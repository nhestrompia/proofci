#!/usr/bin/env python3
import json
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from kernel_provenance import (
    ProvenanceError,
    canonical_kernel,
    extract_kernel_from_archive,
    load_kernel_provenance,
    read_crate_archive,
    verify_kernel_bytes,
)
from r0bf import decode_program_binary, encode_program_binary


def run(cmd):
    cp = subprocess.run(cmd, text=True, capture_output=True)
    return {'exit': cp.returncode, 'stdout': cp.stdout, 'stderr': cp.stderr, 'combined': cp.stdout + cp.stderr}


def loadable_mutation_offset(elf):
    phoff, = struct.unpack_from('<I', elf, 28)
    phentsize, = struct.unpack_from('<H', elf, 42)
    phnum, = struct.unpack_from('<H', elf, 44)
    for index in range(phnum):
        at = phoff + index * phentsize
        p_type, p_offset, _, _, p_filesz, _, _, _ = struct.unpack_from('<IIIIIIII', elf, at)
        if p_type == 1 and p_offset >= 1024 and p_filesz > 128:
            return p_offset + 100
    raise RuntimeError('no suitable PT_LOAD mutation point found')


def verify_build(sp, user, package):
    return run([sys.executable, str(sp / 'tools/verify_guest_build.py'), str(sp), str(user), str(package)])


def verification_errors(result):
    try:
        return json.loads(result['stdout']).get('errors', [])
    except Exception:
        return [result['combined'].strip()[-700:]]


def main():
    if len(sys.argv) != 2:
        print('usage: test_guest_provenance.py SPIKE_ROOT', file=sys.stderr)
        return 64
    sp = Path(sys.argv[1]).resolve()
    target = sp / 'guest/target/riscv32im-risc0-zkvm-elf/release'
    user_path = target / 'proofci-execution-receipt-guest'
    package_path = target / 'proofci-execution-receipt-guest.bin'
    if not user_path.exists() or not package_path.exists():
        print('guest build artifacts are missing; run tools/build_guest.sh first', file=sys.stderr)
        return 64

    controls = []
    provenance = load_kernel_provenance(sp)
    kernel, metadata = canonical_kernel(sp)
    controls.append({
        'control': 'canonical pinned crate extraction',
        'expected': 'locked crates.io archive yields the pinned kernel SHA-256',
        'passed': len(kernel) == int(provenance['kernel_size_bytes']),
        'kernel_sha256': provenance['kernel_sha256'],
        'archive_sha256': provenance['archive_sha256'],
        'archive_origin': metadata['archive_origin'],
    })

    archive, _ = read_crate_archive(provenance)
    tampered_archive = bytearray(archive)
    tampered_archive[-1] ^= 1
    try:
        extract_kernel_from_archive(bytes(tampered_archive), provenance)
        passed = False
        detail = 'tampered archive was accepted'
    except ProvenanceError as exc:
        detail = str(exc)
        passed = 'crate archive SHA-256 mismatch' in detail
    controls.append({
        'control': 'tampered crate archive',
        'expected': 'archive checksum mismatch is rejected before extraction',
        'passed': passed,
        'detail': detail,
    })

    tampered_kernel = bytearray(kernel)
    tampered_kernel[512] ^= 1
    try:
        verify_kernel_bytes(bytes(tampered_kernel), provenance)
        passed = False
        detail = 'tampered kernel bytes were accepted'
    except ProvenanceError as exc:
        detail = str(exc)
        passed = 'kernel SHA-256 mismatch' in detail
    controls.append({
        'control': 'tampered kernel bytes before packaging',
        'expected': 'kernel digest mismatch is rejected before packaging',
        'passed': passed,
        'detail': detail,
    })

    original_user = user_path.read_bytes()
    _, packaged_user, packaged_kernel = decode_program_binary(package_path.read_bytes())
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        bad_kernel = bytearray(packaged_kernel)
        bad_kernel[loadable_mutation_offset(bad_kernel)] ^= 1
        bad_kernel_package = td / 'tampered-kernel.bin'
        bad_kernel_package.write_bytes(encode_program_binary(packaged_user, bytes(bad_kernel)))
        r = verify_build(sp, user_path, bad_kernel_package)
        controls.append({
            'control': 'tampered kernel inside R0BF package',
            'expected': 'guest build verification fails on the packaged kernel digest',
            'passed': r['exit'] != 0 and 'kernel SHA-256 mismatch' in r['combined'],
            'detail': verification_errors(r),
        })

        changed_user = bytearray(original_user)
        mutation_at = loadable_mutation_offset(changed_user)
        changed_user[mutation_at] ^= 1
        changed_user_path = td / 'tampered-user-elf'
        changed_user_path.write_bytes(changed_user)
        changed_package = td / 'tampered-user.bin'
        changed_package.write_bytes(encode_program_binary(bytes(changed_user), packaged_kernel))
        r = verify_build(sp, changed_user_path, changed_package)
        actual_id = None
        expected_id = None
        try:
            detail_json = json.loads(r['stdout'])['guest_image_id']
            actual_id = detail_json['r0vm_actual']
            expected_id = detail_json['verifier_config']
        except Exception:
            pass
        controls.append({
            'control': 'tampered user ELF inside R0BF package',
            'expected': 'r0vm computes a different guest image ID and verification fails against the checked-in ID',
            'passed': r['exit'] != 0 and 'guest image ID mismatch' in r['combined'] and actual_id is not None and actual_id != expected_id,
            'detail': verification_errors(r),
            'tampered_guest_image_id': actual_id,
        })

    ok = all(x['passed'] for x in controls)
    out = {
        'schema': 1,
        'ok': ok,
        'result': 'guest-provenance-controls-pass' if ok else 'guest-provenance-controls-failure',
        'controls': controls,
    }
    result_path = sp / 'results/guest-provenance-controls.json'
    result_path.write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps(out, indent=2))
    return 0 if ok else 1


if __name__ == '__main__':
    raise SystemExit(main())
