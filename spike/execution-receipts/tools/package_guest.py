#!/usr/bin/env python3
import hashlib
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from kernel_provenance import ProvenanceError, canonical_kernel, sha256_bytes, verify_elf32_riscv
from r0bf import decode_program_binary, encode_program_binary


def package_guest(user_path, out_path, spike_root):
    user_path = Path(user_path)
    out_path = Path(out_path)
    user = user_path.read_bytes()
    verify_elf32_riscv(user, 'guest user')
    kernel, provenance = canonical_kernel(spike_root)
    blob = encode_program_binary(user, kernel)
    _, packaged_user, packaged_kernel = decode_program_binary(blob)
    if packaged_user != user:
        raise ProvenanceError('R0BF round-trip user ELF mismatch')
    if packaged_kernel != kernel:
        raise ProvenanceError('R0BF round-trip kernel ELF mismatch')
    out_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = out_path.with_name(out_path.name + '.tmp')
    tmp.write_bytes(blob)
    os.replace(tmp, out_path)
    return {
        'crate': provenance['crate'],
        'version': provenance['version'],
        'crate_source': provenance['crate_source'],
        'archive_sha256': provenance['archive_sha256'],
        'archive_origin': provenance['archive_origin'],
        'kernel_member': provenance['kernel_member'],
        'kernel_sha256': hashlib.sha256(kernel).hexdigest(),
        'kernel_size_bytes': len(kernel),
        'user_elf_sha256': sha256_bytes(user),
        'user_elf_size_bytes': len(user),
        'package_sha256': sha256_bytes(blob),
        'package_size_bytes': len(blob),
    }


def main():
    if len(sys.argv) != 3:
        print('usage: package_guest.py USER_ELF OUT_R0BF', file=sys.stderr)
        return 64
    spike_root = Path(__file__).resolve().parents[1]
    try:
        metadata = package_guest(sys.argv[1], sys.argv[2], spike_root)
    except (OSError, ValueError, ProvenanceError) as exc:
        print(f'guest packaging failed: {exc}', file=sys.stderr)
        return 1
    print(json.dumps(metadata, indent=2))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
