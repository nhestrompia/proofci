#!/usr/bin/env python3
import json
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from kernel_provenance import ProvenanceError, canonical_kernel, sha256_bytes, verify_kernel_bytes
from r0bf import decode_program_binary


def rel(path, root):
    try:
        return str(Path(path).relative_to(root))
    except ValueError:
        return str(path)


def r0vm_image_id(package):
    try:
        cp = subprocess.run(['r0vm', '--elf', str(package), '--id'], text=True, capture_output=True)
    except FileNotFoundError:
        raise RuntimeError('r0vm is not on PATH')
    if cp.returncode != 0:
        raise RuntimeError(f'r0vm --id failed: {(cp.stderr or cp.stdout).strip()}')
    ids = re.findall(r'(?<![0-9a-fA-F])[0-9a-fA-F]{64}(?![0-9a-fA-F])', cp.stdout)
    unique = sorted(set(ids))
    if len(unique) != 1:
        raise RuntimeError(f'r0vm --id did not print exactly one image ID: {cp.stdout.strip()!r}')
    return unique[0].lower()


def main():
    if len(sys.argv) not in (4, 5):
        print('usage: verify_guest_build.py SPIKE_ROOT USER_ELF R0BF_PACKAGE [RESULT_JSON]', file=sys.stderr)
        return 64
    sp = Path(sys.argv[1]).resolve()
    user_path = Path(sys.argv[2])
    package_path = Path(sys.argv[3])
    result_path = Path(sys.argv[4]) if len(sys.argv) == 5 else None
    errors = []
    checks = {}

    def check(name, passed, detail):
        checks[name] = bool(passed)
        if not passed:
            errors.append(f'{name}: {detail}')

    try:
        config = json.loads((sp / 'verifier-config.json').read_text())
        config_id = config['guest_image_id'].lower()
    except Exception as exc:
        print(f'guest build verification failed: read verifier-config.json: {exc}', file=sys.stderr)
        return 1
    try:
        recorded_id = (sp / 'results/image-id.txt').read_text().strip().lower()
    except Exception as exc:
        print(f'guest build verification failed: read results/image-id.txt: {exc}', file=sys.stderr)
        return 1
    check('checked_in_guest_ids_agree', config_id == recorded_id, f'verifier-config.json has {config_id}, results/image-id.txt has {recorded_id}')

    canonical = None
    provenance = None
    try:
        canonical, provenance = canonical_kernel(sp)
    except (OSError, ProvenanceError) as exc:
        errors.append(f'canonical kernel provenance: {exc}')
        checks['canonical_kernel_provenance'] = False
    else:
        checks['canonical_kernel_provenance'] = True

    try:
        user = user_path.read_bytes()
        blob = package_path.read_bytes()
        _, packaged_user, packaged_kernel = decode_program_binary(blob)
    except Exception as exc:
        print(f'guest build verification failed: read or decode inputs: {exc}', file=sys.stderr)
        return 1

    check('packaged_user_matches_build_output', packaged_user == user, 'R0BF user bytes differ from the cargo build output')
    if canonical is not None:
        try:
            verify_kernel_bytes(packaged_kernel, provenance)
            checks['packaged_kernel_digest'] = True
        except ProvenanceError as exc:
            checks['packaged_kernel_digest'] = False
            errors.append(f'packaged kernel digest: {exc}')
        check('packaged_kernel_matches_canonical_crate_member', packaged_kernel == canonical, 'R0BF kernel bytes differ from the pinned crate member')

    try:
        actual_id = r0vm_image_id(package_path)
        checks['r0vm_image_id_computed'] = True
    except RuntimeError as exc:
        actual_id = None
        checks['r0vm_image_id_computed'] = False
        errors.append(f'guest image ID computation: {exc}')
    if actual_id is not None:
        check('guest_image_id_matches_checked_in_id', actual_id == config_id, f'guest image ID mismatch: expected checked-in {config_id}, got {actual_id}; reproduction failed')

    ok = not errors and all(checks.values())
    out = {
        'schema': 1,
        'ok': ok,
        'checked_at': datetime.now(timezone.utc).isoformat().replace('+00:00', 'Z'),
        'result': 'guest-build-provenance-match' if ok else 'guest-build-provenance-failure',
        'errors': errors,
        'checks': checks,
        'kernel': provenance,
        'user_elf': {
            'path': rel(user_path, sp),
            'sha256': sha256_bytes(user),
            'size_bytes': len(user),
        },
        'package': {
            'path': rel(package_path, sp),
            'sha256': sha256_bytes(blob),
            'size_bytes': len(blob),
        },
        'guest_image_id': {
            'verifier_config': config_id,
            'results_image_id_txt': recorded_id,
            'r0vm_actual': actual_id,
            'matches_checked_in': actual_id == config_id == recorded_id,
        },
    }
    if ok and result_path is not None:
        result_path.parent.mkdir(parents=True, exist_ok=True)
        result_path.write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps(out, indent=2))
    return 0 if ok else 1


if __name__ == '__main__':
    raise SystemExit(main())
