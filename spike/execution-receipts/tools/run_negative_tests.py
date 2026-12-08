#!/usr/bin/env python3
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def run(cmd):
    cp = subprocess.run(cmd, text=True, capture_output=True)
    return {'exit': cp.returncode, 'stdout': cp.stdout, 'stderr': cp.stderr}


def verify(sp, receipt, case, evidence=None):
    cmd = [sys.executable, str(sp / 'tools/verify_receipt.py'), str(receipt), case, str(sp)]
    if evidence is not None:
        cmd.append(str(evidence))
    return run(cmd)


def failed_checks(stdout):
    try:
        detail = json.loads(stdout)
        return [k for k, v in detail.get('checks', {}).items() if not v]
    except Exception:
        return []


def main():
    sp = Path(sys.argv[1])
    case = sys.argv[2]
    receipt = sp / 'results' / f'{case}-exact-receipt.bin'
    results = []

    with tempfile.TemporaryDirectory() as td:
        tampered = Path(td) / 'tampered-receipt.bin'
        data = bytearray(receipt.read_bytes())
        data[1024] ^= 1
        tampered.write_bytes(data)
        r = verify(sp, tampered, case)
        results.append({
            'test': 'tampered receipt bytes',
            'expected': 'typed cryptographic verification failure',
            'passed': r['exit'] != 0,
            'detail': (r['stdout'] + r['stderr']).strip()[-500:],
        })

    other = 'clean' if case == 'failing' else 'failing'
    r = verify(sp, receipt, other)
    results.append({
        'test': 'receipt checked against the wrong case',
        'expected': 'independent case, path, manifest, report, and verdict rejection',
        'passed': r['exit'] != 0,
        'failed_checks': failed_checks(r['stdout']),
        'detail': r['stdout'][-500:],
    })

    dev_receipt = sp / 'results' / f'{case}-dev-receipt.bin'
    if dev_receipt.exists():
        r = verify(sp, dev_receipt, case)
        results.append({
            'test': 'dev-mode fake receipt',
            'expected': 'explicit rejection before cryptographic acceptance',
            'passed': r['exit'] != 0 and 'fake receipts are rejected' in (r['stdout'] + r['stderr']),
            'detail': (r['stdout'] + r['stderr']).strip()[-500:],
        })

    mutations = {
        'stale-source-edit': ('candidate', 'src/constants.ts', '99n' if case == 'failing' else '100n', '98n'),
        'stale-proof-edit': ('candidate', 'proofci/Proofs.lean', 'theorem', 'theorem -- spike-edit\ntheorem'),
        'stale-policy-edit': ('candidate', 'proofci.yaml', 'version:', '# spike-edit\nversion:'),
        'stale-report-edit': ('report', None, None, None),
    }
    for name, (side, rel, old, new) in mutations.items():
        with tempfile.TemporaryDirectory() as td:
            ev = Path(td) / 'evidence'
            shutil.copytree(sp / 'evidence', ev)
            if side == 'report':
                report = ev / 'reports' / ('ts-failing-report.json' if case == 'failing' else 'ts-clean-report.json')
                report.write_text(report.read_text() + '\n')
            else:
                root = ev / ('head-failing' if case == 'failing' else 'head-clean')
                p = root / rel
                text = p.read_text()
                if old not in text:
                    raise RuntimeError(f'mutation marker {old} absent in {p}')
                p.write_text(text.replace(old, new, 1))
            r = verify(sp, receipt, case, ev)
            results.append({
                'test': name,
                'expected': 'semantic staleness rejection',
                'passed': r['exit'] != 0,
                'failed_checks': failed_checks(r['stdout']),
                'detail': r['stdout'][-500:],
            })

    out = sp / 'results' / f'{case}-exact-negative-tests.json'
    out.write_text(json.dumps(results, indent=2) + '\n')
    print(json.dumps(results, indent=2))
    return 0 if all(x['passed'] for x in results) else 1


if __name__ == '__main__':
    raise SystemExit(main())
