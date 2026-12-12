#!/usr/bin/env python3
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

TYPED_REJECTIONS = (
    'typed Receipt::verify_with_context rejected the receipt',
    'dev-mode fake receipts are rejected',
)


def run(cmd):
    cp = subprocess.run(cmd, text=True, capture_output=True)
    return {'exit': cp.returncode, 'stdout': cp.stdout, 'stderr': cp.stderr}


def verify(sp, receipt, case, evidence=None):
    cmd = [sys.executable, str(sp / 'tools/verify_receipt.py'), str(receipt), case, str(sp)]
    if evidence is not None:
        cmd.append(str(evidence))
    return run(cmd)


def classify(result):
    try:
        detail = json.loads(result['stdout'])
    except Exception:
        return 'infrastructure-or-malformed-output', {}, []
    if not isinstance(detail, dict) or not isinstance(detail.get('cryptographic_verify'), dict):
        return 'infrastructure-or-malformed-output', {}, []
    crypto = detail['cryptographic_verify']
    checks = detail.get('checks') if isinstance(detail.get('checks'), dict) else {}
    failed = sorted(k for k, v in checks.items() if v is not True)
    if crypto.get('ok') is True:
        if detail.get('semantic_status') == 'fail' and detail.get('evidence_valid') is False and checks:
            return 'cryptographically-valid-semantic-rejection', detail, failed
        if detail.get('semantic_status') == 'pass' and detail.get('evidence_valid') is True:
            return 'cryptographically-valid-semantic-pass', detail, failed
        return 'infrastructure-or-malformed-output', detail, failed
    stderr = crypto.get('stderr')
    if crypto.get('ok') is False and isinstance(stderr, str) and any(x in stderr for x in TYPED_REJECTIONS):
        return 'typed-cryptographic-rejection', detail, failed
    return 'infrastructure-or-malformed-output', detail, failed


def row(test, expected, result, passed):
    classification, _, failed = classify(result)
    return {
        'test': test,
        'expected': expected,
        'passed': bool(passed),
        'classification': classification,
        'failed_checks': failed,
        'detail': (result['stdout'] + result['stderr']).strip()[-500:],
    }


def semantic_detection(result, required_failed_checks):
    classification, _, failed = classify(result)
    return classification == 'cryptographically-valid-semantic-rejection' and all(x in failed for x in required_failed_checks)


def typed_rejection(result, needle):
    classification, detail, _ = classify(result)
    stderr = detail.get('cryptographic_verify', {}).get('stderr', '') if isinstance(detail, dict) else ''
    return classification == 'typed-cryptographic-rejection' and needle in stderr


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
        results.append(row(
            'tampered receipt bytes',
            'typed cryptographic verification failure',
            r,
            typed_rejection(r, 'typed Receipt::verify_with_context rejected the receipt'),
        ))

    other = 'clean' if case == 'failing' else 'failing'
    r = verify(sp, receipt, other)
    wrong_case_checks = ['case', 'expected_receipt_verdict', 'package_path', 'candidate_manifest_sha256', 'report_sha256']
    results.append(row(
        'receipt checked against the wrong case',
        'cryptographically valid receipt with independent case, path, manifest, report, and verdict rejection',
        r,
        semantic_detection(r, wrong_case_checks),
    ))

    dev_receipt = sp / 'results' / f'{case}-dev-receipt.bin'
    if dev_receipt.exists():
        r = verify(sp, dev_receipt, case)
        results.append(row(
            'dev-mode fake receipt',
            'explicit typed rejection before cryptographic acceptance',
            r,
            typed_rejection(r, 'dev-mode fake receipts are rejected'),
        ))
    else:
        results.append({
            'test': 'dev-mode fake receipt',
            'expected': 'explicit typed rejection before cryptographic acceptance',
            'passed': False,
            'classification': 'infrastructure-or-malformed-output',
            'failed_checks': [],
            'detail': f'dev receipt fixture missing: {dev_receipt}',
        })

    mutations = {
        'stale-source-edit': ('candidate', 'src/constants.ts', '99n' if case == 'failing' else '100n', '98n', ['config_candidate_manifest_sha256', 'config_candidate_constants_sha256']),
        'stale-proof-edit': ('candidate', 'proofci/Proofs.lean', 'theorem', 'theorem -- spike-edit\ntheorem', ['config_candidate_manifest_sha256']),
        'stale-policy-edit': ('candidate', 'proofci.yaml', 'version:', '# spike-edit\nversion:', ['config_candidate_manifest_sha256']),
        'stale-report-edit': ('report', None, None, None, ['config_report_sha256']),
    }
    for name, (side, rel, old, new, required_checks) in mutations.items():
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
            results.append(row(
                name,
                'cryptographically valid receipt with the relevant semantic staleness check failed',
                r,
                semantic_detection(r, required_checks),
            ))

    out = sp / 'results' / f'{case}-exact-negative-tests.json'
    out.write_text(json.dumps(results, indent=2) + '\n')
    print(json.dumps(results, indent=2))
    return 0 if all(x['passed'] for x in results) else 1


if __name__ == '__main__':
    raise SystemExit(main())
