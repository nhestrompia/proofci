#!/usr/bin/env python3
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from distill_report import distill
from evidence_identity import EVIDENCE_SCOPE, case_settings, corpus_payload, digest_tree, sha256_bytes


def sha256_file(path):
    return sha256_bytes(Path(path).read_bytes())


def behavior_entry(report, suffix):
    for entry in report['behavior']:
        if entry['function'].endswith(suffix):
            return entry
    return None


def exact_inputs_from_reports(evidence):
    failing = distill(evidence / 'reports/ts-failing-report.json')
    pricing = behavior_entry(failing, '::deriveAuctionPricing')['first_input']
    spacing = behavior_entry(failing, '::deriveAuctionTickSpacing')['first_input']
    return {'pricing': [int(pricing[:-1])], 'tick_spacing': [int(spacing[:-1])]}


def run_typed_verify(sp, receipt, image_id):
    binary = Path(os.environ.get('PROOFCI_RECEIPT_VERIFIER', sp / 'verifier/target/release/proofci-receipt-verifier'))
    if not binary.exists():
        return {'ok': False, 'error': f'typed verifier binary missing: {binary}; run cargo build --release --locked in verifier/'}
    with tempfile.TemporaryDirectory() as td:
        journal_path = Path(td) / 'authenticated-journal.bin'
        start = time.monotonic()
        cp = subprocess.run([str(binary), str(receipt), image_id, str(journal_path)], text=True, capture_output=True)
        wall_seconds = time.monotonic() - start
        out = {'ok': cp.returncode == 0, 'wall_seconds': wall_seconds, 'stdout': cp.stdout.strip(), 'stderr': cp.stderr.strip(), 'exit': cp.returncode}
        if cp.returncode != 0:
            return out
        try:
            meta = json.loads(cp.stdout)
            out.update(meta)
            out['authenticated_journal'] = journal_path.read_bytes()
        except Exception as exc:
            out['ok'] = False
            out['error'] = f'typed verifier output was invalid: {exc}'
        return out


def compare_report_scope(journal, expected, prefix, checks):
    entry = behavior_entry(expected, f'::{prefix}')
    journal_prefix = 'tick_spacing' if prefix == 'deriveAuctionTickSpacing' else 'pricing'
    checks[f'report_{journal_prefix}_count'] = journal.get(f'report_{journal_prefix}_count') == (entry['count'] if entry else 0)
    checks[f'report_{journal_prefix}_tested'] = journal.get(f'report_{journal_prefix}_tested') == (entry['tested'] if entry else 0)
    checks[f'report_{journal_prefix}_first_input'] = journal.get(f'report_{journal_prefix}_first_input') == (entry['first_input'] if entry else '')


def main():
    if len(sys.argv) not in (4, 5):
        print('usage: verify_receipt.py RECEIPT CASE SPIKE_ROOT [EVIDENCE_ROOT]', file=sys.stderr)
        return 64
    receipt = Path(sys.argv[1])
    case = sys.argv[2]
    sp = Path(sys.argv[3])
    evidence = Path(sys.argv[4]) if len(sys.argv) == 5 else sp / 'evidence'
    config = json.loads((sp / 'verifier-config.json').read_text())
    if case not in config['cases']:
        print(f'unknown case {case!r}', file=sys.stderr)
        return 64
    expected_case = config['cases'][case]
    settings = case_settings(case)
    candidate = evidence / settings['candidate_root']
    report_path = evidence / 'reports' / settings['report']
    input_json_path = sp / 'results' / f'{case}-input.json'
    input_frame_path = sp / 'results' / f'{case}-input.frame'

    crypto = run_typed_verify(sp, receipt, config['guest_image_id'])
    out = {
        'schema': 1,
        'receipt': str(receipt),
        'receipt_sha256': sha256_file(receipt),
        'case': case,
        'cryptographic_verify': {k: v for k, v in crypto.items() if k != 'authenticated_journal'},
        'complete_behavior_verification': False,
        'gate_success': False,
        'exit_meaning': 'zero means only that the fixed receipt and exact-scope evidence binding are valid; it never means complete verification, production gate success, or a passing application',
    }
    if not crypto['ok']:
        out['semantic_status'] = 'not checked: typed receipt verification failed'
        print(json.dumps(out, indent=2))
        return 2

    journal_bytes = crypto.pop('authenticated_journal')
    out['cryptographic_verify'] = {k: v for k, v in crypto.items() if k != 'authenticated_journal'}
    try:
        journal = json.loads(journal_bytes.decode('utf-8'))
    except Exception as exc:
        out['semantic_status'] = f'authenticated journal bytes are not valid UTF-8 JSON: {exc}'
        print(json.dumps(out, indent=2))
        return 3

    expected_report = distill(report_path)
    inputs = exact_inputs_from_reports(evidence)
    pricing_payload = corpus_payload(inputs['pricing'])
    spacing_payload = corpus_payload(inputs['tick_spacing'])
    input_json = json.loads(input_json_path.read_text())

    binding_values = {
        'base_manifest_sha256': digest_tree(evidence / 'base'),
        'candidate_manifest_sha256': digest_tree(candidate),
        'base_constants_sha256': sha256_file(evidence / 'base/src/constants.ts'),
        'candidate_constants_sha256': sha256_file(candidate / 'src/constants.ts'),
        'base_price_sha256': sha256_file(evidence / 'base/src/config/price.ts'),
        'candidate_price_sha256': sha256_file(candidate / 'src/config/price.ts'),
        'report_sha256': sha256_file(report_path),
        'input_json_sha256': sha256_file(input_json_path),
        'input_frame_sha256': sha256_file(input_frame_path),
    }
    binding_checks = {f'config_{key}': value == expected_case[key] for key, value in binding_values.items()}
    corpus_checks = {
        'config_pricing_corpus_sha256': sha256_bytes(pricing_payload) == config['corpus']['pricing']['sha256'],
        'config_tick_spacing_corpus_sha256': sha256_bytes(spacing_payload) == config['corpus']['tick_spacing']['sha256'],
        'input_json_schema': input_json.get('schema') == 3,
        'input_json_case': input_json.get('case') == case,
        'input_json_scope': input_json.get('evidence_scope') == EVIDENCE_SCOPE,
        'input_json_pricing_inputs': input_json.get('exact_inputs', {}).get('pricing') == inputs['pricing'],
        'input_json_tick_spacing_inputs': input_json.get('exact_inputs', {}).get('tick_spacing') == inputs['tick_spacing'],
    }

    checks = {
        'receipt_kind': crypto.get('receipt_kind') == config['receipt_kind'],
        'journal_schema': journal.get('schema') == 2,
        'case': journal.get('case') == case,
        'expected_receipt_verdict': journal.get('receipt_verdict') == expected_case['expected_receipt_verdict'],
        'expected_application_result': journal.get('application_passed_within_exact_scope') is expected_case['expected_application_passed_within_exact_scope'],
        'scope': journal.get('evidence_scope') == config['evidence_scope'] == EVIDENCE_SCOPE,
        'never_complete': journal.get('complete_behavior_verification') is False,
        'never_gate_success': journal.get('gate_success') is False,
        'base_commit': journal.get('base_commit') == config['base_commit'],
        'head_commit': journal.get('head_commit') == config['head_commit'],
        'package_path': journal.get('package_path') == expected_case['package_path'],
        'proofci_image': journal.get('proofci_image') == config['proofci_image'],
        'action_ref': journal.get('action_ref') == config['action_ref'],
        'base_manifest_sha256': journal.get('base_manifest_sha256') == expected_case['base_manifest_sha256'],
        'candidate_manifest_sha256': journal.get('candidate_manifest_sha256') == expected_case['candidate_manifest_sha256'],
        'base_constants_sha256': journal.get('base_constants_sha256') == expected_case['base_constants_sha256'],
        'candidate_constants_sha256': journal.get('candidate_constants_sha256') == expected_case['candidate_constants_sha256'],
        'base_price_sha256': journal.get('base_price_sha256') == expected_case['base_price_sha256'],
        'candidate_price_sha256': journal.get('candidate_price_sha256') == expected_case['candidate_price_sha256'],
        'report_sha256': journal.get('report_sha256') == expected_case['report_sha256'],
        'pricing_corpus_sha256': journal.get('pricing_corpus_sha256') == config['corpus']['pricing']['sha256'],
        'tick_spacing_corpus_sha256': journal.get('tick_spacing_corpus_sha256') == config['corpus']['tick_spacing']['sha256'],
        'pricing_input_count': journal.get('pricing_input_count') == config['corpus']['pricing']['input_count'],
        'tick_spacing_input_count': journal.get('tick_spacing_input_count') == config['corpus']['tick_spacing']['input_count'],
        'pricing_inputs': journal.get('pricing_inputs') == config['corpus']['pricing']['inputs'],
        'tick_spacing_inputs': journal.get('tick_spacing_inputs') == config['corpus']['tick_spacing']['inputs'],
        'reported_passed': journal.get('reported_passed') is expected_report['passed'],
        'report_policy_source': journal.get('report_policy_source') == expected_report['policy_source'],
        'report_invalid_contract': journal.get('report_invalid_contract') is expected_report['invalid_contract'],
        'report_context_matches_input': journal.get('report_context_matches_input') is True,
        'report_guarantee_statuses': journal.get('report_guarantee_statuses') == [g['status'] for g in expected_report['guarantees']],
        'report_guarantee_required': journal.get('report_guarantee_required') == [g['required'] for g in expected_report['guarantees']],
        'pricing_exact_evidence_matches_report': journal.get('pricing_exact_evidence_matches_report') is True,
        'tick_spacing_exact_evidence_matches_report': journal.get('tick_spacing_exact_evidence_matches_report') is True,
        'exact_evidence_matches_report': journal.get('exact_evidence_matches_report') is True,
    }
    compare_report_scope(journal, expected_report, 'deriveAuctionPricing', checks)
    compare_report_scope(journal, expected_report, 'deriveAuctionTickSpacing', checks)
    checks.update(binding_checks)
    checks.update(corpus_checks)

    semantic_pass = all(checks.values())
    if semantic_pass:
        outcome = 'valid-clean-exact-prefix-evidence' if case == 'clean' else 'valid-failing-exact-evidence'
    else:
        outcome = 'invalid-evidence'
    out.update({
        'journal_sha256': sha256_bytes(journal_bytes),
        'journal_bytes': len(journal_bytes),
        'journal': journal,
        'binding_current_inputs': binding_values,
        'checks': checks,
        'semantic_status': 'pass' if semantic_pass else 'fail',
        'evidence_valid': semantic_pass,
        'verification_outcome': outcome,
        'application_passed_within_exact_scope': journal.get('application_passed_within_exact_scope'),
    })
    print(json.dumps(out, indent=2))
    return 0 if semantic_pass else 4


if __name__ == '__main__':
    raise SystemExit(main())
