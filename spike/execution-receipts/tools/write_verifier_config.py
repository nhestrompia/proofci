#!/usr/bin/env python3
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from evidence_identity import ACTION_REF, BASE_COMMIT, EVIDENCE_SCOPE, HEAD_COMMIT, IMAGE, case_settings, corpus_payload, digest_tree, sha256_bytes


def sha256_file(path):
    return sha256_bytes(Path(path).read_bytes())


def exact_inputs(sp):
    sys.path.insert(0, str(sp / 'tools'))
    from distill_report import distill
    failing = distill(sp / 'evidence/reports/ts-failing-report.json')
    by_function = {b['function']: b['first_input'] for b in failing['behavior']}
    pricing = by_function['src/config/price.ts::deriveAuctionPricing']
    spacing = by_function['src/config/price.ts::deriveAuctionTickSpacing']
    return {'pricing': [int(pricing[:-1])], 'tick_spacing': [int(spacing[:-1])]}


def main():
    sp = Path(sys.argv[1])
    image_id = (sp / 'results/image-id.txt').read_text().strip() if (sp / 'results/image-id.txt').exists() else sys.argv[2]
    inputs = exact_inputs(sp)
    pricing_payload = corpus_payload(inputs['pricing'])
    spacing_payload = corpus_payload(inputs['tick_spacing'])
    config = {
        'schema': 1,
        'risc0_version': '3.1.0',
        'receipt_kind': 'composite',
        'guest_image_id': image_id,
        'action_ref': ACTION_REF,
        'base_commit': BASE_COMMIT,
        'head_commit': HEAD_COMMIT,
        'proofci_image': IMAGE,
        'evidence_scope': EVIDENCE_SCOPE,
        'complete_behavior_verification': False,
        'gate_success': False,
        'corpus': {
            'pricing': {
                'inputs': [f'{v}n' for v in inputs['pricing']],
                'sha256': sha256_bytes(pricing_payload),
                'input_count': len(inputs['pricing']),
            },
            'tick_spacing': {
                'inputs': [f'{v}n' for v in inputs['tick_spacing']],
                'sha256': sha256_bytes(spacing_payload),
                'input_count': len(inputs['tick_spacing']),
            },
        },
        'cases': {},
    }
    for case in ('clean', 'failing'):
        settings = case_settings(case)
        candidate = sp / 'evidence' / settings['candidate_root']
        report = sp / 'evidence/reports' / settings['report']
        input_json = sp / 'results' / f'{case}-input.json'
        input_frame = sp / 'results' / f'{case}-input.frame'
        config['cases'][case] = {
            'package_path': settings['package_path'],
            'candidate_root': settings['candidate_root'],
            'report': settings['report'],
            'expected_receipt_verdict': 'pass-exact-evidence-prefix-not-complete' if case == 'clean' else 'fail-exact-evidence',
            'expected_application_passed_within_exact_scope': case == 'clean',
            'base_manifest_sha256': digest_tree(sp / 'evidence/base'),
            'candidate_manifest_sha256': digest_tree(candidate),
            'base_constants_sha256': sha256_file(sp / 'evidence/base/src/constants.ts'),
            'candidate_constants_sha256': sha256_file(candidate / 'src/constants.ts'),
            'base_price_sha256': sha256_file(sp / 'evidence/base/src/config/price.ts'),
            'candidate_price_sha256': sha256_file(candidate / 'src/config/price.ts'),
            'report_sha256': sha256_file(report),
            'input_json_sha256': sha256_file(input_json),
            'input_frame_sha256': sha256_file(input_frame),
        }
    out = sp / 'verifier-config.json'
    out.write_text(json.dumps(config, indent=2) + '\n')
    print(out)


if __name__ == '__main__':
    main()
