#!/usr/bin/env python3
import hashlib
import json
import struct
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from evidence_identity import ACTION_REF, BASE_COMMIT, EVIDENCE_SCOPE, HEAD_COMMIT, IMAGE, case_settings, corpus_payload, frame


def files(root):
    return [{'path': str(p.relative_to(root)), 'text': p.read_text()} for p in sorted(root.rglob('*')) if p.is_file()]


def encode_files(root):
    fs = files(root)
    out = struct.pack('<I', len(fs))
    for f in fs:
        p = f['path'].encode()
        b = f['text'].encode()
        out += struct.pack('<I', len(p)) + p + struct.pack('<I', len(b)) + b
    return out


def exact_inputs(sp):
    distilled = json.loads(subprocess.check_output([
        sys.executable,
        str(sp / 'tools/distill_report.py'),
        str(sp / 'evidence/reports/ts-failing-report.json'),
    ], text=True))
    by_function = {b['function']: b['first_input'] for b in distilled['behavior']}
    pricing = by_function['src/config/price.ts::deriveAuctionPricing']
    spacing = by_function['src/config/price.ts::deriveAuctionTickSpacing']
    if not pricing.endswith('n') or not spacing.endswith('n'):
        raise RuntimeError('report first evidence is not a bigint literal')
    return {'pricing': [int(pricing[:-1])], 'tick_spacing': [int(spacing[:-1])]}


def main():
    sp = Path(sys.argv[1])
    case = sys.argv[2]
    settings = case_settings(case)
    report_path = sp / 'evidence/reports' / settings['report']
    distilled = json.loads(subprocess.check_output([
        sys.executable,
        str(sp / 'tools/distill_report.py'),
        str(report_path),
    ], text=True))
    inputs = exact_inputs(sp)
    out = {
        'schema': 3,
        'case': case,
        'evidence_scope': EVIDENCE_SCOPE,
        'base_commit': BASE_COMMIT,
        'head_commit': HEAD_COMMIT,
        'package_path': settings['package_path'],
        'proofci_image': IMAGE,
        'report_sha256': hashlib.sha256(report_path.read_bytes()).hexdigest(),
        'action_ref': ACTION_REF,
        'exact_inputs': inputs,
        'report': distilled,
    }
    data = json.dumps(out, separators=(',', ':')).encode()
    pricing_payload = corpus_payload(inputs['pricing'])
    spacing_payload = corpus_payload(inputs['tick_spacing'])
    target = sp / 'results' / f'{case}-input.json'
    target.write_bytes(data)
    frame_path = sp / 'results' / f'{case}-input.frame'
    frame_path.write_bytes(
        frame(data)
        + frame(encode_files(sp / 'evidence/base'))
        + frame(encode_files(sp / 'evidence' / settings['candidate_root']))
        + frame(pricing_payload)
        + frame(spacing_payload)
        + frame(report_path.read_bytes())
    )
    print(json.dumps({
        'input_json': str(target),
        'input_frame': str(frame_path),
        'pricing_corpus_sha256': hashlib.sha256(pricing_payload).hexdigest(),
        'tick_spacing_corpus_sha256': hashlib.sha256(spacing_payload).hexdigest(),
    }, indent=2))


if __name__ == '__main__':
    main()
