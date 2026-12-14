#!/usr/bin/env python3
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path


def ts(value):
    return datetime.fromisoformat(value.replace('Z', '+00:00'))


def elapsed(a, b):
    return (ts(b) - ts(a)).total_seconds()


def parse_jobs(path):
    text = Path(path).read_text()
    dec = json.JSONDecoder()
    pos = 0
    jobs = []
    while pos < len(text):
        while pos < len(text) and text[pos].isspace():
            pos += 1
        if pos >= len(text):
            break
        obj, pos = dec.raw_decode(text, pos)
        if isinstance(obj, list):
            jobs.extend(obj)
        else:
            jobs.append(obj)
    return jobs


def main():
    artifacts = Path(sys.argv[1])
    jobs_path = Path(sys.argv[2])
    out_dir = Path(sys.argv[3])
    jobs = parse_jobs(jobs_path)
    by_key = {}
    for job in jobs:
        m = re.match(r'(clean|failing) fixed receipt / sample (\d+)', job['name'])
        if not m:
            continue
        by_key[(m.group(1), int(m.group(2)))] = job
    samples = []
    for path in sorted(artifacts.glob('*/measurement.json')):
        data = json.loads(path.read_text())
        key = (data['case'], data['sample'])
        job = by_key[key]
        steps = {s['name']: s for s in job['steps']}
        checkout = elapsed(steps['Checkout benchmark branch']['started_at'], steps['Checkout benchmark branch']['completed_at'])
        upload = elapsed(steps['Upload measurement evidence']['started_at'], steps['Upload measurement evidence']['completed_at'])
        data['queue_seconds'] = elapsed(job['created_at'], job['started_at'])
        data['checkout_seconds'] = checkout
        data['artifact_upload_seconds'] = upload
        data['job_wall_seconds_excluding_queue'] = elapsed(job['started_at'], job['completed_at'])
        data['job_created_at'] = job['created_at']
        data['job_started_at'] = job['started_at']
        data['job_completed_at'] = job['completed_at']
        data['job_url'] = job['html_url']
        data['queue_measurement'] = 'job started_at minus created_at from the GitHub Actions jobs API'
        data['checkout_measurement'] = 'Checkout benchmark branch step completed_at minus started_at from the GitHub Actions jobs API'
        out_dir.mkdir(parents=True, exist_ok=True)
        out = out_dir / f"{data['case']}-sample-{data['sample']}.json"
        out.write_text(json.dumps(data, indent=2) + '\n')
        samples.append(data)

    def stats(case, field):
        vals = [x[field] for x in samples if x['case'] == case]
        return {'min': min(vals), 'median': sorted(vals)[len(vals)//2], 'max': max(vals), 'mean': sum(vals)/len(vals), 'samples': vals}
    fields = ['queue_seconds','checkout_seconds','job_wall_seconds_excluding_queue','wall_seconds_in_job_script','artifact_upload_seconds']
    phase_fields = ['install_download_trusted_verifier','rust_toolchain_download_install','typed_verifier_cargo_build','binding_current_inputs','cryptographic_verify','typed_decode_and_verify_process_wall','semantic_validation_wall_including_second_verify','publication_result']
    summary = {
        'schema': 1,
        'run_id': '47963733216',
        'run_url': 'https://github.com/nhestrompia/proofci-demo/actions/runs/47963733216',
        'demo_branch': 'bench/v032-preinstalled-floor-20261207',
        'demo_commit': '07fb90c90d6d3e3d7a86b95cf94d5d85fe89ab0f',
        'runner': 'ubuntu-24.04 GitHub-hosted standard Linux x64, one fresh runner per matrix job',
        'samples_per_case': 3,
        'queue_note': 'queue is reported separately and never added to verification wall; one failing sample queued behind the other fresh jobs',
        'coverage_mismatch': 'these jobs measure verification of two fixed exact-scope receipts only; they do not measure hosted proving, TypeScript translation, Node semantics generally, Lean/kernel/nanoda checking, sandboxing, package installation, image provenance, or a complete ProofCI Action run',
        'cases': {},
    }
    for case in ('clean','failing'):
        case_stats = {field: stats(case, field) for field in fields}
        case_stats['phases'] = {field: {'min': min(x['phases_seconds'][field] for x in samples if x['case']==case), 'median': sorted(x['phases_seconds'][field] for x in samples if x['case']==case)[1], 'max': max(x['phases_seconds'][field] for x in samples if x['case']==case), 'mean': sum(x['phases_seconds'][field] for x in samples if x['case']==case)/3, 'samples': [x['phases_seconds'][field] for x in samples if x['case']==case]} for field in phase_fields}
        case_stats['verification_outcomes'] = [x['verification']['outcome'] for x in samples if x['case']==case]
        case_stats['receipt_verdicts'] = sorted(set(x['verification']['receipt_verdict'] for x in samples if x['case']==case))
        case_stats['application_passed_within_exact_scope'] = sorted(set(x['verification']['application_passed_within_exact_scope'] for x in samples if x['case']==case))
        summary['cases'][case] = case_stats
    (out_dir.parent / 'hosted-verification-summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps(summary, indent=2))

if __name__ == '__main__':
    main()
