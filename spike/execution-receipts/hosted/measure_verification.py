#!/usr/bin/env python3
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

RUSTUP_VERSION = '1.28.2'
RUSTUP_URL = f'https://static.rust-lang.org/rustup/archive/{RUSTUP_VERSION}/x86_64-unknown-linux-gnu/rustup-init'
RUSTUP_SHA256 = '20a06e644b0d9bd2fbdbfd52d42540bdde820ea7df86e92e533c073da0cdd43c'
RUST_TOOLCHAIN = '1.97.1'


def utc_now():
    return datetime.now(timezone.utc).isoformat().replace('+00:00', 'Z')


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run(cmd, env=None, cwd=None):
    return subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)


def download_verified(url, digest, target):
    with urllib.request.urlopen(url, timeout=60) as response:
        data = response.read()
    got = hashlib.sha256(data).hexdigest()
    if got != digest:
        raise RuntimeError(f'rustup-init sha256 mismatch: got {got}, expected {digest}')
    target.write_bytes(data)
    target.chmod(0o755)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--case', choices=['clean', 'failing'], required=True)
    parser.add_argument('--sample', type=int, required=True)
    parser.add_argument('--demo-root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()

    started_monotonic = time.monotonic()
    started_utc = utc_now()
    bundle = Path(__file__).resolve().parents[1]
    result = {
        'schema': 1,
        'case': args.case,
        'sample': args.sample,
        'started_utc': started_utc,
        'runner': {
            'name': os.environ.get('RUNNER_NAME'),
            'os': os.environ.get('RUNNER_OS'),
            'arch': os.environ.get('RUNNER_ARCH'),
            'environment': os.environ.get('RUNNER_ENVIRONMENT'),
            'github_sha': os.environ.get('GITHUB_SHA'),
            'github_run_id': os.environ.get('GITHUB_RUN_ID'),
            'github_run_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
        },
        'fresh_runner_assumption': 'GitHub-hosted standard Linux runner; each matrix job is documented by GitHub as a fresh virtual machine',
        'queue_seconds': None,
        'checkout_seconds': None,
        'queue_and_checkout_measurement': 'filled during post-run aggregation from the GitHub Actions jobs API; not included in in-job wall time',
    }

    with tempfile.TemporaryDirectory(prefix='receipt-verify-') as td:
        work = Path(td)
        sp = work / 'spike'
        copy_start = time.monotonic()
        shutil.copytree(bundle, sp, ignore=shutil.ignore_patterns('target', '__pycache__'))
        verifier_source_copy_seconds = time.monotonic() - copy_start

        sys.path.insert(0, str(sp / 'tools'))
        from evidence_identity import digest_tree

        config = json.loads((sp / 'verifier-config.json').read_text())
        case_config = config['cases'][args.case]
        rustup_home = work / 'rustup'
        cargo_home = work / 'cargo'
        env = dict(os.environ)
        env.update({
            'RUSTUP_HOME': str(rustup_home),
            'CARGO_HOME': str(cargo_home),
            'CARGO_NET_RETRY': '3',
            'PATH': str(cargo_home / 'bin') + os.pathsep + env.get('PATH', ''),
        })

        install_start = time.monotonic()
        rustup = work / 'rustup-init'
        download_verified(RUSTUP_URL, RUSTUP_SHA256, rustup)
        cp = run([str(rustup), '-y', '--profile', 'minimal', '--default-toolchain', RUST_TOOLCHAIN, '--no-modify-path'], env=env)
        if cp.returncode != 0:
            raise RuntimeError('rustup install failed:\n' + cp.stdout + cp.stderr)
        rustup_install_seconds = time.monotonic() - install_start

        build_start = time.monotonic()
        cp = run(['cargo', 'build', '--release', '--locked'], env=env, cwd=sp / 'verifier')
        verifier_build_seconds = time.monotonic() - build_start
        if cp.returncode != 0:
            raise RuntimeError('typed verifier cargo build failed:\n' + cp.stdout[-4000:] + cp.stderr[-4000:])
        install_download_seconds = time.monotonic() - install_start + verifier_source_copy_seconds

        binding_start = time.monotonic()
        evidence = sp / 'evidence'
        for name in ('base', 'head-clean', 'head-failing'):
            target = evidence / name
            if target.exists():
                shutil.rmtree(target)
        shutil.copytree(args.demo_root / 'benchmarks/ts-real', evidence / 'base')
        shutil.copytree(args.demo_root / 'benchmarks/ts-real', evidence / 'head-clean')
        shutil.copytree(args.demo_root / 'benchmarks/ts-real-failing', evidence / 'head-failing')

        actual_base = digest_tree(args.demo_root / 'benchmarks/ts-real')
        actual_clean = digest_tree(args.demo_root / 'benchmarks/ts-real')
        actual_failing = digest_tree(args.demo_root / 'benchmarks/ts-real-failing')
        candidate_actual = actual_clean if args.case == 'clean' else actual_failing
        report = evidence / 'reports' / case_config['report']
        input_json = sp / 'results' / f'{args.case}-input.json'
        input_frame = sp / 'results' / f'{args.case}-input.frame'
        binding_checks = {
            'actual_base_source_matches_trusted_config': actual_base == case_config['base_manifest_sha256'],
            'actual_candidate_source_matches_trusted_config': candidate_actual == case_config['candidate_manifest_sha256'],
            'clean_fixture_identity_matches_config': actual_clean == config['cases']['clean']['candidate_manifest_sha256'],
            'failing_fixture_identity_matches_config': actual_failing == config['cases']['failing']['candidate_manifest_sha256'],
            'report_matches_trusted_config': sha256_file(report) == case_config['report_sha256'],
            'input_json_matches_trusted_config': sha256_file(input_json) == case_config['input_json_sha256'],
            'input_frame_matches_trusted_config': sha256_file(input_frame) == case_config['input_frame_sha256'],
        }
        binding = {
            'actual_base_manifest_sha256': actual_base,
            'actual_clean_manifest_sha256': actual_clean,
            'actual_failing_manifest_sha256': actual_failing,
            'report_sha256': sha256_file(report),
            'input_json_sha256': sha256_file(input_json),
            'input_frame_sha256': sha256_file(input_frame),
            'checks': binding_checks,
        }
        binding_seconds = time.monotonic() - binding_start
        if not all(binding_checks.values()):
            raise RuntimeError('current checked-out inputs do not match trusted verifier configuration: ' + json.dumps(binding_checks))

        semantic_start = time.monotonic()
        receipt = sp / 'results' / f'{args.case}-exact-receipt.bin'
        verifier_env = dict(env)
        verifier_env['PROOFCI_RECEIPT_VERIFIER'] = str(sp / 'verifier/target/release/proofci-receipt-verifier')
        cp = run([sys.executable, str(sp / 'tools/verify_receipt.py'), str(receipt), args.case, str(sp)], env=verifier_env)
        semantic_wall_seconds = time.monotonic() - semantic_start
        try:
            verification = json.loads(cp.stdout)
        except Exception as exc:
            raise RuntimeError(f'verifier did not emit JSON (exit {cp.returncode}): {exc}\n{cp.stdout[-1000:]}\n{cp.stderr[-1000:]}')
        if cp.returncode != 0 or verification.get('semantic_status') != 'pass':
            raise RuntimeError('typed receipt semantic verification failed: ' + cp.stdout[-4000:] + cp.stderr[-1000:])

        publication_start = time.monotonic()
        crypto = verification['cryptographic_verify']
        result.update({
            'finished_utc': utc_now(),
            'wall_seconds_in_job_script': time.monotonic() - started_monotonic,
            'phases_seconds': {
                'install_download_trusted_verifier': install_download_seconds,
                'verifier_source_copy': verifier_source_copy_seconds,
                'rust_toolchain_download_install': rustup_install_seconds,
                'typed_verifier_cargo_build': verifier_build_seconds,
                'binding_current_inputs': binding_seconds,
                'cryptographic_verify': crypto['verify_seconds'],
                'typed_decode_and_verify_process_wall': crypto['wall_seconds'],
                'semantic_validation_wall_including_second_verify': semantic_wall_seconds,
            },
            'binding_current_inputs': binding,
            'verification': {
                'outcome': verification['verification_outcome'],
                'evidence_valid': verification['evidence_valid'],
                'application_passed_within_exact_scope': verification['application_passed_within_exact_scope'],
                'complete_behavior_verification': verification['complete_behavior_verification'],
                'gate_success': verification['gate_success'],
                'receipt_sha256': verification['receipt_sha256'],
                'journal_sha256': verification['journal_sha256'],
                'journal_bytes': verification['journal_bytes'],
                'receipt_kind': crypto['receipt_kind'],
                'receipt_verdict': verification['journal']['receipt_verdict'],
                'evidence_scope': verification['journal']['evidence_scope'],
            },
            'trusted_verifier': {
                'rustup_version': RUSTUP_VERSION,
                'rustup_sha256': RUSTUP_SHA256,
                'rust_toolchain': RUST_TOOLCHAIN,
                'cargo_lock_sha256': sha256_file(sp / 'verifier/Cargo.lock'),
                'verifier_binary_sha256': sha256_file(sp / 'verifier/target/release/proofci-receipt-verifier'),
                'guest_image_id': config['guest_image_id'],
                'risc0_version': config['risc0_version'],
            },
        })
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + '\n')
        result['phases_seconds']['publication_result'] = time.monotonic() - publication_start
        args.output.write_text(json.dumps(result, indent=2) + '\n')

    print('RECEIPT_MEASUREMENT ' + json.dumps({
        'case': args.case,
        'sample': args.sample,
        'outcome': result['verification']['outcome'],
        'receipt_verdict': result['verification']['receipt_verdict'],
        'application_passed_within_exact_scope': result['verification']['application_passed_within_exact_scope'],
        'complete_behavior_verification': False,
        'gate_success': False,
        'phases_seconds': result['phases_seconds'],
        'wall_seconds_in_job_script': result['wall_seconds_in_job_script'],
    }))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
