#!/usr/bin/env python3
"""Measure signed production Docker fetch-to-ready on a clean image store."""

import argparse
import json
import subprocess
import sys
import time
from pathlib import Path

from experiment_common import compressed_manifest_bytes, image_index_arch_digest, run, verify_attestation
from measure_docker_pull import pull_events

SMOKE = "test -x /opt/lean/bin/lean && test -x /opt/lean/bin/lake && command -v nanoda_bin >/dev/null && test -x /opt/cargo/bin/cargo && test -x /opt/charon/bin/charon && test -x /opt/aeneas/aeneas && test -x /opt/node/bin/node && test -f /opt/proofci/lean-runtime-cache/manifest.json"


def resolve_production(repository, commit, arch):
    started = time.perf_counter()
    raw = run(["docker", "buildx", "imagetools", "inspect", f"{repository}:{commit}", "--format", "{{json .Manifest}}"]).stdout
    index_digest = json.loads(raw)["digest"]
    resolve_seconds = time.perf_counter() - started
    started = time.perf_counter()
    arch_digest = image_index_arch_digest(repository, index_digest, arch)
    arch_seconds = time.perf_counter() - started
    return index_digest, arch_digest, resolve_seconds, arch_seconds


def measure_ready(repository, commit, arch, signer_repo, signer_workflow):
    total_start = time.perf_counter()
    index_digest, arch_digest, resolve_seconds, arch_seconds = resolve_production(repository, commit, arch)
    started = time.perf_counter()
    verify_attestation(f"oci://{repository}@{index_digest}", signer_repo, signer_workflow, "refs/heads/main", commit)
    attestation_seconds = time.perf_counter() - started
    image = f"{repository}@{arch_digest}"
    pull = pull_events(image)
    started = time.perf_counter()
    subprocess.run(["docker", "run", "--rm", "--network", "none", "--entrypoint", "/bin/sh", image, "-c", SMOKE],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    smoke_seconds = time.perf_counter() - started
    ready_seconds = time.perf_counter() - total_start
    # Size accounting is instrumentation, outside the measured readiness interval.
    compressed_bytes, layer_count = compressed_manifest_bytes(repository, arch_digest)
    return {
        "schema": "proofci-baseline-ready-v1",
        "mode": "signed-docker-pull",
        "arch": arch,
        "source_commit": commit,
        "source_index": index_digest,
        "image": image,
        "resolve_seconds": round(resolve_seconds, 3),
        "arch_resolve_seconds": round(arch_seconds, 3),
        "attestation_seconds": round(attestation_seconds, 3),
        "pull": pull,
        "smoke_seconds": round(smoke_seconds, 3),
        "ready_seconds": round(ready_seconds, 3),
        "compressed_layer_bytes": compressed_bytes,
        "compressed_layer_mib": round(compressed_bytes / 1024 / 1024, 1),
        "compressed_layer_count": layer_count,
    }


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--arch", required=True)
    parser.add_argument("--signer-repo", default="nhestrompia/proofci")
    parser.add_argument("--signer-workflow", default="nhestrompia/proofci/.github/workflows/ci.yml")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        report = measure_ready(args.repository, args.commit, args.arch, args.signer_repo, args.signer_workflow)
    except Exception as error:
        print(f"baseline_ready: {error}", file=sys.stderr)
        return 1
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: report[key] for key in ("ready_seconds", "compressed_layer_bytes", "compressed_layer_mib")}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
