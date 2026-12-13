#!/usr/bin/env python3
"""Measure direct docker import of a digest-validated compressed runner layer."""

import argparse
import json
import os
import subprocess
import sys
import time
from pathlib import Path

from fast_runner_import import OCI_MANIFEST, curl_json, fetch_exact_blob, parse_reference, registry_token
import fast_runner_import as fast


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--reference", required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    username = os.environ.get("GHCR_USER") or os.environ.get("GITHUB_ACTOR")
    password = os.environ.get("GHCR_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if not username or not password:
        raise SystemExit("registry credentials are required")
    started_total = time.perf_counter()
    repo, manifest_digest = parse_reference(args.reference)
    token = registry_token(repo, username, password)
    started = time.perf_counter()
    raw_manifest = curl_json(f"https://ghcr.io/v2/{repo}/manifests/{manifest_digest}", token, OCI_MANIFEST)
    manifest = json.loads(raw_manifest)
    manifest_seconds = time.perf_counter() - started
    layers = manifest.get("layers") or []
    if len(layers) != 1:
        raise SystemExit("import benchmark expects exactly one runner layer")
    layer = layers[0]
    blob_dir = args.work / "blobs" / "sha256"
    blob_dir.mkdir(parents=True, exist_ok=True)
    blob = blob_dir / layer["digest"].split(":", 1)[1]
    started = time.perf_counter()
    fetch_exact_blob(repo, token, layer["digest"], layer["size"], blob)
    fetch_seconds = time.perf_counter() - started
    started = time.perf_counter()
    subprocess.run(["docker", "import", str(blob), "proofci-import-bench:runner"], check=True,
                   stdout=subprocess.DEVNULL)
    import_seconds = time.perf_counter() - started
    total = time.perf_counter() - started_total
    report = {
        "schema": "proofci-runner-import-bench-v1",
        "reference": args.reference,
        "compressed_bytes": layer["size"],
        "timings": {
            "manifest_seconds": round(manifest_seconds, 3),
            "blob_fetch_seconds": round(fetch_seconds, 3),
            "docker_import_seconds": round(import_seconds, 3),
            "total_seconds": round(total, 3),
        },
    }
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
