#!/usr/bin/env python3
"""Verify, fetch, mount and smoke-test the disposable squashfs toolchain."""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

from baseline_ready import SMOKE, resolve_production
from experiment_common import digest_reference, run, verify_attestation
from measure_docker_pull import pull_events
from pull_oci import pull_artifact

SMOKE_MOUNT = SMOKE


def mount_squashfs(payload, mount_dir):
    mount_dir.mkdir(parents=True, exist_ok=True)
    command = ["sudo", "mount", "-t", "squashfs", "-o", "ro,nosuid,nodev", str(payload), str(mount_dir)]
    result = subprocess.run(command, text=True, capture_output=True)
    if result.returncode != 0:
        raise RuntimeError((result.stderr or result.stdout).strip() or "mount failed")


def validate_root(path, arch, source_commit, source_index, source_image):
    root = json.loads(path.read_text())
    problems = []
    if root.get("schema") != "proofci-squashfs-root-v1":
        problems.append("schema")
    if root.get("arch") != arch:
        problems.append("arch")
    if root.get("source_commit") != source_commit:
        problems.append("source_commit")
    if root.get("source_index") != source_index:
        problems.append("source_index")
    if root.get("source_image") != source_image:
        problems.append("source_image")
    if not re.fullmatch(r"[0-9a-f]{64}", str(root.get("squashfs_sha256", ""))):
        problems.append("squashfs_sha256")
    if not digest_reference(root.get("runner_image")):
        problems.append("runner_image")
    if not isinstance(root.get("runner_compressed_bytes"), int) or root.get("runner_compressed_bytes", 0) <= 0:
        problems.append("runner_compressed_bytes")
    if problems:
        raise ValueError("attested root validation failed: " + ", ".join(problems))
    return root


def measure_ready(args):
    total_start = time.perf_counter()
    timings = {}
    index_digest, arch_digest, resolve_seconds, arch_seconds = resolve_production(
        args.production_repository, args.source_commit, args.arch)
    timings["production_resolve_seconds"] = round(resolve_seconds + arch_seconds, 3)
    started = time.perf_counter()
    verify_attestation(f"oci://{args.production_repository}@{index_digest}", args.signer_repo,
                       args.production_signer_workflow, "refs/heads/main", args.source_commit)
    timings["production_attestation_seconds"] = round(time.perf_counter() - started, 3)
    source_image = f"{args.production_repository}@{arch_digest}"

    work = args.work
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)
    artifact_dir = work / "artifact"
    pull_report_path = work / "artifact-pull.json"
    started = time.perf_counter()
    username = os.environ.get("GHCR_USER") or os.environ.get("GITHUB_ACTOR")
    password = os.environ.get("GHCR_TOKEN") or os.environ.get("GITHUB_TOKEN")
    files, artifact_pull = pull_artifact(args.artifact, artifact_dir, username, password)
    timings["artifact_fetch_validate_seconds"] = round(time.perf_counter() - started, 3)

    root_path = Path(files["root.json"])
    started = time.perf_counter()
    verify_attestation(str(root_path), args.signer_repo, args.experiment_signer_workflow,
                       args.experiment_source_ref, args.experiment_source_digest)
    timings["artifact_attestation_seconds"] = round(time.perf_counter() - started, 3)
    root = validate_root(root_path, args.arch, args.source_commit, index_digest, source_image)
    layer_digests = {layer["title"]: layer["digest"] for layer in artifact_pull["layers"]}
    if layer_digests.get("proofci-opt.squashfs") != "sha256:" + root["squashfs_sha256"]:
        raise ValueError("the downloaded squashfs digest does not match the attested root")
    squashfs_layer = next(layer for layer in artifact_pull["layers"] if layer["title"] == "proofci-opt.squashfs")
    if int(root["squashfs_bytes"]) != squashfs_layer["bytes"]:
        raise ValueError("the downloaded squashfs size does not match the attested root")

    squashfs = Path(files["proofci-opt.squashfs"])
    started = time.perf_counter()
    subprocess.run(["docker", "pull", "-q", root["runner_image"]], check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    timings["runner_image_pull_seconds"] = round(time.perf_counter() - started, 3)

    mount_dir = work / "mount"
    mode = "squashfs"
    fallback = None
    started = time.perf_counter()
    try:
        mount_squashfs(squashfs, mount_dir)
        timings["mount_seconds"] = round(time.perf_counter() - started, 3)
        image = root["runner_image"]
        opt_mount = str(mount_dir)
    except RuntimeError as error:
        # Only an unsupported host filesystem falls back. Digest, attestation or
        # schema failures above are trusted-code failures and never fall back.
        timings["mount_seconds"] = round(time.perf_counter() - started, 3)
        fallback = str(error)
        mode = "fallback-signed-docker-pull"
        image = source_image
        opt_mount = None
        pull_events(image)

    if opt_mount is not None:
        started = time.perf_counter()
        subprocess.run(["docker", "run", "--rm", "--network", "none",
                        "-v", f"{opt_mount}:/opt:ro", "--entrypoint", "/bin/sh", image, "-c", SMOKE_MOUNT],
                       check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        timings["smoke_seconds"] = round(time.perf_counter() - started, 3)
    else:
        started = time.perf_counter()
        subprocess.run(["docker", "run", "--rm", "--network", "none", "--entrypoint", "/bin/sh", image, "-c", SMOKE],
                       check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        timings["smoke_seconds"] = round(time.perf_counter() - started, 3)

    ready_seconds = time.perf_counter() - total_start
    state = {
        "mode": mode,
        "image": image,
        "opt_mount": opt_mount,
        "mount_dir": str(mount_dir) if opt_mount else None,
        "work": str(work),
    }
    state_path = work / "state.json"
    state_path.write_text(json.dumps(state, indent=2, sort_keys=True) + "\n")
    return {
        "schema": "proofci-squashfs-ready-v1",
        "mode": mode,
        "fallback": fallback,
        "arch": args.arch,
        "artifact": args.artifact,
        "source_commit": args.source_commit,
        "source_index": index_digest,
        "source_image": source_image,
        "runner_image": root["runner_image"],
        "runner_compressed_bytes": root["runner_compressed_bytes"],
        "squashfs_bytes": root["squashfs_bytes"],
        "squashfs_mib": round(root["squashfs_bytes"] / 1024 / 1024, 1),
        "payload_uncompressed_bytes": root["payload_uncompressed_bytes"],
        "payload_files": root["payload_files"],
        "artifact_pull": artifact_pull,
        "timings": timings,
        "ready_seconds": round(ready_seconds, 3),
        "state": state,
    }


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--artifact", required=True)
    parser.add_argument("--production-repository", required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--arch", required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--signer-repo", default="nhestrompia/proofci")
    parser.add_argument("--production-signer-workflow", default="nhestrompia/proofci/.github/workflows/ci.yml")
    parser.add_argument("--experiment-signer-workflow", required=True)
    parser.add_argument("--experiment-source-ref", required=True)
    parser.add_argument("--experiment-source-digest", required=True)
    args = parser.parse_args(argv)
    try:
        report = measure_ready(args)
    except Exception as error:
        print(f"prototype_ready: {error}", file=sys.stderr)
        return 1
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"ready_seconds": report["ready_seconds"], "mode": report["mode"],
                      "squashfs_mib": report["squashfs_mib"]}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
