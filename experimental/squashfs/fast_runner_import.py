#!/usr/bin/env python3
"""Preload an exact OCI runner image through digest-validated parallel range pulls."""

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import time
from pathlib import Path

from pull_oci import (OCI_MANIFEST, curl_json, parse_reference, registry_token,
                      sha256_bytes, stream_blob, stream_blob_parallel)

OCI_CONFIG = "application/vnd.oci.image.config.v1+json"
DOCKER_CONFIG = "application/vnd.docker.container.image.v1+json"
OCI_INDEX = "application/vnd.oci.image.index.v1+json"
DOCKER_MANIFEST = "application/vnd.docker.distribution.manifest.v2+json"
ALLOWED_LAYERS = {
    "application/vnd.oci.image.layer.v1.tar",
    "application/vnd.oci.image.layer.v1.tar+gzip",
    "application/vnd.oci.image.layer.v1.tar+zstd",
    "application/vnd.docker.image.rootfs.diff.tar",
    "application/vnd.docker.image.rootfs.diff.tar.gzip",
}
MAX_COMPRESSED_BYTES = 768 * 1024 * 1024
MAX_LAYERS = 24


def valid_tag(tag):
    return re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9._-]{0,127}", tag or "") is not None


def layer_part_count(size):
    if size >= 32 * 1024 * 1024:
        return 6
    if size >= 8 * 1024 * 1024:
        return 3
    return 1


def fetch_exact_blob(repo, token, digest, size, destination):
    url = f"https://ghcr.io/v2/{repo}/blobs/{digest}"
    destination.unlink(missing_ok=True)
    if size >= 8 * 1024 * 1024:
        stream_blob_parallel(url, token, digest, destination, size, layer_part_count(size))
        method = "parallel-ranges"
    else:
        stream_blob(url, token, digest, destination)
        method = "single-stream"
    if destination.stat().st_size != size:
        destination.unlink(missing_ok=True)
        raise RuntimeError(f"runner blob size mismatch for {digest}")
    return {"method": method, "bytes": size}


def write_tar_file(layout, blobs, destination):
    def add_bytes(tar, name, data):
        import io
        info = tarfile.TarInfo(name)
        info.size = len(data)
        info.mode = 0o644
        info.mtime = 0
        tar.addfile(info, io.BytesIO(data))

    with tarfile.open(destination, mode="w", format=tarfile.PAX_FORMAT) as tar:
        add_bytes(tar, "oci-layout", layout["oci_layout"])
        add_bytes(tar, "index.json", layout["index"])
        add_bytes(tar, "manifest.json", layout["legacy_manifest"])
        for path in blobs:
            info = tar.gettarinfo(str(path), arcname="blobs/sha256/" + path.name)
            info.mtime = 0
            with open(path, "rb") as handle:
                tar.addfile(info, handle)


def docker_load_stream(layout, blobs, work):
    process = subprocess.Popen(["docker", "load"], stdin=subprocess.PIPE,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=False)

    def add_bytes(tar, name, data):
        import io
        info = tarfile.TarInfo(name)
        info.size = len(data)
        info.mode = 0o644
        info.mtime = 0
        tar.addfile(info, io.BytesIO(data))

    write_error = None
    try:
        with tarfile.open(fileobj=process.stdin, mode="w|", format=tarfile.PAX_FORMAT) as tar:
            add_bytes(tar, "oci-layout", layout["oci_layout"])
            add_bytes(tar, "index.json", layout["index"])
            add_bytes(tar, "manifest.json", layout["legacy_manifest"])
            for path in blobs:
                info = tar.gettarinfo(str(path), arcname="blobs/sha256/" + path.name)
                info.mtime = 0
                with open(path, "rb") as handle:
                    tar.addfile(info, handle)
    except (BrokenPipeError, OSError) as error:
        write_error = error
    finally:
        try:
            process.stdin.close()
        except (BrokenPipeError, OSError):
            pass
    stdout = process.stdout.read().decode(errors="replace")
    stderr = process.stderr.read().decode(errors="replace")
    returncode = process.wait()
    if returncode != 0 or write_error is not None:
        detail = stderr[:500] or str(write_error)
        raise RuntimeError("docker load failed: " + detail)
    return stdout[-500:]


def docker_pull(reference):
    return subprocess.run(["docker", "pull", "-q", reference], stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True)


def build_layout(repo, reference, manifest_digest, raw_manifest, manifest, config):
    architecture = config.get("architecture")
    os_name = config.get("os")
    if not re.fullmatch(r"[A-Za-z0-9._-]+", str(architecture)) or not re.fullmatch(r"[A-Za-z0-9._-]+", str(os_name)):
        raise ValueError("the runner config does not declare a safe os/architecture")
    tag = "proofci-fast-" + manifest_digest.removeprefix("sha256:")[:32]
    if not valid_tag(tag):
        raise ValueError("could not derive a safe local runner tag")
    namespaced = reference.split("@", 1)[0]
    tagged = f"{namespaced}:{tag}"
    canonical = f"{namespaced}@{manifest_digest}"
    config_path = "blobs/sha256/" + manifest["config"]["digest"].split(":", 1)[1]
    layer_paths = ["blobs/sha256/" + layer["digest"].split(":", 1)[1] for layer in manifest["layers"]]
    descriptor = {
        "mediaType": manifest.get("mediaType", OCI_MANIFEST),
        "digest": manifest_digest,
        "size": len(raw_manifest),
        "platform": {"os": os_name, "architecture": architecture},
        "annotations": {
            "io.containerd.image.name": canonical,
            "org.opencontainers.image.ref.name": manifest_digest,
            f"containerd.io/distribution.source.ghcr.io": repo,
        },
    }
    index = {
        "schemaVersion": 2,
        "mediaType": OCI_INDEX,
        "manifests": [descriptor],
    }
    legacy = [{
        "Config": config_path,
        "RepoTags": [tagged],
        "Layers": layer_paths,
    }]
    return {
        "tagged": tagged,
        "canonical": canonical,
        "oci_layout": json.dumps({"imageLayoutVersion": "1.0.0"}, separators=(",", ":")).encode(),
        "index": json.dumps(index, separators=(",", ":")).encode(),
        "legacy_manifest": json.dumps(legacy, separators=(",", ":")).encode(),
    }


def fast_import(reference, work, report_path=None):
    timings = {}
    total_started = time.perf_counter()
    username = os.environ.get("GHCR_USER") or os.environ.get("GITHUB_ACTOR")
    password = os.environ.get("GHCR_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if not username or not password:
        raise RuntimeError("GHCR credentials are required for fast runner import")
    repo, manifest_digest = parse_reference(reference)
    token = registry_token(repo, username, password)
    started = time.perf_counter()
    raw_manifest = curl_json(f"https://ghcr.io/v2/{repo}/manifests/{manifest_digest}", token,
                             OCI_MANIFEST + "," + DOCKER_MANIFEST)
    if "sha256:" + sha256_bytes(raw_manifest) != manifest_digest:
        raise RuntimeError("runner manifest digest mismatch")
    manifest = json.loads(raw_manifest)
    timings["manifest_seconds"] = round(time.perf_counter() - started, 3)
    if manifest.get("mediaType") not in (OCI_MANIFEST, DOCKER_MANIFEST):
        raise ValueError(f"unsupported runner manifest media type {manifest.get('mediaType')}")
    config_descriptor = manifest.get("config") or {}
    if config_descriptor.get("mediaType") not in (OCI_CONFIG, DOCKER_CONFIG):
        raise ValueError(f"unsupported runner config media type {config_descriptor.get('mediaType')}")
    layers = manifest.get("layers") or []
    if not layers or len(layers) > MAX_LAYERS:
        raise ValueError("the runner image has an unsupported layer count")
    compressed_total = 0
    descriptors = [("config", config_descriptor)] + [(f"layer-{index}", layer) for index, layer in enumerate(layers)]
    for title, descriptor in descriptors:
        digest = descriptor.get("digest", "")
        size = descriptor.get("size")
        if not re.fullmatch(r"sha256:[0-9a-f]{64}", digest) or not isinstance(size, int) or size < 0:
            raise ValueError(f"invalid runner {title} descriptor")
        if title != "config" and descriptor.get("mediaType") not in ALLOWED_LAYERS:
            raise ValueError(f"unsupported runner layer media type {descriptor.get('mediaType')}")
        compressed_total += size
    if compressed_total > MAX_COMPRESSED_BYTES:
        raise ValueError("the runner image exceeds the fast-import size cap")

    blob_dir = work / "blobs" / "sha256"
    blob_dir.mkdir(parents=True, exist_ok=True)

    def fetch_one(item):
        title, descriptor = item
        digest = descriptor["digest"]
        destination = blob_dir / digest.split(":", 1)[1]
        return title, digest, fetch_exact_blob(repo, token, digest, descriptor["size"], destination)

    started = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(6, len(descriptors))) as executor:
        fetched = list(executor.map(fetch_one, descriptors))
    timings["blob_fetch_seconds"] = round(time.perf_counter() - started, 3)
    config_path = blob_dir / config_descriptor["digest"].split(":", 1)[1]
    config = json.loads(config_path.read_text())
    layout = build_layout(repo, reference, manifest_digest, raw_manifest, manifest, config)
    blob_paths = [blob_dir / digest.split(":", 1)[1] for _title, digest, _result in fetched]
    started = time.perf_counter()
    load_output = docker_load_stream(layout, blob_paths, work)
    timings["docker_load_seconds"] = round(time.perf_counter() - started, 3)
    started = time.perf_counter()
    inspected = subprocess.run(
        ["docker", "image", "inspect", reference],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    if inspected.returncode == 0:
        digest_pull_skipped = True
    else:
        pulled = docker_pull(reference)
        digest_pull_skipped = False
        if pulled.returncode != 0:
            raise RuntimeError("digest-pinned runner pull after preload failed: " + pulled.stderr[:500])
    timings["digest_pull_seconds"] = round(time.perf_counter() - started, 3)
    timings["total_seconds"] = round(time.perf_counter() - total_started, 3)
    report = {
        "schema": "proofci-fast-runner-import-v1",
        "reference": reference,
        "tagged": layout["tagged"],
        "canonical": layout["canonical"],
        "compressed_bytes": compressed_total,
        "layers": len(layers),
        "timings": timings,
        "load_output": load_output,
        "digest_pull_skipped": digest_pull_skipped,
    }
    if report_path is not None:
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    shutil.rmtree(work, ignore_errors=True)
    return report


def fallback_pull(reference):
    return subprocess.run(["docker", "pull", "-q", reference]).returncode


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--reference", required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args(argv)
    work = args.work
    try:
        fast_import(args.reference, work, args.report)
        return 0
    except Exception as error:
        print(f"fast_runner_import: falling back to docker pull after: {error}", file=sys.stderr)
        shutil.rmtree(work, ignore_errors=True)
        started = time.perf_counter()
        status = fallback_pull(args.reference)
        if args.report is not None:
            args.report.parent.mkdir(parents=True, exist_ok=True)
            args.report.write_text(json.dumps({
                "schema": "proofci-fast-runner-import-v1",
                "reference": args.reference,
                "method": "fallback-docker-pull",
                "error": str(error),
                "timings": {"fallback_pull_seconds": round(time.perf_counter() - started, 3)},
            }, indent=2, sort_keys=True) + "\n")
        return status


if __name__ == "__main__":
    raise SystemExit(main())
