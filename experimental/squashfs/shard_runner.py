#!/usr/bin/env python3
"""Build and push a multi-layer flattened runner image for concurrent pulls.

The layers are disjoint shards of the same runner root filesystem. Their union
is byte-for-byte the runner-root tar produced by runner_export.py; splitting is
only a registry transport decision. The image reference remains immutable and
the attested squashfs root records its exact digest before any client use.
"""

import argparse
import concurrent.futures
import copy
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path

from push_oci import registry_token, upload_blob

DOCKER_MANIFEST = "application/vnd.docker.distribution.manifest.v2+json"
DOCKER_CONFIG = "application/vnd.docker.container.image.v1+json"
DOCKER_LAYER = "application/vnd.docker.image.rootfs.diff.tar.gzip"


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for block in iter(lambda: handle.read(8 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def least_loaded(loads):
    return min(range(len(loads)), key=lambda index: (loads[index], index))


def copy_member(member):
    copied = copy.copy(member)
    copied.pax_headers = dict(member.pax_headers)
    return copied


def split_runner_tar(runner_tar, outdir, shards):
    """Split regular files across independent tar shards, preserving the union."""
    if not 2 <= shards <= 8:
        raise ValueError("shard count must be between 2 and 8")
    outdir.mkdir(parents=True, exist_ok=True)
    shard_paths = [outdir / f"layer-{index}.tar" for index in range(shards)]
    source = tarfile.open(runner_tar, "r:")
    outputs = [tarfile.open(path, "w") for path in shard_paths]
    loads = [0] * shards
    regular_group = {}
    try:
        for member in source:
            if member.isdir():
                for output in outputs:
                    output.addfile(copy_member(member))
                continue
            group = least_loaded(loads)
            if member.islnk():
                target = member.linkname.lstrip("/")
                group = regular_group.get(target, group)
            copied = copy_member(member)
            if member.isfile():
                loads[group] += member.size
                regular_group[member.name.lstrip("/")] = group
                extracted = source.extractfile(member)
                if extracted is None:
                    raise ValueError(f"could not read regular tar member {member.name}")
                outputs[group].addfile(copied, extracted)
            else:
                outputs[group].addfile(copied)
    finally:
        source.close()
        for output in outputs:
            output.close()
    return shard_paths, loads


def gzip_deterministic(path):
    compressed = path.with_suffix(path.suffix + ".gz")
    with open(path, "rb") as source, open(compressed, "wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, compresslevel=6, mtime=0) as encoder:
            shutil.copyfileobj(source, encoder, 8 << 20)
    return compressed


def compress_shards(shard_paths):
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(shard_paths)) as executor:
        return list(executor.map(gzip_deterministic, shard_paths))


def inspect_source(image):
    raw = subprocess.run(["docker", "inspect", image], check=True, text=True,
                         capture_output=True).stdout
    data = json.loads(raw)[0]
    return data.get("Architecture", "amd64"), data.get("Os", "linux"), data.get("Config") or {}


def image_config(architecture, os_name, runtime_config, diff_ids, created):
    return {
        "architecture": architecture,
        "config": runtime_config,
        "created": created,
        "history": [{"created": created, "created_by": "proofci sharded squashfs runner transport"}
                    for _ in diff_ids],
        "os": os_name,
        "rootfs": {"type": "layers", "diff_ids": ["sha256:" + digest for digest in diff_ids]},
    }


def push_image(repo, tag, config_json, compressed_layers):
    username = os.environ.get("GHCR_USER") or os.environ.get("GITHUB_ACTOR")
    password = os.environ.get("GHCR_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if not username or not password:
        raise RuntimeError("GHCR_USER/GITHUB_ACTOR and GHCR_TOKEN/GITHUB_TOKEN are required")
    token = registry_token(repo, username, password)
    with tempfile.TemporaryDirectory() as temp:
        config_path = Path(temp) / "config.json"
        encoded_config = json.dumps(config_json, separators=(",", ":")).encode()
        config_path.write_bytes(encoded_config)
        config_digest = sha256_file(config_path)
        upload_blob(repo, token, str(config_path), config_digest)
        layers = []
        for path in compressed_layers:
            digest = sha256_file(path)
            upload_blob(repo, token, str(path), digest)
            layers.append({"mediaType": DOCKER_LAYER, "digest": "sha256:" + digest,
                           "size": os.path.getsize(path)})
            print(f"pushed runner shard sha256:{digest} bytes={os.path.getsize(path)}")
        manifest = {
            "schemaVersion": 2,
            "mediaType": DOCKER_MANIFEST,
            "config": {"mediaType": DOCKER_CONFIG, "digest": "sha256:" + config_digest,
                       "size": len(encoded_config)},
            "layers": layers,
        }
        encoded_manifest = json.dumps(manifest, separators=(",", ":")).encode()
        manifest_path = Path(temp) / "manifest.json"
        manifest_path.write_bytes(encoded_manifest)
        upload_url = f"https://ghcr.io/v2/{repo}/manifests/{tag}"
        subprocess.run(["curl", "-fsS", "-X", "PUT", "-H", f"Authorization: Bearer {token}",
                        "-H", f"Content-Type: {DOCKER_MANIFEST}", "-T", str(manifest_path), upload_url],
                       check=True, capture_output=True)
    digest = hashlib.sha256(encoded_manifest).hexdigest()
    return {"reference": f"ghcr.io/{repo}@sha256:{digest}", "digest": "sha256:" + digest,
            "tag": tag, "layers": layers, "bytes": sum(layer["size"] for layer in layers),
            "config_digest": "sha256:" + config_digest}


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", required=True)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--source", required=True)
    parser.add_argument("--runner-tar", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--shards", type=int, default=4)
    args = parser.parse_args(argv)
    try:
        started = time.perf_counter()
        shard_paths, loads = split_runner_tar(args.runner_tar, args.work, args.shards)
        compressed = compress_shards(shard_paths)
        diff_ids = [sha256_file(path) for path in shard_paths]
        architecture, os_name, runtime_config = inspect_source(args.source)
        created = time.strftime("%Y-%m-%dT%H:%M:%S.000000000Z", time.gmtime())
        config = image_config(architecture, os_name, runtime_config, diff_ids, created)
        report = push_image(args.repo, args.tag, config, compressed)
        report["uncompressed_shard_bytes"] = loads
        report["build_seconds"] = round(time.perf_counter() - started, 3)
        args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        print(f"runner image {report['reference']} compressed_bytes={report['bytes']}")
    except Exception as error:
        print(f"shard_runner: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
