#!/usr/bin/env python3
"""Prepare explicit malformed squashfs artifacts for hosted negative controls.

The artifacts are published only on the disposable experimental branch workflow.
The consumer must reject them; they are never valid inputs for benchmarking.
"""

import argparse
import hashlib
import json
import os
import shutil
import sys
import tempfile
from pathlib import Path

import push_oci
from pull_oci import pull_artifact

OCI_MANIFEST = "application/vnd.oci.image.manifest.v1+json"
OCI_LAYER = "application/vnd.oci.image.layer.v1.tar"
ZERO40 = "0" * 40
ZERO64 = "0" * 64


def load_env(path):
    values = {}
    for line in Path(path).read_text().splitlines():
        if line and not line.startswith("#") and "=" in line:
            key, value = line.split("=", 1)
            values[key] = value
    return values


def publish_artifact(repo, tag, files, reusable_digests, out_path):
    username = os.environ.get("GHCR_USER") or os.environ.get("GITHUB_ACTOR")
    password = os.environ.get("GHCR_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if not username or not password:
        raise RuntimeError("GHCR_USER/GITHUB_ACTOR and GHCR_TOKEN/GITHUB_TOKEN are required")
    token = push_oci.registry_token(repo, username, password)

    config_path = tempfile.mktemp()
    with open(config_path, "wb") as handle:
        handle.write(b"{}")
    config_digest = push_oci.sha256_file(config_path)
    push_oci.upload_blob(repo, token, config_path, config_digest)
    os.unlink(config_path)

    layers = []
    for title, path in files:
        digest = push_oci.sha256_file(path)
        if "sha256:" + digest not in reusable_digests:
            push_oci.upload_blob(repo, token, str(path), digest)
        layers.append({
            "mediaType": OCI_LAYER,
            "digest": "sha256:" + digest,
            "size": os.path.getsize(path),
            "annotations": {"org.opencontainers.image.title": title},
        })

    manifest = {
        "schemaVersion": 2,
        "mediaType": OCI_MANIFEST,
        "config": {
            "mediaType": "application/vnd.oci.image.config.v1+json",
            "digest": "sha256:" + config_digest,
            "size": 2,
        },
        "layers": layers,
    }
    encoded = json.dumps(manifest, separators=(",", ":")).encode()
    manifest_path = tempfile.mktemp()
    with open(manifest_path, "wb") as handle:
        handle.write(encoded)
    url = f"https://ghcr.io/v2/{repo}/manifests/{tag}"
    _status, _headers, body_path = push_oci.request(
        "PUT", url, token, data_path=manifest_path,
        headers={"Content-Type": OCI_MANIFEST}, expected=(201, 202))
    os.unlink(body_path)
    os.unlink(manifest_path)
    digest = hashlib.sha256(encoded).hexdigest()
    reference = f"ghcr.io/{repo}@sha256:{digest}"
    result = {"reference": reference, "digest": "sha256:" + digest, "tag": tag, "layers": layers}
    out_path.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result


def hardlink_or_copy(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    try:
        os.link(source, target)
    except OSError:
        shutil.copy2(source, target)


def prepare(args):
    coordinates = load_env(args.coordinates)
    repo = coordinates["artifact_reference"].split("@", 1)[0].removeprefix("ghcr.io/")
    source_work = args.work / "source"
    username = os.environ.get("GHCR_USER") or os.environ.get("GITHUB_ACTOR")
    password = os.environ.get("GHCR_TOKEN") or os.environ.get("GITHUB_TOKEN")
    files, pull_report = pull_artifact(coordinates["artifact_reference"], source_work, username, password)
    reusable_digests = {layer["digest"] for layer in pull_report["layers"]}

    original_root_path = Path(files["root.json"])
    original_root = json.loads(original_root_path.read_text())
    original_payload = Path(files["proofci-opt.squashfs"])
    original_runner_payload = Path(files["proofci-runner.squashfs"])
    variants = {}

    for control in ("wrong-source", "wrong-runner", "corrupted-payload", "missing-attestation"):
        directory = args.work / control
        directory.mkdir(parents=True, exist_ok=True)
        root = dict(original_root)
        root_path = directory / "root.json"
        payload_path = directory / "proofci-opt.squashfs"
        runner_path = directory / "proofci-runner.squashfs"
        hardlink_or_copy(original_payload, payload_path)
        hardlink_or_copy(original_runner_payload, runner_path)
        if control == "wrong-source":
            root["source_commit"] = ZERO40
            root["source_index"] = "sha256:" + ZERO64
            root["source_image"] = coordinates["source_image"].split("@", 1)[0] + "@sha256:" + ZERO64
        elif control == "missing-attestation":
            root["missing_attestation_control"] = True
        elif control == "wrong-runner":
            # This is a valid digest-pinned production image, but not the tiny
            # runner signed by this experiment. Direct runner provenance must fail.
            root["runner_image"] = coordinates["source_image"]
        elif control == "corrupted-payload":
            # os.link may share storage with the source download. Always replace
            # the hardlink with an independent copy before changing one byte.
            shutil.copy2(original_payload, payload_path.with_suffix(".copy"))
            payload_path.unlink()
            payload_path.with_suffix(".copy").rename(payload_path)
            with payload_path.open("r+b") as handle:
                first = handle.read(1)
                handle.seek(0)
                handle.write(bytes([first[0] ^ 1]))
        root_path.write_text(json.dumps(root, indent=2, sort_keys=True) + "\n")
        artifact_json = directory / "artifact.json"
        tag = f"negative-control-{args.run_id}-{args.attempt}-{args.language}-{args.arch}-{control}"
        result = publish_artifact(repo, tag, [
            ("root.json", root_path),
            ("proofci-opt.squashfs", payload_path),
            ("proofci-runner.squashfs", runner_path),
        ], reusable_digests, artifact_json)
        env_path = directory / "control.env"
        env_path.write_text(
            f"artifact={result['reference']}\n"
            f"artifact_digest={result['digest']}\n"
            f"root_path={root_path}\n"
        )
        variants[control] = {"artifact": result["reference"], "digest": result["digest"],
                             "root_path": str(root_path), "env": str(env_path)}

    summary_path = args.work / "negative-artifacts.json"
    summary_path.write_text(json.dumps(variants, indent=2, sort_keys=True) + "\n")
    if args.github_output:
        with open(args.github_output, "a") as output:
            for control, item in variants.items():
                name = control.replace("-", "_")
                output.write(f"{name}_digest={item['digest']}\n")
                output.write(f"{name}_root={item['root_path']}\n")
    print(json.dumps(variants, sort_keys=True))
    return variants


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--coordinates", type=Path, required=True)
    parser.add_argument("--language", choices=("rust", "typescript"), required=True)
    parser.add_argument("--arch", choices=("amd64", "arm64"), required=True)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--attempt", required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--github-output", type=Path)
    args = parser.parse_args(argv)
    try:
        prepare(args)
    except Exception as error:
        print(f"negative_artifact: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
