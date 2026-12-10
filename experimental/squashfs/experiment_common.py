"""Shared helpers for the disposable squashfs cold-delivery experiment."""

import json
import re
import subprocess


def run(command, **kwargs):
    return subprocess.run(command, check=True, text=True, capture_output=True, **kwargs)


def verify_attestation(reference, repo, signer_workflow, source_ref, source_digest):
    command = [
        "gh", "attestation", "verify", reference,
        "--repo", repo,
        "--signer-workflow", signer_workflow,
        "--source-ref", source_ref,
        "--source-digest", source_digest,
    ]
    run(command)


def image_index_arch_digest(repository, index_digest, arch):
    raw = run(["docker", "buildx", "imagetools", "inspect", "--raw", f"{repository}@{index_digest}"]).stdout
    index = json.loads(raw)
    for manifest in index.get("manifests", []):
        platform = manifest.get("platform") or {}
        if platform.get("os") == "linux" and platform.get("architecture") == arch:
            return manifest["digest"]
    raise ValueError(f"no linux/{arch} image in {repository}@{index_digest}")


def compressed_manifest_bytes(repository, digest):
    raw = run(["docker", "buildx", "imagetools", "inspect", "--raw", f"{repository}@{digest}"]).stdout
    manifest = json.loads(raw)
    layers = manifest.get("layers")
    if layers is None:
        raise ValueError(f"{repository}@{digest} is not a single-architecture image manifest")
    return sum(layer["size"] for layer in layers), len(layers)


def digest_reference(reference):
    return re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._/-]*@sha256:[0-9a-f]{64}", reference or "") is not None
