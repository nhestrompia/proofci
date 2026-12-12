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


def digest_reference(reference):
    return re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._/-]*@sha256:[0-9a-f]{64}", reference or "") is not None
