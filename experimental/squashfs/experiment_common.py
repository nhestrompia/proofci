"""Shared helpers for the disposable squashfs cold-delivery experiment."""

import json
import re
import subprocess
import time


def run(command, **kwargs):
    return subprocess.run(command, check=True, text=True, capture_output=True, **kwargs)


def verify_attestation(reference, repo, signer_workflow, source_ref, source_digest, trusted_root=None):
    command = [
        "gh", "attestation", "verify", reference,
        "--repo", repo,
        "--signer-workflow", signer_workflow,
        "--source-ref", source_ref,
        "--source-digest", source_digest,
    ]
    if trusted_root is not None:
        command += ["--custom-trusted-root", str(trusted_root)]
    # GitHub's attestation index is eventually consistent immediately after a
    # build job completes. Retrying never relaxes the policy: every attempt
    # must satisfy the same signer workflow, source ref and source digest.
    for attempt in range(3):
        try:
            run(command)
            return
        except subprocess.CalledProcessError:
            if attempt == 2:
                raise
            time.sleep(1 + attempt)


def digest_reference(reference):
    return re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._/-]*@sha256:[0-9a-f]{64}", reference or "") is not None
