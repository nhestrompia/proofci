"""Shared helpers for the disposable squashfs cold-delivery experiment."""

import json
import re
import subprocess
import time

# Verifier-controlled supply-chain policy for this isolated experiment.  These
# values are deliberately not command-line inputs: a caller may choose which
# exact artifact/build it asks for, but cannot widen the repository, signer
# workflow, source ref, trust roots, or runner-class policy.
PRODUCTION_REPOSITORY = "ghcr.io/nhestrompia/proofci-toolchain"
ARTIFACT_REPOSITORY = PRODUCTION_REPOSITORY
SIGNER_REPO = "nhestrompia/proofci"
PRODUCTION_SIGNER_WORKFLOW = "nhestrompia/proofci/.github/workflows/ci.yml"
PRODUCTION_SOURCE_REF = "refs/heads/main"
EXPERIMENT_SIGNER_WORKFLOW = "nhestrompia/proofci/.github/workflows/squashfs-artifact.yml"
EXPERIMENT_SOURCE_REF = "refs/heads/t3/squashfs-trust-policy-1"


def run(command, **kwargs):
    return subprocess.run(command, check=True, text=True, capture_output=True, **kwargs)


def verify_attestation(reference, repo, signer_workflow, source_ref, source_digest):
    command = [
        "gh", "attestation", "verify", reference,
        "--repo", repo,
        "--signer-workflow", signer_workflow,
        "--source-ref", source_ref,
        "--source-digest", source_digest,
        "--signer-digest", source_digest,
        "--deny-self-hosted-runners",
    ]
    # GitHub's attestation index is eventually consistent immediately after a
    # build job completes. Retrying never relaxes the policy: every attempt uses
    # gh's official trust roots and must satisfy the same repository, signer
    # workflow, source ref, source revision, signer revision and hosted-runner
    # requirements. There is deliberately no caller-selected trusted root.
    for attempt in range(5):
        try:
            run(command)
            return
        except subprocess.CalledProcessError:
            if attempt == 4:
                raise
            time.sleep(1 + attempt)


def digest_reference(reference):
    return re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._/-]*@sha256:[0-9a-f]{64}", reference or "") is not None
