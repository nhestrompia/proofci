#!/usr/bin/env python3
"""Validate the experimental host-side source verification receipt."""

import json
import re
import sys

SCHEMA = "proofci-squashfs-source-verification-v2"
EXPERIMENT_REF = "refs/heads/t3/squashfs-trust-policy-1"
SIGNER_WORKFLOW = "nhestrompia/proofci/.github/workflows/squashfs-artifact.yml"
TRUSTED_REPOSITORY = "ghcr.io/nhestrompia/proofci-toolchain"


def fail(message):
    print(f"::error::{message}", file=sys.stderr)
    sys.exit(1)


def digest(value):
    return isinstance(value, str) and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None


def main(argv):
    if len(argv) != 5:
        fail("The experimental source verification receipt arguments are invalid.")
    try:
        with open(argv[1]) as handle:
            receipt = json.load(handle)
    except (OSError, json.JSONDecodeError):
        fail("The experimental source verification receipt is unreadable.")
    if receipt.get("schema") != SCHEMA:
        fail("The experimental source verification receipt has an unknown schema.")
    if receipt.get("source_commit") != argv[2]:
        fail("The experimental source verification receipt does not match the verified source commit.")
    index = receipt.get("source_index")
    if not digest(index):
        fail("The experimental source verification receipt has an invalid source index.")
    if (receipt.get("source_image") != argv[3]
            or not str(receipt.get("source_image")).startswith(TRUSTED_REPOSITORY + "@sha256:")):
        fail("The experimental source verification receipt has an invalid source image.")
    if (receipt.get("runner_image") != argv[4]
            or not str(receipt.get("runner_image")).startswith(TRUSTED_REPOSITORY + "@sha256:")):
        fail("The experimental source verification receipt does not match the requested runner image.")
    if not digest(receipt.get("artifact_digest")):
        fail("The experimental source verification receipt has an invalid artifact digest.")
    if receipt.get("experiment_source_ref") != EXPERIMENT_REF:
        fail("The experimental source verification receipt names the wrong experimental ref.")
    if receipt.get("experiment_signer_workflow") != SIGNER_WORKFLOW:
        fail("The experimental source verification receipt names the wrong signer workflow.")
    experiment_digest = receipt.get("experiment_source_digest")
    if not re.fullmatch(r"[0-9a-f]{40}", str(experiment_digest)):
        fail("The experimental source verification receipt has an invalid experiment revision.")
    artifact_digest = receipt.get("artifact_digest")
    print(index)
    print(experiment_digest)
    print(artifact_digest)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
