#!/usr/bin/env python3
"""Validate the experimental host-side source verification receipt."""

import json
import re
import sys


def fail(message):
    print(f"::error::{message}", file=sys.stderr)
    sys.exit(1)


def main(argv):
    if len(argv) != 4:
        fail("The experimental source verification receipt arguments are invalid.")
    try:
        with open(argv[1]) as handle:
            receipt = json.load(handle)
    except (OSError, json.JSONDecodeError):
        fail("The experimental source verification receipt is unreadable.")
    if receipt.get("schema") != "proofci-squashfs-source-verification-v1" or receipt.get("source_commit") != argv[2]:
        fail("The experimental source verification receipt does not match the verified source commit.")
    index = receipt.get("source_index")
    if not isinstance(index, str) or not re.fullmatch(r"sha256:[0-9a-f]{64}", index):
        fail("The experimental source verification receipt has an invalid source index.")
    if receipt.get("source_image") != argv[3] or "@sha256:" not in str(receipt.get("source_image")):
        fail("The experimental source verification receipt has an invalid source image.")
    print(index)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
