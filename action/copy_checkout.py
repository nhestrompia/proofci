#!/usr/bin/env python3
"""Copy the clean workflow checkout without its git or ProofCI metadata."""

import shutil
import sys


def ignored(directory, names):
    return {".git", ".proofci"}.intersection(names)


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: copy_checkout.py TARGET")
    shutil.copytree(".", sys.argv[1], symlinks=True, ignore=ignored)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
