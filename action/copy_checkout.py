#!/usr/bin/env python3
"""Copy exactly the tracked files in the clean workflow checkout."""

import os
import shutil
import subprocess
import sys


def tracked_files():
    output = subprocess.check_output(["git", "ls-files", "-z"])
    return [path for path in output.split(b"\0") if path]


def copy_tree(target):
    target = os.fsencode(target)
    for relative in tracked_files():
        parts = relative.split(b"/")
        if relative.startswith(b"/") or b".." in parts:
            raise ValueError("unsafe git path")
        source = os.path.join(b".", relative)
        destination = os.path.join(target, relative)
        parent = os.path.dirname(destination)
        if parent:
            os.makedirs(parent, exist_ok=True)
        if os.path.islink(source):
            os.symlink(os.readlink(source), destination)
        elif os.path.isdir(source):
            os.makedirs(destination, exist_ok=True)
        else:
            shutil.copy2(source, destination)


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: copy_checkout.py TARGET")
    copy_tree(sys.argv[1])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
