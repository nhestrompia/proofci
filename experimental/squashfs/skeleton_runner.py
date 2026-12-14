#!/usr/bin/env python3
"""Create the tiny runner image filesystem used with a mounted system root."""

import argparse
import tarfile
from pathlib import Path

DIRECTORIES = {
    "boot": 0o755,
    "dev": 0o755,
    "etc": 0o755,
    "home": 0o755,
    "media": 0o755,
    "mnt": 0o755,
    "opt": 0o755,
    "proc": 0o755,
    "root": 0o700,
    "run": 0o755,
    "srv": 0o755,
    "sys": 0o755,
    "tmp": 0o1777,
    "usr": 0o755,
    "var": 0o755,
    "work": 0o755,
}
SYMLINKS = {
    "bin": "usr/bin",
    "lib": "usr/lib",
    "lib64": "usr/lib64",
    "sbin": "usr/sbin",
}


def add_directory(tar, name, mode):
    info = tarfile.TarInfo(name)
    info.type = tarfile.DIRTYPE
    info.mode = mode
    info.mtime = 0
    tar.addfile(info)


def add_symlink(tar, name, target):
    info = tarfile.TarInfo(name)
    info.type = tarfile.SYMTYPE
    info.linkname = target
    info.mode = 0o777
    info.mtime = 0
    tar.addfile(info)


def write_skeleton(path):
    with tarfile.open(path, "w", format=tarfile.PAX_FORMAT) as tar:
        add_directory(tar, ".", 0o755)
        for name, mode in sorted(DIRECTORIES.items()):
            add_directory(tar, name, mode)
        for name, target in sorted(SYMLINKS.items()):
            add_symlink(tar, name, target)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.parent.mkdir(parents=True, exist_ok=True)
    write_skeleton(args.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
