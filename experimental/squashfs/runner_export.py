#!/usr/bin/env python3
"""Stream a flattened export once: copy non-/opt to a runner tar and hash /opt."""

import argparse
import copy
import hashlib
import json
import os
import stat
import sys
import tarfile
from pathlib import Path


def clean_name(name):
    while name.startswith("./"):
        name = name[2:]
    return name.lstrip("/")


def payload_rel(name):
    if name == "opt":
        return ""
    if name.startswith("opt/"):
        return name[4:]
    return None


def hashed_member_data(source):
    digest = hashlib.sha256()
    size = 0
    while True:
        block = source.read(4 << 20)
        if not block:
            break
        digest.update(block)
        size += len(block)
    return digest.hexdigest(), size


def finish_hardlinks(entries, links, totals):
    for rel, item in links:
        target = payload_rel(clean_name(item.pop("link_target_tar")))
        target_entry = entries.get(target)
        if target_entry is None or target_entry["type"] != "file":
            raise ValueError(f"hardlink target is unavailable for {rel}")
        item.update({"type": "file", "size": target_entry["size"], "sha256": target_entry["sha256"]})
        entries[rel] = item
        totals["files"] += 1
        totals["bytes"] += item["size"]
        if os.path.basename(rel).endswith(".olean.private"):
            totals["olean_private_files"] += 1
            totals["olean_private_bytes"] += item["size"]

PRUNE_PREFIXES = (
    "usr/libexec/gcc/",
    "usr/lib/gcc/",
    "usr/include/",
    "usr/lib/git-core/",
    "usr/share/gitweb/",
    "usr/share/git-core/",
    "usr/share/perl/",
    "usr/share/perl5/",
)
PRUNE_USR_BIN_EXACT = {
    "cc", "cpp", "c++", "g++", "gcc", "curl", "scalar",
    "xz", "unxz", "xzcat", "lzma", "unlzma", "lzcat",
    "ld", "ld.bfd", "ld.gold",
}
PRUNE_SHARED_PREFIXES = (
    "libasan", "libtsan", "libhwasan", "libubsan", "liblsan", "libgprofng",
    "libisl", "libmpc", "libmpfr", "libbfd", "libopcodes", "libctf", "libsframe",
)


def prune_runner_member(name):
    """Whether a flattened build-time system file is outside the runner runtime closure."""
    base = name.rsplit("/", 1)[-1]
    if any(name.startswith(prefix) for prefix in PRUNE_PREFIXES):
        return True
    if name.startswith("usr/bin/"):
        if base in PRUNE_USR_BIN_EXACT or base.startswith("git") or base.startswith("zstd"):
            return True
        if "gcc" in base or base.endswith("-ld.bfd") or base.endswith("-ld.gold"):
            return True
    if name.startswith("usr/lib/"):
        if "/perl/" in name or base.startswith("libperl") or base.endswith(".a"):
            return True
        if any(base.startswith(prefix) for prefix in PRUNE_SHARED_PREFIXES):
            return True
    return False


def runner_export(runner_tar_path, manifest_path, stats_path):
    entries = {}
    hardlinks = []
    totals = {"files": 0, "bytes": 0, "symlinks": 0, "hardlinks": 0,
              "olean_private_files": 0, "olean_private_bytes": 0, "runner_entries": 0}
    with tarfile.open(fileobj=sys.stdin.buffer, mode="r|") as source, \
            tarfile.open(runner_tar_path, mode="w|") as runner:
        for member in source:
            name = clean_name(member.name)
            if not name or member.type in (tarfile.XHDTYPE, tarfile.XGLTYPE):
                continue
            rel = payload_rel(name)
            if rel is not None:
                if rel == "":
                    # Keep the empty /opt directory as the runner's mount target.
                    copied = copy.copy(member)
                    copied.name = name
                    runner.addfile(copied)
                    totals["runner_entries"] += 1
                elif rel:
                    item = {"mode": stat.S_IMODE(member.mode), "uid": member.uid, "gid": member.gid,
                            "mtime": int(member.mtime)}
                    if member.isdir():
                        item["type"] = "dir"
                    elif member.isreg():
                        data = source.extractfile(member)
                        if data is None:
                            raise ValueError(f"missing file data for {name}")
                        digest, size = hashed_member_data(data)
                        if size != member.size:
                            raise ValueError(f"short file data for {name}")
                        item.update({"type": "file", "size": size, "sha256": digest})
                        totals["files"] += 1
                        totals["bytes"] += size
                        if os.path.basename(rel).endswith(".olean.private"):
                            totals["olean_private_files"] += 1
                            totals["olean_private_bytes"] += size
                    elif member.issym():
                        item.update({"type": "symlink", "target": member.linkname})
                        totals["symlinks"] += 1
                    elif member.islnk():
                        item.update({"type": "hardlink", "link_target_tar": member.linkname})
                        hardlinks.append((rel, item))
                        totals["hardlinks"] += 1
                    elif member.isfifo() or member.ischr() or member.isblk():
                        raise ValueError(f"unsupported device or fifo in /opt: {name}")
                    else:
                        continue
                    entries[rel] = item
                continue
            if not prune_runner_member(name):
                copied = copy.copy(member)
                copied.name = name
                data = source.extractfile(member) if member.isreg() else None
                runner.addfile(copied, data)
                totals["runner_entries"] += 1
    finish_hardlinks(entries, hardlinks, totals)
    totals["entries"] = len(entries)
    manifest = {"schema": "proofci-payload-manifest-v1", "entries": entries, "totals": totals}
    manifest_path.write_text(json.dumps(manifest, separators=(",", ":"), sort_keys=True) + "\n")
    stats = dict(totals)
    stats["runner_tar_bytes"] = runner_tar_path.stat().st_size
    stats_path.write_text(json.dumps(stats, indent=2, sort_keys=True) + "\n")
    print(json.dumps(stats, sort_keys=True))


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--runner-tar", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--stats", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        runner_export(args.runner_tar, args.manifest, args.stats)
    except Exception as error:
        print(f"runner_export: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
