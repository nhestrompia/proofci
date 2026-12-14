#!/usr/bin/env python3
"""Compare the streaming source-/opt manifest with a mounted squashfs tree."""

import argparse
import hashlib
import json
import os
import stat
import sys
from pathlib import Path



def scan(root):
    entries = {}
    seen_inodes = {}
    totals = {"files": 0, "bytes": 0, "symlinks": 0, "hardlinks": 0,
              "olean_private_files": 0, "olean_private_bytes": 0}
    for base, dirs, files in os.walk(root, followlinks=False):
        for name in sorted(dirs + files):
            path = Path(base) / name
            rel = str(path.relative_to(root))
            st = os.lstat(path)
            item = {"mode": stat.S_IMODE(st.st_mode), "uid": st.st_uid, "gid": st.st_gid,
                    "mtime": int(st.st_mtime)}
            if stat.S_ISDIR(st.st_mode):
                item["type"] = "dir"
            elif stat.S_ISLNK(st.st_mode):
                item.update({"type": "symlink", "target": os.readlink(path)})
                totals["symlinks"] += 1
            elif stat.S_ISREG(st.st_mode):
                digest = hashlib.sha256()
                with open(path, "rb") as handle:
                    for block in iter(lambda: handle.read(4 << 20), b""):
                        digest.update(block)
                item.update({"type": "file", "size": st.st_size, "sha256": digest.hexdigest()})
                totals["files"] += 1
                totals["bytes"] += st.st_size
                if st.st_nlink > 1:
                    inode = (st.st_dev, st.st_ino)
                    seen_inodes[inode] = seen_inodes.get(inode, 0) + 1
                if name.endswith(".olean.private"):
                    totals["olean_private_files"] += 1
                    totals["olean_private_bytes"] += st.st_size
            else:
                raise ValueError(f"unsupported mounted entry: {path}")
            entries[rel] = item
    totals["hardlinks"] = sum(count - 1 for count in seen_inodes.values())
    return entries, totals


FIELDS = {"type", "mode", "uid", "gid", "mtime", "size", "sha256", "target"}


def compare(manifest_path, root):
    manifest = json.loads(manifest_path.read_text())
    if manifest.get("schema") != "proofci-payload-manifest-v1":
        raise ValueError("not a proofci payload manifest")
    expected = manifest["entries"]
    actual, actual_totals = scan(root)
    differences = []
    for rel in sorted(set(expected) | set(actual)):
        left = {key: value for key, value in (expected.get(rel) or {}).items() if key in FIELDS}
        right = {key: value for key, value in (actual.get(rel) or {}).items() if key in FIELDS}
        if left != right:
            differences.append(rel)
            if len(differences) >= 20:
                break
    result = {
        "same": not differences,
        "differences": differences,
        "source": manifest["totals"],
        "mounted": actual_totals,
        "entries": len(expected),
    }
    return result


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("manifest", type=Path)
    parser.add_argument("root", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args(argv)
    try:
        result = compare(args.manifest, args.root)
    except Exception as error:
        print(f"compare_manifest_tree: {error}", file=sys.stderr)
        return 2
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.out:
        args.out.write_text(text)
    print(text, end="")
    return 0 if result["same"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
