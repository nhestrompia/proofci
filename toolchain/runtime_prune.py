"""Reduce prebuilt Lean artifacts to what the verifier runtime reads.

Lake decides whether a prebuilt module is current from its trace and the
existence of every artifact recorded there; by default it trusts the matching
`.hash` file rather than hashing the artifact again. The verifier never reads
dependency `.ilean` files (editor metadata) or dependency `.c` files (C output
used only when compiling native artifacts). Replacing those two kinds with
zero-length sentinels therefore keeps Lake's replay semantics intact while
avoiding hundreds of megabytes in the published image. `.setup.json` records
how a module was produced and is not read by downstream compilation at all.

This is deliberately a small, testable transformation rather than a copy of
Lake's build logic. If Lake changes its artifact contract, the image-only
Rust and TypeScript end-to-end tests fail instead of silently weakening the
proof check.

usage: runtime_prune.py TREE [--drop RELATIVE-PATH]...
"""

import shutil
import sys
from pathlib import Path


def in_ir_build(path: Path):
    parts = path.parts
    return any(parts[i:i + 3] == (".lake", "build", "ir") for i in range(len(parts) - 2))


def remove(path: Path):
    if path.is_dir() and not path.is_symlink():
        shutil.rmtree(path)
    elif path.exists() or path.is_symlink():
        path.unlink()


def prepare(tree: Path, drops):
    if not tree.is_dir():
        raise FileNotFoundError(f"tree does not exist: {tree}")
    drop_targets = []
    for relative in drops:
        if not relative.parts or relative.is_absolute() or ".." in relative.parts:
            raise ValueError(f"drop path must stay inside the tree: {relative}")
        target = tree / relative
        if any((tree / parent).is_symlink() for parent in relative.parents if parent.parts):
            raise ValueError(f"drop path traverses a symlink: {relative}")
        if not target.exists() and not target.is_symlink():
            raise FileNotFoundError(f"drop path does not exist: {target}")
        drop_targets.append(target)
    stats = {"ilean_files": 0, "c_files": 0, "setup_files": 0,
             "sentinel_bytes": 0, "dropped_bytes": 0}
    for path in sorted(tree.rglob("*")):
        if not path.is_file() or path.is_symlink():
            continue
        if path.name.endswith(".ilean"):
            stats["ilean_files"] += 1
            stats["sentinel_bytes"] += path.stat().st_size
            path.write_bytes(b"")
        elif in_ir_build(path) and path.name.endswith(".c"):
            stats["c_files"] += 1
            stats["sentinel_bytes"] += path.stat().st_size
            path.write_bytes(b"")
        elif in_ir_build(path) and path.name.endswith(".setup.json"):
            stats["setup_files"] += 1
            stats["dropped_bytes"] += path.stat().st_size
            path.unlink()
    for target in drop_targets:
        if target.is_file() or target.is_symlink():
            stats["dropped_bytes"] += target.lstat().st_size
        else:
            stats["dropped_bytes"] += sum(p.stat().st_size for p in target.rglob("*") if p.is_file())
        remove(target)
    print("runtime-prune "
          f"ilean={stats['ilean_files']} c={stats['c_files']} setup={stats['setup_files']} "
          f"sentinel_bytes={stats['sentinel_bytes']} dropped_bytes={stats['dropped_bytes']}")
    return stats


def main(argv):
    if len(argv) < 2:
        print(__doc__.strip(), file=sys.stderr)
        return 2
    tree = Path(argv[1])
    drops = []
    args = argv[2:]
    while args:
        if args[0] != "--drop" or len(args) == 1:
            print(__doc__.strip(), file=sys.stderr)
            return 2
        drops.append(Path(args[1]))
        args = args[2:]
    prepare(tree, drops)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
