#!/usr/bin/env python3
"""Opportunistically warm hot Lean artifacts from a mounted compressed filesystem."""

import argparse
import json
import os
import queue
import signal
import stat
import sys
import threading
import time
from pathlib import Path

CHUNK = 1024 * 1024
RUNTIME_FILE_CAP = 64 * 1024 * 1024
STOP = threading.Event()


def stop(signum, frame):
    STOP.set()


def hot_file(path):
    name = path.name
    return name.endswith((".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"))


def priority(rel):
    parts = rel.parts
    if parts and parts[0] == "proofci":
        return 0
    if parts and parts[0] == "lean":
        return 1
    if parts and parts[0] == "aeneas":
        return 2
    return 3


def read_file(path, stats):
    total = 0
    try:
        with open(path, "rb", buffering=0) as handle:
            while not STOP.is_set():
                block = os.read(handle.fileno(), CHUNK)
                if not block:
                    break
                total += len(block)
    except OSError:
        return 0
    return total


def worker(items, scan_complete, stats, lock):
    while not STOP.is_set():
        try:
            path = items.get_nowait()
        except queue.Empty:
            if scan_complete.is_set():
                return
            time.sleep(0.005)
            continue
        count = read_file(path, stats)
        with lock:
            stats["completed_files"] += 1
            stats["completed_bytes"] += count
        items.task_done()


def runtime_file(rel, mode, size):
    """Toolchain executables and control-plane files needed before the proof cache."""
    if not stat.S_ISREG(mode) or size > RUNTIME_FILE_CAP:
        return False
    parts = rel.parts
    name = rel.name
    if not parts:
        return False
    if parts[0] == "proofci" and len(parts) > 1 and parts[1] in ("action", "proofci", "typescript"):
        return True
    if parts[0] in ("node", "cargo", "charon"):
        return True
    if mode & 0o111:
        return True
    return (name.endswith(".so") or ".so." in name
            or name.endswith((".rlib", ".rmeta")))


def iter_tree(base, root, include):
    try:
        if base.is_file():
            mode = os.lstat(base).st_mode
            if stat.S_ISREG(mode) and include(base.relative_to(root), mode, os.lstat(base).st_size):
                yield base
            return
    except OSError:
        return
    for current, dirs, names in os.walk(base):
        dirs.sort()
        for name in sorted(names):
            path = Path(current) / name
            try:
                mode = os.lstat(path).st_mode
                if stat.S_ISREG(mode) and include(path.relative_to(root), mode, os.lstat(path).st_size):
                    yield path
            except OSError:
                continue


def collect(root):
    # Scan runtime executables before proof caches in every top-level bucket,
    # and stream discoveries to the workers. Waiting for a complete 60k-file
    # walk before the first read would waste most of the otherwise idle
    # runner-import window.
    preferred = ("proofci", "node", "cargo", "rustup", "charon", "lean", "aeneas")
    seen = set()
    emitted = set()

    def hot_only(rel, mode, size):
        return hot_file(rel) and not runtime_file(rel, mode, size)

    for name in ("proofci/action", "proofci/proofci", "proofci/typescript"):
        for path in iter_tree(root / name, root, runtime_file):
            emitted.add(path)
            yield path

    bases = []
    for name in preferred:
        base = root / name
        seen.add(name)
        bases.append(base)
    try:
        children = sorted(root.iterdir())
    except OSError:
        children = []
    bases += [child for child in children if child.name not in seen]
    for include in (runtime_file, hot_only):
        for base in bases:
            for path in iter_tree(base, root, include):
                if path not in emitted:
                    emitted.add(path)
                    yield path


def warm(root, report_path, workers):
    if hasattr(os, "nice"):
        try:
            os.nice(10)
        except OSError:
            pass
    root = root.resolve()
    started = time.perf_counter()
    items = queue.Queue()
    scan_complete = threading.Event()
    lock = threading.Lock()
    stats = {"completed_files": 0, "completed_bytes": 0}
    threads = [threading.Thread(target=worker, args=(items, scan_complete, stats, lock), daemon=True)
               for _ in range(max(1, workers))]
    for thread in threads:
        thread.start()
    candidate_files = 0
    for path in collect(root):
        if STOP.is_set():
            break
        candidate_files += 1
        items.put(path)
    scan_complete.set()
    for thread in threads:
        thread.join()
    seconds = time.perf_counter() - started
    status = "terminated" if STOP.is_set() else "complete"
    report = {
        "schema": "proofci-squashfs-hot-warm-v1",
        "status": status,
        "root": str(root),
        "workers": workers,
        "candidate_files": candidate_files,
        "read_files": stats["completed_files"],
        "read_bytes": stats["completed_bytes"],
        "seconds": round(seconds, 3),
    }
    report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0 if status == "complete" else 2


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--mount", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args(argv)
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    try:
        return warm(args.mount, args.report, max(1, args.workers))
    except Exception as error:
        print(f"warm_mount: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
