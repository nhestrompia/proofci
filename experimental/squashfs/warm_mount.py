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


def worker(items, stats, lock):
    while not STOP.is_set():
        try:
            path = items.get_nowait()
        except queue.Empty:
            return
        count = read_file(path, stats)
        with lock:
            stats["completed_files"] += 1
            stats["completed_bytes"] += count
        items.task_done()


def collect(root):
    files = []
    for base, dirs, names in os.walk(root):
        dirs.sort()
        for name in sorted(names):
            path = Path(base) / name
            try:
                if hot_file(path) and stat.S_ISREG(os.lstat(path).st_mode):
                    files.append(path)
            except OSError:
                continue
    # The small ProofCI runtime cache and the Lean core are common to Rust and
    # TypeScript; Aeneas follows. Within each bucket interleave directory order
    # rather than consuming one very large package subtree at a time.
    return sorted(files, key=lambda path: (priority(path.relative_to(root)), str(path)))


def warm(root, report_path, workers):
    if hasattr(os, "nice"):
        try:
            os.nice(10)
        except OSError:
            pass
    root = root.resolve()
    started = time.perf_counter()
    files = collect(root)
    items = queue.Queue()
    for path in files:
        items.put(path)
    lock = threading.Lock()
    stats = {"completed_files": 0, "completed_bytes": 0}
    threads = [threading.Thread(target=worker, args=(items, stats, lock), daemon=True)
               for _ in range(max(1, workers))]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join()
    seconds = time.perf_counter() - started
    status = "terminated" if STOP.is_set() else "complete"
    report = {
        "schema": "proofci-squashfs-hot-warm-v1",
        "status": status,
        "root": str(root),
        "workers": workers,
        "candidate_files": len(files),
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
