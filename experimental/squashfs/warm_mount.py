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
    return name.endswith((".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig", ".snap", ".rmeta", ".rlib"))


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


def iter_tree(base):
    try:
        if base.is_file():
            if hot_file(base) and stat.S_ISREG(os.lstat(base).st_mode):
                yield base
            return
    except OSError:
        return
    for current, dirs, names in os.walk(base):
        dirs.sort()
        for name in sorted(names):
            path = Path(current) / name
            try:
                if hot_file(path) and stat.S_ISREG(os.lstat(path).st_mode):
                    yield path
            except OSError:
                continue


def collect(root):
    # Scan the hottest top-level buckets first and stream discoveries to the
    # workers. Waiting for a complete 60k-file walk before the first read would
    # waste most of the otherwise idle runner-import window.
    preferred = ("proofci", "lean", "aeneas")
    seen = set()
    for name in preferred:
        base = root / name
        seen.add(name)
        yield from iter_tree(base)
    try:
        children = sorted(root.iterdir())
    except OSError:
        return
    for child in children:
        if child.name not in seen:
            yield from iter_tree(child)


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
