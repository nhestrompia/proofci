#!/usr/bin/env python3
"""Unmount and remove a prototype workspace, reporting cleanup cost."""

import argparse
import json
import shutil
import subprocess
import time
from pathlib import Path


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--state", type=Path, required=True)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args(argv)
    started = time.perf_counter()
    state = json.loads(args.state.read_text())
    errors = []
    mount = state.get("mount_dir")
    if mount:
        result = subprocess.run(["sudo", "umount", mount], text=True, capture_output=True)
        if result.returncode != 0:
            errors.append((result.stderr or result.stdout).strip())
    work = Path(state["work"])
    shutil.rmtree(work, ignore_errors=True)
    seconds = time.perf_counter() - started
    report = {"cleanup_seconds": round(seconds, 3), "errors": errors}
    if args.out:
        args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, sort_keys=True))
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
