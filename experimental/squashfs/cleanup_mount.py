#!/usr/bin/env python3
"""Unmount and remove a prototype workspace, reporting cleanup cost."""

import argparse
import json
import os
import shutil
import signal
import subprocess
import time
from pathlib import Path


SCRATCH_PREFIX = ".proofci-ready-"


def owned_scratch(path):
    path = Path(path)
    return (path.name.startswith(SCRATCH_PREFIX) and not path.is_symlink()
            and (path / ".proofci-owned-scratch").is_file())


def warm_process_matches(pid, warm):
    try:
        parts = Path(f"/proc/{int(pid)}/cmdline").read_bytes().split(b"\0")
    except (OSError, ValueError):
        return False
    text = [part.decode(errors="replace") for part in parts]
    return (any(part.endswith("warm_mount.py") for part in text)
            and str(warm.get("report")) in text and str(warm.get("mount", "")) in text)


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--state", type=Path, required=True)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args(argv)
    started = time.perf_counter()
    state = json.loads(args.state.read_text())
    errors = []
    warm_report = None
    warm = state.get("warm_hot_files") or {}
    warm_pid = warm.get("pid")
    if warm_pid and warm_process_matches(warm_pid, warm):
        try:
            os.kill(int(warm_pid), signal.SIGTERM)
        except (ProcessLookupError, PermissionError, ValueError):
            pass
        else:
            deadline = time.perf_counter() + 5
            while time.perf_counter() < deadline:
                try:
                    os.kill(int(warm_pid), 0)
                except ProcessLookupError:
                    break
                time.sleep(0.05)
            else:
                os.kill(int(warm_pid), signal.SIGKILL)
    report_path = warm.get("report")
    if report_path and Path(report_path).is_file():
        try:
            warm_report = json.loads(Path(report_path).read_text())
        except json.JSONDecodeError as error:
            errors.append(f"hot-cache warm report unreadable: {error}")
    for mount in (state.get("runner_mount"), state.get("mount_dir")):
        if mount:
            result = subprocess.run(["sudo", "umount", mount], text=True, capture_output=True)
            if result.returncode != 0:
                errors.append((result.stderr or result.stdout).strip())
    transport_dir = state.get("transport_dir")
    if transport_dir:
        transport = Path(transport_dir)
        if (transport.parent == Path("/dev/shm") and transport.name.startswith("proofci-squashfs-")
                and not transport.is_symlink()):
            shutil.rmtree(transport, ignore_errors=True)
        else:
            errors.append(f"refusing to remove unexpected transport directory {transport}")
    work = Path(state["work"])
    if owned_scratch(work):
        shutil.rmtree(work, ignore_errors=True)
    else:
        errors.append(f"refusing to remove unexpected work directory {work}")
    seconds = time.perf_counter() - started
    report = {"cleanup_seconds": round(seconds, 3), "errors": errors, "warm_hot_files": warm_report}
    if args.out:
        args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, sort_keys=True))
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
