#!/usr/bin/env python3
"""Run one original positive or negative fixture through action/run.py."""

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def copy_fixture(fixture, workspace, replacements):
    for side in ("base", "head"):
        target = workspace / ".proofci" / side
        target.mkdir(parents=True, exist_ok=True)
        shutil.copytree(fixture, target, dirs_exist_ok=True)
    for old, new in replacements:
        changed = 0
        for path in (workspace / ".proofci").rglob("*"):
            if path.is_file() and path.suffix in (".ts", ".rs", ".lean"):
                text = path.read_text()
                if old in text:
                    path.write_text(text.replace(old, new))
                    changed += 1
        if not changed:
            raise ValueError(f"negative-control mutation text was not found: {old!r}")


def parse_output(path):
    values = {}
    if path.exists():
        for line in path.read_text().splitlines():
            key, separator, value = line.partition("=")
            if separator:
                values[key] = value
    return values


def run_case(args):
    script = Path(__file__).resolve().parents[2] / "action" / "run.py"
    workspace = Path(tempfile.mkdtemp(prefix="proofci-action-case-", dir=args.work))
    copy_fixture(args.fixture.resolve(), workspace, args.replace or [])
    output_file = workspace / "github-output"
    env = os.environ.copy()
    env.update({
        "IMAGE": args.image,
        "IMAGE_DIGEST": args.image,
        "IMAGE_PROVENANCE": "verified",
        "PROOFCI_PATH": ".",
        "PROOFCI_POLICY": "base",
        "BASE_SHA": "0" * 40,
        "HEAD_SHA": "0" * 40,
        "GITHUB_OUTPUT": str(output_file),
        "PROOFCI_BRIDGE_TIMEOUT": os.environ.get("PROOFCI_BRIDGE_TIMEOUT", "120"),
        "PROOFCI_BRIDGE_BUDGET": os.environ.get("PROOFCI_BRIDGE_BUDGET", "900"),
    })
    if args.mount:
        env["PROOFCI_OPT_HOST_MOUNT"] = args.mount
    else:
        env.pop("PROOFCI_OPT_HOST_MOUNT", None)
    started = time.perf_counter()
    completed = subprocess.run([sys.executable, str(script)], cwd=workspace, env=env,
                               text=True, capture_output=True)
    seconds = time.perf_counter() - started
    (args.outdir / f"{args.label}.stdout.log").write_text(completed.stdout)
    (args.outdir / f"{args.label}.stderr.log").write_text(completed.stderr)
    outputs = parse_output(output_file)
    report = None
    report_path = outputs.get("report")
    if report_path:
        source = workspace / report_path
        if source.exists():
            report = json.loads(source.read_text())
            shutil.copy2(source, args.outdir / f"{args.label}-report.json")
    passed = bool(report and report.get("passed") is True)
    expected_pass = args.expect == "pass"
    correct = passed == expected_pass and report is not None
    if expected_pass:
        correct = correct and completed.returncode == 0
    else:
        correct = correct and completed.returncode != 0
    return {
        "schema": "proofci-action-case-v1",
        "label": args.label,
        "fixture": str(args.fixture),
        "expected": args.expect,
        "exit_code": completed.returncode,
        "passed": passed,
        "correct": correct,
        "seconds": round(seconds, 3),
        "guarantees": report.get("guarantees", []) if report else [],
        "workspace": str(workspace),
    }


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixture", type=Path, required=True)
    parser.add_argument("--image", required=True)
    parser.add_argument("--expect", choices=("pass", "fail"), required=True)
    parser.add_argument("--label", required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--outdir", type=Path, required=True)
    parser.add_argument("--mount")
    parser.add_argument("--replace", nargs=2, action="append", metavar=("OLD", "NEW"))
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    args.work.mkdir(parents=True, exist_ok=True)
    args.outdir.mkdir(parents=True, exist_ok=True)
    try:
        report = run_case(args)
    except Exception as error:
        print(f"run_action_case: {error}", file=sys.stderr)
        return 2
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: report[key] for key in ("label", "expected", "passed", "correct", "seconds")}, sort_keys=True))
    return 0 if report["correct"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
