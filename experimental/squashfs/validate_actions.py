#!/usr/bin/env python3
"""Run paired total-action measurements and positive/negative controls."""

import argparse
import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def load(path):
    return json.loads(path.read_text())


def run_command(command):
    return subprocess.run(command, text=True, capture_output=True)


def clean_docker():
    subprocess.run(["docker", "system", "prune", "-af"], check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def action_case(outdir, workroot, label, fixture, image, expect, mount=None, replacements=()):
    report_path = outdir / f"{label}.json"
    command = [
        sys.executable, str(HERE / "run_action_case.py"),
        "--fixture", str(ROOT / fixture),
        "--image", image,
        "--expect", expect,
        "--label", label,
        "--work", str(workroot / label),
        "--outdir", str(outdir),
        "--out", str(report_path),
    ]
    if mount:
        command += ["--mount", mount]
    for old, new in replacements:
        command += ["--replace", old, new]
    completed = run_command(command)
    if report_path.exists():
        report = load(report_path)
    else:
        report = {"label": label, "correct": False, "error": completed.stderr[-1000:], "seconds": None}
    report["driver_exit"] = completed.returncode
    report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


def validate(args):
    outdir = args.outdir
    workroot = args.workroot
    outdir.mkdir(parents=True, exist_ok=True)
    workroot.mkdir(parents=True, exist_ok=True)
    prototype_ready = load(args.prototype_report)
    state = prototype_ready["state"]
    image = state["image"]
    mount = state.get("opt_mount")
    cases = []

    # Prototype behavior controls: the original Rust positive/negative fixtures
    # and the original TypeScript example, plus a one-line TypeScript defect.
    cases.append(action_case(outdir, workroot, "prototype-rust-pass",
                             "tests/fixtures/action-ledger-pass", image, "pass", mount))
    # A repeated positive case separates the one-time compressed-filesystem
    # cache cost from the check itself. It is timing evidence, not an extra
    # correctness control.
    cases.append(action_case(outdir, workroot, "prototype-rust-pass-warm",
                             "tests/fixtures/action-ledger-pass", image, "pass", mount))
    cases.append(action_case(outdir, workroot, "prototype-rust-fail",
                             "tests/fixtures/action-ledger-fail", image, "fail", mount))
    cases.append(action_case(outdir, workroot, "prototype-ts-pass",
                             "examples/ts-text", image, "pass", mount))
    cases.append(action_case(outdir, workroot, "prototype-ts-fail",
                             "examples/ts-text", image, "fail", mount,
                             [('return s.split(",").join(",");', 'return s.split(",").join(",,");')]))

    cleanup_status = 0
    cleanup_error = None
    cleanup_started = time.perf_counter()
    try:
        state_path = Path(state["work"]) / "state.json"
        completed = subprocess.run([sys.executable, str(HERE / "cleanup_mount.py"),
                                    "--state", str(state_path),
                                    "--out", str(outdir / "prototype-cleanup.json")], text=True, capture_output=True)
        cleanup_status = completed.returncode
        if completed.returncode:
            cleanup_error = completed.stderr[-1000:] or completed.stdout[-1000:]
    except Exception as error:
        cleanup_error = str(error)
    clean_docker()
    prototype_cleanup_seconds = round(time.perf_counter() - cleanup_started, 3)

    baseline_report_path = outdir / "baseline-ready.json"
    completed = subprocess.run([
        sys.executable, str(HERE / "baseline_ready.py"),
        "--repository", args.production_repository,
        "--commit", args.source_commit,
        "--arch", args.arch,
        "--out", str(baseline_report_path),
    ], text=True, capture_output=True)
    baseline_ready_report = load(baseline_report_path) if baseline_report_path.exists() else None
    baseline_cases = []
    if completed.returncode == 0 and baseline_ready_report:
        baseline_image = baseline_ready_report["image"]
        baseline_cases.append(action_case(outdir, workroot, "baseline-rust-pass",
                                          "tests/fixtures/action-ledger-pass", baseline_image, "pass"))
        baseline_cases.append(action_case(outdir, workroot, "baseline-ts-pass",
                                          "examples/ts-text", baseline_image, "pass"))
    baseline_cleanup_started = time.perf_counter()
    clean_docker()
    baseline_cleanup_seconds = round(time.perf_counter() - baseline_cleanup_started, 3)

    prototype_positive = {case["label"]: case for case in cases}
    baseline_positive = {case["label"]: case for case in baseline_cases}
    totals = {}
    if baseline_ready_report:
        for language, prototype_label, baseline_label in (
            ("rust", "prototype-rust-pass", "baseline-rust-pass"),
            ("typescript", "prototype-ts-pass", "baseline-ts-pass"),
        ):
            prototype_case = prototype_positive.get(prototype_label, {})
            baseline_case = baseline_positive.get(baseline_label, {})
            if prototype_case.get("seconds") is not None and baseline_case.get("seconds") is not None:
                prototype_total = prototype_ready["ready_seconds"] + prototype_case["seconds"] + prototype_cleanup_seconds
                baseline_total = baseline_ready_report["ready_seconds"] + baseline_case["seconds"] + baseline_cleanup_seconds
                totals[language] = {
                    "prototype_seconds": round(prototype_total, 3),
                    "baseline_seconds": round(baseline_total, 3),
                    "difference_seconds": round(prototype_total - baseline_total, 3),
                    "reduction_percent": round((1 - prototype_total / baseline_total) * 100, 2),
                }
    correct = (len(cases) == 5 and len(baseline_cases) == 2 and
               all(case.get("correct") for case in cases + baseline_cases))
    prototype_cleanup = None
    cleanup_report_path = outdir / "prototype-cleanup.json"
    if cleanup_report_path.is_file():
        prototype_cleanup = load(cleanup_report_path)
    return {
        "schema": "proofci-squashfs-action-validation-v1",
        "arch": args.arch,
        "prototype_mode": prototype_ready["mode"],
        "prototype_ready_seconds": prototype_ready["ready_seconds"],
        "prototype_cleanup_seconds": prototype_cleanup_seconds,
        "prototype_cleanup_status": cleanup_status,
        "prototype_cleanup_error": cleanup_error,
        "prototype_cleanup": prototype_cleanup,
        "baseline_ready": baseline_ready_report,
        "baseline_cleanup_seconds": baseline_cleanup_seconds,
        "cases": cases,
        "baseline_cases": baseline_cases,
        "total_action_comparison": totals,
        "all_controls_correct": correct,
    }


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--prototype-report", type=Path, required=True)
    parser.add_argument("--production-repository", required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--arch", required=True)
    parser.add_argument("--workroot", type=Path, required=True)
    parser.add_argument("--outdir", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        report = validate(args)
    except Exception as error:
        print(f"validate_actions: {error}", file=sys.stderr)
        return 2
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"all_controls_correct": report["all_controls_correct"],
                      "total_action_comparison": report["total_action_comparison"]}, sort_keys=True))
    return 0 if report["all_controls_correct"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
