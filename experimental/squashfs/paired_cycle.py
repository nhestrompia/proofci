#!/usr/bin/env python3
"""Interleave clean cold baseline/prototype measurements on one hosted runner."""

import argparse
import json
import statistics
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def clean_docker():
    subprocess.run(["docker", "system", "prune", "-af"], check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def run_json(command):
    subprocess.run(command, check=True)


def load(path):
    return json.loads(path.read_text())


def measure_baseline(args, repetition, outdir):
    clean_docker()
    report_path = outdir / f"baseline-{repetition}.json"
    command = [
        sys.executable, str(HERE / "baseline_ready.py"),
        "--repository", args.production_repository,
        "--commit", args.source_commit,
        "--arch", args.arch,
        "--out", str(report_path),
    ]
    run_json(command)
    started = time.perf_counter()
    clean_docker()
    cleanup = round(time.perf_counter() - started, 3)
    report = load(report_path)
    report["cleanup_seconds"] = cleanup
    report["ready_teardown_seconds"] = round(report["ready_seconds"] + cleanup, 3)
    report["repetition"] = repetition
    report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


def measure_prototype(args, repetition, outdir):
    clean_docker()
    work = args.workroot / f"prototype-{repetition}"
    report_path = outdir / f"prototype-{repetition}.json"
    command = [
        sys.executable, str(HERE / "prototype_ready.py"),
        "--artifact", args.artifact,
        "--production-repository", args.production_repository,
        "--source-commit", args.source_commit,
        "--source-index", args.source_index,
        "--source-image", args.source_image,
        "--arch", args.arch,
        "--work", str(work),
        "--out", str(report_path),
        "--experiment-signer-workflow", args.experiment_signer_workflow,
        "--experiment-source-ref", args.experiment_source_ref,
        "--experiment-source-digest", args.experiment_source_digest,
    ]
    run_json(command)
    state = work / "state.json"
    cleanup_report = outdir / f"prototype-cleanup-{repetition}.json"
    started = time.perf_counter()
    cleanup_status = subprocess.run([sys.executable, str(HERE / "cleanup_mount.py"),
                                     "--state", str(state), "--out", str(cleanup_report)]).returncode
    docker_cleanup_started = time.perf_counter()
    clean_docker()
    docker_cleanup = time.perf_counter() - docker_cleanup_started
    cleanup = round(time.perf_counter() - started, 3)
    report = load(report_path)
    report["cleanup_seconds"] = cleanup
    report["cleanup_mount_status"] = cleanup_status
    report["docker_cleanup_seconds"] = round(docker_cleanup, 3)
    report["ready_teardown_seconds"] = round(report["ready_seconds"] + cleanup, 3)
    report["repetition"] = repetition
    report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


def values(rows, key):
    return [row[key] for row in rows if row.get(key) is not None]


def compare(baselines, prototypes, key):
    pairs = []
    proto_by_rep = {row["repetition"]: row for row in prototypes}
    for baseline in baselines:
        prototype = proto_by_rep.get(baseline["repetition"])
        if prototype and key in baseline and key in prototype:
            pairs.append({"repetition": baseline["repetition"], "baseline": baseline[key],
                          "prototype": prototype[key], "difference": round(prototype[key] - baseline[key], 3),
                          "reduction_percent": round((1 - prototype[key] / baseline[key]) * 100, 2)})
    differences = [pair["difference"] for pair in pairs]
    reductions = [pair["reduction_percent"] for pair in pairs]
    return {
        "pairs": pairs,
        "mean_difference_seconds": round(statistics.fmean(differences), 3) if differences else None,
        "mean_reduction_percent": round(statistics.fmean(reductions), 2) if reductions else None,
        "min_reduction_percent": min(reductions) if reductions else None,
        "max_reduction_percent": max(reductions) if reductions else None,
        "stdev_reduction_percent": round(statistics.stdev(reductions), 2) if len(reductions) > 1 else 0 if reductions else None,
    }


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--artifact", required=True)
    parser.add_argument("--production-repository", required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--source-index", required=True)
    parser.add_argument("--source-image", required=True)
    parser.add_argument("--arch", required=True)
    parser.add_argument("--order", choices=("baseline-first", "prototype-first"), required=True)
    parser.add_argument("--repetitions", type=int, default=2)
    parser.add_argument("--workroot", type=Path, required=True)
    parser.add_argument("--outdir", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--experiment-signer-workflow", required=True)
    parser.add_argument("--experiment-source-ref", required=True)
    parser.add_argument("--experiment-source-digest", required=True)
    args = parser.parse_args(argv)
    args.workroot.mkdir(parents=True, exist_ok=True)
    args.outdir.mkdir(parents=True, exist_ok=True)
    baselines = []
    prototypes = []
    errors = []
    try:
        for repetition in range(1, args.repetitions + 1):
            if args.order == "baseline-first":
                baselines.append(measure_baseline(args, repetition, args.outdir))
                prototypes.append(measure_prototype(args, repetition, args.outdir))
            else:
                prototypes.append(measure_prototype(args, repetition, args.outdir))
                baselines.append(measure_baseline(args, repetition, args.outdir))
    except Exception as error:
        errors.append(str(error))
    report = {
        "schema": "proofci-squashfs-paired-cycle-v1",
        "arch": args.arch,
        "order": args.order,
        "artifact": args.artifact,
        "source_commit": args.source_commit,
        "baseline_count": len(baselines),
        "prototype_count": len(prototypes),
        "baselines": baselines,
        "prototypes": prototypes,
        "ready_comparison": compare(baselines, prototypes, "ready_seconds"),
        "ready_teardown_comparison": compare(baselines, prototypes, "ready_teardown_seconds"),
        "errors": errors,
    }
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"errors": errors, "ready": report["ready_comparison"],
                      "ready_teardown": report["ready_teardown_comparison"]}, sort_keys=True))
    return 1 if errors or len(baselines) != args.repetitions or len(prototypes) != args.repetitions else 0


if __name__ == "__main__":
    raise SystemExit(main())
