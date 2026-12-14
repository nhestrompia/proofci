#!/usr/bin/env python3
"""Run hosted negative substitution controls and require rejection before use."""

import argparse
import json
import subprocess
import sys
from pathlib import Path


def load_env(path):
    values = {}
    for line in Path(path).read_text().splitlines():
        if line and not line.startswith("#") and "=" in line:
            key, value = line.split("=", 1)
            values[key] = value
    return values


def decision_events(path):
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def run_control(args, control, artifact, expectation):
    correct = load_env(args.coordinates / f"{args.language}-amd64" / "coordinates.env")
    work = args.work / control
    evidence = args.out / control
    evidence.mkdir(parents=True, exist_ok=True)
    decision_log = evidence / "decisions.jsonl"
    command = [
        sys.executable, str(args.scripts / "prototype_ready.py"),
        "--artifact", artifact,
        "--source-commit", correct["source_commit"],
        "--source-index", correct["source_index"],
        "--source-image", correct["source_image"],
        "--arch", "amd64",
        "--language", args.language,
        "--work", str(work),
        "--out", str(evidence / "ready.json"),
        "--decision-log", str(decision_log),
        "--artifact-builder-commit", correct["artifact_builder_commit"],
        "--warm-workers", "0",
    ]
    completed = subprocess.run(command, text=True, capture_output=True, timeout=args.timeout)
    (evidence / "stdout.txt").write_text(completed.stdout)
    (evidence / "stderr.txt").write_text(completed.stderr)
    events = decision_events(decision_log)
    names = [event["event"] for event in events]
    result = {
        "control": control,
        "artifact": artifact,
        "expected_rejection": expectation,
        "returncode": completed.returncode,
        "events": names,
    }
    problems = []
    if completed.returncode == 0:
        problems.append("control unexpectedly prepared successfully")
    if expectation not in names:
        problems.append(f"missing expected rejection event {expectation}")
    for forbidden in ("runner_import_started", "mount_started", "smoke_started"):
        if forbidden in names:
            problems.append(f"forbidden use event occurred: {forbidden}")
    if expectation == "artifact_direct_attestation_failed" and "artifact_fetch_started" in names:
        problems.append("payload fetch started before direct artifact verification")
    if problems:
        result["problems"] = problems
        (evidence / "result.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        raise RuntimeError(control + ": " + "; ".join(problems))
    result["status"] = "rejected-before-use"
    (evidence / "result.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--coordinates", type=Path, required=True)
    parser.add_argument("--negative-artifacts", type=Path, required=True)
    parser.add_argument("--language", choices=("rust", "typescript"), required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--scripts", type=Path, default=Path(__file__).parent)
    parser.add_argument("--timeout", type=int, default=900)
    args = parser.parse_args(argv)

    correct = load_env(args.coordinates / f"{args.language}-amd64" / "coordinates.env")
    other_language = "typescript" if args.language == "rust" else "rust"
    wrong_language = load_env(args.coordinates / f"{other_language}-amd64" / "coordinates.env")
    wrong_arch = load_env(args.coordinates / f"{args.language}-arm64" / "coordinates.env")
    negative = {}
    for control in ("wrong-source", "wrong-runner", "corrupted-payload", "missing-attestation"):
        negative[control] = load_env(args.negative_artifacts / control / "control.env")

    controls = [
        ("wrong-language", wrong_language["artifact_reference"], "root_validation_failed"),
        ("wrong-arch", wrong_arch["artifact_reference"], "root_validation_failed"),
        ("wrong-source", negative["wrong-source"]["artifact"], "root_validation_failed"),
        ("wrong-runner", negative["wrong-runner"]["artifact"], "runner_attestation_failed"),
        ("corrupted-payload", negative["corrupted-payload"]["artifact"], "payload_validation_failed"),
        ("missing-attestation", negative["missing-attestation"]["artifact"], "artifact_direct_attestation_failed"),
    ]
    results = []
    try:
        for control, artifact, expectation in controls:
            results.append(run_control(args, control, artifact, expectation))
    except Exception as error:
        print(f"negative_controls: {error}", file=sys.stderr)
        return 1
    summary = {
        "schema": "proofci-squashfs-negative-controls-v1",
        "language": args.language,
        "controls": results,
        "all_rejected_before_use": True,
    }
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "negative-controls.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"language": args.language, "controls": len(results), "all_rejected_before_use": True}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
