#!/usr/bin/env python3
"""Summarize paired consumer artifacts and, optionally, their raw job logs."""

import argparse
import datetime
import json
import re
import statistics
from pathlib import Path

ANSI = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
START_ACTION = re.compile(r"^(\S+) ##\[start-action display=([^;\]]+)")
PULL = re.compile(r"Pulled toolchain in (\d+)s")


def read_env(path):
    try:
        return dict(line.split("=", 1) for line in path.read_text().splitlines() if "=" in line)
    except FileNotFoundError:
        return {}


def elapsed(env, start, end):
    if start not in env or end not in env:
        return 0.0
    return round((int(env[end]) - int(env[start])) / 1000, 3)


def timestamp(value):
    return datetime.datetime.fromisoformat(value.replace("Z", "+00:00")).timestamp()


def parse_log(path):
    steps = []
    pull_seconds = None
    for raw in path.read_text(errors="ignore").splitlines():
        line = ANSI.sub("", raw).lstrip("\ufeff")
        match = START_ACTION.match(line)
        if match:
            steps.append((timestamp(match.group(1)), match.group(2)))
        pull = PULL.search(line)
        if pull:
            pull_seconds = int(pull.group(1))
    first = {}
    for when, name in steps:
        first.setdefault(name, when)
    needed = [
        "Refuse runners that aren't GitHub-hosted",
        "Check out the protected base",
        "Check out the candidate",
        "Resolve, verify and pull the toolchain",
        "Verify guarantees",
        "Check approved policy",
    ]
    if any(name not in first for name in needed):
        return {}
    runner = first[needed[0]]
    base = first[needed[1]]
    head = first[needed[2]]
    image = first[needed[3]]
    verify = first[needed[4]]
    approve = first[needed[5]]
    return {
        "action_setup_before_image_seconds": round(image - runner, 3),
        "base_checkout_step_seconds": round(head - base, 3),
        "image_step_seconds": round(verify - image, 3),
        "reported_image_pull_seconds": pull_seconds,
        "verify_step_seconds": round(approve - verify, 3),
    }


def step_order(path):
    try:
        return int(path.name.split("_", 1)[0])
    except ValueError:
        return 999


def concatenated_job_log(directory, output):
    steps = sorted(directory.glob("[0-9]*_*.txt"), key=step_order)
    if not steps:
        return None
    with open(output, "w", encoding="utf-8") as target:
        for step in steps:
            target.write(step.read_text(errors="ignore"))
            target.write("\n")
    return output


def load_logs(logs_dir):
    if not logs_dir:
        return {}
    root = Path(logs_dir)
    result = {}
    for directory in root.iterdir() if root.is_dir() else []:
        if not directory.is_dir():
            continue
        combined = root / ".combined" / directory.name
        combined.parent.mkdir(exist_ok=True)
        path = concatenated_job_log(directory, combined)
        if path:
            result[directory.name] = parse_log(path)
    if result:
        return result
    jobs_path = root / "jobs.json"
    if not jobs_path.is_file():
        return {}
    jobs = json.loads(jobs_path.read_text())["jobs"]
    for job in jobs:
        path = root / f"{job['databaseId']}.log"
        if path.is_file():
            result[job["name"]] = parse_log(path)
    return result


def read_rows(artifacts, logs_dir=None):
    rows = []
    logs = load_logs(logs_dir)
    for report_path in sorted(Path(artifacts).glob("language-*/report.json")):
        directory = report_path.parent
        report = json.loads(report_path.read_text())
        context = read_env(directory / "context.env")
        action = read_env(directory / "action-timing.env")
        prepare = read_env(directory / "prepare-timing.env")
        coordinates = read_env(directory / "coordinates.env")
        host_timing_path = directory / "host-timing.json"
        host_timing = json.loads(host_timing_path.read_text()) if host_timing_path.is_file() else {}
        repeat_action = read_env(directory / "repeat-action-timing.env")
        repeat_host_path = directory / "repeat-host-timing.json"
        repeat_host = json.loads(repeat_host_path.read_text()) if repeat_host_path.is_file() else {}
        repeat_report_path = directory / "repeat-report.json"
        repeat_report = json.loads(repeat_report_path.read_text()) if repeat_report_path.is_file() else {}
        ready_path = directory / "prototype-ready.json"
        ready = json.loads(ready_path.read_text()) if ready_path.is_file() else {}
        cleanup_path = directory / "prototype-cleanup.json"
        cleanup = json.loads(cleanup_path.read_text()) if cleanup_path.is_file() else {}
        action_seconds = elapsed(action, "action_started_epoch_ms", "action_ended_epoch_ms")
        prepare_seconds = elapsed(prepare, "prepare_started_epoch_ms", "prepare_ended_epoch_ms")
        verifier_seconds = (report.get("timings_seconds") or {}).get("total")
        name = f"{context.get('arch')} {context.get('treatment')} {context.get('case')} s{context.get('sample')}"
        replay = report.get("replay_context") or {}
        row = {
            "arch": context.get("arch"),
            "case": context.get("case"),
            "treatment": context.get("treatment"),
            "compressor": context.get("artifact_compressor", "lz4"),
            "sample": int(context.get("sample", "0")),
            "outcome": (directory / "step-outcome").read_text().strip(),
            "passed": (directory / "passed").read_text().strip(),
            "prepare_seconds": round(prepare_seconds, 3),
            "action_seconds": round(action_seconds, 3),
            "end_to_end_seconds": round(prepare_seconds + action_seconds, 3),
            "verifier_seconds": verifier_seconds,
            "action_less_verifier_seconds": round(action_seconds - verifier_seconds, 3) if verifier_seconds is not None else None,
            "report_timings": report.get("timings_seconds") or {},
            "host_timing": host_timing,
            "repeat_action_seconds": round(elapsed(repeat_action, "repeat_started_epoch_ms", "repeat_ended_epoch_ms"), 3),
            "repeat_host_timing": repeat_host,
            "repeat_image_provenance": (repeat_report.get("replay_context") or {}).get("image_provenance"),
            "repeat_outcome": (directory / "repeat-step-outcome").read_text().strip()
                if (directory / "repeat-step-outcome").is_file() else None,
            "repeat_passed": (directory / "repeat-passed").read_text().strip()
                if (directory / "repeat-passed").is_file() else None,
            "ready": ready,
            "cleanup": cleanup,
            "coordinates": coordinates,
            "replay_image": replay.get("image"),
            "replay_image_provenance": replay.get("image_provenance"),
            "replay_context_error": report.get("replay_context_error"),
            "job_log": logs.get(name, {}),
        }
        rows.append(row)
    return rows


def mean(rows, key):
    values = [row[key] for row in rows if row.get(key) is not None]
    return round(statistics.mean(values), 3) if values else None


def group_rows(rows):
    groups = {}
    for row in rows:
        groups.setdefault((row["arch"], row["case"], row["treatment"], row.get("compressor", "lz4")), []).append(row)
    return groups


def aggregate(rows):
    result = {}
    for key, items in sorted(group_rows(rows).items()):
        arch, case, treatment, compressor = key
        result.setdefault((arch, case, compressor), {})[treatment] = {
            "n": len(items),
            "prepare_seconds": mean(items, "prepare_seconds"),
            "action_seconds": mean(items, "action_seconds"),
            "end_to_end_seconds": mean(items, "end_to_end_seconds"),
            "verifier_seconds": mean(items, "verifier_seconds"),
            "image_step_seconds": mean([row for row in items for row in [dict(row, **row.get("job_log", {}))]], "image_step_seconds"),
            "verify_step_seconds": mean([row for row in items for row in [dict(row, **row.get("job_log", {}))]], "verify_step_seconds"),
        }
    comparisons = []
    for (arch, case, compressor), treatments in sorted(result.items()):
        production = treatments.get("production")
        if not production:
            continue
        for treatment, values in sorted(treatments.items()):
            if treatment == "production" or values.get("end_to_end_seconds") is None:
                continue
            saving = production["end_to_end_seconds"] - values["end_to_end_seconds"]
            comparisons.append({
                "arch": arch,
                "case": case,
                "treatment": treatment,
                "compressor": compressor,
                "production_end_to_end_seconds": production["end_to_end_seconds"],
                "treatment_end_to_end_seconds": values["end_to_end_seconds"],
                "saving_seconds": round(saving, 3),
                "saving_percent": round(100 * saving / production["end_to_end_seconds"], 1),
            })
    return {"groups": {"|".join(key): value for key, value in result.items()}, "comparisons": comparisons}


def fmt(value):
    return "—" if value is None else f"{value:.1f}"


def markdown(rows, summary):
    lines = ["# ProofCI squashfs consumer analysis", ""]
    lines += ["## End-to-end comparison", "",
              "| arch | workload | compressor | treatment | production s | treatment s | saving s | saving % | n |",
              "|---|---|---|---:|---:|---:|---:|---:|---:|"]
    groups = group_rows(rows)
    for item in summary["comparisons"]:
        key = (item["arch"], item["case"], item["treatment"], item.get("compressor", "lz4"))
        lines.append(
            f"| {item['arch']} | {item['case']} | {item.get('compressor', 'lz4')} | {item['treatment']} | "
            f"{fmt(item['production_end_to_end_seconds'])} | {fmt(item['treatment_end_to_end_seconds'])} | "
            f"{fmt(item['saving_seconds'])} | {item['saving_percent']:.1f}% | {len(groups[key])} |")
    lines += ["", "## Samples", "",
              "| arch | workload | compressor | treatment | sample | prepare | action | end-to-end | verifier | image step | fetch+check step | provenance |",
              "|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|"]
    for row in sorted(rows, key=lambda item: (item["arch"], item["case"], item.get("compressor", "lz4"), item["treatment"], item["sample"])):
        provenance = row.get("replay_image_provenance") or ("error: " + row["replay_context_error"] if row.get("replay_context_error") else "missing")
        lines.append(
            f"| {row['arch']} | {row['case']} | {row.get('compressor', 'lz4')} | {row['treatment']} | {row['sample']} | "
            f"{fmt(row['prepare_seconds'])} | {fmt(row['action_seconds'])} | {fmt(row['end_to_end_seconds'])} | "
            f"{fmt(row['verifier_seconds'])} | {fmt(row.get('job_log', {}).get('image_step_seconds'))} | "
            f"{fmt(row.get('job_log', {}).get('verify_step_seconds'))} | {provenance} |")
    repeated = [row for row in rows if row.get("repeat_outcome")]
    if repeated:
        lines += ["", "## Repeat warmed prototype invocations", "",
                  "| arch | workload | sample | action s | fetch+check s | verdict | provenance |",
                  "|---|---|---:|---:|---:|---|---|"]
        for row in sorted(repeated, key=lambda item: (item["arch"], item["case"])):
            lines.append(
                f"| {row['arch']} | {row['case']} | {row['sample']} | {fmt(row['repeat_action_seconds'])} | "
                f"{fmt(row.get('repeat_host_timing', {}).get('fetch_check_seconds'))} | "
                f"{row.get('repeat_outcome')}/{row.get('repeat_passed')} | {row.get('repeat_image_provenance') or 'missing'} |")
    lines.append("")
    return "\n".join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("artifacts")
    parser.add_argument("--logs")
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--markdown-out", type=Path)
    args = parser.parse_args(argv)
    rows = read_rows(args.artifacts, args.logs)
    summary = aggregate(rows)
    payload = {"schema": "proofci-squashfs-consumer-analysis-v1", "rows": rows, "summary": summary}
    if args.json_out:
        args.json_out.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    text = markdown(rows, summary)
    if args.markdown_out:
        args.markdown_out.write_text(text)
    print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
