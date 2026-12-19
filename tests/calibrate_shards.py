"""Calibrate and audit duration-balanced CI scenario shards.

The calibrator consumes the timing summaries written by ``tests.run_scenarios``
(and completed legacy per-scenario reports), aggregates repeated observations,
and updates the additive ``by_arch`` profiles in ``scenario-weights.json``. The
auditor uses the production ``choose_shard`` implementation directly, so the
report is the same partition CI will run rather than a second approximation.
"""

import argparse
import copy
import difflib
import json
import math
import os
import statistics
import sys
import tempfile
from pathlib import Path

from tests.test_scenarios import ROOT, SCENARIOS, choose_shard, load_scenario_weights, normalize_arch

WEIGHT_SCHEMAS = {"proofci-scenario-weights-v1", "proofci-scenario-weights-v2"}
TIMING_SCHEMA = "proofci-scenario-timing-v1"
MEASURED_STATUSES = {"passed", "ok", "success", "known-gap"}
EXCLUDED_STATUSES = {"failed", "error", "errored", "timeout", "timed-out", "timed_out", "skipped", "skip", "cancelled", "canceled"}
DEFAULT_WEIGHTS = ROOT / "tests" / "scenario-weights.json"
CALIBRATED_SOURCE = "calibrated from CI timing artifacts; see provenance"


class InputError(ValueError):
    """Invalid user input, reported as exit status 2 by the CLI."""


def _positive_number(value, what):
    if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value) or value <= 0:
        raise InputError(f"{what} must be a positive number")
    return float(value)


def _strict_weight_document(path):
    path = Path(path)
    try:
        data = json.loads(path.read_text())
    except OSError as error:
        raise InputError(f"cannot read weights {path}: {error}") from error
    except json.JSONDecodeError as error:
        raise InputError(f"malformed weights JSON {path}: {error}") from error
    if not isinstance(data, dict) or data.get("schema") not in WEIGHT_SCHEMAS:
        raise InputError(f"{path}: schema must be one of {sorted(WEIGHT_SCHEMAS)}")
    seconds = data.get("seconds")
    if not isinstance(seconds, dict):
        raise InputError(f"{path}: seconds must be an object")
    for name, value in seconds.items():
        if not isinstance(name, str) or not name:
            raise InputError(f"{path}: seconds contains an invalid scenario name")
        _positive_number(value, f"{path}: seconds[{name!r}]")
    by_arch = data.get("by_arch", {})
    if not isinstance(by_arch, dict):
        raise InputError(f"{path}: by_arch must be an object")
    for arch, profile in by_arch.items():
        if not isinstance(profile, dict):
            raise InputError(f"{path}: by_arch[{arch!r}] must be an object")
        for name, value in profile.items():
            if not isinstance(name, str) or not name:
                raise InputError(f"{path}: by_arch[{arch!r}] contains an invalid scenario name")
            _positive_number(value, f"{path}: by_arch[{arch!r}][{name!r}]")
    return data


def _timing_files(inputs):
    files = []
    for raw in inputs:
        path = Path(raw)
        if not path.exists():
            raise InputError(f"input does not exist: {path}")
        if path.is_dir():
            candidates = sorted(candidate for candidate in path.rglob("*.json") if candidate.is_file())
            by_directory = {}
            for candidate in candidates:
                by_directory.setdefault(candidate.parent, []).append(candidate)
            for directory in sorted(by_directory):
                group = by_directory[directory]
                modern = [candidate for candidate in group if candidate.name.startswith("timing-")]
                files.extend(modern or group)
        elif path.is_file():
            files.append(path)
        else:
            raise InputError(f"input is neither a file nor a directory: {path}")
    files = sorted(dict.fromkeys(files))
    if not files:
        raise InputError("no timing JSON files found in the inputs")
    return files


def _observation_status(status, path, name):
    if not isinstance(status, str):
        raise InputError(f"{path}: scenario {name!r} has a missing or non-string status")
    normalized = status.strip().lower()
    if normalized in MEASURED_STATUSES:
        return True
    if normalized in EXCLUDED_STATUSES:
        return False
    raise InputError(f"{path}: scenario {name!r} has unknown status {status!r}")


def _read_timing_file(path, arch_fallback):
    try:
        data = json.loads(path.read_text())
    except json.JSONDecodeError as error:
        raise InputError(f"malformed timing JSON {path}: {error}") from error
    except OSError as error:
        raise InputError(f"cannot read timing JSON {path}: {error}") from error
    if not isinstance(data, dict):
        raise InputError(f"{path}: timing JSON must contain an object")

    observations = []
    excluded = 0
    raw_generated_at = data.get("generated_at")
    if raw_generated_at is not None and not isinstance(raw_generated_at, str):
        raise InputError(f"{path}: generated_at must be a string")
    generated_at = raw_generated_at
    arch = data.get("arch")
    if arch is None:
        arch = arch_fallback or normalize_arch()
    if not isinstance(arch, str):
        raise InputError(f"{path}: arch must be a string")
    arch = normalize_arch(arch)

    if data.get("schema") == TIMING_SCHEMA:
        scenarios = data.get("scenarios")
        if not isinstance(scenarios, dict):
            raise InputError(f"{path}: scenarios must be an object")
        for field in ("shard", "total_shards", "jobs"):
            if isinstance(data.get(field), bool) or not isinstance(data.get(field), int) or data[field] < 1:
                raise InputError(f"{path}: {field} must be a positive integer")
        if data["shard"] > data["total_shards"]:
            raise InputError(f"{path}: shard exceeds total_shards")
        for name, entry in scenarios.items():
            if not isinstance(name, str) or not name:
                raise InputError(f"{path}: scenarios contains an invalid scenario name")
            if not isinstance(entry, dict):
                raise InputError(f"{path}: scenario {name!r} must be an object")
            seconds = _positive_number(entry.get("seconds"), f"{path}: seconds for {name!r}")
            if _observation_status(entry.get("status"), path, name):
                observations.append((arch, name, seconds, generated_at))
            else:
                excluded += 1
        return observations, excluded, arch, True

    if isinstance(data.get("timings_seconds"), dict) and isinstance(data.get("guarantees"), list):
        name = path.stem
        seconds = _positive_number(data["timings_seconds"].get("total"), f"{path}: timings_seconds.total")
        observations.append((arch, name, seconds, generated_at))
        return observations, excluded, arch, False

    raise InputError(f"{path}: unrecognized timing JSON schema")


def read_observations(inputs, arch_fallback=None):
    """Read validated timing observations as ``(arch, name) -> samples``."""
    files = _timing_files(inputs)
    observations = {}
    excluded = 0
    excluded_by_arch = {}
    contributing = {}
    generated = {}
    modern_files = {}
    legacy_files = {}
    errors = []
    for path in files:
        try:
            rows, skipped, file_arch, modern = _read_timing_file(path, arch_fallback)
        except InputError as error:
            errors.append(str(error))
            continue
        if not rows and not skipped:
            errors.append(f"{path}: no scenario observations")
            continue
        excluded += skipped
        if skipped:
            excluded_by_arch[file_arch] = excluded_by_arch.get(file_arch, 0) + skipped
        for arch, name, seconds, generated_at in rows:
            observations.setdefault(arch, {}).setdefault(name, []).append(seconds)
            contributing.setdefault(arch, set()).add(path)
            formats = modern_files if modern else legacy_files
            formats.setdefault(arch, set()).add(path)
            if generated_at:
                generated[arch] = max(generated.get(arch, ""), generated_at)
    if errors:
        raise InputError("\n".join(errors))
    if not observations:
        raise InputError("inputs contained no usable successful scenario timings")
    return {
        "files": files,
        "observations": observations,
        "excluded": excluded,
        "excluded_by_arch": excluded_by_arch,
        "contributing": contributing,
        "modern_files": modern_files,
        "legacy_files": legacy_files,
        "generated_at": generated,
    }


def aggregate(samples, method):
    values = sorted(float(value) for value in samples)
    if method == "median":
        return float(statistics.median(values))
    if method == "trimmed-mean":
        trim = len(values) // 5
        if trim and len(values) > trim * 2:
            values = values[trim:-trim]
        return sum(values) / len(values)
    raise InputError(f"unknown aggregation method: {method}")


def _weight_value(value):
    rounded = round(float(value), 3)
    return int(rounded) if rounded.is_integer() else rounded


def _sorted_numeric_map(mapping):
    return {name: mapping[name] for name in sorted(mapping)}


def serialize_weights(data):
    """Serialize with a stable conventional top-level order and sorted weight keys.

    Preserving the v1 top-level order keeps calibration diffs small; the weight
    maps themselves are sorted before this function is called.
    """
    ordered = {}
    for key in ("schema", "seconds", "by_arch", "provenance", "source"):
        if key in data:
            ordered[key] = data[key]
    for key in sorted(key for key in data if key not in ordered):
        ordered[key] = data[key]
    return json.dumps(ordered, indent=1) + "\n"


def atomic_write(path, text):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temporary_name = tempfile.mkstemp(prefix=path.name + ".", dir=path.parent, text=True)
    try:
        with os.fdopen(descriptor, "w") as temporary:
            temporary.write(text)
        if path.exists():
            os.chmod(temporary_name, path.stat().st_mode & 0o777)
        os.replace(temporary_name, path)
    except BaseException:
        try:
            os.unlink(temporary_name)
        except OSError:
            pass
        raise


def calibrate(inputs, weights_path, arch_fallback=None, aggregation="median", prune_unknown=False):
    weights_path = Path(weights_path)
    original = _strict_weight_document(weights_path)
    data = copy.deepcopy(original)
    observed = read_observations(inputs, arch_fallback=arch_fallback)
    observations = observed["observations"]
    by_arch = data.get("by_arch")
    if not isinstance(by_arch, dict):
        by_arch = {}
    else:
        by_arch = copy.deepcopy(by_arch)

    for arch in sorted(observations):
        profile = dict(by_arch.get(arch) or {})
        for name, samples in sorted(observations[arch].items()):
            profile[name] = _weight_value(aggregate(samples, aggregation))
        by_arch[arch] = _sorted_numeric_map(profile)

    seconds = dict(data.get("seconds") or {})
    measured_names = sorted({name for profile in observations.values() for name in profile})
    for name in measured_names:
        values = [by_arch[arch][name] for arch in sorted(by_arch) if name in by_arch[arch]]
        seconds[name] = _weight_value(statistics.median(values))

    live = set(SCENARIOS)
    pruned = []
    if prune_unknown:
        before = set(seconds)
        seconds = {name: value for name, value in seconds.items() if name in live}
        pruned.extend(sorted(before - set(seconds)))
        for arch in list(by_arch):
            before = set(by_arch[arch])
            by_arch[arch] = {name: value for name, value in by_arch[arch].items() if name in live}
            pruned.extend(sorted(before - set(by_arch[arch])))
        pruned = sorted(set(pruned))

    provenance = copy.deepcopy(data.get("provenance") if isinstance(data.get("provenance"), dict) else {})
    for arch in sorted(observations):
        entry = {
            "aggregation": aggregation,
            "files": len(observed["contributing"].get(arch, ())),
            "modern_files": len(observed["modern_files"].get(arch, ())),
            "legacy_files": len(observed["legacy_files"].get(arch, ())),
            "observations": sum(len(samples) for samples in observations[arch].values()),
            "excluded": observed["excluded_by_arch"].get(arch, 0),
            "scenarios": len(observations[arch]),
        }
        if observed["generated_at"].get(arch):
            entry["calibrated_at"] = observed["generated_at"][arch]
        provenance[arch] = entry
    previous_seconds = provenance.get("seconds") if isinstance(provenance.get("seconds"), dict) else {}
    legacy_source = previous_seconds.get("legacy_source")
    original_source = data.get("source")
    if legacy_source is None and isinstance(original_source, str) and original_source != CALIBRATED_SOURCE:
        legacy_source = original_source
    seconds_provenance = {
        "scenarios": len(seconds),
        "source": "median of calibrated architecture profiles; unmeasured entries retain the legacy fallback",
    }
    if legacy_source:
        seconds_provenance["legacy_source"] = legacy_source
    provenance["seconds"] = seconds_provenance

    data["seconds"] = _sorted_numeric_map(seconds)
    data["by_arch"] = {arch: _sorted_numeric_map(by_arch[arch]) for arch in sorted(by_arch)}
    data["provenance"] = provenance
    data["source"] = CALIBRATED_SOURCE
    return data, {
        "architectures": sorted(observations),
        "measured": sum(len(profile) for profile in observations.values()),
        "scenarios": measured_names,
        "excluded": observed["excluded"],
        "files": len(observed["files"]),
        "pruned": pruned,
    }


def simulate_runner(names, weights, jobs, unknown_weight=60):
    """Simulate the runner's FIFO thread-pool scheduling for one shard."""
    workers = [0.0] * max(1, jobs)
    schedule = []
    for name in names:
        worker = min(range(len(workers)), key=lambda index: (workers[index], index))
        start = workers[worker]
        duration = float(weights.get(name, unknown_weight))
        finish = start + duration
        workers[worker] = finish
        schedule.append({"scenario": name, "worker": worker + 1, "start": round(start, 3), "finish": round(finish, 3)})
    makespan = max((entry["finish"] for entry in schedule), default=0.0)
    critical = max(schedule, key=lambda entry: (entry["finish"], -entry["start"], -entry["worker"]))["scenario"] if schedule else None
    return round(makespan, 3), critical, schedule


def _parse_capacities(raw, count):
    if not raw:
        return None
    try:
        capacities = [float(value) for value in raw.split(",") if value]
    except ValueError as error:
        raise InputError("capacities must be comma-separated numbers") from error
    if len(capacities) != count:
        raise InputError("capacities must contain one positive value per shard")
    for index, value in enumerate(capacities, 1):
        _positive_number(value, f"capacity #{index}")
    return capacities


def _parse_pins(values):
    pins = {}
    for value in values or []:
        name, separator, shard = value.rpartition(":")
        if not separator or not name:
            raise InputError(f"pin must be NAME:SHARD: {value}")
        try:
            pins[name] = int(shard)
        except ValueError as error:
            raise InputError(f"pin shard must be an integer: {value}") from error
    return pins


def audit(weights_path, arch, shards, jobs, capacities_raw="", pins_raw=None, max_skew=None):
    data = _strict_weight_document(weights_path)
    arch = normalize_arch(arch)
    if shards < 1 or jobs < 1:
        raise InputError("shards and jobs must be positive integers")
    weights = load_scenario_weights(weights_path, arch=arch)
    capacities = _parse_capacities(capacities_raw, shards)
    pins = _parse_pins(pins_raw)
    names = list(SCENARIOS)
    partitions = [choose_shard(names, index, shards, weights=weights, capacities=capacities, pins=pins)
                  for index in range(1, shards + 1)]

    rows = []
    for index, partition in enumerate(partitions, 1):
        makespan, critical, schedule = simulate_runner(partition, weights, jobs)
        rows.append({
            "shard": index,
            "capacity": capacities[index - 1] if capacities else 1.0,
            "scenarios": list(partition),
            "scenario_count": len(partition),
            "total_weight": round(sum(float(weights.get(name, 60)) for name in partition), 3),
            "makespan": makespan,
            "critical_path": critical,
            "schedule": schedule,
        })
    makespans = [row["makespan"] for row in rows]
    totals = [row["total_weight"] for row in rows]
    mean = sum(makespans) / len(makespans) if makespans else 0.0
    mean_weight = sum(totals) / len(totals) if totals else 0.0
    ratio = max(makespans) / mean if mean else 1.0
    weight_ratio = max(totals) / mean_weight if mean_weight else 1.0

    live = set(names)
    seconds = data.get("seconds") or {}
    by_arch = data.get("by_arch") if isinstance(data.get("by_arch"), dict) else {}
    profile = by_arch.get(arch) if isinstance(by_arch.get(arch), dict) else {}
    effective_names = set(seconds) | set(profile)
    all_weighted_names = set(seconds)
    for arch_profile in by_arch.values():
        if isinstance(arch_profile, dict):
            all_weighted_names.update(arch_profile)
    missing = sorted(live - effective_names)
    stale = sorted(all_weighted_names - live)
    fallback = sorted(name for name in live if name not in profile and name in seconds)
    report = {
        "schema": "proofci-shard-audit-v1",
        "arch": arch,
        "shard_count": shards,
        "jobs": jobs,
        "scenario_count": len(names),
        "shards": rows,
        "skew": {
            "ratio": round(ratio, 6),
            "makespan_ratio": round(ratio, 6),
            "max_minus_min": round(max(makespans) - min(makespans), 3) if makespans else 0.0,
            "max_makespan": max(makespans) if makespans else 0.0,
            "mean_makespan": round(mean, 3),
            "weight_ratio": round(weight_ratio, 6),
            "weight_max_minus_min": round(max(totals) - min(totals), 3) if totals else 0.0,
        },
        "weights": {
            "missing": missing,
            "stale": stale,
            "uncalibrated": fallback,
            "explicit_arch_profiles": sorted(by_arch),
        },
    }
    if max_skew is not None:
        report["max_skew"] = max_skew
        report["within_max_skew"] = ratio <= max_skew
    return report


def human_audit(report):
    skew = report["skew"]
    lines = [
        f"# Scenario shard audit ({report['arch']})",
        "",
        f"{report['scenario_count']} scenarios across {report['shard_count']} shards, {report['jobs']} workers per shard.",
        "",
        "| shard | scenarios | weight (s) | makespan (s) | critical scenario |",
        "| ---: | ---: | ---: | ---: | --- |",
    ]
    for row in report["shards"]:
        lines.append(f"| {row['shard']} | {row['scenario_count']} | {row['total_weight']:.1f} | "
                     f"{row['makespan']:.1f} | `{row['critical_path']}` |")
    lines.extend([
        "",
        f"Skew ratio (max/mean makespan): **{skew['ratio']:.3f}**; "
        f"max-min spread: **{skew['max_minus_min']:.1f}s**; weight ratio: **{skew['weight_ratio']:.3f}** "
        f"(weight spread {skew['weight_max_minus_min']:.1f}s).",
    ])
    if "max_skew" in report:
        state = "within" if report["within_max_skew"] else "exceeds"
        lines.append(f"Configured max skew {report['max_skew']:.3f}: {state} budget.")
    weights = report["weights"]
    for key, label in (("missing", "Missing weights entirely"), ("stale", "Stale weights"),
                       ("uncalibrated", "Scenarios using generic fallback for this arch")):
        values = weights[key]
        if values:
            shown = ", ".join(f"`{name}`" for name in values[:12])
            suffix = f" and {len(values) - 12} more" if len(values) > 12 else ""
            lines.append(f"{label} ({len(values)}): {shown}{suffix}")
        else:
            lines.append(f"{label}: none")
    return "\n".join(lines) + "\n"


def _print_calibration_summary(summary, before_text, after_text, wrote):
    print(f"calibration: {summary['files']} timing file(s), {summary['measured']} per-arch scenario measurement(s), "
          f"{summary['excluded']} excluded failed/skipped observation(s)")
    print("architectures: " + ", ".join(summary["architectures"]))
    print(f"scenarios updated: {len(summary['scenarios'])}")
    if summary["pruned"]:
        print("pruned stale weights: " + ", ".join(summary["pruned"]))
    if wrote:
        print("weights written atomically")
        return
    print("dry run; weights not written")
    if before_text != after_text:
        print("".join(difflib.unified_diff(before_text.splitlines(True), after_text.splitlines(True),
                                           fromfile="before", tofile="after")), end="")
    else:
        print("no weight changes")


def build_parser():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inputs", nargs="+", help="timing JSON files or directories to calibrate from")
    mode.add_argument("--audit", action="store_true", help="audit the shard plan instead of calibrating")
    parser.add_argument("--weights", default=str(DEFAULT_WEIGHTS), help="scenario weight JSON file")
    parser.add_argument("--arch", default=None, help="architecture to audit, or fallback for legacy timing files")
    parser.add_argument("--aggregator", choices=("median", "trimmed-mean"), default="median")
    parser.add_argument("--prune-unknown", action="store_true", help="drop weights absent from the live scenario registry")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--write", action="store_true", help="atomically update the weights file")
    output.add_argument("--dry-run", action="store_true", help="print the calibration diff without writing (default)")
    parser.add_argument("--shards", type=int, default=10, help="number of shards to audit")
    parser.add_argument("--jobs", type=int, default=4, help="parallel scenario workers per shard")
    parser.add_argument("--capacities", default="", help="comma-separated relative shard capacities")
    parser.add_argument("--pin", action="append", default=[], help="pin NAME:SHARD before balancing")
    parser.add_argument("--max-skew", type=float, default=None, help="exit 1 when makespan skew exceeds RATIO")
    parser.add_argument("--fail-on-skew", type=float, default=None, help="exit 1 when makespan skew exceeds RATIO")
    parser.add_argument("--fail-on-missing", action="store_true", help="exit 1 when live scenarios lack weights")
    parser.add_argument("--fail-on-uncalibrated", action="store_true", help="exit 1 when live scenarios use only generic fallback weights")
    parser.add_argument("--json", action="store_true", help="print the audit report as deterministic JSON")
    return parser


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)
    if bool(args.inputs) == bool(args.audit):
        parser.error("choose exactly one mode: --inputs or --audit")
    try:
        if args.audit:
            if args.max_skew is not None:
                _positive_number(args.max_skew, "max-skew")
            if args.fail_on_skew is not None:
                _positive_number(args.fail_on_skew, "fail-on-skew")
            arch = args.arch or normalize_arch()
            report = audit(args.weights, arch, args.shards, args.jobs,
                           capacities_raw=args.capacities, pins_raw=args.pin,
                           max_skew=args.max_skew)
            if args.json:
                print(json.dumps(report, indent=1, sort_keys=True))
            else:
                print(human_audit(report), end="")
            violations = []
            if args.max_skew is not None and report["skew"]["ratio"] > args.max_skew:
                violations.append(f"skew {report['skew']['ratio']:.3f} exceeds max-skew {args.max_skew:.3f}")
            if args.fail_on_skew is not None and report["skew"]["ratio"] > args.fail_on_skew:
                violations.append(f"skew {report['skew']['ratio']:.3f} exceeds {args.fail_on_skew:.3f}")
            if args.fail_on_missing and report["weights"]["missing"]:
                violations.append(f"{len(report['weights']['missing'])} scenario(s) missing weights")
            if args.fail_on_uncalibrated and report["weights"]["uncalibrated"]:
                violations.append(f"{len(report['weights']['uncalibrated'])} scenario(s) lack an arch-specific profile")
            for violation in violations:
                print(f"gate failed: {violation}", file=sys.stderr)
            return 1 if violations else 0

        data, summary = calibrate(args.inputs, args.weights, arch_fallback=args.arch,
                                  aggregation=args.aggregator, prune_unknown=args.prune_unknown)
        before = Path(args.weights).read_text()
        after = serialize_weights(data)
        if args.write:
            atomic_write(args.weights, after)
        _print_calibration_summary(summary, before, after, wrote=args.write)
        return 0
    except (InputError, ValueError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
