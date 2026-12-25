#!/usr/bin/env python3
"""Reproducible TypeScript coverage scorecard.

Host mode freezes inputs, materializes pinned public revisions, installs locked
dependencies in isolated copies with lifecycle scripts disabled, and drives the
pinned ProofCI toolchain image. Image mode performs the measurement with the
production translator, Lean compiler, bridge and Node differential.

The accounting is deliberately not a funnel of mutually exclusive states: each
sampled function has independent cells for every stage. A function can be bridge
proved and Node compared; a skipped downstream stage does not erase an upstream
success.
"""

import argparse
import copy
import hashlib
import io
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import tarfile
import tempfile
import time
from collections import Counter
from pathlib import Path

YES, NO, SKIPPED, TIMEOUT, UNAVAILABLE, UNADOPTED = (
    "yes", "no", "skipped", "timeout", "unavailable", "unadopted")
STATES = (YES, NO, SKIPPED, TIMEOUT, UNAVAILABLE, UNADOPTED)
STAGES = ("attempted", "translated", "compiled", "bridge_proved", "node_compared", "protected_required")
NODE_CASE_KINDS = ("agree", "differ", "failed", "skipped")
NODE_EXCLUSION_CAUSES = {
    "failed": "model could not evaluate the case",
    "skipped": "Node outcome was unmodelled",
}
MEASUREMENT_SETTING_FIELDS = (
    "seed", "sample_size", "batch_size", "bridge_timeout", "bridge_budget",
    "bridge_jobs", "node_cases", "node_timeout", "host_timeout")
ROOT = Path(__file__).resolve().parent.parent.parent
DEFAULT_LOCK_PATH = ROOT / "typescript" / "survey" / "scorecard.lock.json"
DEFAULT_EVIDENCE_PATH = ROOT / "typescript" / "survey" / "evidence" / "typescript-scorecard.json"


def stable_json(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def lock_payload(lock):
    """Canonical lock payload: every frozen input and setting except the self-hash."""
    payload = copy.deepcopy(lock)
    payload.pop("lock_sha256", None)
    return payload


def lock_payload_sha256(lock):
    return sha256_bytes(stable_json(lock_payload(lock)).encode())


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_tree(root, skip_names=(".git", "node_modules")):
    """Hash relative paths and bytes below root without following any symlink."""
    root = Path(root)
    h = hashlib.sha256()

    def walk(directory):
        for entry in sorted(os.scandir(directory), key=lambda item: item.name):
            rel = (Path(entry.path).relative_to(root)).as_posix()
            if entry.name in skip_names or any(part in skip_names for part in Path(rel).parts):
                continue
            if entry.is_symlink():
                h.update(b"L\0" + rel.encode() + b"\0" + os.readlink(entry.path).encode() + b"\0")
            elif entry.is_dir(follow_symlinks=False):
                walk(Path(entry.path))
            elif entry.is_file(follow_symlinks=False):
                h.update(b"F\0" + rel.encode() + b"\0" + Path(entry.path).read_bytes() + b"\0")

    walk(root)
    return h.hexdigest()


def run_quiet(argv, cwd=None, timeout=120, input_bytes=None):
    return subprocess.run(argv, cwd=cwd, input=input_bytes, capture_output=True, timeout=timeout)


def require_command(argv, cwd=None, timeout=120, input_bytes=None):
    result = run_quiet(argv, cwd, timeout, input_bytes)
    if result.returncode != 0:
        raise RuntimeError(f"command failed ({' '.join(map(str, argv))}):\n{result.stderr.decode(errors='replace')[-2000:]}")
    return result.stdout


def cell(state, reason="", **extra):
    out = {"state": state}
    if reason:
        out["reason"] = reason
    out.update({k: v for k, v in extra.items() if v is not None})
    return out


def initial_row(target):
    return {"function": target, "stages": {
        "attempted": cell(YES),
        "translated": cell(UNAVAILABLE, "measurement did not reach translation"),
        "compiled": cell(SKIPPED, "translation did not succeed"),
        "bridge_proved": cell(SKIPPED, "compilation did not succeed"),
        "node_compared": cell(SKIPPED, "compilation did not succeed"),
        "protected_required": cell(SKIPPED, "protection evidence was not measured"),
    }}


def failure_state(reason):
    text = str(reason or "").lower()
    if any(phrase in text for phrase in ("did not finish", "timed out", "timeout", "time budget", "deadline")):
        return TIMEOUT
    return UNAVAILABLE


def bridge_state(status, reason=""):
    if status == "proved":
        return cell(YES)
    reason = reason or ""
    text = reason.lower()
    if "assumed outside call" in text:
        return cell(SKIPPED, reason)
    state = failure_state(reason)
    if state == TIMEOUT:
        return cell(TIMEOUT, reason)
    if any(phrase in text for phrase in (
            "not installed", "could not be run", "generator failed", "gave no result",
            "out of memory", "no cpu lane", "did not start")):
        return cell(UNAVAILABLE, reason)
    return cell(NO, reason)


def node_case_counts(cases):
    """Return the pinned per-function case counts, or None for malformed harness data."""
    if not isinstance(cases, dict) or set(cases) != set(NODE_CASE_KINDS):
        return None
    values = {kind: cases[kind] for kind in NODE_CASE_KINDS}
    if any(isinstance(value, bool) or not isinstance(value, int) or value < 0
           for value in values.values()):
        return None
    return values


def node_stage(target, detail, infra=None, harness_error=None):
    if harness_error:
        result = cell(failure_state(harness_error), harness_error)
        result["infrastructure"] = True
        return result
    if infra:
        result = cell(failure_state(infra), infra)
        result["infrastructure"] = True
        return result
    cases = (detail or {}).get("cases") or {}
    skipped = (detail or {}).get("skipped") or {}
    differing = set((detail or {}).get("differ") or [])
    if target not in cases:
        return cell(UNAVAILABLE, "the Node comparison returned no per-function accounting")
    own = cases.get(target)
    counts = node_case_counts(own)
    if counts is None:
        return cell(UNAVAILABLE, "the Node comparison returned invalid per-function accounting", cases=own)
    if counts["differ"]:
        if target in differing:
            return cell(NO, "the Node comparison ran and found a disagreement", cases=own)
        return cell(UNAVAILABLE, "the Node comparison's per-function disagreement accounting is inconsistent", cases=own)
    if target in differing:
        return cell(UNAVAILABLE, "the Node comparison's per-function disagreement accounting is inconsistent", cases=own)
    if counts["agree"]:
        return cell(YES, cases=own)
    if target in skipped:
        return cell(SKIPPED, skipped[target], cases=own)
    if counts["failed"] or counts["skipped"]:
        return cell(SKIPPED, "every generated input left the model or was skipped", cases=own)
    return cell(UNAVAILABLE, "the Node comparison counted no inputs and gave no skip reason", cases=own)


@contextmanager
def temporary_scratch(work_dir, label):
    root = Path(work_dir)
    root.mkdir(parents=True, exist_ok=True)
    scratch = Path(tempfile.mkdtemp(prefix=f".proofci-scorecard-{label}-", dir=root))
    try:
        yield scratch
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def normalize_reason(text, limit=180):
    """Group a refusal without hiding its construct: first line, locations and numbers folded."""
    if not text:
        return "unspecified"
    first = str(text).splitlines()[0]
    first = re.sub(r"^[^:]*\.ts:\d+:\d+:?\s*", "", first)
    first = re.sub(r"`[^`]*`", "`_`", first)
    first = re.sub(r"\b\d+\b", "N", first)
    return first[:limit]


def stage_counts(rows, stage):
    counts = Counter(row["stages"][stage]["state"] for row in rows)
    return {state: counts.get(state, 0) for state in STATES}


def node_infrastructure_reasons(batches):
    return {batch.get("node_infra") for batch in batches or []
            if isinstance(batch.get("node_infra"), str) and batch.get("node_infra")}


def node_cell_is_infrastructure(node, batch_reasons):
    if node.get("infrastructure") is True:
        return True
    return (node.get("state") in (TIMEOUT, UNAVAILABLE)
            and node.get("reason") in batch_reasons)


def node_input_accounting(rows, batches=None):
    """Sum pinned per-input counts without treating exclusions as parity outcomes."""
    batch_reasons = node_infrastructure_reasons(batches)
    totals = {kind: 0 for kind in NODE_CASE_KINDS}
    rows_with_counts = rows_without_counts = rows_with_invalid_counts = 0
    infrastructure_functions = []
    per_function = []
    for row in rows:
        node = (row.get("stages") or {}).get("node_compared") or {}
        infrastructure = node_cell_is_infrastructure(node, batch_reasons)
        if infrastructure:
            infrastructure_functions.append(row.get("function"))
        if "cases" not in node:
            rows_without_counts += 1
            continue
        counts = node_case_counts(node.get("cases"))
        if counts is None:
            rows_with_invalid_counts += 1
            continue
        rows_with_counts += 1
        for kind in NODE_CASE_KINDS:
            totals[kind] += counts[kind]
        generated = sum(counts.values())
        measured = counts["agree"] + counts["differ"]
        excluded = counts["failed"] + counts["skipped"]
        if excluded:
            item = {"function": row.get("function"), "state": node.get("state"),
                    "generated": generated, "measured": measured, "excluded": excluded,
                    "failed": counts["failed"], "skipped": counts["skipped"],
                    "wholly_excluded": measured == 0}
            if infrastructure:
                item["infrastructure"] = True
            per_function.append(item)
    total = sum(totals.values())
    measured = totals["agree"] + totals["differ"]
    return {
        "totals": {**totals, "total": total},
        "measured_coverage": {
            "measured": measured,
            "counted_inputs": total,
            "fraction": measured / total if total else None,
            "rows_with_counts": rows_with_counts,
            "rows_without_counts": rows_without_counts,
            "rows_with_invalid_counts": rows_with_invalid_counts,
        },
        "exclusions": {
            "total": totals["failed"] + totals["skipped"],
            "by_cause": [
                {"kind": kind, "cause": NODE_EXCLUSION_CAUSES[kind], "count": totals[kind]}
                for kind in ("failed", "skipped")
            ],
            "per_function": per_function,
        },
        "infrastructure": {"rows": len(infrastructure_functions), "functions": infrastructure_functions},
    }


def score_rows(rows, batches=None):
    denominator = len(rows)
    stages = {}
    for stage in STAGES:
        counts = stage_counts(rows, stage)
        item = {"yes": counts[YES], "denominator": denominator, "states": counts,
                "fraction": counts[YES] / denominator if denominator else None}
        if stage == "node_compared":
            compared_rows = counts[YES] + counts[NO]
            matched = differed = 0
            for row in rows:
                if row["stages"][stage].get("state") not in (YES, NO):
                    continue
                cases = node_case_counts((row["stages"][stage] or {}).get("cases"))
                if cases is None:
                    continue
                matched += cases["agree"]
                differed += cases["differ"]
            parity_total = matched + differed
            item["comparison_coverage"] = {
                "rows": compared_rows, "denominator": denominator,
                "fraction": compared_rows / denominator if denominator else None}
            item["comparison_parity"] = {
                "matched": matched, "differed": differed, "denominator": parity_total,
                "fraction": matched / parity_total if parity_total else None}
            item["input_accounting"] = node_input_accounting(rows, batches)
        stages[stage] = item
    refusal = Counter()
    for row in rows:
        translated = row["stages"]["translated"]
        if translated["state"] == NO:
            refusal[normalize_reason(translated.get("reason", ""))] += 1
    return {"denominator": denominator, "stages": stages,
            "refusal_reasons": [{"reason": reason, "count": count} for reason, count in refusal.most_common()]}


def latency_summary(values):
    values = sorted(float(v) for v in values if v is not None)
    if not values:
        return {"n": 0, "median": None, "p90": None, "max": None}
    index = min(len(values) - 1, int(0.9 * (len(values) - 1) + 0.999999))
    return {"n": len(values), "median": round(statistics.median(values), 3),
            "p90": round(values[index], 3), "max": round(values[-1], 3)}


def wilson_interval(yes, n):
    if not n:
        return None
    z = 1.959963984540054
    p = yes / n
    den = 1 + z * z / n
    centre = (p + z * z / (2 * n)) / den
    radius = z * ((p * (1 - p) / n + z * z / (4 * n * n)) ** 0.5) / den
    return {"low": round(max(0, centre - radius), 4), "high": round(min(1, centre + radius), 4), "confidence": 0.95}


def select_sample(targets, size, seed):
    keyed = sorted(targets, key=lambda target: sha256_bytes(f"{seed}\0{target}".encode()) + "\0" + target)
    return sorted(keyed[:min(size, len(keyed))])


def chunks(items, size):
    return [items[at:at + size] for at in range(0, len(items), size)]


def inventory(node_script, package_root, exclude):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as handle:
        json.dump({"root": str(package_root), "exclude": exclude}, handle)
        config = handle.name
    try:
        output = require_command(["node", str(node_script), config], timeout=120)
        return json.loads(output)
    finally:
        Path(config).unlink(missing_ok=True)


# ---------------------------------------------------------------- image modes

def image_install(spec):
    """Install dependencies inside the pinned image. Kept for npm/pnpm/yarn parity;
    the host runner currently uses its own isolated npm/bun installers so Bun
    workspaces can be measured too."""
    from proofci import typescript
    modules = typescript.install(Path(spec["checkout"]), spec["package"], Path(spec["vendor"]), Path(spec["work"]))
    return {"modules": modules or []}


def extraction_failure_rows(rows, batch, state, reason):
    for target in batch:
        row = rows[target]
        row["stages"]["translated"] = cell(state, reason)
        for stage in ("compiled", "bridge_proved", "node_compared"):
            row["stages"][stage] = cell(SKIPPED, "translation did not succeed")


def measure_in_image(spec):
    from proofci import bridge, lean, typescript
    from proofci.extract import InfrastructureFailure, Unsupported

    checkout = Path(spec["checkout"])
    package = spec.get("package") or "."
    work = Path(spec["work"])
    vendor = Path(spec["vendor"]) if spec.get("vendor") else None
    targets = sorted(spec["targets"])
    rows = {target: initial_row(target) for target in targets}
    batches_out = []
    batch_size = int(spec.get("batch_size") or 8)
    bridge_timeout = int(spec.get("bridge_timeout") or 120)
    bridge_budget = int(spec.get("bridge_budget") or 900)
    node_timeout = int(spec.get("node_timeout") or 300)

    for batch_number, batch in enumerate(chunks(targets, batch_size), 1):
        batch_work = work / f"batch-{batch_number}"
        extract_work = batch_work / "extract"
        extract_work.mkdir(parents=True, exist_ok=True)
        batch_record = {"batch": batch_number, "targets": batch}
        started = time.monotonic()
        try:
            extraction = typescript.extract(checkout, package, extract_work, batch, vendor_dir=vendor)
        except InfrastructureFailure as error:
            extraction_failure_rows(rows, batch, failure_state(str(error)), str(error))
            batch_record["translation"] = {"state": failure_state(str(error)), "reason": str(error),
                                           "seconds": round(time.monotonic() - started, 3)}
            batches_out.append(batch_record)
            continue
        except Unsupported as error:
            # A batch can die on a type or file only one target reaches. That must not
            # contaminate its neighbours: retry singly so every named function gets its
            # own verdict. A singleton failure is the function's own refusal.
            if len(batch) > 1:
                batch_record["translation"] = {"state": "split", "reason": str(error),
                                               "seconds": round(time.monotonic() - started, 3)}
                batches_out.append(batch_record)
                for target in batch:
                    safe = sha256_bytes(target.encode())[:12]
                    child_spec = dict(spec, targets=[target], work=str(batch_work / f"single-{safe}"))
                    child = measure_in_image(child_spec)
                    rows[target] = child["rows"][0]
                    for child_batch in child["batches"]:
                        child_batch["split_from_batch"] = batch_number
                        batches_out.append(child_batch)
                continue
            extraction_failure_rows(rows, batch, NO, str(error))
            batch_record["translation"] = {"state": NO, "reason": str(error),
                                           "seconds": round(time.monotonic() - started, 3)}
            batches_out.append(batch_record)
            continue
        except Exception as error:
            extraction_failure_rows(rows, batch, UNAVAILABLE, f"scorecard measurement failed: {error}")
            batch_record["translation"] = {"state": UNAVAILABLE, "reason": str(error),
                                           "seconds": round(time.monotonic() - started, 3)}
            batches_out.append(batch_record)
            continue

        batch_record["translation_seconds"] = round(time.monotonic() - started, 3)
        failures = dict(extraction.failures)
        for target in batch:
            if target in failures:
                reason, hint = typescript.split_hint(failures[target])
                rows[target]["stages"]["translated"] = cell(NO, reason, hint=hint)
            else:
                rows[target]["stages"]["translated"] = cell(YES)
        live = [target for target in batch if target not in failures]
        if not live:
            batches_out.append(batch_record)
            continue

        policy = batch_work / "empty-policy"
        policy.mkdir(parents=True, exist_ok=True)
        (policy / "Contract.lean").write_text("")
        (policy / "Proofs.lean").write_text("")
        compile_harness_error = None
        try:
            ws = lean.assemble(batch_work / "lean", extraction.lean_file, extraction.module, policy, policy)
            started_compile = time.monotonic()
            problem = lean.build_translation(ws)
            compile_seconds = round(time.monotonic() - started_compile, 3)
        except Exception as error:
            ws, problem, compile_seconds = None, None, None
            compile_harness_error = f"scorecard compile harness failed: {error}"
        batch_record["compile_seconds"] = compile_seconds
        batch_record["compile_problem"] = problem or compile_harness_error
        if compile_harness_error is not None:
            for target in live:
                rows[target]["stages"]["compiled"] = cell(UNAVAILABLE, compile_harness_error)
                for stage in ("bridge_proved", "node_compared"):
                    rows[target]["stages"][stage] = cell(SKIPPED, "compilation did not succeed")
            batches_out.append(batch_record)
            continue
        compiled = problem is None
        if not compiled and len(live) > 1:
            batch_record["compile"] = {"state": "split", "reason": problem}
            batches_out.append(batch_record)
            middle = (len(live) + 1) // 2
            for part_number, part in enumerate((live[:middle], live[middle:]), 1):
                safe = sha256_bytes(stable_json(part).encode())[:12]
                child_spec = dict(spec, targets=part,
                                  work=str(batch_work / f"compile-split-{part_number}-{safe}"))
                child = measure_in_image(child_spec)
                for child_row in child["rows"]:
                    rows[child_row["function"]] = child_row
                for child_batch in child["batches"]:
                    child_batch["split_from_batch"] = batch_number
                    child_batch["split_reason"] = "compile"
                    batches_out.append(child_batch)
            continue
        for target in live:
            rows[target]["stages"]["compiled"] = cell(YES, seconds=compile_seconds) if compiled else cell(NO, problem or "translation did not compile")
        if not compiled:
            for target in live:
                for stage in ("bridge_proved", "node_compared"):
                    rows[target]["stages"][stage] = cell(SKIPPED, "compilation did not succeed")
            batches_out.append(batch_record)
            continue

        started_bridge = time.monotonic()
        try:
            bridge_results = bridge.run(extraction, batch_work, live,
                                        timeout=bridge_timeout, budget=bridge_budget,
                                        jobs=int(spec.get("bridge_jobs") or 4))
            bridge_error = None
        except Exception as error:
            bridge_results, bridge_error = {}, str(error)
        batch_record["bridge_seconds"] = round(time.monotonic() - started_bridge, 3)
        for target in live:
            if bridge_error is not None:
                rows[target]["stages"]["bridge_proved"] = cell(UNAVAILABLE, bridge_error)
                continue
            status = bridge_results.get(target)
            if status is None:
                rows[target]["stages"]["bridge_proved"] = cell(UNAVAILABLE, "the bridge runner returned no status")
                continue
            bridge_cell = bridge_state(status.status, status.reason or "")
            if status.seconds is not None:
                bridge_cell["seconds"] = status.seconds
            rows[target]["stages"]["bridge_proved"] = bridge_cell
            rows[target]["bridge_status"] = status.status

        detail = {}
        started_node = time.monotonic()
        try:
            disagreements, notes, infra = typescript.differential(
                checkout, package, batch_work, ws, extraction,
                cases=spec.get("node_cases"), timeout=node_timeout, detail=detail)
            node_error = None
        except Exception as error:
            disagreements, notes, infra, node_error = [], [], "scorecard Node harness failed", str(error)
        batch_record["node_seconds"] = round(time.monotonic() - started_node, 3)
        batch_record["node_notes"] = notes
        batch_record["node_infra"] = infra
        batch_record["node_differ"] = sorted(disagreements)
        cases = detail.get("cases", {})
        skipped = detail.get("skipped", {})
        differing = set(detail.get("differ", []))
        for target in live:
            rows[target]["stages"]["node_compared"] = node_stage(
                target, {"differ": differing, "skipped": skipped, "cases": cases},
                infra=infra, harness_error=node_error)
        batches_out.append(batch_record)

    return {"rows": [rows[target] for target in targets], "batches": batches_out}


# ---------------------------------------------------------------- host runner

def atomic_write_text(path, text):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, temporary = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    try:
        with os.fdopen(fd, "w") as handle:
            handle.write(text)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(temporary, path)
    except Exception:
        Path(temporary).unlink(missing_ok=True)
        raise


def reproduction_commands():
    return ("python3 typescript/survey/scorecard.py run --lock typescript/survey/scorecard.lock.json "
            "--work-dir .scratch/scorecard-run --out-dir typescript/survey/evidence --repo-root . --skip-protection\n"
            "python3 typescript/survey/scorecard.py protect --lock typescript/survey/scorecard.lock.json "
            "--evidence typescript/survey/evidence/typescript-scorecard.json --work-dir .scratch/scorecard-protection --repo-root .\n"
            "python3 typescript/survey/scorecard.py check --lock typescript/survey/scorecard.lock.json "
            "--evidence typescript/survey/evidence/typescript-scorecard.json")


def copy_source(src, dest):
    def ignore(directory, names):
        return {name for name in names if name in {".git", "node_modules"}}

    if dest.exists():
        shutil.rmtree(dest)
    shutil.copytree(src, dest, symlinks=True, ignore=ignore)
    return dest


def git_cache_ready(clone):
    return subprocess.run(["git", "-C", str(clone), "rev-parse", "--git-dir"],
                          capture_output=True).returncode == 0


def materialize_git(source, cache, dest):
    url, revision = source["url"], source["revision"]
    cache.mkdir(parents=True, exist_ok=True)
    name = re.sub(r"[^A-Za-z0-9_.-]", "-", source["id"])
    clone = cache / name
    if not git_cache_ready(clone):
        temp = Path(tempfile.mkdtemp(prefix=f"{name}.tmp-", dir=cache))
        try:
            require_command(["git", "clone", "--quiet", "--bare", "--filter=blob:none", url, str(temp)], timeout=300)
            if git_cache_ready(clone):
                shutil.rmtree(temp)
            else:
                try:
                    os.replace(temp, clone)
                except OSError:
                    if not git_cache_ready(clone):
                        raise
                    shutil.rmtree(temp)
        except Exception:
            shutil.rmtree(temp, ignore_errors=True)
            raise
    if subprocess.run(["git", "-C", str(clone), "cat-file", "-e", f"{revision}^{{commit}}"], capture_output=True).returncode:
        require_command(["git", "-C", str(clone), "fetch", "--quiet", "--depth", "1", "origin", revision], timeout=300)
    pinned = require_command(["git", "-C", str(clone), "rev-parse", f"{revision}^{{commit}}"], timeout=30).decode().strip()
    if pinned != revision:
        raise RuntimeError(f"{source['id']} resolved to {pinned}, not the frozen {revision}")
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    archive = require_command(["git", "-C", str(clone), "archive", "--format=tar", revision], timeout=120)
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as tar:
        tar.extractall(dest, filter="data")
    return dest


def materialize_example(repo_root, revision, subtree, dest):
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    archive = require_command(["git", "-C", str(repo_root), "archive", "--format=tar", f"{revision}:{subtree}"], timeout=60)
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as tar:
        tar.extractall(dest, filter="data")
    return dest


def npm_lockfile_safe(path):
    text = Path(path).read_text(errors="replace")
    data = json.loads(text)
    bad = []
    for key, entry in (data.get("packages") or {}).items():
        if not isinstance(entry, dict):
            continue
        resolved = entry.get("resolved")
        if isinstance(resolved, str) and resolved.startswith(("http://", "https://")) \
                and not resolved.startswith("https://registry.npmjs.org/"):
            bad.append(resolved)
    if bad:
        raise RuntimeError("npm lockfile names a non-public-registry tarball: " + ", ".join(bad[:3]))


def bun_lockfile_safe(path):
    text = Path(path).read_text(errors="replace")
    forbidden = [token for token in ("git+", "github:", "file:", "link:", "http://", "https://") if token in text]
    if forbidden:
        raise RuntimeError("bun.lock names a non-registry or non-default-registry dependency: " + ", ".join(forbidden))


def move_module_dirs(install_dir, vendor):
    modules = []
    for found in sorted(install_dir.rglob("node_modules")):
        # Do not treat nested dependency-owned node_modules as install roots; npm's
        # layout still works through the outer directory. Moving everything would
        # break those nested symlinks and multiply the artifact size.
        parts = found.relative_to(install_dir).parts
        if "node_modules" in parts[:-1]:
            continue
        relative = found.parent.relative_to(install_dir)
        destination = vendor / "modules" / relative / "node_modules"
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists():
            shutil.rmtree(destination)
        shutil.move(str(found), str(destination))
        modules.append(relative.as_posix())
    return modules


def install_locked(source_dir, lock, install_dir, vendor):
    manager = lock.get("manager")
    lockfile = lock.get("path")
    if not lockfile:
        return {"state": "not-needed", "reason": "the workload declares no runtime dependency lockfile"}
    if manager not in ("npm", "bun"):
        return {"state": "unsupported", "reason": f"{manager} lockfiles are not installed by this scorecard"}
    lock_path = source_dir / lockfile
    if not lock_path.is_file():
        return {"state": "unavailable", "reason": f"frozen lockfile {lockfile} is missing"}
    (npm_lockfile_safe if manager == "npm" else bun_lockfile_safe)(lock_path)
    if (vendor / "dependencies.json").is_file():
        try:
            existing = json.loads((vendor / "dependencies.json").read_text())
            if existing.get("lockfile_sha256") == sha256_file(lock_path) and existing.get("state") == "installed":
                return existing | {"state": "installed", "reused": True}
        except json.JSONDecodeError:
            pass
    copy_source(source_dir, install_dir)
    cwd = install_dir / str(Path(lockfile).parent)
    env = {"CI": "1", "npm_config_update_notifier": "false", "COREPACK_ENABLE_STRICT": "0",
           "PATH": os.environ.get("PATH", ""), "HOME": os.environ.get("HOME", "")}
    if manager == "npm":
        command = ["npm", "ci", "--ignore-scripts", "--no-audit", "--no-fund", "--registry", "https://registry.npmjs.org/"]
    else:
        command = ["bun", "install", "--frozen-lockfile", "--ignore-scripts"]
    started = time.monotonic()
    done = subprocess.run(command, cwd=cwd, env=env, capture_output=True, timeout=1800)
    seconds = round(time.monotonic() - started, 3)
    log = (done.stdout + done.stderr).decode(errors="replace")
    if done.returncode != 0:
        return {"state": "failed", "reason": "locked install failed", "log_tail": log[-2000:], "seconds": seconds}
    if vendor.exists():
        shutil.rmtree(vendor)
    vendor.mkdir(parents=True)
    modules = move_module_dirs(install_dir, vendor)
    installer = require_command([manager, "--version"], timeout=30).decode().strip()
    record = {"state": "installed", "manager": manager, "installer_version": installer,
              "scripts": "disabled", "lockfile": lockfile, "lockfile_sha256": sha256_file(lock_path),
              "modules": modules, "seconds": seconds, "isolation": "private copied checkout; no lifecycle scripts"}
    (vendor / "dependencies.json").write_text(json.dumps(record, indent=2))
    return record


def container_limits():
    """Optional resource caps for the measurement container, from
    PROOFCI_SCORECARD_LIMITS (`memory=3g,cpus=2`). Only memory and CPU caps are
    accepted, so the isolation flags below can't be loosened from outside."""
    text = os.environ.get("PROOFCI_SCORECARD_LIMITS", "").strip()
    limits = {}
    for part in filter(None, (item.strip() for item in text.split(","))):
        key, _, value = part.partition("=")
        if key not in ("memory", "cpus") or not re.fullmatch(r"[0-9]+(\.[0-9]+)?[kmg]?", value):
            raise ValueError(f"PROOFCI_SCORECARD_LIMITS accepts memory=<n>[kmg] and cpus=<n>, not {part!r}")
        limits[key] = value
    return limits


def docker_base(image, mounts, network):
    command = ["docker", "run", "--rm", "--user", f"{os.getuid()}:{os.getgid()}",
               "--cap-drop", "ALL", "--security-opt", "no-new-privileges", "--read-only",
               "--tmpfs", "/tmp:exec,mode=1777",
               "--security-opt", f"seccomp={ROOT / 'action' / 'seccomp.json'}",
               "--security-opt", "apparmor=unconfined", "--security-opt", "systempaths=unconfined"]
    if network is not None:
        command += ["--network", network]
    limits = container_limits()
    if "memory" in limits:
        command += ["--memory", limits["memory"], "--memory-swap", limits["memory"]]
    if "cpus" in limits:
        command += ["--cpus", limits["cpus"]]
    for host, guest, mode in mounts:
        command += ["-v", f"{host}:{guest}:{mode}"]
    return command + ["--entrypoint", "python3", image]


def measure_in_container(script, image, checkout, package, vendor, work, targets, options):
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)
    os.chmod(work, 0o777)
    spec = {"checkout": "/workload", "package": package, "vendor": "/vendor" if vendor else None,
            "work": "/work", "targets": targets, **options}
    spec_path = work / "spec.json"
    spec_path.write_text(json.dumps(spec))
    mounts = [(script, "/scorecard.py", "ro"), (checkout, "/workload", "ro"),
              (work, "/work", "rw"), (spec_path, "/spec.json", "ro")]
    if vendor:
        mounts.insert(2, (vendor, "/vendor", "ro"))
    command = docker_base(image, mounts, "none") + ["/scorecard.py", "image-measure", "--spec", "/spec.json"]
    started = time.monotonic()
    done = subprocess.run(command, capture_output=True, timeout=options.get("host_timeout", 7200))
    wall = round(time.monotonic() - started, 3)
    result_path = work / "measurement.json"
    if not result_path.is_file():
        raise RuntimeError("toolchain measurement produced no result: " + done.stderr.decode(errors="replace")[-2000:]
                           + done.stdout.decode(errors="replace")[-1000:])
    result = json.loads(result_path.read_text())
    result["container"] = {"exit_code": done.returncode, "wall_seconds": wall,
                           "stderr_tail": done.stderr.decode(errors="replace")[-2000:]}
    if container_limits():
        result["container"]["limits"] = container_limits()
    return result


def freeze_workload(workload, config, repo_root, cache, temp):
    """Freeze one workload's immutable source, inventory and sample before classification."""
    node_script = ROOT / "typescript" / "survey" / "inventory.mjs"
    item = dict(workload)
    source = dict(item["source"])
    source["id"] = item["id"]
    if source["type"] == "git":
        materialize_git(source, cache, temp / item["id"])
        source_root = temp / item["id"]
    elif source["type"] == "proofci-example":
        materialize_example(repo_root, source["revision"], source["path"], temp / item["id"])
        source_root = temp / item["id"]
    else:
        raise ValueError(source["type"])
    package_root = source_root / source.get("package", ".")
    inv = inventory(node_script, package_root, source.get("exclude", []))
    sample = select_sample(inv["targets"], int(item.get("sample_size") or config["sample_size"]), config["seed"] + "\0" + item["id"])
    lock = dict(item.get("lockfile") or {})
    if lock.get("path") and (source_root / lock["path"]).is_file():
        lock["sha256"] = sha256_file(source_root / lock["path"])
    item["inventory"] = {"denominator": inv["denominator"], "sha256": inv["sha256"], "files": len(inv["files"])}
    item["package_tree_sha256"] = sha256_tree(package_root)
    item["selection_seed"] = config["seed"] + "\0" + item["id"]
    item["sample"] = sample
    item["sample_coverage"] = len(sample) / inv["denominator"] if inv["denominator"] else None
    item["lockfile"] = lock
    return item


def freeze_workloads(workloads, config, repo_root):
    cache = repo_root / ".scratch" / "scorecard-repos"
    temp = Path(tempfile.mkdtemp(prefix="proofci-scorecard-freeze-"))
    try:
        return [freeze_workload(workload, config, repo_root, cache, temp) for workload in workloads]
    finally:
        shutil.rmtree(temp, ignore_errors=True)


def freeze(config_path, lock_path, repo_root):
    config = json.loads(Path(config_path).read_text())
    frozen = dict(config)
    frozen["version"] = 1
    frozen["created_at"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    frozen["workloads"] = freeze_workloads(config["workloads"], config, repo_root)
    frozen["lock_sha256"] = lock_payload_sha256(frozen)
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    atomic_write_text(lock_path, json.dumps(frozen, indent=2) + "\n")
    return frozen


def validate_drift(workload, source_root, package_root, node_script):
    checks = []
    def add(name, passed, detail):
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    inv = inventory(node_script, package_root, workload["source"].get("exclude", []))
    frozen_inv = workload["inventory"]
    add("inventory denominator unchanged", inv["denominator"] == frozen_inv["denominator"],
        f"frozen {frozen_inv['denominator']}, now {inv['denominator']}")
    add("inventory hash unchanged", inv["sha256"] == frozen_inv["sha256"], inv["sha256"])
    sample = select_sample(inv["targets"], len(workload["sample"]), workload["selection_seed"])
    add("sample selection unchanged", sample == sorted(workload["sample"]),
        f"{len(sample)} deterministic targets")
    tree_hash = sha256_tree(package_root)
    add("package tree hash unchanged", tree_hash == workload["package_tree_sha256"], tree_hash)
    lock = workload.get("lockfile") or {}
    if lock.get("sha256"):
        path = source_root / lock["path"]
        actual = sha256_file(path) if path.is_file() else "missing"
        add("dependency lockfile unchanged", actual == lock["sha256"], actual)
    if workload.get("kind") == "upstream":
        manifests = []
        for current, directories, files in os.walk(source_root, followlinks=False):
            directories[:] = sorted(name for name in directories
                                    if name not in (".git", "node_modules")
                                    and not (Path(current) / name).is_symlink())
            manifests += [(Path(current) / name).relative_to(source_root).as_posix()
                          for name in sorted(files) if name in ("proofci.yaml", "proofci.yml")]
        add("upstream has no adoption manifest", not manifests,
            "proofci manifest absent" if not manifests else "found " + ", ".join(manifests[:3]))
    return checks


def protect_with_existing_example(repo_root, example_source, image, work):
    """Run the example's own manifest in a temporary local git checkout.

    The temp checkout is only a harness for `proofci local`; it is not a fork and
    no upstream repository is modified. The measured verifier is the pinned image.
    """
    if work.exists():
        shutil.rmtree(work)
    copy_source(example_source, work)
    require_command(["git", "init", "-q"], cwd=work)
    require_command(["git", "add", "-A"], cwd=work)
    require_command(["git", "-c", "user.name=ProofCI scorecard", "-c", "user.email=scorecard@example.invalid",
                     "commit", "-q", "-m", "frozen scorecard fixture"], cwd=work)
    started = time.monotonic()
    try:
        done = subprocess.run([sys.executable, "-m", "proofci", "local", "--repo", str(work), "--base", "HEAD",
                               "--policy", "base", "--image", image], cwd=repo_root,
                              capture_output=True, text=True, timeout=3600)
    except subprocess.TimeoutExpired as error:
        return {"seconds": round(time.monotonic() - started, 3), "exit_code": None, "timeout": True,
                "error": "proofci local did not finish in 3600 seconds",
                "stdout_tail": (error.stdout or "")[-1000:] if isinstance(error.stdout, str) else "",
                "stderr_tail": (error.stderr or "")[-2000:] if isinstance(error.stderr, str) else "",
                "report": {}}
    seconds = round(time.monotonic() - started, 3)
    try:
        report = json.loads(done.stdout)
    except json.JSONDecodeError:
        report = {"error": "proofci local did not print JSON", "stdout_tail": done.stdout[-1000:],
                  "stderr_tail": done.stderr[-2000:], "exit_code": done.returncode}
    return {"seconds": seconds, "exit_code": done.returncode, "report": report,
            "stderr_tail": done.stderr[-2000:]}


def apply_protection(rows, protection, kind):
    if kind == "upstream":
        for row in rows:
            row["stages"]["protected_required"] = cell(UNADOPTED, "the pinned upstream revision has no proofci.yaml")
        return {"state": "unadopted", "reason": "no ProofCI adoption exists upstream"}
    if protection is None:
        for row in rows:
            row["stages"]["protected_required"] = cell(SKIPPED, "protection evidence was not measured")
        return {"state": "skipped", "reason": "protection evidence was not measured"}
    if protection.get("timeout"):
        reason = protection.get("error") or "the protection measurement timed out"
        for row in rows:
            row["stages"]["protected_required"] = cell(TIMEOUT, reason)
        return {"state": "timeout", "reason": reason, "exit_code": protection.get("exit_code"),
                "seconds": protection.get("seconds")}
    report = protection.get("report") or {}
    if report.get("error"):
        reason = report["error"]
        for row in rows:
            row["stages"]["protected_required"] = cell(UNAVAILABLE, reason)
        return {"state": "unavailable", "reason": reason, "exit_code": protection.get("exit_code"),
                "seconds": protection.get("seconds")}
    guarantees = report.get("guarantees")
    if not isinstance(guarantees, list):
        reason = "the protection report has no guarantees list"
        for row in rows:
            row["stages"]["protected_required"] = cell(UNAVAILABLE, reason)
        return {"state": "unavailable", "reason": reason, "exit_code": protection.get("exit_code"),
                "seconds": protection.get("seconds")}
    by_function = {}
    for guarantee in guarantees:
        if not isinstance(guarantee, dict):
            continue
        function = guarantee.get("function")
        if function and guarantee.get("required", True):
            by_function.setdefault(function, []).append(guarantee)
    for row in rows:
        function = row["function"]
        entries = by_function.get(function, [])
        if not entries:
            state, reason = NO, "no existing required guarantee names this function"
        elif any(str(entry.get("status", "")).lower() == "verified" for entry in entries):
            state, reason = YES, "an existing required guarantee verified in this run"
        else:
            infrastructure = [entry for entry in entries if entry.get("infrastructure")]
            if infrastructure:
                reason = infrastructure[0].get("reason") or "the protection measurement hit an infrastructure failure"
                state = failure_state(reason)
            elif any(failure_state(entry.get("reason", "")) == TIMEOUT for entry in entries):
                entry = next(entry for entry in entries if failure_state(entry.get("reason", "")) == TIMEOUT)
                state, reason = TIMEOUT, entry.get("reason") or "the protection measurement timed out"
            else:
                state, reason = NO, "an existing required guarantee did not verify in this run"
        row["stages"]["protected_required"] = cell(state, reason)
    return {"state": "measured", "passed": report.get("passed"), "exit_code": protection.get("exit_code"),
            "seconds": protection.get("seconds")}


def batch_values(batches, key):
    values = []
    for batch in batches:
        value = batch.get(key)
        if value is None and key == "translation_seconds" and isinstance(batch.get("translation"), dict):
            value = batch["translation"].get("seconds")
        if value is not None:
            values.append(value)
    return values


def percentile_stage_rows(rows, batches=None):
    batches = batches or []
    bridge_values = [row["stages"]["bridge_proved"].get("seconds") for row in rows]
    return {"bridge_proved_per_function": latency_summary(bridge_values),
            "translation_batch_wall": latency_summary(batch_values(batches, "translation_seconds")),
            "compile_batch_wall": latency_summary(batch_values(batches, "compile_seconds")),
            "bridge_batch_wall": latency_summary(batch_values(batches, "bridge_seconds")),
            "node_batch_wall": latency_summary(batch_values(batches, "node_seconds"))}


def summarize_latency(workload_results):
    bridge_values = []
    for result in workload_results:
        bridge_values += [row["stages"]["bridge_proved"].get("seconds") for row in result["rows"]]
    return {"bridge_proved_per_function": latency_summary(bridge_values)}


def markdown_cell(text):
    return str(text).replace("\n", " ").replace("|", "\\|")


def normalized_stage_reason(stage_cell):
    return normalize_reason(stage_cell.get("reason", ""))


def reason_counter_entries(counter):
    return [{"state": state, "reason": reason, "count": count}
            for (state, reason), count in counter.most_common()]


def first_blockers(rows):
    """First causal blocker before the independent downstream bridge/Node stages."""
    counts = Counter()
    for row in rows:
        translated = row["stages"]["translated"]
        compiled = row["stages"]["compiled"]
        if translated.get("state") != YES:
            counts[(translated.get("state"), normalized_stage_reason(translated))] += 1
        elif compiled.get("state") != YES:
            counts[(compiled.get("state"), normalized_stage_reason(compiled))] += 1
    return reason_counter_entries(counts)


def downstream_blockers(rows, stage):
    """Bridge or Node blockers measured after a successful translation and compile."""
    counts = Counter()
    for row in rows:
        if row["stages"]["compiled"].get("state") != YES:
            continue
        value = row["stages"][stage]
        if value.get("state") != YES:
            counts[(value.get("state"), normalized_stage_reason(value))] += 1
    return reason_counter_entries(counts)


def format_blockers(entries):
    if not entries:
        return "none"
    return "; ".join(markdown_cell(f"{entry['count']}× {entry['state']}: {entry['reason']}")
                     for entry in entries[:6])


def inventory_exclusion_sentence(workloads):
    notes = []
    for workload in workloads:
        exclusions = ((workload.get("source") or {}).get("exclude") or [])
        if exclusions:
            patterns = ", ".join(f"`{pattern}`" for pattern in exclusions)
            notes.append(f"`{workload['id']}` also excludes {patterns}")
    if not notes:
        return "No workload has an additional exclusion."
    return "; ".join(notes) + "."


def markdown_report(document):
    lines = []
    meta = document["metadata"]
    lines += ["# TypeScript coverage scorecard", "",
              f"Measured ProofCI revision `{meta['proofci_revision']}` with toolchain `{meta['image']}`.",
              "The historical `82/1457` number is **not comparable** and is not used anywhere in this scorecard.",
              "",
              "Cells are independent, not mutually exclusive funnel states. For example, a function can count as both bridge-proved and Node-compared. `unadopted` and `unavailable` are explicit states rather than zero-looking blanks. For Node comparison, row coverage counts every sampled function whose comparison executed, including one that found a disagreement; measured input coverage counts agree plus differ outcomes against every pinned generated input; input parity separately counts matched versus differed comparable inputs, so a differed input is never counted as agreement and an excluded input is never counted as covered.", ""]
    migration = meta.get("lock_digest_migration")
    if isinstance(migration, dict):
        lines += ["## Lock digest migration", "",
                  "The raw measurement rows predate the lock-digest correction. They are reused only because the migration record below discloses the original measurement settings and those settings still match the checked-in lock; no measurement outcome was relabeled or rerun.",
                  "",
                  f"- Legacy workload-only digest: `{migration.get('legacy_workloads_sha256')}`",
                  f"- Canonical full-lock digest: `{migration.get('canonical_lock_sha256')}`",
                  f"- Migration reason: {migration.get('reason')}"]
        extension = migration.get("corpus_extension")
        if isinstance(extension, dict):
            added = ", ".join(f"`{item}`" for item in extension.get("added_workload_ids") or [])
            lines += [f"- Corpus extension: {extension.get('reason')}",
                      f"- Added workloads: {added}",
                      f"- Historical lock digest preserved: `{extension.get('historical_lock_sha256')}`",
                      "- The canonical digest above is the unchanged historical subset. The top-level `lock_sha256` covers the extended append-only lock."]
        lines.append("")
    exclusion_note = inventory_exclusion_sentence(document["workloads"])
    lines += ["## Denominator and selection", "",
              "The denominator is a deliberately scoped syntactic inventory: exported non-type function declarations, plus variables initialized directly by a function or arrow, in production `.ts` files below the selected package. It is **not** a claim to inventory the package's whole public API. Test, documentation, example, script, fixture/mock/story, generated, benchmark, declaration, dependency-vendored and build-output files or directories are excluded; so are `.mts`/`.cts`/`.tsx` files, methods, type-only exports, callables created by wrappers or other expressions, re-exports whose implementation lives in another module, and every symlinked file or directory. " + exclusion_note + " Excluded files can still be translated as callees when production code imports them. The sample is a deterministic hash ordering keyed by the frozen seed and workload id, written to `scorecard.lock.json` before any upstream classification ran.", "",
              "| Workload | Evidence class | Category | Denominator | Frozen sample | Attempted | Translated | Compiled | Bridge proved | Node compared | Existing required guarantee |",
              "|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for w in document["workloads"]:
        s = w["score"]
        def fmt(stage):
            item = s["stages"][stage]
            yes, den = item["yes"], item["denominator"]
            states = item["states"]
            extras = [f"{state} {count}" for state, count in states.items() if count and state not in (YES, NO)]
            if stage == "node_compared" and "comparison_coverage" in item:
                coverage = item["comparison_coverage"]
                parity = item["comparison_parity"]
                accounting = item.get("input_accounting") or {}
                input_coverage = accounting.get("measured_coverage") or {}
                compared = coverage["rows"]
                label = (f"{compared}/{den} rows compared ({100 * compared / den:.1f}%)"
                         if den else "0/0 rows compared")
                counted_inputs = input_coverage.get("counted_inputs")
                measured_inputs = input_coverage.get("measured")
                if counted_inputs:
                    label += (f"; {measured_inputs}/{counted_inputs} inputs measured "
                              f"({100 * measured_inputs / counted_inputs:.1f}%)")
                elif input_coverage:
                    label += "; no pinned input counts"
                if parity["denominator"]:
                    label += (f"; {parity['matched']}/{parity['denominator']} comparable inputs matched "
                              f"({100 * parity['matched'] / parity['denominator']:.1f}%)")
                else:
                    label += "; no comparable inputs"
                excluded = ((accounting.get("exclusions") or {}).get("total") or 0)
                if excluded:
                    unit = "input" if excluded == 1 else "inputs"
                    label += f"<br>{excluded} {unit} excluded"
                if parity["differed"]:
                    unit = "input" if parity["differed"] == 1 else "inputs"
                    label += f"<br>{parity['differed']} {unit} differed"
            else:
                label = f"{yes}/{den} ({100 * yes / den:.1f}%)" if den else "0/0"
            if extras:
                label += "<br>" + ", ".join(extras)
            return label
        lines.append("| {id} | {kind} | {category} | {den} | {sample}/{den} ({cov:.1f}%) | {attempted} | {translated} | {compiled} | {bridge} | {node} | {protected} |".format(
            id=w["id"], kind=w["kind"], category=w.get("category") or "not labelled",
            den=w["inventory"]["denominator"], sample=s["denominator"],
            cov=100 * w["sample_coverage"], attempted=fmt("attempted"), translated=fmt("translated"),
            compiled=fmt("compiled"), bridge=fmt("bridge_proved"), node=fmt("node_compared"), protected=fmt("protected_required")))
    lines += ["", "## First and downstream blockers", "",
              "The first blocker is the first causal stage, translation or Lean compile, that did not reach `yes`. Bridge and Node comparison are independent downstream stages, so their rows count only functions whose Lean compilation succeeded. Cascaded skips are not called downstream blockers; they are listed as unmeasured in the coverage-gap details below.", "",
              "| Workload | First blocker | Bridge after compile | Node after compile |",
              "|---|---|---|---|"]
    for w in document["workloads"]:
        rows = w.get("rows") or []
        lines.append(f"| {w['id']} | {format_blockers(first_blockers(rows))} | "
                     f"{format_blockers(downstream_blockers(rows, 'bridge_proved'))} | "
                     f"{format_blockers(downstream_blockers(rows, 'node_compared'))} |")
    lines += ["", "## Unmeasured stages and uncovered functions", "",
              "`no` is a measured negative result. `skipped`, `timeout`, `unavailable` and `unadopted` are unmeasured or not-applicable states, not negative evidence. A function is uncovered for a stage here when that stage did not reach `yes`; because cells are independent, one function can appear in more than one downstream list.", ""]
    for w in document["workloads"]:
        rows = w.get("rows") or []
        denominator = len(rows)
        summaries = []
        stage_entries = {}
        for stage in ("translated", "compiled", "bridge_proved", "node_compared", "protected_required"):
            entries = [{"function": row["function"], "state": row["stages"][stage]["state"]}
                       for row in rows if row["stages"][stage]["state"] != YES]
            stage_entries[stage] = entries
            summaries.append(f"{stage} {len(entries)}/{denominator}")
        lines += [f"<details><summary>{w['id']}: " + "; ".join(summaries) + "</summary>", ""]
        for stage, entries in stage_entries.items():
            states = Counter(entry["state"] for entry in entries)
            state_detail = ", ".join(f"`{state}` {count}" for state, count in sorted(states.items())) or "none"
            unmeasured = sum(states.get(state, 0) for state in (SKIPPED, TIMEOUT, UNAVAILABLE, UNADOPTED))
            functions = ", ".join(f"`{entry['function']}` ({entry['state']})" for entry in entries) or "none"
            lines.append(f"- `{stage}`: {len(entries)}/{denominator} did not reach `yes` ({state_detail}); "
                         f"unmeasured/not-applicable {unmeasured}, measured negative {states.get(NO, 0)}. Functions: {functions}")
        lines += ["", "</details>", ""]
    lines += ["## Node input coverage and exclusions", "",
              "These totals are summed from the pinned per-function `cases` across every row, including a row whose generated inputs were wholly excluded. Rows without recorded counts contribute no inputs. `failed` means the model could not evaluate the case. The counts do not distinguish safe-integer limits from other causes, such as an unrepresentable input or division by zero. `skipped` means the Node outcome was unmodelled. Neither kind is an agreement or a disagreement.", "",
              "| Workload | Rows with input counts | Inputs counted | Measured coverage | Agree | Differ | Failed/model limit | Skipped/unmodelled | Excluded |",
              "|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for w in document["workloads"]:
        node_score = w["score"]["stages"]["node_compared"]
        accounting = node_score.get("input_accounting") or {}
        totals = accounting.get("totals") or {kind: 0 for kind in NODE_CASE_KINDS}
        coverage = accounting.get("measured_coverage") or {}
        rows_with_counts = coverage.get("rows_with_counts", 0)
        rows_detail = f"{rows_with_counts}/{node_score['denominator']}"
        if coverage.get("rows_with_invalid_counts"):
            rows_detail += f", {coverage['rows_with_invalid_counts']} invalid"
        counted = totals.get("total", 0)
        measured = coverage.get("measured", 0)
        coverage_label = (f"{measured}/{counted} ({100 * measured / counted:.1f}%)" if counted
                          else "no pinned input counts")
        excluded = totals.get("failed", 0) + totals.get("skipped", 0)
        lines.append(f"| {w['id']} | {rows_detail} | {counted} | {coverage_label} | {totals.get('agree', 0)} | "
                     f"{totals.get('differ', 0)} | {totals.get('failed', 0)} | {totals.get('skipped', 0)} | {excluded} |")
    lines.append("")
    for w in document["workloads"]:
        accounting = w["score"]["stages"]["node_compared"].get("input_accounting") or {}
        entries = (accounting.get("exclusions") or {}).get("per_function") or []
        if not entries:
            continue
        lines.append(f"### {w['id']} per-function input exclusions")
        for entry in entries:
            causes = []
            if entry.get("failed"):
                causes.append(f"{entry['failed']} outside the model")
            if entry.get("skipped"):
                unit = "outcome" if entry["skipped"] == 1 else "outcomes"
                causes.append(f"{entry['skipped']} unmodelled Node {unit}")
            wholly = " (wholly excluded)" if entry.get("wholly_excluded") else ""
            infrastructure = "; infrastructure-affected" if entry.get("infrastructure") else ""
            lines.append(f"- `{entry['function']}`: {entry['excluded']}/{entry['generated']} generated inputs excluded{wholly} — "
                         f"{'; '.join(causes)}; measured {entry['measured']}/{entry['generated']}{infrastructure}.")
        lines.append("")
    infrastructure_lines = []
    for w in document["workloads"]:
        accounting = w["score"]["stages"]["node_compared"].get("input_accounting") or {}
        functions = (accounting.get("infrastructure") or {}).get("functions") or []
        if functions:
            infrastructure_lines.append(f"- {w['id']}: " + ", ".join(f"`{function}`" for function in functions))
    if infrastructure_lines:
        lines += ["Infrastructure-affected Node rows are reported separately and are not counted as input exclusions:",
                  *infrastructure_lines, ""]
    lines += ["## Dependency installation", "",
              "| Workload | State | Detail |", "|---|---|---|"]
    for w in document["workloads"]:
        dep = w["dependencies"]
        detail = dep.get("reason") or (f"{dep.get('manager')} {dep.get('installer_version')}, scripts disabled, "
                                       f"{len(dep.get('modules') or [])} module roots")
        lines.append(f"| {w['id']} | {dep.get('state')} | {detail} |")
    lines += ["", "## Refusal reasons", "",
              "Reasons are normalized only by folding source locations, quoted names and numbers; no construct is renamed.", ""]
    for w in document["workloads"]:
        lines.append(f"### {w['id']}")
        if not w["score"]["refusal_reasons"]:
            lines.append("No translation refusals in the frozen sample.")
        for item in w["score"]["refusal_reasons"][:12]:
            lines.append(f"- {item['count']}× {item['reason']}")
        lines.append("")
    lines += ["## Latency", "",
              "Bridge values are per function. Batch wall times are operational evidence, not per-function proof latency.",
              "", "| Scope | n | Median s | p90 s | Max s |", "|---|---:|---:|---:|---:|"]
    for w in document["workloads"]:
        for key, label in (("translation_batch_wall", "translation batch"),
                           ("compile_batch_wall", "compile batch"),
                           ("bridge_batch_wall", "bridge batch"),
                           ("node_batch_wall", "Node batch"),
                           ("bridge_proved_per_function", "bridge/function")):
            lat = w["latency"].get(key, {"n": 0, "median": None, "p90": None, "max": None})
            lines.append(f"| {w['id']} {label} | {lat['n']} | {lat['median']} | {lat['p90']} | {lat['max']} |")
    lines += ["", "## Protection evidence", "",
              "For fixture workloads, `protected_required` means an already checked-in required `proofci.yaml` guarantee for that exact function reached status `verified` when the pinned verifier ran. The temporary first-adoption harness exits nonzero because it has no prior accepted base state and reports conservative unknown-base downgrades; the raw JSON keeps `passed=false` and the full report rather than hiding that distinction.", ""]
    lines += ["| Workload | Required guarantees verified | Harness exit |", "|---|---|---|"]
    for w in document["workloads"]:
        if w["kind"] == "upstream":
            continue
        prot = w.get("protection") or {}
        yes = w["score"]["stages"]["protected_required"]["yes"]
        den = w["score"]["stages"]["protected_required"]["denominator"]
        lines.append(f"| {w['id']} | {yes}/{den} | {prot.get('exit_code')} |")
    lines += ["", "## Uncertainty", "",
              "Intervals are Wilson 95% intervals for the frozen hash sample treated as a simple random sample. They quantify binomial sampling uncertainty only; they do not cover selection bias in the chosen repositories, installer differences, host load, or the fact that downstream stages are conditional on translation.", "",
              "| Workload | Translated/sample (95% Wilson) | Bridge-proved/sample | Node rows compared/sample |", "|---|---|---|---|"]
    for w in document["workloads"]:
        s = w["score"]
        def interval(stage):
            item = s["stages"][stage]
            yes, n = item["yes"], item["denominator"]
            if stage == "node_compared":
                yes = (item.get("comparison_coverage") or {}).get("rows", yes)
            got = wilson_interval(yes, n)
            return f"{yes}/{n} [{got['low']:.3f}, {got['high']:.3f}]" if got else "0/0"
        lines.append(f"| {w['id']} | {interval('translated')} | {interval('bridge_proved')} | {interval('node_compared')} |")
    lines += ["", "## Generated-data drift checks", "",
              "| Workload | Check | Result | Detail |", "|---|---|---|---|"]
    for w in document["workloads"]:
        for check in w["drift_checks"]:
            lines.append(f"| {w['id']} | {check['name']} | {'PASS' if check['passed'] else 'FAIL'} | {check['detail']} |")
    lines += ["", "## Reproduce", "", "```sh"]
    lines += document["reproduce"]["commands"].splitlines()
    lines += ["```", "", "Raw per-function rows, exact commands, container output tails, install records and report metadata are in the companion JSON artifact."]
    return "\n".join(lines) + "\n"



# ---------------------------------------------------------------- comparison

def compare_percentage(numerator, denominator):
    return numerator / denominator if denominator else None


def validate_scorecard_document(document, label="scorecard"):
    """Validate the reproducible scorecard artifact shape used by compare.

    This is deliberately local artifact validation rather than lock validation:
    comparison inputs may come from two different locks, revisions and images.
    """
    errors = []
    if not isinstance(document, dict):
        raise ValueError(f"{label} is not a JSON object")
    if document.get("schema") != 1:
        errors.append(f"schema is {document.get('schema')!r}, not 1")
    metadata = document.get("metadata")
    if not isinstance(metadata, dict):
        errors.append("metadata is not an object")
        metadata = {}
    for field in ("proofci_revision", "image"):
        if not isinstance(metadata.get(field), str) or not metadata.get(field):
            errors.append(f"metadata.{field} is missing or not a string")
    if "image_digest" in metadata and not isinstance(metadata.get("image_digest"), str):
        errors.append("metadata.image_digest is not a string")
    workloads = document.get("workloads")
    if not isinstance(workloads, list):
        errors.append("workloads is not a list")
        workloads = []
    seen = set()
    for index, workload in enumerate(workloads):
        prefix = f"workload[{index}]"
        if not isinstance(workload, dict):
            errors.append(f"{prefix} is not an object")
            continue
        workload_id = workload.get("id")
        if not isinstance(workload_id, str) or not workload_id:
            errors.append(f"{prefix}.id is missing or not a string")
            workload_id = f"#{index}"
        elif workload_id in seen:
            errors.append(f"workload {workload_id} is duplicated")
        seen.add(workload_id)
        prefix = f"workload {workload_id}"
        inventory = workload.get("inventory")
        if not isinstance(inventory, dict) or isinstance(inventory.get("denominator"), bool) \
                or not isinstance(inventory.get("denominator"), int) or inventory.get("denominator") < 0:
            errors.append(f"{prefix} inventory denominator is not a nonnegative integer")
        sample = workload.get("sample")
        if sample is not None and (not isinstance(sample, list)
                                   or any(not isinstance(item, str) for item in sample)):
            errors.append(f"{prefix} sample is not a list of function names")
            sample = None
        if sample is not None and len(set(sample)) != len(sample):
            errors.append(f"{prefix} sample contains duplicate functions")
        rows = workload.get("rows")
        if not isinstance(rows, list):
            errors.append(f"{prefix} rows is not a list")
            continue
        functions = []
        row_errors = []
        for row_index, row in enumerate(rows):
            row_prefix = f"{prefix} row[{row_index}]"
            if not isinstance(row, dict):
                errors.append(f"{row_prefix} is not an object")
                continue
            function = row.get("function")
            if not isinstance(function, str) or not function:
                errors.append(f"{row_prefix}.function is missing or not a string")
            functions.append(function)
            stages = row.get("stages")
            if not isinstance(stages, dict) or set(stages) != set(STAGES):
                errors.append(f"{row_prefix} does not have exactly the pinned stage cells")
                continue
            for stage in STAGES:
                value = stages.get(stage)
                if not isinstance(value, dict) or value.get("state") not in STATES:
                    errors.append(f"{row_prefix} {stage} is missing a pinned state")
            validate_reused_row_shape(row_prefix, row, row_errors)
        errors.extend(row_errors)
        if len(set(functions)) != len(functions):
            errors.append(f"{prefix} rows contain duplicate functions")
        if sample is not None and functions != sorted(sample):
            errors.append(f"{prefix} rows do not match its frozen sample order")
        score = workload.get("score")
        score_stages = score.get("stages") if isinstance(score, dict) else None
        if not isinstance(score_stages, dict) or set(score_stages) != set(STAGES):
            errors.append(f"{prefix} score does not have exactly the pinned stage summaries")
        else:
            for stage in STAGES:
                item = score_stages.get(stage)
                stage_prefix = f"{prefix} score {stage}"
                if not isinstance(item, dict):
                    errors.append(f"{stage_prefix} is not an object")
                    continue
                yes, denominator = item.get("yes"), item.get("denominator")
                if (isinstance(yes, bool) or not isinstance(yes, int) or yes < 0
                        or isinstance(denominator, bool) or not isinstance(denominator, int)
                        or denominator < 0 or yes > denominator):
                    errors.append(f"{stage_prefix} yes/denominator counts are invalid")
                states = item.get("states")
                if not isinstance(states, dict) or set(states) != set(STATES) or any(
                        isinstance(count, bool) or not isinstance(count, int) or count < 0
                        for count in states.values()):
                    errors.append(f"{stage_prefix} states are not pinned nonnegative counts")
                elif isinstance(denominator, int) and sum(states.values()) != denominator:
                    errors.append(f"{stage_prefix} states do not sum to the denominator")
                if stage == "node_compared":
                    for field in ("comparison_coverage", "comparison_parity", "input_accounting"):
                        if not isinstance(item.get(field), dict):
                            errors.append(f"{stage_prefix} {field} is missing")
    if errors:
        raise ValueError(f"invalid {label}: " + "; ".join(errors[:16]))
    return True


def comparison_metadata(document):
    metadata = document.get("metadata") or {}
    return {"proofci_revision": metadata.get("proofci_revision"),
            "image": metadata.get("image"),
            "image_digest": metadata.get("image_digest"),
            "lock_sha256": metadata.get("lock_sha256"),
            "generated_at": metadata.get("generated_at"),
            "scorecard_sha256": sha256_bytes(stable_json(document).encode())}


def comparison_provenance(before, after):
    first = comparison_metadata(before)
    second = comparison_metadata(after)
    changes = []
    for field in ("proofci_revision", "image", "image_digest", "lock_sha256"):
        if first.get(field) != second.get(field):
            changes.append({"field": field, "before": first.get(field), "after": second.get(field)})
    return {"before": first, "after": second, "changes": changes}


def rows_by_function(workload):
    return {row["function"]: row for row in workload.get("rows") or []
            if isinstance(row, dict) and isinstance(row.get("function"), str)}


def latency_delta(before, after):
    before = before or {"n": 0, "median": None, "p90": None, "max": None}
    after = after or {"n": 0, "median": None, "p90": None, "max": None}
    delta = {"n": after.get("n", 0) - before.get("n", 0)}
    for key in ("median", "p90", "max"):
        first, second = before.get(key), after.get(key)
        delta[key] = round(second - first, 3) if first is not None and second is not None else None
    return {"before": before, "after": after, "delta": delta}


def blocker_shifts(before_entries, after_entries):
    before_counts = {(entry.get("state"), entry.get("reason")): entry.get("count", 0)
                     for entry in before_entries or []}
    after_counts = {(entry.get("state"), entry.get("reason")): entry.get("count", 0)
                    for entry in after_entries or []}
    shifts = []
    for key in sorted(set(before_counts) | set(after_counts)):
        first, second = before_counts.get(key, 0), after_counts.get(key, 0)
        if first == second:
            continue
        state, reason = key
        shifts.append({"state": state, "reason": reason, "before": first,
                       "after": second, "delta": second - first,
                       "direction": "grew" if second > first else "shrank"})
    shifts.sort(key=lambda item: (abs(item["delta"]), item["reason"] or ""), reverse=True)
    return shifts


def compare_stage_rows(before_rows, after_rows, stage):
    functions = sorted(set(before_rows) & set(after_rows))
    before_counts = Counter()
    after_counts = Counter()
    gained = []
    regressed = []
    positive_inconclusive = []
    transitions = Counter()
    for function in functions:
        first = before_rows[function]["stages"][stage]["state"]
        second = after_rows[function]["stages"][stage]["state"]
        before_counts[first] += 1
        after_counts[second] += 1
        transitions[f"{first}->{second}"] += 1
        item = {"function": function, "before": first, "after": second}
        if first != YES and second == YES:
            gained.append(item)
        elif first == YES and second in (NO, TIMEOUT, UNAVAILABLE):
            regressed.append(item)
        elif first == YES and second in (SKIPPED, UNADOPTED):
            positive_inconclusive.append(item)
    common = len(functions)
    states = {}
    for state in STATES:
        states[state] = {"before": before_counts.get(state, 0),
                         "after": after_counts.get(state, 0),
                         "delta": after_counts.get(state, 0) - before_counts.get(state, 0)}
    before_fraction = compare_percentage(before_counts.get(YES, 0), common)
    after_fraction = compare_percentage(after_counts.get(YES, 0), common)
    return {"common_functions": common,
            "before_yes": before_counts.get(YES, 0), "after_yes": after_counts.get(YES, 0),
            "yes_delta": after_counts.get(YES, 0) - before_counts.get(YES, 0),
            "before_fraction": before_fraction,
            "after_fraction": after_fraction,
            "fraction_delta": (after_fraction - before_fraction) if common else None,
            "states": states,
            "newly_gained": gained,
            "regressed": regressed,
            "positive_then_inconclusive": positive_inconclusive,
            "transitions": dict(sorted(transitions.items()))}


def score_stage_snapshot(workload, stage):
    item = ((workload.get("score") or {}).get("stages") or {}).get(stage) or {}
    return {"yes": item.get("yes", 0), "denominator": item.get("denominator", 0),
            "fraction": item.get("fraction"), "states": item.get("states") or {}}


def compare_node_inputs(before_rows, after_rows, before_workload, after_workload):
    functions = sorted(set(before_rows) & set(after_rows))
    totals = {"before": Counter(), "after": Counter()}
    newly_differing_functions = []
    newly_differing_inputs = 0
    for function in functions:
        first = node_case_counts((before_rows[function]["stages"]["node_compared"] or {}).get("cases"))
        second = node_case_counts((after_rows[function]["stages"]["node_compared"] or {}).get("cases"))
        if first:
            totals["before"].update(first)
        if second:
            totals["after"].update(second)
        first_differ = first.get("differ", 0) if first else 0
        second_differ = second.get("differ", 0) if second else 0
        second_measured = (second["agree"] + second["differ"]) if second else 0
        if second_measured and second_differ > first_differ:
            newly_differing_inputs += second_differ - first_differ
            newly_differing_functions.append({"function": function,
                                              "before_differ": first_differ,
                                              "after_differ": second_differ,
                                              "delta": second_differ - first_differ})
    for function in sorted(set(after_rows) - set(before_rows)):
        second = node_case_counts((after_rows[function]["stages"]["node_compared"] or {}).get("cases"))
        second_differ = second.get("differ", 0) if second else 0
        if second_differ > 0:
            newly_differing_inputs += second_differ
            newly_differing_functions.append({"function": function,
                                              "before_differ": 0,
                                              "after_differ": second_differ,
                                              "delta": second_differ})

    def score_node(workload):
        node = ((workload.get("score") or {}).get("stages") or {}).get("node_compared") or {}
        return {"comparison_coverage": node.get("comparison_coverage") or {},
                "comparison_parity": node.get("comparison_parity") or {},
                "measured_coverage": ((node.get("input_accounting") or {}).get("measured_coverage") or {})}

    before_score, after_score = score_node(before_workload), score_node(after_workload)

    def coverage_delta(nested):
        first, second = before_score[nested], after_score[nested]
        first_fraction, second_fraction = first.get("fraction"), second.get("fraction")
        result = {"before": first, "after": second,
                  "fraction_delta": (second_fraction - first_fraction)
                  if first_fraction is not None and second_fraction is not None else None}
        for field in ("rows", "measured", "counted_inputs", "matched", "differed", "denominator"):
            a, b = first.get(field), second.get(field)
            if (not isinstance(a, bool) and isinstance(a, int)
                    and not isinstance(b, bool) and isinstance(b, int)):
                result[field + "_delta"] = b - a
        return result

    return {"comparison_coverage": coverage_delta("comparison_coverage"),
            "input_coverage": coverage_delta("measured_coverage"),
            "comparison_parity": coverage_delta("comparison_parity"),
            "counted_case_totals": {
                "before": {kind: totals["before"].get(kind, 0) for kind in NODE_CASE_KINDS},
                "after": {kind: totals["after"].get(kind, 0) for kind in NODE_CASE_KINDS},
                "delta": {kind: totals["after"].get(kind, 0) - totals["before"].get(kind, 0)
                          for kind in NODE_CASE_KINDS}},
            "newly_differing_inputs": newly_differing_inputs,
            "newly_differing_functions": newly_differing_functions}


def compare_workload(before_workload, after_workload):
    before_rows, after_rows = rows_by_function(before_workload), rows_by_function(after_workload)
    before_sample = sorted(before_workload.get("sample") or before_rows)
    after_sample = sorted(after_workload.get("sample") or after_rows)
    before_set, after_set = set(before_sample), set(after_sample)
    before_inventory = (before_workload.get("inventory") or {}).get("denominator")
    after_inventory = (after_workload.get("inventory") or {}).get("denominator")
    stages = {stage: compare_stage_rows(before_rows, after_rows, stage) for stage in STAGES}
    before_result_rows = before_workload.get("rows") or []
    after_result_rows = after_workload.get("rows") or []
    blockers = {}
    for key, stage in (("first", None), ("bridge_proved", "bridge_proved"), ("node_compared", "node_compared")):
        first_entries = first_blockers(before_result_rows) if stage is None else downstream_blockers(before_result_rows, stage)
        second_entries = first_blockers(after_result_rows) if stage is None else downstream_blockers(after_result_rows, stage)
        blockers[key] = {"before": first_entries, "after": second_entries,
                         "shifts": blocker_shifts(first_entries, second_entries)}
    latency_keys = sorted(set(before_workload.get("latency") or {}) | set(after_workload.get("latency") or {}))
    return {"id": before_workload.get("id") or after_workload.get("id"),
            "label": after_workload.get("label") or before_workload.get("label"),
            "inventory_denominator": {"before": before_inventory, "after": after_inventory,
                                      "delta": ((after_inventory or 0) - (before_inventory or 0))
                                      if isinstance(before_inventory, int) and isinstance(after_inventory, int) else None,
                                      "match": before_inventory == after_inventory},
            "sample": {"before": len(before_sample), "after": len(after_sample),
                       "common": len(before_set & after_set), "match": before_sample == after_sample,
                       "only_before": sorted(before_set - after_set),
                       "only_after": sorted(after_set - before_set)},
            "stages": stages,
            "score_stage_totals": {stage: {"before": score_stage_snapshot(before_workload, stage),
                                           "after": score_stage_snapshot(after_workload, stage)}
                                   for stage in STAGES},
            "node_inputs": compare_node_inputs(before_rows, after_rows, before_workload, after_workload),
            "blockers": blockers,
            "latency": {key: latency_delta((before_workload.get("latency") or {}).get(key),
                                           (after_workload.get("latency") or {}).get(key))
                        for key in latency_keys}}


def aggregate_fractional_metric(workload_comparisons, metric, count_fields):
    before = {field: 0 for field in count_fields}
    after = {field: 0 for field in count_fields}
    for workload in workload_comparisons:
        value = workload["node_inputs"][metric]
        for field in count_fields:
            before[field] += (value["before"].get(field) or 0)
            after[field] += (value["after"].get(field) or 0)
    numerator, denominator = count_fields[0], count_fields[-1]

    def side(values):
        fraction = compare_percentage(values[numerator], values[denominator])
        return {**values, "fraction": fraction}

    first, second = side(before), side(after)
    return {"before": first, "after": second,
            "delta": {field: after[field] - before[field] for field in count_fields},
            "fraction_delta": ((second["fraction"] - first["fraction"])
                               if first["fraction"] is not None and second["fraction"] is not None else None)}


def aggregate_comparison(workload_comparisons):
    stages = {}
    regressions = []
    gains = []
    newly_differing = []
    newly_differing_inputs = 0
    for workload in workload_comparisons:
        workload_id = workload["id"]
        for stage, comparison in workload["stages"].items():
            aggregate = stages.setdefault(stage, {
                "common_functions": 0, "before_yes": 0, "after_yes": 0, "yes_delta": 0,
                "states": {state: {"before": 0, "after": 0, "delta": 0} for state in STATES},
                "newly_gained": [], "regressed": [], "positive_then_inconclusive": []})
            for key in ("common_functions", "before_yes", "after_yes", "yes_delta"):
                aggregate[key] += comparison[key]
            for state in STATES:
                for key in ("before", "after", "delta"):
                    aggregate["states"][state][key] += comparison["states"][state][key]
            for key in ("newly_gained", "regressed", "positive_then_inconclusive"):
                aggregate[key] += [dict(item, workload=workload_id, stage=stage) for item in comparison[key]]
        regressions += [dict(item, workload=workload_id, stage=stage)
                        for stage in STAGES for item in workload["stages"][stage]["regressed"]]
        gains += [dict(item, workload=workload_id, stage=stage)
                  for stage in STAGES for item in workload["stages"][stage]["newly_gained"]]
        node = workload["node_inputs"]
        newly_differing_inputs += node["newly_differing_inputs"]
        newly_differing += [dict(item, workload=workload_id) for item in node["newly_differing_functions"]]
    for stage, aggregate in stages.items():
        common = aggregate["common_functions"]
        aggregate["before_fraction"] = compare_percentage(aggregate["before_yes"], common)
        aggregate["after_fraction"] = compare_percentage(aggregate["after_yes"], common)
        aggregate["fraction_delta"] = (aggregate["after_fraction"] - aggregate["before_fraction"]) if common else None
    case_totals = {"before": Counter(), "after": Counter()}
    for workload in workload_comparisons:
        case_totals["before"].update(workload["node_inputs"]["counted_case_totals"]["before"])
        case_totals["after"].update(workload["node_inputs"]["counted_case_totals"]["after"])
    node_inputs = {
        "comparison_coverage": aggregate_fractional_metric(workload_comparisons, "comparison_coverage", ("rows", "denominator")),
        "input_coverage": aggregate_fractional_metric(workload_comparisons, "input_coverage", ("measured", "counted_inputs")),
        "comparison_parity": aggregate_fractional_metric(workload_comparisons, "comparison_parity", ("matched", "denominator")),
        "counted_case_totals": {
            "before": {kind: case_totals["before"].get(kind, 0) for kind in NODE_CASE_KINDS},
            "after": {kind: case_totals["after"].get(kind, 0) for kind in NODE_CASE_KINDS},
            "delta": {kind: case_totals["after"].get(kind, 0) - case_totals["before"].get(kind, 0)
                      for kind in NODE_CASE_KINDS}},
        "differed_inputs": {
            "before": sum((workload["node_inputs"]["comparison_parity"]["before"].get("differed") or 0)
                          for workload in workload_comparisons),
            "after": sum((workload["node_inputs"]["comparison_parity"]["after"].get("differed") or 0)
                         for workload in workload_comparisons)}}
    node_inputs["differed_inputs"]["delta"] = (node_inputs["differed_inputs"]["after"]
                                               - node_inputs["differed_inputs"]["before"])
    return {"stages": stages, "node_inputs": node_inputs,
            "regressed": regressions, "newly_gained": gains,
            "regression_count": len(regressions), "newly_gained_count": len(gains),
            "newly_differing_inputs": newly_differing_inputs,
            "newly_differing_functions": newly_differing}


def compare_scorecard_documents(before, after):
    validate_scorecard_document(before, "before scorecard")
    validate_scorecard_document(after, "after scorecard")
    before_workloads = {workload["id"]: workload for workload in before.get("workloads") or []}
    after_workloads = {workload["id"]: workload for workload in after.get("workloads") or []}
    comparisons = []
    warnings = []
    workload_order = [workload.get("id") for workload in before.get("workloads") or []
                      if workload.get("id") in after_workloads]
    workload_order += sorted((set(before_workloads) & set(after_workloads)) - set(workload_order))
    for workload_id in workload_order:
        comparison = compare_workload(before_workloads[workload_id], after_workloads[workload_id])
        comparisons.append(comparison)
        if not comparison["inventory_denominator"]["match"]:
            warnings.append(f"{workload_id}: inventory denominator changed "
                            f"{comparison['inventory_denominator']['before']} -> "
                            f"{comparison['inventory_denominator']['after']}")
        if not comparison["sample"]["match"]:
            warnings.append(f"{workload_id}: frozen sample changed; exact transitions use "
                            f"{comparison['sample']['common']} common functions")
    only_before = sorted(set(before_workloads) - set(after_workloads))
    only_after = sorted(set(after_workloads) - set(before_workloads))
    for workload_id in only_before:
        warnings.append(f"{workload_id}: present only in the before scorecard")
    for workload_id in only_after:
        warnings.append(f"{workload_id}: present only in the after scorecard")
    aggregate = aggregate_comparison(comparisons)
    return {"schema": 1,
            "provenance": comparison_provenance(before, after),
            "workloads": comparisons,
            "workloads_only_before": only_before,
            "workloads_only_after": only_after,
            "aggregate": aggregate,
            "regression": {"count": aggregate["regression_count"],
                           "stage_regressions": aggregate["regressed"],
                           "newly_differing_inputs": aggregate["newly_differing_inputs"],
                           "newly_differing_functions": aggregate["newly_differing_functions"]},
            "warnings": warnings}


def signed(number, digits=None):
    if number is None:
        return "n/a"
    if digits is not None and isinstance(number, float):
        return f"{number:+.{digits}f}"
    return f"{number:+d}" if isinstance(number, int) else f"{number:+}"


def format_transition_list(items, limit=30):
    if not items:
        return "none"
    values = [f"`{item['workload']}` `{item['function']}` `{item['stage']}` "
              f"({item['before']} → {item['after']})" for item in items[:limit]]
    if len(items) > limit:
        values.append(f"… {len(items) - limit} more")
    return "; ".join(values)


def markdown_comparison(comparison):
    provenance = comparison["provenance"]
    lines = ["# TypeScript scorecard comparison", "",
             f"Before: revision `{provenance['before'].get('proofci_revision')}`, image `{provenance['before'].get('image')}`",
             f"After: revision `{provenance['after'].get('proofci_revision')}`, image `{provenance['after'].get('image')}`",
             ""]
    if provenance["changes"]:
        lines += ["## Provenance and lock changes", ""]
        for change in provenance["changes"]:
            lines.append(f"- `{change['field']}`: `{change.get('before')}` → `{change.get('after')}`")
        lines.append("")
    else:
        lines += ["## Provenance and lock changes", "", "No revision, image, digest or lock change detected.", ""]
    if comparison["warnings"]:
        lines += ["## Comparability warnings", ""]
        lines += [f"- {warning}" for warning in comparison["warnings"]]
        lines.append("")
    lines += ["## Aggregate stage deltas", "",
              "Rows are exact per-function transitions over functions present in both artifacts. `yes → skipped/unadopted` is reported as inconclusive evidence loss, not as a regression; `yes → no/timeout/unavailable` is a regression.", "",
              "| Stage | Common rows | Before yes | After yes | Δ yes | Δ fraction | Gained | Regressed | Positive→inconclusive |",
              "|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for stage in STAGES:
        item = comparison["aggregate"]["stages"][stage]
        lines.append(f"| `{stage}` | {item['common_functions']} | {item['before_yes']} | {item['after_yes']} | "
                     f"{signed(item['yes_delta'])} | {signed(item['fraction_delta'], 4)} | "
                     f"{len(item['newly_gained'])} | {len(item['regressed'])} | "
                     f"{len(item['positive_then_inconclusive'])} |")
    lines += ["", "## Workload stage deltas", "",
              "| Workload | Translated Δ | Compiled Δ | Bridge proved Δ | Node compared Δ | Protected required Δ | Inventory Δ | Sample |",
              "|---|---:|---:|---:|---:|---:|---:|---|"]
    for workload in comparison["workloads"]:
        sample = workload["sample"]
        sample_label = f"{sample['common']} common" if sample["match"] else \
            f"{sample['common']} common; {sample['before']}→{sample['after']} frozen"
        lines.append(f"| `{workload['id']}` | {signed(workload['stages']['translated']['yes_delta'])} | "
                     f"{signed(workload['stages']['compiled']['yes_delta'])} | "
                     f"{signed(workload['stages']['bridge_proved']['yes_delta'])} | "
                     f"{signed(workload['stages']['node_compared']['yes_delta'])} | "
                     f"{signed(workload['stages']['protected_required']['yes_delta'])} | "
                     f"{signed(workload['inventory_denominator']['delta'])} | {sample_label} |")
    regression = comparison["regression"]
    lines += ["", "## Regression gate", "",
              f"- Stage regressions (`yes → no/timeout/unavailable`): **{regression['count']}**",
              f"- Newly differing comparable Node inputs: **{regression['newly_differing_inputs']}**",
              f"- Gate result: **{'FAIL' if regression['count'] or regression['newly_differing_inputs'] else 'PASS'}**", ""]
    aggregate_node = comparison["aggregate"]["node_inputs"]
    lines += ["## Aggregate Node input coverage and parity", "",
              f"- Row coverage: {aggregate_node['comparison_coverage']['before']['rows']} → "
              f"{aggregate_node['comparison_coverage']['after']['rows']} rows "
              f"({signed(aggregate_node['comparison_coverage']['delta']['rows'])}; "
              f"fraction {signed(aggregate_node['comparison_coverage']['fraction_delta'], 4)})",
              f"- Measured input coverage: {aggregate_node['input_coverage']['before']['measured']}/"
              f"{aggregate_node['input_coverage']['before']['counted_inputs']} → "
              f"{aggregate_node['input_coverage']['after']['measured']}/"
              f"{aggregate_node['input_coverage']['after']['counted_inputs']} "
              f"(fraction {signed(aggregate_node['input_coverage']['fraction_delta'], 4)})",
              f"- Comparable input parity: {aggregate_node['comparison_parity']['before']['matched']}/"
              f"{aggregate_node['comparison_parity']['before']['denominator']} → "
              f"{aggregate_node['comparison_parity']['after']['matched']}/"
              f"{aggregate_node['comparison_parity']['after']['denominator']} matched "
              f"(fraction {signed(aggregate_node['comparison_parity']['fraction_delta'], 4)})",
              f"- Differed inputs: {aggregate_node['differed_inputs']['before']} → "
              f"{aggregate_node['differed_inputs']['after']} ({signed(aggregate_node['differed_inputs']['delta'])})",
              ""]
    lines += ["## Newly gained functions", "", format_transition_list(comparison["aggregate"]["newly_gained"]), "",
              "## Regressed functions", "", format_transition_list(regression["stage_regressions"]), ""]
    if regression["newly_differing_functions"]:
        lines += ["## Newly differing Node inputs", ""]
        for item in regression["newly_differing_functions"]:
            lines.append(f"- `{item['workload']}` `{item['function']}`: differed inputs "
                         f"{item['before_differ']} → {item['after_differ']} ({signed(item['delta'])})")
        lines.append("")
    lines += ["## Node input coverage and parity deltas", "",
              "| Workload | Rows compared | Inputs measured | Comparable inputs matched | Differed inputs | Newly differing inputs |",
              "|---|---:|---:|---:|---:|---:|"]
    for workload in comparison["workloads"]:
        node = workload["node_inputs"]
        row_coverage = node["comparison_coverage"]
        input_coverage = node["input_coverage"]
        parity = node["comparison_parity"]
        rows_label = (f"{row_coverage['before'].get('rows', 0)} → {row_coverage['after'].get('rows', 0)} "
                      f"({signed(row_coverage.get('rows_delta', 0))})")
        inputs_label = (f"{input_coverage['before'].get('measured', 0)}/{input_coverage['before'].get('counted_inputs', 0)} → "
                        f"{input_coverage['after'].get('measured', 0)}/{input_coverage['after'].get('counted_inputs', 0)} "
                        f"(fraction {signed(input_coverage.get('fraction_delta'), 4)})")
        parity_label = (f"{parity['before'].get('matched', 0)}/{parity['before'].get('denominator', 0)} → "
                        f"{parity['after'].get('matched', 0)}/{parity['after'].get('denominator', 0)} "
                        f"(fraction {signed(parity.get('fraction_delta'), 4)})")
        differed_delta = parity.get("differed_delta", 0)
        lines.append(f"| `{workload['id']}` | {rows_label} | {inputs_label} | {parity_label} | "
                     f"{signed(differed_delta)} | {node['newly_differing_inputs']} |")
    lines += ["", "## Blocker shifts", ""]
    any_shifts = False
    for workload in comparison["workloads"]:
        entries = []
        for scope, label in (("first", "first blocker"), ("bridge_proved", "bridge after compile"),
                             ("node_compared", "Node after compile")):
            for shift in workload["blockers"][scope]["shifts"][:8]:
                entries.append(f"- `{workload['id']}` {label}: {shift['before']} → {shift['after']} "
                               f"({signed(shift['delta'])}; {shift['direction']}) "
                               f"`{shift['state']}`: {shift['reason']}")
        if entries:
            any_shifts = True
            lines += entries
    if not any_shifts:
        lines.append("No blocker category changed.")
    lines += ["", "## Latency deltas", "",
              "| Workload | Metric | Median Δ s | p90 Δ s | Max Δ s | n Δ |",
              "|---|---|---:|---:|---:|---:|"]
    for workload in comparison["workloads"]:
        for key, delta in sorted(workload["latency"].items()):
            values = delta["delta"]
            lines.append(f"| `{workload['id']}` | `{key}` | {signed(values['median'], 3)} | "
                         f"{signed(values['p90'], 3)} | {signed(values['max'], 3)} | {signed(values['n'])} |")
    lines.append("")
    return "\n".join(lines)


def validate_lock_payload(lock):
    recorded = lock.get("lock_sha256")
    if not isinstance(recorded, str) or not re.fullmatch(r"[0-9a-f]{64}", recorded):
        raise ValueError("scorecard lock is missing a valid lowercase sha256 payload hash")
    actual = lock_payload_sha256(lock)
    if actual != recorded:
        raise ValueError(f"scorecard lock payload hash mismatch: recorded {recorded}, computed {actual}")


def workloads_sha256(workloads):
    return sha256_bytes(stable_json(workloads).encode())


def legacy_workloads_sha256(lock):
    return workloads_sha256(lock.get("workloads") or [])


def lock_payload_excluding_workloads(lock, workload_ids):
    payload = lock_payload(lock)
    dropped = set(workload_ids)
    payload["workloads"] = [workload for workload in payload.get("workloads") or []
                            if workload.get("id") not in dropped]
    return payload


def validate_lock_digest_migration(lock, metadata, errors):
    migration = metadata.get("lock_digest_migration")
    if migration is None:
        return
    if not isinstance(migration, dict):
        errors.append("lock digest migration disclosure is not an object")
        return
    for field in ("reason", "previous_algorithm", "current_algorithm", "raw_evidence_reuse"):
        if not isinstance(migration.get(field), str) or not migration[field].strip():
            errors.append(f"lock digest migration does not disclose {field}")

    extension = migration.get("corpus_extension")
    if extension is None:
        historical_workloads = lock.get("workloads") or []
        historical_lock_sha256 = lock.get("lock_sha256")
    else:
        if not isinstance(extension, dict):
            errors.append("lock digest migration corpus extension is not an object")
            return
        if not isinstance(extension.get("reason"), str) or not extension["reason"].strip():
            errors.append("lock digest migration corpus extension does not disclose reason")
        added_ids = extension.get("added_workload_ids")
        if (not isinstance(added_ids, list) or not added_ids
                or any(not isinstance(item, str) or not item for item in added_ids)
                or len(set(added_ids)) != len(added_ids)):
            errors.append("lock digest migration corpus extension does not disclose distinct added workload ids")
            return
        locked_ids = [workload.get("id") for workload in lock.get("workloads") or []]
        missing = [item for item in added_ids if item not in locked_ids]
        if missing:
            errors.append("lock digest migration corpus extension names workloads absent from the lock: " + ", ".join(missing))
            return
        if locked_ids[-len(added_ids):] != added_ids:
            errors.append("lock digest migration corpus extension is not append-only in the locked workload order")
            return
        historical_payload = lock_payload_excluding_workloads(lock, added_ids)
        historical_workloads = historical_payload.get("workloads") or []
        if not historical_workloads:
            errors.append("lock digest migration corpus extension leaves no historical workloads")
            return
        historical_lock_sha256 = sha256_bytes(stable_json(historical_payload).encode())
        if extension.get("historical_lock_sha256") != historical_lock_sha256:
            errors.append("lock digest migration corpus extension historical lock hash does not match the unchanged historical subset")

    if migration.get("legacy_workloads_sha256") != workloads_sha256(historical_workloads):
        errors.append("lock digest migration legacy workload hash does not match the locked workloads")
    if migration.get("canonical_lock_sha256") != historical_lock_sha256:
        errors.append("lock digest migration canonical hash does not match the checked-in lock")
    settings = migration.get("measurement_settings")
    if not isinstance(settings, dict):
        errors.append("lock digest migration does not disclose the original measurement settings")
        return
    sentinel = object()
    for field in MEASUREMENT_SETTING_FIELDS:
        if settings.get(field, sentinel) != lock.get(field, sentinel):
            errors.append(f"lock digest migration measurement setting {field} does not match the lock")
    if settings.get("proofci", sentinel) != lock.get("proofci", sentinel):
        errors.append("lock digest migration measurement setting proofci does not match the lock")


def validate_reused_row_shape(prefix, row, errors):
    stages = row.get("stages") or {}
    for stage in STAGES:
        cell_value = stages.get(stage)
        if not isinstance(cell_value, dict):
            errors.append(f"{prefix} row {row.get('function')} {stage} cell is not an object")
            continue
        state = cell_value.get("state")
        if state not in STATES:
            errors.append(f"{prefix} row {row.get('function')} {stage} state {state!r} is not pinned")
        if "infrastructure" in cell_value and not isinstance(cell_value["infrastructure"], bool):
            errors.append(f"{prefix} row {row.get('function')} {stage} infrastructure flag is not boolean")
    node_value = stages.get("node_compared")
    node = node_value if isinstance(node_value, dict) else {}
    state = node.get("state")
    has_cases = "cases" in node
    counts = node_case_counts(node.get("cases")) if has_cases else None
    if has_cases and counts is None:
        errors.append(f"{prefix} row {row.get('function')} node_compared cases are not the pinned nonnegative-integer count shape")
        return
    if state in (YES, NO) and not has_cases:
        errors.append(f"{prefix} row {row.get('function')} node_compared {state} has no pinned cases counts")
        return
    if counts is None:
        return
    if state == YES and not (counts["agree"] > 0 and counts["differ"] == 0):
        errors.append(f"{prefix} row {row.get('function')} node_compared yes contradicts stored agreement/difference counts")
    elif state == NO and counts["differ"] == 0:
        errors.append(f"{prefix} row {row.get('function')} node_compared no contradicts stored difference counts")
    elif state == SKIPPED and (counts["agree"] or counts["differ"]):
        errors.append(f"{prefix} row {row.get('function')} node_compared skipped contradicts stored agreement/difference counts")


def validate_evidence_matches_lock(lock, document):
    validate_lock_payload(lock)
    errors = []
    if document.get("schema") != 1:
        errors.append(f"schema is {document.get('schema')!r}, not 1")
    metadata = document.get("metadata") or {}
    proofci = lock.get("proofci") or {}
    for key, field in (("revision", "proofci_revision"), ("image", "image"), ("image_digest", "image_digest")):
        if metadata.get(field) != proofci.get(key):
            errors.append(f"{field} is {metadata.get(field)!r}, not locked {proofci.get(key)!r}")
    if lock.get("lock_sha256") and metadata.get("lock_sha256") != lock.get("lock_sha256"):
        errors.append(f"lock_sha256 is {metadata.get('lock_sha256')!r}, not locked {lock.get('lock_sha256')!r}")
    validate_lock_digest_migration(lock, metadata, errors)
    if (document.get("selection") or {}).get("seed") != lock.get("seed"):
        errors.append("selection seed does not match the lock")
    locked = lock.get("workloads") or []
    results = document.get("workloads") or []
    if [item.get("id") for item in results] != [item.get("id") for item in locked]:
        errors.append("workload ids or order do not match the lock")
    for workload, result in zip(locked, results):
        if workload.get("id") != result.get("id"):
            continue
        prefix = f"workload {workload['id']}"
        for field in ("label", "kind", "category", "source", "inventory", "sample", "sample_coverage",
                      "package_tree_sha256", "lockfile"):
            if result.get(field) != workload.get(field):
                errors.append(f"{prefix} {field} does not match the lock")
        rows_value = result.get("rows")
        if not isinstance(rows_value, list):
            errors.append(f"{prefix} rows are not a list")
            rows = []
        else:
            rows = rows_value
        functions = [row.get("function") if isinstance(row, dict) else None for row in rows]
        if functions != list(workload.get("sample") or []):
            errors.append(f"{prefix} rows do not match the locked sample")
        for row in rows:
            if not isinstance(row, dict):
                errors.append(f"{prefix} row is not an object")
                continue
            row_stages = row.get("stages")
            if not isinstance(row_stages, dict) or set(row_stages) != set(STAGES):
                errors.append(f"{prefix} row {row.get('function')} does not have exactly the pinned stage cells")
            else:
                validate_reused_row_shape(prefix, row, errors)
    if errors:
        raise ValueError("evidence does not match the checked-in scorecard lock: " + "; ".join(errors[:12]))


def refresh_derived_evidence(document):
    for result in document["workloads"]:
        result["score"] = score_rows(result["rows"], result.get("batches", []))
        result["latency"] = percentile_stage_rows(result["rows"], result.get("batches", []))
    document["latency"] = summarize_latency(document["workloads"])
    document.setdefault("reproduce", {})["commands"] = reproduction_commands()
    return document


def regenerate_evidence(lock_path, evidence_path):
    lock = json.loads(Path(lock_path).read_text())
    evidence_path = Path(evidence_path)
    document = json.loads(evidence_path.read_text())
    validate_evidence_matches_lock(lock, document)
    document = refresh_derived_evidence(document)
    atomic_write_text(evidence_path, json.dumps(document, indent=2) + "\n")
    atomic_write_text(evidence_path.with_suffix(".md"), markdown_report(document))
    return document


def check_evidence(lock_path, evidence_path):
    lock = json.loads(Path(lock_path).read_text())
    evidence_path = Path(evidence_path)
    document = json.loads(evidence_path.read_text())
    validate_evidence_matches_lock(lock, document)
    expected = refresh_derived_evidence(copy.deepcopy(document))
    if stable_json(expected) != stable_json(document):
        raise ValueError("evidence derived data is stale; run typescript/survey/scorecard.py regenerate")
    expected_markdown = markdown_report(expected)
    actual_markdown = evidence_path.with_suffix(".md").read_text() if evidence_path.with_suffix(".md").is_file() else ""
    if actual_markdown != expected_markdown:
        raise ValueError("evidence markdown is stale; run typescript/survey/scorecard.py regenerate")
    return document


def _protect_existing_evidence_in_scratch(lock_path, evidence_path, work_dir, repo_root):
    """Measure protection cells for an existing scorecard artifact.

    This is an incremental evidence-generation command. It changes no pipeline
    measurements; it fills only the independent `protected_required` cells for
    fixture workloads whose checked-in manifests already carry guarantees.
    """
    lock = json.loads(Path(lock_path).read_text())
    document = json.loads(Path(evidence_path).read_text())
    validate_evidence_matches_lock(lock, document)
    node_script = ROOT / "typescript" / "survey" / "inventory.mjs"
    image = lock["proofci"]["image"]
    work_dir = Path(work_dir)
    sources = work_dir / "sources"
    sources.mkdir(parents=True)

    def one(result):
        workload = next(item for item in lock["workloads"] if item["id"] == result["id"])
        if workload["kind"] == "upstream":
            summary = apply_protection(result["rows"], None, workload["kind"])
            return result["id"], summary, None
        source = workload["source"]
        source_dir = sources / workload["id"]
        materialize_example(repo_root, source["revision"], source["path"], source_dir)
        package_root = source_dir / source.get("package", ".")
        frozen = dict(workload, selection_seed=workload.get("selection_seed") or lock["seed"] + "\0" + workload["id"])
        drift_checks = validate_drift(frozen, source_dir, package_root, node_script)
        failed = [check for check in drift_checks if not check["passed"]]
        if failed:
            raise RuntimeError(f"generated-input drift in {workload['id']}: " + "; ".join(c["name"] for c in failed))
        protection = protect_with_existing_example(repo_root, source_dir, image,
                                                   work_dir / "protection" / workload["id"])
        summary = apply_protection(result["rows"], protection, workload["kind"])
        return result["id"], summary, protection

    fixture_results = [result for result in document["workloads"]]
    with ThreadPoolExecutor(max_workers=3) as pool:
        outcomes = list(pool.map(one, fixture_results))
    protection_by_id = {key: (summary, protection) for key, summary, protection in outcomes}
    for result in document["workloads"]:
        summary, protection = protection_by_id[result["id"]]
        result["protection"] = summary
        result["protection_report"] = protection
    document["metadata"]["protection_measured_at"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    refresh_derived_evidence(document)
    evidence_path = Path(evidence_path)
    atomic_write_text(evidence_path, json.dumps(document, indent=2) + "\n")
    atomic_write_text(evidence_path.with_suffix(".md"), markdown_report(document))
    return document


def protect_existing_evidence(lock_path, evidence_path, work_dir, repo_root):
    with temporary_scratch(work_dir, "protect") as scratch:
        return _protect_existing_evidence_in_scratch(lock_path, evidence_path, scratch, repo_root)

def measure_locked_workload(lock, workload_input, work_dir, repo_root, skip_protection=False):
    """Measure one already frozen workload without changing its selection or raw inputs."""
    workload = copy.deepcopy(workload_input)
    node_script = ROOT / "typescript" / "survey" / "inventory.mjs"
    script = ROOT / "typescript" / "survey" / "scorecard.py"
    image = lock["proofci"]["image"]
    source = workload["source"]
    source_dir = work_dir / "sources" / workload["id"]
    if source["type"] == "git":
        materialize_git({**source, "id": workload["id"]}, repo_root / ".scratch" / "scorecard-repos", source_dir)
    else:
        materialize_example(repo_root, source["revision"], source["path"], source_dir)
    package_root = source_dir / source.get("package", ".")
    # Frozen seeds are stored explicitly so selection is auditable even if the config format changes.
    workload["selection_seed"] = workload.get("selection_seed") or lock["seed"] + "\0" + workload["id"]
    drift_checks = validate_drift(workload, source_dir, package_root, node_script)
    failed = [check for check in drift_checks if not check["passed"]]
    if failed:
        raise RuntimeError(f"generated-input drift in {workload['id']}: " + "; ".join(c["name"] for c in failed))

    vendor = work_dir / "vendor" / workload["id"]
    install_dir = work_dir / "install" / workload["id"]
    dep = install_locked(source_dir, workload.get("lockfile") or {}, install_dir, vendor)
    use_vendor = vendor if dep.get("state") == "installed" else None
    if dep.get("state") in ("failed", "unavailable", "unsupported"):
        reason = f"locked dependency installation did not complete ({dep.get('state')}): {dep.get('reason', 'no reason recorded')}"
        rows = []
        for target in workload["sample"]:
            item = initial_row(target)
            item["stages"]["translated"] = cell(UNAVAILABLE, reason)
            for stage in ("compiled", "bridge_proved", "node_compared"):
                item["stages"][stage] = cell(SKIPPED, "locked dependency installation did not complete")
            rows.append(item)
        measurement = {"rows": rows, "batches": [], "container": None}
    else:
        measurement = measure_in_container(
            script, image, source_dir, source.get("package", "."), use_vendor,
            work_dir / "measure" / workload["id"], workload["sample"],
            {"batch_size": lock.get("batch_size", 8), "bridge_timeout": lock.get("bridge_timeout", 120),
             "bridge_budget": lock.get("bridge_budget", 900), "node_timeout": lock.get("node_timeout", 300),
             "bridge_jobs": lock.get("bridge_jobs", 4), "node_cases": lock.get("node_cases"),
             "host_timeout": lock.get("host_timeout", 7200)})
    rows = measurement["rows"]
    protection = None
    if workload["kind"] != "upstream" and not skip_protection:
        protection = protect_with_existing_example(repo_root, source_dir, image,
                                                   work_dir / "protection" / workload["id"])
    protection_summary = apply_protection(rows, protection, workload["kind"])
    score = score_rows(rows, measurement.get("batches", []))
    result = {"id": workload["id"], "label": workload.get("label"), "kind": workload["kind"],
              "source": source, "inventory": workload["inventory"], "sample": workload["sample"],
              "sample_coverage": workload["sample_coverage"], "package_tree_sha256": workload["package_tree_sha256"],
              "lockfile": workload.get("lockfile"), "dependencies": dep, "drift_checks": drift_checks,
              "rows": rows, "batches": measurement.get("batches", []), "container": measurement.get("container"),
              "protection": protection_summary, "protection_report": protection,
              "score": score, "latency": percentile_stage_rows(rows, measurement.get("batches", []))}
    if workload.get("category") is not None:
        result["category"] = workload.get("category")
    return result


FROZEN_WORKLOAD_FIELDS = {"inventory", "package_tree_sha256", "selection_seed", "sample", "sample_coverage"}


def expansion_config_matches_lock(config, lock):
    """The append-only expansion must not retune the measurement the old rows used."""
    sentinel = object()
    for field in ("version", *MEASUREMENT_SETTING_FIELDS, "proofci"):
        if config.get(field, sentinel) != lock.get(field, sentinel):
            raise ValueError(f"expansion config changes measurement setting {field}")
    locked = {workload.get("id"): workload for workload in lock.get("workloads") or []}
    configured = [workload.get("id") for workload in config.get("workloads") or []]
    if len(set(configured)) != len(configured):
        repeated = next(item for item in configured if configured.count(item) > 1)
        raise ValueError(f"expansion config repeats workload {repeated}")
    missing_historical = [workload_id for workload_id in locked if workload_id not in configured]
    if missing_historical:
        raise ValueError(f"expansion config omits historical workload {missing_historical[0]}")
    for workload in config.get("workloads") or []:
        existing = locked.get(workload.get("id"))
        if existing is None:
            continue
        for key, value in workload.items():
            expected = value
            actual = existing.get(key, sentinel)
            if key == "lockfile":
                expected = copy.deepcopy(value or {})
                actual = copy.deepcopy(actual or {})
                if isinstance(actual, dict):
                    actual.pop("sha256", None)
            if actual != expected:
                raise ValueError(f"expansion config changes historical workload {workload.get('id')} field {key}")
        missing = sorted(key for key in existing
                         if key not in workload and key not in FROZEN_WORKLOAD_FIELDS)
        if missing:
            raise ValueError(f"expansion config omits historical workload {workload.get('id')} field {missing[0]}")


def freeze_corpus_extension(config, lock, repo_root):
    """Freeze only newly configured workloads, leaving every historical lock entry unchanged."""
    expansion_config_matches_lock(config, lock)
    locked_ids = {workload.get("id") for workload in lock.get("workloads") or []}
    new_specs = []
    for workload in config.get("workloads") or []:
        workload_id = workload.get("id")
        if workload_id in locked_ids:
            continue
        if workload_id in {item.get("id") for item in new_specs}:
            raise ValueError(f"expansion config repeats workload {workload_id}")
        new_specs.append(workload)
    if not new_specs:
        raise ValueError("expansion config adds no workloads")
    frozen_new = freeze_workloads(new_specs, config, repo_root)
    extended = copy.deepcopy(lock)
    extended["workloads"] = copy.deepcopy(lock.get("workloads") or []) + frozen_new
    extended["lock_sha256"] = lock_payload_sha256(extended)
    return extended, [workload["id"] for workload in frozen_new]


def _expand_scorecard_in_scratch(config_path, lock_path, evidence_path, work_dir, repo_root,
                                 reason, skip_protection=False):
    config = json.loads(Path(config_path).read_text())
    old_lock = json.loads(Path(lock_path).read_text())
    old_document = json.loads(Path(evidence_path).read_text())
    validate_evidence_matches_lock(old_lock, old_document)
    extended_lock, added_ids = freeze_corpus_extension(config, old_lock, repo_root)
    now = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())

    document = copy.deepcopy(old_document)
    historical_rows = {result["id"]: copy.deepcopy(result.get("rows")) for result in document.get("workloads") or []}
    metadata = document.setdefault("metadata", {})
    migration = copy.deepcopy(metadata.get("lock_digest_migration") or {})
    if migration:
        historical_payload = lock_payload_excluding_workloads(extended_lock, added_ids)
        migration["legacy_workloads_sha256"] = workloads_sha256(historical_payload.get("workloads") or [])
        migration["canonical_lock_sha256"] = sha256_bytes(stable_json(historical_payload).encode())
        migration["corpus_extension"] = {
            "reason": reason,
            "added_at": now,
            "added_workload_ids": added_ids,
            "historical_lock_sha256": old_lock.get("lock_sha256"),
            "historical_rows": "existing raw rows are reused without reclassification; added workloads were measured only after their samples were frozen",
        }
        metadata["lock_digest_migration"] = migration
    metadata["generated_at"] = now
    metadata["lock_sha256"] = extended_lock["lock_sha256"]
    metadata["host"] = {"platform": platform.platform(), "machine": platform.machine(),
                        "python": platform.python_version()}

    work_dir = Path(work_dir)
    (work_dir / "sources").mkdir(parents=True)
    for workload_id in added_ids:
        workload = next(item for item in extended_lock["workloads"] if item["id"] == workload_id)
        document["workloads"].append(measure_locked_workload(
            extended_lock, workload, work_dir, repo_root, skip_protection=skip_protection))

    refresh_derived_evidence(document)
    for result in document["workloads"][:len(historical_rows)]:
        if result["id"] in historical_rows and result.get("rows") != historical_rows[result["id"]]:
            raise RuntimeError(f"historical rows changed while expanding {result['id']}")
    validate_evidence_matches_lock(extended_lock, document)

    lock_path = Path(lock_path)
    evidence_path = Path(evidence_path)
    atomic_write_text(lock_path, json.dumps(extended_lock, indent=2) + "\n")
    atomic_write_text(evidence_path, json.dumps(document, indent=2) + "\n")
    atomic_write_text(evidence_path.with_suffix(".md"), markdown_report(document))
    return document


def expand_scorecard(config_path, lock_path, evidence_path, work_dir, repo_root,
                     reason, skip_protection=False):
    with temporary_scratch(work_dir, "expand") as scratch:
        return _expand_scorecard_in_scratch(config_path, lock_path, evidence_path, scratch, repo_root,
                                            reason, skip_protection=skip_protection)


def _run_scorecard_in_scratch(lock_path, work_dir, out_dir, repo_root, skip_protection=False):
    lock = json.loads(Path(lock_path).read_text())
    validate_lock_payload(lock)
    work_dir = Path(work_dir)
    (work_dir / "sources").mkdir(parents=True)
    image = lock["proofci"]["image"]
    workload_results = [measure_locked_workload(lock, workload, work_dir, repo_root,
                                                skip_protection=skip_protection)
                        for workload in lock["workloads"]]

    image_digest = lock["proofci"].get("image_digest")
    document = {"schema": 1, "metadata": {
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "proofci_revision": lock["proofci"]["revision"], "image": image, "image_digest": image_digest,
        "lock_sha256": lock.get("lock_sha256"),
        "host": {"platform": platform.platform(), "machine": platform.machine(), "python": platform.python_version()},
        "historical_numbers": "82/1457 is historical only and is not comparable with this denominator or stage accounting"},
        "selection": {"seed": lock["seed"], "method": "sort by sha256(seed, workload id, target); fixed sample in scorecard.lock.json before classification"},
        "workloads": workload_results,
        "latency": summarize_latency(workload_results),
        "reproduce": {"commands": reproduction_commands()}}
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    json_path = out_dir / "typescript-scorecard.json"
    md_path = out_dir / "typescript-scorecard.md"
    atomic_write_text(json_path, json.dumps(document, indent=2) + "\n")
    atomic_write_text(md_path, markdown_report(document))
    return document, json_path, md_path


def run_scorecard(lock_path, work_dir, out_dir, repo_root, skip_protection=False):
    with temporary_scratch(work_dir, "run") as scratch:
        return _run_scorecard_in_scratch(lock_path, scratch, out_dir, repo_root, skip_protection=skip_protection)


def main(argv=None):
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    f = sub.add_parser("freeze")
    f.add_argument("--config", type=Path, required=True)
    f.add_argument("--lock", type=Path, required=True)
    f.add_argument("--repo-root", type=Path, default=Path("."))
    r = sub.add_parser("run")
    r.add_argument("--lock", type=Path, required=True)
    r.add_argument("--work-dir", type=Path, required=True)
    r.add_argument("--out-dir", type=Path, required=True)
    r.add_argument("--repo-root", type=Path, default=Path("."))
    r.add_argument("--skip-protection", action="store_true")
    ex = sub.add_parser("expand")
    ex.add_argument("--config", type=Path, required=True)
    ex.add_argument("--lock", type=Path, required=True)
    ex.add_argument("--evidence", type=Path, required=True)
    ex.add_argument("--work-dir", type=Path, required=True)
    ex.add_argument("--repo-root", type=Path, default=Path("."))
    ex.add_argument("--reason", required=True)
    ex.add_argument("--skip-protection", action="store_true")
    pr = sub.add_parser("protect")
    pr.add_argument("--lock", type=Path, required=True)
    pr.add_argument("--evidence", type=Path, required=True)
    pr.add_argument("--work-dir", type=Path, required=True)
    pr.add_argument("--repo-root", type=Path, default=Path("."))
    rg = sub.add_parser("regenerate")
    rg.add_argument("--lock", type=Path, required=True)
    rg.add_argument("--evidence", type=Path, required=True)
    ck = sub.add_parser("check")
    ck.add_argument("--lock", type=Path, default=DEFAULT_LOCK_PATH)
    ck.add_argument("--evidence", type=Path, default=DEFAULT_EVIDENCE_PATH)
    cmp_parser = sub.add_parser("compare")
    cmp_parser.add_argument("--before", type=Path, required=True)
    cmp_parser.add_argument("--after", type=Path, required=True)
    cmp_parser.add_argument("--json", type=Path)
    cmp_parser.add_argument("--markdown", type=Path)
    cmp_parser.add_argument("--fail-on-regression", action="store_true")
    im = sub.add_parser("image-measure")
    im.add_argument("--spec", type=Path, required=True)
    ii = sub.add_parser("image-install")
    ii.add_argument("--spec", type=Path, required=True)
    args = parser.parse_args(argv)
    if args.command == "freeze":
        freeze(args.config, args.lock, args.repo_root.resolve())
        return 0
    if args.command == "run":
        _, json_path, md_path = run_scorecard(args.lock, args.work_dir, args.out_dir, args.repo_root.resolve(),
                                              skip_protection=args.skip_protection)
        print(json.dumps({"json": str(json_path), "markdown": str(md_path)}))
        return 0
    if args.command == "expand":
        expand_scorecard(args.config, args.lock, args.evidence, args.work_dir, args.repo_root.resolve(),
                         args.reason, skip_protection=args.skip_protection)
        return 0
    if args.command == "protect":
        protect_existing_evidence(args.lock, args.evidence, args.work_dir, args.repo_root.resolve())
        return 0
    if args.command == "regenerate":
        regenerate_evidence(args.lock, args.evidence)
        return 0
    if args.command == "check":
        check_evidence(args.lock, args.evidence)
        return 0
    if args.command == "compare":
        before = json.loads(args.before.read_text())
        after = json.loads(args.after.read_text())
        comparison = compare_scorecard_documents(before, after)
        markdown = markdown_comparison(comparison)
        if args.json:
            atomic_write_text(args.json, json.dumps(comparison, indent=2) + "\n")
        if args.markdown:
            atomic_write_text(args.markdown, markdown)
        if not args.json and not args.markdown:
            print(markdown, end="")
        if args.fail_on_regression and (comparison["regression"]["count"]
                                        or comparison["regression"]["newly_differing_inputs"]):
            return 1
        return 0
    if args.command == "image-measure":
        spec = json.loads(args.spec.read_text())
        result = measure_in_image(spec)
        out = Path(spec["work"]) / "measurement.json"
        out.write_text(json.dumps(result))
        print(json.dumps({"result": str(out)}))
        return 0
    if args.command == "image-install":
        spec = json.loads(args.spec.read_text())
        print(json.dumps(image_install(spec)))
        return 0
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
