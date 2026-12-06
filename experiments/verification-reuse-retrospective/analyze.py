#!/usr/bin/env python3
"""Offline retrospective analysis for trusted per-guarantee verification records.

Reads sample-manifest.json and the copied v0.3.2 evidence in this directory. It
never uses the network and never implements reuse; it classifies what could have
been reused only if a future trusted record carried the missing evidence.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE_EXTENSIONS = (".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".rs")


def median(values):
    values = sorted(values)
    return statistics.median(values) if values else 0.0


def fmt(seconds):
    return f"{seconds:.1f}"


def match_prefix(path: str, prefix: str) -> bool:
    """Match an exact file, a directory prefix, or an extensionless source stem."""
    if prefix.endswith("/"):
        return path.startswith(prefix)
    if path == prefix or path.startswith(prefix + "/"):
        return True
    return any(path == prefix + ext for ext in SOURCE_EXTENSIONS)


def any_match(path: str, prefixes) -> bool:
    return any(match_prefix(path, prefix) for prefix in prefixes)


def environment_match(path: str, project) -> bool:
    return path in project["environment_exact_paths"] or any(
        path.endswith(suffix) for suffix in project["environment_suffixes"]
    )


VALID_FILE_STATUSES = {"added", "modified", "removed", "renamed", "copied", "changed"}
PROSPECTIVE_WHOLE_INPUT_OVERLAP = "prospective_whole_input_overlap"
INPUT_EQUIVALENCE_HIT = "input_equivalence_hit"
PER_GUARANTEE_CANDIDATE = "per_guarantee_candidate_conditional"
UNKNOWN = "unknown_requires_full_verification"


def unique_in_order(values):
    out = []
    seen = set()
    for value in values:
        if value not in seen:
            seen.add(value)
            out.append(value)
    return out


def changed_input_paths(sample):
    """Return every observable input path and conservative input-integrity issues.

    GitHub represents a rename with the new path in filename and the old path in
    previous_filename. Both sides are verification inputs: the old object was
    removed from its prior protected or dependency path, and the new object was
    added at the new path. Deletions likewise count because filename is the
    removed object, not an irrelevant nonexistent path.
    """
    paths = []
    issues = []
    entries = sample.get("changed_files")
    if not isinstance(entries, list):
        return [], ["changed_files is missing or is not a list"]
    for index, entry in enumerate(entries):
        if not isinstance(entry, dict):
            issues.append(f"changed_files[{index}] is not an object")
            continue
        filename = entry.get("filename")
        status = entry.get("status")
        if not isinstance(filename, str) or not filename:
            issues.append(f"changed_files[{index}] has no filename")
        else:
            paths.append(filename)
        if status not in VALID_FILE_STATUSES:
            issues.append(f"changed_files[{index}] has unknown status {status!r}")
        previous = entry.get("previous_filename")
        if status == "renamed":
            if not isinstance(previous, str) or not previous:
                issues.append(f"changed_files[{index}] is a rename without previous_filename")
            else:
                paths.append(previous)
        elif isinstance(previous, str) and previous:
            paths.append(previous)
    return unique_in_order(paths), issues


def changed_file_integrity(sample, entries_count, input_path_count):
    issues = []
    completeness = sample.get("changed_file_completeness")
    if not isinstance(completeness, dict):
        issues.append("missing changed_file_completeness metadata")
        completeness = {}
    if completeness.get("status") != "verified":
        issues.append(f"changed-file completeness is {completeness.get('status', 'missing')!r}, not verified")
    if completeness.get("verified_at_revisions") is not True:
        issues.append("changed-file list was not verified at the frozen base/head revisions")
    for key in ("api_changed_files", "manifest_entries", "git_diff_entries"):
        value = completeness.get(key)
        if not isinstance(value, int) or value < 0:
            issues.append(f"changed-file completeness has invalid {key}")
    if isinstance(completeness.get("api_changed_files"), int) and completeness["api_changed_files"] != entries_count:
        issues.append(f"API changed-file count {completeness['api_changed_files']} does not match manifest entries {entries_count}")
    if isinstance(completeness.get("manifest_entries"), int) and completeness["manifest_entries"] != entries_count:
        issues.append(f"recorded manifest entry count {completeness['manifest_entries']} does not match entries {entries_count}")
    if isinstance(completeness.get("git_diff_entries"), int) and completeness["git_diff_entries"] != entries_count:
        issues.append(f"frozen-revision git diff count {completeness['git_diff_entries']} does not match manifest entries {entries_count}")
    return {
        "complete": not issues,
        "issues": issues,
        "entries": entries_count,
        "input_paths": input_path_count,
        "completeness": completeness,
    }


def classify_sample(sample, project, global_rules):
    paths, malformed_input_issues = changed_input_paths(sample)
    entries = sample.get("changed_files") if isinstance(sample.get("changed_files"), list) else []
    integrity = changed_file_integrity(sample, len(entries), len(paths))
    integrity["issues"] = malformed_input_issues + integrity["issues"]
    integrity["complete"] = not integrity["issues"]

    policy_hits = [p for p in paths if any_match(p, global_rules["policy_prefixes"])]
    proof_hits = [p for p in paths if any_match(p, global_rules["proof_prefixes"])]
    environment_hits = [p for p in paths if environment_match(p, project)]
    dependency_hits = [p for p in paths if any_match(p, project["guarantee_dependency_prefixes"])]
    verification_hits = [p for p in paths if any_match(p, project["verification_input_prefixes"])]

    unit_overlap = {}
    for unit in project["target_units"]:
        unit_overlap[unit["id"]] = [p for p in paths if any_match(p, unit["paths"])]

    dependency_hit_set = set(dependency_hits)
    direct_hit_set = set(p for hits in unit_overlap.values() for p in hits)
    shared_dependency_hits = sorted(dependency_hit_set - direct_hit_set)
    global_blocker_hits = sorted(set(policy_hits + proof_hits + environment_hits + shared_dependency_hits))
    affected_units = sorted(unit for unit, hits in unit_overlap.items() if hits)
    verification_only_hits = sorted(set(verification_hits) - dependency_hit_set)

    whole_overlay_clear = not (global_blocker_hits or dependency_hits or verification_hits)
    exact_observable_inputs_match = sample.get("exact_observable_inputs_match") is True
    input_unknown = not integrity["complete"]

    guarantee_rows = []
    for unit in project["target_units"]:
        unit_unknown = input_unknown or bool(global_blocker_hits or shared_dependency_hits or unit_overlap[unit["id"]])
        # A dependency entry that is not assigned to one unit is shared evidence:
        # without compiler/proof dependency evidence it contaminates every guarantee.
        if unit_unknown:
            status = UNKNOWN
            reason = "input completeness, target, shared dependency, policy, proof, or runtime input is unknown or changed"
        elif whole_overlay_clear and exact_observable_inputs_match:
            status = INPUT_EQUIVALENCE_HIT
            reason = "exact observable inputs match"
        elif whole_overlay_clear:
            status = PROSPECTIVE_WHOLE_INPUT_OVERLAP
            reason = "no changed file in the conservative path overlay; exact observable input evidence is absent"
        else:
            status = PER_GUARANTEE_CANDIDATE
            reason = "guarantee dependency overlay unchanged, but other verification inputs changed"
        guarantee_rows.append({
            "unit": unit["id"],
            "guarantees": unit["guarantees"],
            "status": status,
            "reason": reason,
            "direct_overlap": unit_overlap[unit["id"]],
        })

    candidate_guarantees = sum(row["guarantees"] for row in guarantee_rows if row["status"] == PER_GUARANTEE_CANDIDATE)
    prospective_guarantees = sum(row["guarantees"] for row in guarantee_rows if row["status"] == PROSPECTIVE_WHOLE_INPUT_OVERLAP)
    exact_guarantees = sum(row["guarantees"] for row in guarantee_rows if row["status"] == INPUT_EQUIVALENCE_HIT)
    unknown_guarantees = sum(row["guarantees"] for row in guarantee_rows if row["status"] == UNKNOWN)

    if input_unknown or global_blocker_hits or dependency_hits:
        sample_class = UNKNOWN
    elif verification_hits:
        sample_class = PER_GUARANTEE_CANDIDATE
    elif exact_observable_inputs_match:
        sample_class = INPUT_EQUIVALENCE_HIT
    else:
        sample_class = PROSPECTIVE_WHOLE_INPUT_OVERLAP

    return {
        "id": sample["id"],
        "project": sample["project"],
        "repository": sample["repository"] if "repository" in sample else project["repository"],
        "language": project["language"],
        "pr": sample["pr"],
        "title": sample["title"],
        "base_sha": sample["base_sha"],
        "head_sha": sample["head_sha"],
        "edit_class": sample["edit_class"],
        "control_role": sample["control_role"],
        "selection": sample["selection"],
        "cohort": sample.get("cohort", "legacy_unseparated"),
        "sample_kind": sample.get("sample_kind", "evaluation"),
        "classification": sample_class,
        "prospective_whole_input_overlap": sample_class in {PROSPECTIVE_WHOLE_INPUT_OVERLAP, INPUT_EQUIVALENCE_HIT},
        "exact_observable_inputs_match": exact_observable_inputs_match,
        "input_integrity": integrity,
        "changed_file_count": len(entries),
        "input_path_count": len(paths),
        "policy_hits": policy_hits,
        "proof_hits": proof_hits,
        "environment_hits": environment_hits,
        "dependency_hits": dependency_hits,
        "shared_dependency_hits": shared_dependency_hits,
        "verification_only_hits": verification_only_hits,
        "affected_units": affected_units,
        "guarantees": guarantee_rows,
        "guarantee_status_counts": {
            INPUT_EQUIVALENCE_HIT: exact_guarantees,
            PROSPECTIVE_WHOLE_INPUT_OVERLAP: prospective_guarantees,
            PER_GUARANTEE_CANDIDATE: candidate_guarantees,
            UNKNOWN: unknown_guarantees,
        },
        "trusted_record": {
            "signed_per_guarantee_record_available": False,
            "signed_image_provenance_available": True,
            "reason": "v0.3.2 signs toolchain image provenance, but report.json/replay_context is unsigned report metadata and contains no input digest or per-guarantee trusted record",
        },
    }


def load_costs(evidence_dir):
    summary = json.loads((evidence_dir / "benchmark-summary.json").read_text())
    out = {}
    for language, case in (("rust", "rust-clean"), ("typescript", "ts-clean")):
        data = summary["cases"][case]["after"]
        actions = data["action_step_seconds"]
        reports = data["report_total_seconds"]
        overhead = [a - r for a, r in zip(actions, reports)]
        phase_medians = {}
        report_files = sorted((evidence_dir / "reports").glob(f"after-{'rust' if language == 'rust' else 'ts'}-clean-s*-r1.json"))
        phase_lists = defaultdict(list)
        for file in report_files:
            report = json.loads(file.read_text())
            for phase, value in report.get("timings_seconds", {}).items():
                phase_lists[phase].append(value)
        phase_medians = {phase: median(values) for phase, values in sorted(phase_lists.items())}
        failing = summary["cases"][f"{'rust' if language == 'rust' else 'ts'}-failing"]["after"]
        out[language] = {
            "case": case,
            "samples": data["samples"],
            "action_seconds": actions,
            "verifier_seconds": reports,
            "median_action_seconds": median(actions),
            "median_verifier_seconds": median(reports),
            "median_unattributed_action_minus_verifier_seconds": median(overhead),
            "unattributed_action_minus_verifier_seconds": overhead,
            "phase_medians_seconds": phase_medians,
            "failing_median_action_seconds": median(failing["action_step_seconds"]),
            "failing_median_verifier_seconds": median(failing["report_total_seconds"]),
        }
    return out


def validate_controls(manifest, evidence_dir, rows):
    results = []

    def row_for(sample_id):
        return next((r for r in rows if r["id"] == sample_id), None)

    for control in manifest["negative_controls"]:
        cid = control["id"]
        ok = False
        detail = ""
        if "sample" in control:
            row = row_for(control["sample"])
            ok = bool(row and row["classification"] == "unknown_requires_full_verification")
            detail = f"classification={row['classification'] if row else 'missing'}"
            if cid == "remeda-pr1281-comment-only":
                detail += "; target-file comment edits remain unknown rather than assumed equivalent"
        else:
            report = json.loads((evidence_dir.parent / control["evidence"]).read_text()) if not control["evidence"].startswith("evidence/") else json.loads((evidence_dir.parent / control["evidence"]).read_text())
            statuses = {f"{g['target']}/{g['guarantee']}": g["status"] for g in report["guarantees"]}
            if cid == "v032-rust-failing":
                ok = statuses.get("fees/fee-capped") == "unproven" and statuses.get("fees/zero-amount") == "unproven" and statuses.get("transfer/conservation") == "verified" and statuses.get("transfer/rejects-overdraft") == "verified"
            elif cid == "v032-ts-failing":
                ok = all(statuses.get(x) == "unproven" for x in ("tick-spacing/positive", "pricing/on-a-tick", "pricing/bounded-drift")) and all(statuses.get(x) == "verified" for x in ("spending-phase/last-started", "spending-phase/earliest-before-any"))
            detail = json.dumps(statuses, sort_keys=True)
        results.append({"id": cid, "expected": control["expected"], "ok": ok, "detail": detail})
    return results


def sample_estimates(row, cost):
    """Return screening ceilings and explicitly modeled estimates for one row.

    Guarantee-count weighting is a model, never a provable upper bound: guarantee
    rows are not known to have equal cost, and overlapping TypeScript lanes mean
    removing one row need not move the critical path.
    """
    total_units = sum(x["guarantees"] for x in row["guarantees"])
    candidate_fraction = row["guarantee_status_counts"][PER_GUARANTEE_CANDIDATE] / total_units if total_units else 0
    whole_overlay = row["classification"] in {PROSPECTIVE_WHOLE_INPUT_OVERLAP, INPUT_EQUIVALENCE_HIT}
    return {
        "whole_sample_verifier_ceiling": cost["median_verifier_seconds"] if whole_overlay else 0.0,
        "whole_sample_action_ceiling": cost["median_action_seconds"] if whole_overlay else 0.0,
        "modeled_guarantee_weighted_verifier": (cost["median_verifier_seconds"] if whole_overlay else 0.0) + cost["median_verifier_seconds"] * candidate_fraction,
        "modeled_guarantee_weighted_proof_lane": (cost["phase_medians_seconds"].get("proofs", 0.0) if whole_overlay else 0.0) + cost["phase_medians_seconds"].get("proofs", 0.0) * candidate_fraction,
    }


def percent(part, whole):
    return round(100 * part / whole, 1) if whole else 0.0


def wilson_interval(successes, total, z=1.959963984540054):
    if total == 0:
        return [0.0, 0.0]
    p = successes / total
    z2 = z * z
    center = (p + z2 / (2 * total)) / (1 + z2 / total)
    margin = z * ((p * (1 - p) / total + z2 / (4 * total * total)) ** 0.5) / (1 + z2 / total)
    return [round(max(0.0, center - margin), 3), round(min(1.0, center + margin), 3)]


def summarize_rows(rows, cost):
    sample_counts = Counter(row["classification"] for row in rows)
    guarantee_counts = Counter()
    for row in rows:
        guarantee_counts.update(row["guarantee_status_counts"])
    n = len(rows)
    baseline_verifier = n * cost["median_verifier_seconds"]
    baseline_action = n * cost["median_action_seconds"]
    whole_verifier = 0.0
    whole_action = 0.0
    modeled_verifier = 0.0
    modeled_proof_lane = 0.0
    for row in rows:
        estimate = sample_estimates(row, cost)
        whole_verifier += estimate["whole_sample_verifier_ceiling"]
        whole_action += estimate["whole_sample_action_ceiling"]
        modeled_verifier += estimate["modeled_guarantee_weighted_verifier"]
        modeled_proof_lane += estimate["modeled_guarantee_weighted_proof_lane"]
    prospective = sample_counts.get(PROSPECTIVE_WHOLE_INPUT_OVERLAP, 0)
    exact = sample_counts.get(INPUT_EQUIVALENCE_HIT, 0)
    overlap = prospective + exact
    verified_completeness = sum(1 for row in rows if row["input_integrity"]["complete"])
    return {
        "samples": n,
        "sample_classification_counts": dict(sample_counts),
        "guarantee_rows": sum(guarantee_counts.values()),
        "guarantee_status_counts": dict(guarantee_counts),
        "verified_changed_file_completeness": verified_completeness,
        "prospective_whole_input_overlaps": prospective,
        "exact_input_equivalence_hits": exact,
        "whole_input_overlap_rate": round(overlap / n, 3) if n else 0.0,
        "whole_input_overlap_wilson95": wilson_interval(overlap, n),
        "baseline_verifier_seconds": round(baseline_verifier, 1),
        "baseline_action_seconds": round(baseline_action, 1),
        "absolute_verifier_ceiling_window_seconds": round(baseline_verifier, 1),
        "absolute_verifier_ceiling_per_cold_action_seconds": round(cost["median_verifier_seconds"], 1),
        "absolute_action_ceiling_window_seconds": round(baseline_action, 1),
        "absolute_action_ceiling_per_cold_action_seconds": round(cost["median_action_seconds"], 1),
        "whole_sample_verifier_ceiling_window_seconds": round(whole_verifier, 1),
        "whole_sample_verifier_ceiling_per_cold_action_seconds": round(whole_verifier / n, 1) if n else 0.0,
        "whole_sample_verifier_ceiling_percent_of_cold": percent(whole_verifier, baseline_verifier),
        "whole_sample_action_ceiling_window_seconds": round(whole_action, 1),
        "whole_sample_action_ceiling_per_cold_action_seconds": round(whole_action / n, 1) if n else 0.0,
        "whole_sample_action_ceiling_percent_of_cold": percent(whole_action, baseline_action),
        "modeled_guarantee_weighted_verifier_window_seconds": round(modeled_verifier, 1),
        "modeled_guarantee_weighted_verifier_per_cold_action_seconds": round(modeled_verifier / n, 1) if n else 0.0,
        "modeled_guarantee_weighted_verifier_percent_of_cold": percent(modeled_verifier, baseline_verifier),
        "modeled_guarantee_weighted_proof_lane_window_seconds": round(modeled_proof_lane, 1),
        "modeled_guarantee_weighted_proof_lane_per_cold_action_seconds": round(modeled_proof_lane / n, 1) if n else 0.0,
        "conservative_realized_seconds_today": 0.0,
        "signed_trusted_record_availability_percent": 0.0,
    }


def pilot_verdict(summary, manifest):
    rule = {}
    plan_path = manifest.get("real_history_window_plan_file")
    if plan_path:
        try:
            rule = json.loads((ROOT / plan_path).read_text()).get("pilot_decision_rule_predeclared", {})
        except OSError:
            rule = {}
    required_completeness = 19 if summary["samples"] == 20 else summary["samples"]
    checks = {
        "changed_file_completeness_at_least_19_of_20": summary["verified_changed_file_completeness"] >= required_completeness,
        "prospective_overlap_at_least_20_percent": summary["whole_input_overlap_rate"] >= 0.20,
        "modeled_verifier_estimate_at_least_10_percent_of_cold": summary["modeled_guarantee_weighted_verifier_percent_of_cold"] >= 10.0,
    }
    return {
        "verdict": "GO" if all(checks.values()) else "NO-GO",
        "checks": checks,
        "rule": rule.get("rule", "predeclared rule unavailable"),
        "rationale": rule.get("why", ""),
    }


def aggregate(rows, projects, costs):
    sample_counts = Counter(row["classification"] for row in rows)
    guarantee_counts = Counter()
    for row in rows:
        guarantee_counts.update(row["guarantee_status_counts"])

    grouped = defaultdict(list)
    for row in rows:
        grouped[(row.get("cohort", "legacy_unseparated"), row["language"])].append(row)
    by_cohort_language = {}
    for (cohort, language), items in sorted(grouped.items()):
        by_cohort_language[f"{cohort}/{language}"] = summarize_rows(items, costs[language])

    real_history = {}
    for language in ("rust", "typescript"):
        items = [r for r in rows if r["language"] == language and r.get("cohort") == "real_history_consecutive_window"]
        real_history[language] = summarize_rows(items, costs[language])

    by_edit_class = {}
    edit_grouped = defaultdict(list)
    for row in rows:
        edit_grouped[(row["language"], row["edit_class"])].append(row)
    for (language, edit_class), items in sorted(edit_grouped.items()):
        by_edit_class[f"{language}/{edit_class}"] = summarize_rows(items, costs[language])

    return {
        "sample_classification_counts": dict(sample_counts),
        "guarantee_status_counts": dict(guarantee_counts),
        "real_history_per_language": real_history,
        "by_cohort_language": by_cohort_language,
        "by_language_edit_class": by_edit_class,
    }


def missing_inputs(rows, projects):
    ts_rows = [row for row in rows if row["language"] == "typescript"]
    ts_projects = sorted({row["project"] for row in ts_rows})
    all_projects = sorted({row["project"] for row in rows})
    entries = {
        "signed trusted per-guarantee record": (len(rows), len(all_projects)),
        "exact transitive dependency/extraction input digest": (len(rows), len(all_projects)),
        "proof-module dependency evidence": (len(rows), len(all_projects)),
        "per-guarantee/critical-path timing evidence": (len(rows), len(all_projects)),
        "caller/coverage/strength control input digest": (len(ts_rows), len(ts_projects)),
        "Node behavior/runtime identity digest": (len(ts_rows), len(ts_projects)),
        "approved-recheck trust evidence for exact-head policy transitions": (len(rows), len(all_projects)),
        "action step decomposition (checkout/provenance/pull/verify/upload)": (len(rows), len(all_projects)),
        "merge-queue merge-commit context versus PR head snapshot": (len(rows), len(all_projects)),
        "upstream-specific cold verification cost": (len(rows), len(all_projects)),
    }
    return {
        "counts": {key: {"samples": value[0], "projects": value[1]} for key, value in entries.items()},
        "project_limitations": {p["id"]: list(p["evidence_limitations"]) for p in projects},
    }


def cost_row(costs, language):
    return costs[language]


def render_report(results, manifest):
    agg = results["aggregate"]
    real = agg["real_history_per_language"]
    costs = results["costs"]
    lines = []
    cohort_counts = Counter(s.get("cohort", "legacy_unseparated") for s in manifest["samples"])
    project_repositories = {p["id"]: p["repository"] for p in manifest["projects"]}
    sample_key = lambda s: (s.get("repository") or project_repositories.get(s.get("project")), s.get("pr"))
    real_keys = {sample_key(s) for s in manifest["samples"] if s.get("cohort") == "real_history_consecutive_window"}
    legacy_keys = {sample_key(s) for s in manifest["samples"] if s.get("cohort") == "purposive_typescript_edge_enriched"}
    cohort_overlap = len(real_keys & legacy_keys)
    lines += [
        "# Retrospective pilot: trusted per-guarantee verification records",
        "",
        "This is an offline, read-only retrospective against frozen public history and ProofCI v0.3.2 cost evidence. It does not implement reuse, write a cache, fork a project, add a service, activate a production gate, or do proof-bundle work.",
        "",
        "## Verdict",
        "",
        "Reusable per-guarantee records still cannot be justified from existing artifacts: signed trusted records are absent, so conservative realized saving is **0 seconds**. The new consecutive real-history windows are screening evidence only. Path-disjoint rows are **prospective overlaps**, not input-equivalence hits, because no exact observable input digest exists to compare.",
        "",
        "## Frozen sample and separation",
        "",
        f"- Frozen at: `{manifest['frozen_at_utc']}`; original purposive sample freeze: `{manifest.get('original_frozen_at_utc', 'unknown')}`.",
        f"- Rows: {len(manifest['samples'])} total = {cohort_counts.get('real_history_consecutive_window', 0)} predeclared consecutive real-history rows + {cohort_counts.get('purposive_typescript_edge_enriched', 0)} legacy purposive TypeScript edge rows + {cohort_counts.get('owned_rust_control', 0)} owned Rust controls + {cohort_counts.get('upstream_negative_control', 0)} separated upstream negative-control row.",
        f"- Real-history rows are reported only per language. Legacy purposive rows and controls are preserved but separated; they are not population evidence. {cohort_overlap} remeda PRs naturally appear both in the consecutive window and the preserved purposive legacy cohort; cohorts are never pooled, so they are not double-counted.",
        "- Every row carries exact base/head commit IDs. Changed-file lists are complete only when the paginated GitHub PR file entries, the PR `changed_files` count, and a frozen-revision git diff count all agree.",
        "",
        "## Predeclared consecutive windows",
        "",
        "Window membership was fixed in `real-history-window-plan.json` before file hits were classified: the 20 most recently merged non-draft PRs at or before `2026-12-06T22:00:00Z`, in merge order, with no hit-based exclusion or substitution.",
        "",
        "| language | upstream | overlay version | merged range | consecutive cross-check | PRs |",
        "|---|---|---|---|---|---|",
    ]
    for window in manifest.get("real_history_windows", []):
        overlay_project = next(p for p in manifest["projects"] if p["repository"] == window["repository"] and p["language"] == window["language"])
        lines.append(
            f"| {window['language']} | `{window['repository']}` | `{overlay_project.get('protected_overlay', {}).get('overlay_version', 'legacy')}` | "
            f"`{window['selected_merge_range'][0]}` … `{window['selected_merge_range'][1]}` | "
            f"{'PASS' if window.get('consecutive_verified') else 'FAIL'} | {', '.join(str(x) for x in window['selected_prs'])} |"
        )
    lines += [
        "",
        "The Rust upstream is `serde-rs/json` at fixture ref `v1.0.156` / commit `bbb495a07e53941da7a80032f1e873dc6ea95872`. The TypeScript upstream is `remeda/remeda` at fixture ref `v2.62.4` / commit `b7d47c0acee6a7ae55f1e2312d275e50a0612e73`, reusing the versioned purry fixture overlay. These are counterfactual protected overlays: upstream never adopted ProofCI. The consecutive cross-check passes only when an independent GitHub merged-date search over the window date range reproduces exactly the same top-20 merge sequence; its query and URLs are frozen in `sample-manifest.json`.",
        "",
        "## Method and conservative unknowns",
        "",
        "The classifier treats path evidence as a screen only. Policy, contract/proof module, runtime/build/lockfile, target, shared dependency, caller, test, coverage, and strength inputs make rows unknown. Rename handling evaluates **both** `filename` (new path) and `previous_filename` (old path); deletions count as changed inputs; unknown or missing file statuses are malformed inputs; paginated-file mismatches, scan truncation, missing completeness metadata, or failed frozen-revision diff verification make the whole row `unknown_requires_full_verification`.",
        "",
        "`prospective_whole_input_overlap` means no old or new changed path intersects the conservative overlay. It is not a hit. A row becomes `input_equivalence_hit` only when exact observable inputs match; no frozen artifact carries the digests needed for that status.",
        "",
        "## Real-history classification",
        "",
        "| language | samples | prospective overlap | conditional candidate | unknown | exact input hit | verified file completeness |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for language in ("rust", "typescript"):
        row = real[language]
        counts = row["sample_classification_counts"]
        lines.append(
            f"| {language} | {row['samples']} | {counts.get(PROSPECTIVE_WHOLE_INPUT_OVERLAP, 0)} | "
            f"{counts.get(PER_GUARANTEE_CANDIDATE, 0)} | {counts.get(UNKNOWN, 0)} | {counts.get(INPUT_EQUIVALENCE_HIT, 0)} | "
            f"{row['verified_changed_file_completeness']}/{row['samples']} |"
        )
    lines += [
        "",
        "Observed prospective-overlap rates use the Wilson interval only as uncertainty display; the rows are consecutive windows, not a claim about all future history.",
        "",
        "| language | prospective rate | Wilson 95% interval |",
        "|---|---:|---:|",
    ]
    for language in ("rust", "typescript"):
        row = real[language]
        lo, hi = row["whole_input_overlap_wilson95"]
        lines.append(f"| {language} | {round(100 * row['whole_input_overlap_rate'], 1)}% | {round(100 * lo, 1)}%–{round(100 * hi, 1)}% |")
    lines += [
        "",
        "## Cost evidence: ceilings versus modeled estimates",
        "",
        f"Costs are the v0.3.2 owned-fixture cold-miss medians, used as a proxy because no upstream-specific ProofCI cost exists. Rust median: {fmt(costs['rust']['median_verifier_seconds'])} verifier seconds and {fmt(costs['rust']['median_action_seconds'])} Action seconds. TypeScript median: {fmt(costs['typescript']['median_verifier_seconds'])} verifier seconds and {fmt(costs['typescript']['median_action_seconds'])} Action seconds. TypeScript verification lanes overlap, so phase durations are never summed.",
        "",
        "Three different quantities are deliberately separate:",
        "",
        "1. **Simple absolute ceiling:** every sample cannot save more than its full cold verifier or Action cost. This is provable but trivial.",
        "2. **Simple whole-sample ceiling:** a prospective whole-input overlap cannot save more than the full cost of that sample, and only if exact observable inputs actually match. Rows requiring full verification contribute zero to this whole-sample ceiling.",
        "3. **Modeled guarantee-weighted estimate:** conditional candidates are weighted by guarantee count. This is only a model, not an upper bound, because guarantees do not have equal measured cost and overlapping lanes may make critical-path saving smaller.",
        "",
        "Window totals and per-cold-Action values are also separate. Dividing by the number of window rows gives the expected value per cold Action under the model; the window total is not a per-Action saving.",
        "",
        "| language | metric | window total s | per cold Action s | percent of one cold run |",
        "|---|---|---:|---:|---:|",
    ]
    for language in ("rust", "typescript"):
        row = real[language]
        for label, prefix, denominator in (
            ("absolute verifier ceiling", "absolute_verifier_ceiling", 100.0),
            ("whole-sample verifier ceiling", "whole_sample_verifier_ceiling", row["whole_sample_verifier_ceiling_percent_of_cold"]),
            ("modeled guarantee-weighted verifier estimate", "modeled_guarantee_weighted_verifier", row["modeled_guarantee_weighted_verifier_percent_of_cold"]),
            ("absolute Action ceiling", "absolute_action_ceiling", 100.0),
            ("whole-sample Action ceiling", "whole_sample_action_ceiling", row["whole_sample_action_ceiling_percent_of_cold"]),
        ):
            lines.append(
                f"| {language} | {label} | {fmt(row[prefix + '_window_seconds'])} | "
                f"{fmt(row[prefix + '_per_cold_action_seconds'])} | {denominator if isinstance(denominator, float) and denominator == 100.0 else denominator}% |"
            )
    lines += [
        "",
        "The modeled verifier estimate includes full-sample cost for prospective overlaps plus guarantee-count-weighted conditional candidates. It is not evidence that the critical path would fall by that amount. Conservative realized saving today remains 0 because signed trusted records and exact input digests are unavailable.",
        "",
        "## Representative pilot go/no-go",
        "",
        "The decision rule was predeclared before hit classification in `real-history-window-plan.json`; it is a product threshold for whether expensive pilot instrumentation is worth doing, not a correctness proof.",
        "",
        "| language | verdict | completeness check | prospective overlap check | modeled estimate check |",
        "|---|---|---|---|---|",
    ]
    verdicts = {}
    for language in ("rust", "typescript"):
        verdict = pilot_verdict(real[language], manifest)
        verdicts[language] = verdict
        lines.append(
            f"| {language} | **{verdict['verdict']}** | {'PASS' if verdict['checks']['changed_file_completeness_at_least_19_of_20'] else 'FAIL'} | "
            f"{'PASS' if verdict['checks']['prospective_overlap_at_least_20_percent'] else 'FAIL'} | {'PASS' if verdict['checks']['modeled_verifier_estimate_at_least_10_percent_of_cold'] else 'FAIL'} |"
        )
    lines += [
        "",
        f"Rust verdict: **{verdicts['rust']['verdict']}** for representative pilot testing. TypeScript verdict: **{verdicts['typescript']['verdict']}** for representative pilot testing.",
        "",
        "## Cohort separation",
        "",
        "| cohort/language | samples | prospective | conditional | unknown | exact hits | verified completeness |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for key, row in agg["by_cohort_language"].items():
        counts = row["sample_classification_counts"]
        lines.append(
            f"| {key} | {row['samples']} | {counts.get(PROSPECTIVE_WHOLE_INPUT_OVERLAP, 0)} | {counts.get(PER_GUARANTEE_CANDIDATE, 0)} | "
            f"{counts.get(UNKNOWN, 0)} | {counts.get(INPUT_EQUIVALENCE_HIT, 0)} | {row['verified_changed_file_completeness']}/{row['samples']} |"
        )
    lines += [
        "",
        "The owned Rust demo rows remain controls. The legacy TypeScript rows remain purposively edge-enriched and biased; neither cohort is pooled with the consecutive windows.",
        "",
        "### Median phase evidence (not additive)",
        "",
        "| language | extract | equivalence | bridge | contract | vacuity | proofs | mutation | critical-path total |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for language in ("rust", "typescript"):
        phases = costs[language]["phase_medians_seconds"]
        lines.append(
            f"| {language} | {fmt(phases.get('extract', 0))} | {fmt(phases.get('equivalence', 0))} | {fmt(phases.get('bridge', 0))} | "
            f"{fmt(phases.get('contract', 0))} | {fmt(phases.get('vacuity', 0))} | {fmt(phases.get('proofs', 0))} | "
            f"{fmt(phases.get('mutation', 0))} | {fmt(phases.get('total', 0))} |"
        )
    lines += [
        "",
        "### Per-sample classifications",
        "",
        "X/P/C/U counts are exact-input-hit, prospective-overlap, conditional-candidate, and unknown guarantee counts. Path hits are screening evidence only.",
        "",
        "| sample | cohort | classification | guarantees X/P/C/U | policy/proof/env hits | dep/shared hits | verification-only hits | affected units |",
        "|---|---|---|---|---:|---:|---:|---|",
    ]
    for row in results["classifications"]:
        gc = row["guarantee_status_counts"]
        units = ",".join(row["affected_units"]) or "none"
        lines.append(
            f"| `{row['id']}` | {row['cohort']} | `{row['classification']}` | "
            f"{gc.get(INPUT_EQUIVALENCE_HIT, 0)}/{gc.get(PROSPECTIVE_WHOLE_INPUT_OVERLAP, 0)}/{gc.get(PER_GUARANTEE_CANDIDATE, 0)}/{gc.get(UNKNOWN, 0)} | "
            f"{len(row['policy_hits'])}/{len(row['proof_hits'])}/{len(row['environment_hits'])} | "
            f"{len(row['dependency_hits'])}/{len(row['shared_dependency_hits'])} | {len(row['verification_only_hits'])} | {units} |"
        )
    lines += [
        "",
        "## Negative controls",
        "",
        "| control | result | evidence |",
        "|---|---|---|",
    ]
    for control in results["negative_controls"]:
        lines.append(f"| `{control['id']}` | {'PASS' if control['ok'] else 'FAIL'} | {control['detail']} |")
    lines += [
        "",
        "The full v0.3.2 failing reports still show per-guarantee outcome asymmetry, but those reports do not supply trusted input digests or signed verdict records.",
        "",
        "## Exact sources",
        "",
        "Primary frozen inputs are exact immutable objects in `sample-manifest.json`: each row stores the GitHub PR detail URL, paginated file URLs, PR HTML URL, base SHA, head SHA, merge SHA, merge timestamp, frozen-diff merge base, entry counts, and verification status. The selection scan URLs are in `real_history_windows[].selection_scan_pages`.",
        "",
        "| window | PR | merged at | base SHA | head SHA |",
        "|---|---:|---|---|---|",
    ]
    for window in manifest.get("real_history_windows", []):
        for row in window["rows"]:
            lines.append(f"| `{window['id']}` | {row['pr']} | `{row['merged_at']}` | `{row['base_sha']}` | `{row['head_sha']}` |")
    lines += [
        "",
        "## Missing inputs preventing a defensible reuse claim",
        "",
        "| missing input | samples | projects |",
        "|---|---:|---:|",
    ]
    for key, count in sorted(results["missing_inputs"]["counts"].items()):
        lines.append(f"| {key} | {count['samples']} | {count['projects']} |")
    lines += [
        "",
        "Upstream repositories never adopted ProofCI, so their rows are counterfactual: protected policy, contracts, proof modules, planted-mutant policy, dependency manifests, exact verification roots, and upstream-specific cold costs did not exist in that history. The consecutive windows therefore screen whether further representative pilot instrumentation is justified; they do not measure savings that occurred or prove that reuse is sound.",
        "",
        "## Reproduce",
        "",
        "```sh",
        "cd experiments/verification-reuse-retrospective",
        "python3 analyze.py --check",
        "python3 -m unittest test_analyze.py -v",
        "```",
        "",
        "`analyze.py --check` uses only committed files in this directory, writes nothing, and exits nonzero if controls or generated outputs drift. `collect-real-history.py` is the network-using generator used to freeze the manifest; it is not part of the offline check. It verifies file completeness in disposable blobless upstream clones and never writes a production cache.",
    ]
    return "\n".join(lines) + "\n"


def sha256_text(text):
    return hashlib.sha256(text.encode()).hexdigest()


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="validate controls and deterministic regeneration")
    args = parser.parse_args(argv)

    manifest_path = ROOT / "sample-manifest.json"
    manifest = json.loads(manifest_path.read_text())
    projects = manifest["projects"]
    by_project = {p["id"]: p for p in projects}
    costs = load_costs(ROOT / "evidence")

    rows = []
    for sample in manifest["samples"]:
        rows.append(classify_sample(sample, by_project[sample["project"]], manifest["global_rules"]))

    controls = validate_controls(manifest, ROOT / "evidence", rows)
    aggregate_result = aggregate(rows, projects, costs)
    results = {
        "schema_version": 2,
        "manifest_sha256": hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
        "classifications": rows,
        "negative_controls": controls,
        "aggregate": aggregate_result,
        "costs": costs,
        "missing_inputs": missing_inputs(rows, projects),
    }
    results_json = json.dumps(results, indent=2, sort_keys=True) + "\n"
    # Render before inserting the result hash so the report is deterministic.
    report = render_report(results, manifest)
    results["report_sha256"] = sha256_text(report)
    results_json = json.dumps(results, indent=2, sort_keys=True) + "\n"

    previous_results = (ROOT / "results.json").read_text() if (ROOT / "results.json").is_file() else None
    previous_report = (ROOT / "report.md").read_text() if (ROOT / "report.md").is_file() else None
    changed = previous_results != results_json or previous_report != report

    if not args.check:
        (ROOT / "results.json").write_text(results_json)
        (ROOT / "report.md").write_text(report)

    failed = [c for c in controls if not c["ok"]]
    print(f"samples={len(rows)} controls={len(controls)} failed_controls={len(failed)}")
    print("classifications=" + json.dumps(aggregate_result["sample_classification_counts"], sort_keys=True))
    print("report_sha256=" + sha256_text(report))
    print("results_sha256=" + hashlib.sha256(results_json.encode()).hexdigest())
    if args.check and changed:
        print("generated outputs differ from the committed files before regeneration", file=sys.stderr)
        return 1
    if args.check and failed:
        for control in failed:
            print(f"control failed: {control['id']}: {control['detail']}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
