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


def file_entries(sample):
    for entry in sample["changed_files"]:
        yield entry["filename"], entry


def classify_sample(sample, project, global_rules):
    paths = [path for path, _ in file_entries(sample)]
    policy_hits = [p for p in paths if any_match(p, global_rules["policy_prefixes"])]
    proof_hits = [p for p in paths if any_match(p, global_rules["proof_prefixes"])]
    environment_hits = [p for p in paths if environment_match(p, project)]
    dependency_hits = [p for p in paths if any_match(p, project["guarantee_dependency_prefixes"])]
    verification_hits = [p for p in paths if any_match(p, project["verification_input_prefixes"])]

    unit_overlap = {}
    unit_paths = {}
    for unit in project["target_units"]:
        hits = [p for p in paths if any_match(p, unit["paths"])]
        unit_overlap[unit["id"]] = hits
        unit_paths[unit["id"]] = list(unit["paths"])

    dependency_hit_set = set(dependency_hits)
    direct_hit_set = set(p for hits in unit_overlap.values() for p in hits)
    shared_dependency_hits = sorted(dependency_hit_set - direct_hit_set)
    global_blocker_hits = sorted(set(policy_hits + proof_hits + environment_hits + shared_dependency_hits))
    affected_units = sorted(unit for unit, hits in unit_overlap.items() if hits)
    verification_only_hits = sorted(set(verification_hits) - dependency_hit_set)

    guarantee_rows = []
    whole_pr = not (global_blocker_hits or dependency_hits or verification_hits)
    for unit in project["target_units"]:
        unit_unknown = bool(global_blocker_hits or shared_dependency_hits or unit_overlap[unit["id"]])
        # A dependency entry that is not assigned to one unit is shared evidence:
        # without compiler/proof dependency evidence it contaminates every guarantee.
        if unit_unknown:
            status = "unknown_requires_full_verification"
            reason = "target, shared dependency, policy, proof, or runtime input changed"
        elif whole_pr:
            status = "whole_input_hit_input_equivalence"
            reason = "no changed file in the conservative verification-input overlay"
        else:
            status = "per_guarantee_candidate_conditional"
            reason = "guarantee dependency overlay unchanged, but other verification inputs changed"
        guarantee_rows.append({
            "unit": unit["id"],
            "guarantees": unit["guarantees"],
            "status": status,
            "reason": reason,
            "direct_overlap": unit_overlap[unit["id"]],
        })

    candidate_guarantees = sum(row["guarantees"] for row in guarantee_rows if row["status"] == "per_guarantee_candidate_conditional")
    whole_guarantees = sum(row["guarantees"] for row in guarantee_rows if row["status"] == "whole_input_hit_input_equivalence")
    unknown_guarantees = sum(row["guarantees"] for row in guarantee_rows if row["status"] == "unknown_requires_full_verification")

    if global_blocker_hits or dependency_hits:
        sample_class = "unknown_requires_full_verification"
    elif verification_hits:
        sample_class = "per_guarantee_candidate_conditional"
    else:
        sample_class = "conservative_whole_input_hit_input_equivalence"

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
        "classification": sample_class,
        "image_avoidance_upper_bound": whole_pr,
        "changed_file_count": len(paths),
        "policy_hits": policy_hits,
        "proof_hits": proof_hits,
        "environment_hits": environment_hits,
        "dependency_hits": dependency_hits,
        "shared_dependency_hits": shared_dependency_hits,
        "verification_only_hits": verification_only_hits,
        "affected_units": affected_units,
        "guarantees": guarantee_rows,
        "guarantee_status_counts": {
            "whole_input_hit_input_equivalence": whole_guarantees,
            "per_guarantee_candidate_conditional": candidate_guarantees,
            "unknown_requires_full_verification": unknown_guarantees,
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


def sample_upper_bounds(row, cost):
    total_units = sum(x["guarantees"] for x in row["guarantees"])
    candidate_fraction = row["guarantee_status_counts"]["per_guarantee_candidate_conditional"] / total_units if total_units else 0
    if row["classification"] == "conservative_whole_input_hit_input_equivalence":
        return {
            "strict_input_verifier": cost["median_verifier_seconds"],
            "optimistic_verifier": cost["median_verifier_seconds"],
            "whole_image_action": cost["median_action_seconds"],
            "proof_lane_ceiling": 0.0,
        }
    return {
        "strict_input_verifier": 0.0,
        "optimistic_verifier": cost["median_verifier_seconds"] * candidate_fraction,
        "whole_image_action": 0.0,
        "proof_lane_ceiling": cost["phase_medians_seconds"].get("proofs", 0.0) * candidate_fraction,
    }


def aggregate(rows, projects, costs):
    sample_counts = Counter(row["classification"] for row in rows)
    guarantee_counts = Counter()
    for row in rows:
        guarantee_counts.update(row["guarantee_status_counts"])

    per_language = {}
    for language in ("rust", "typescript"):
        lang_rows = [r for r in rows if r["language"] == language]
        gc = Counter()
        for row in lang_rows:
            gc.update(row["guarantee_status_counts"])
        total_guarantee_rows = sum(gc.values())
        cost = costs[language]
        strict_input_verifier = 0.0
        optimistic_verifier = 0.0
        optimistic_action_image_avoidance = 0.0
        phase_attributed_ceiling = 0.0
        for row in lang_rows:
            upper = sample_upper_bounds(row, cost)
            strict_input_verifier += upper["strict_input_verifier"]
            optimistic_verifier += upper["optimistic_verifier"]
            optimistic_action_image_avoidance += upper["whole_image_action"]
            phase_attributed_ceiling += upper["proof_lane_ceiling"]
        baseline_verifier = len(lang_rows) * cost["median_verifier_seconds"]
        baseline_action = len(lang_rows) * cost["median_action_seconds"]
        per_language[language] = {
            "samples": len(lang_rows),
            "sample_classification_counts": dict(Counter(r["classification"] for r in lang_rows)),
            "guarantee_rows": total_guarantee_rows,
            "guarantee_status_counts": dict(gc),
            "cost": cost,
            "baseline_verifier_seconds": round(baseline_verifier, 1),
            "baseline_action_seconds": round(baseline_action, 1),
            "strict_input_verifier_seconds": round(strict_input_verifier, 1),
            "strict_input_verifier_percent": round(100 * strict_input_verifier / baseline_verifier, 1) if baseline_verifier else 0.0,
            "optimistic_upper_bound_verifier_seconds": round(optimistic_verifier, 1),
            "optimistic_upper_bound_verifier_percent": round(100 * optimistic_verifier / baseline_verifier, 1) if baseline_verifier else 0.0,
            "optimistic_upper_bound_whole_image_action_seconds": round(optimistic_action_image_avoidance, 1),
            "optimistic_upper_bound_whole_image_action_percent": round(100 * optimistic_action_image_avoidance / baseline_action, 1) if baseline_action else 0.0,
            "phase_attributed_proof_lane_ceiling_seconds": round(phase_attributed_ceiling, 1),
            "conservative_realized_seconds_today": 0.0,
            "conservative_realized_percent_today": 0.0,
            "signed_trusted_record_availability_percent": 0.0,
        }

    by_edit_class = {}
    grouped = defaultdict(list)
    for row in rows:
        grouped[(row["language"], row["edit_class"])].append(row)
    for (language, edit_class), items in sorted(grouped.items()):
        gc = Counter()
        cost = costs[language]
        strict_input_verifier = 0.0
        optimistic_verifier = 0.0
        whole_image_action = 0.0
        for row in items:
            gc.update(row["guarantee_status_counts"])
            upper = sample_upper_bounds(row, cost)
            strict_input_verifier += upper["strict_input_verifier"]
            optimistic_verifier += upper["optimistic_verifier"]
            whole_image_action += upper["whole_image_action"]
        baseline_verifier = len(items) * cost["median_verifier_seconds"]
        baseline_action = len(items) * cost["median_action_seconds"]
        by_edit_class[f"{language}/{edit_class}"] = {
            "samples": len(items),
            "sample_classifications": dict(Counter(r["classification"] for r in items)),
            "guarantee_status_counts": dict(gc),
            "image_avoidance_upper_bound_samples": sum(1 for r in items if r["image_avoidance_upper_bound"]),
            "strict_input_verifier_seconds": round(strict_input_verifier, 1),
            "strict_input_verifier_percent": round(100 * strict_input_verifier / baseline_verifier, 1) if baseline_verifier else 0.0,
            "optimistic_verifier_seconds": round(optimistic_verifier, 1),
            "optimistic_verifier_percent": round(100 * optimistic_verifier / baseline_verifier, 1) if baseline_verifier else 0.0,
            "whole_image_action_seconds": round(whole_image_action, 1),
            "whole_image_action_percent": round(100 * whole_image_action / baseline_action, 1) if baseline_action else 0.0,
            "conservative_realized_seconds_today": 0.0,
        }

    return {
        "sample_classification_counts": dict(sample_counts),
        "guarantee_status_counts": dict(guarantee_counts),
        "per_language": per_language,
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
    }
    return {
        "counts": {key: {"samples": value[0], "projects": value[1]} for key, value in entries.items()},
        "project_limitations": {p["id"]: list(p["evidence_limitations"]) for p in projects},
    }

def render_report(results, manifest):
    agg = results["aggregate"]
    lines = []
    lines += [
        "# Retrospective pilot: trusted per-guarantee verification records",
        "",
        "This is an offline, read-only retrospective against ProofCI v0.3.2 evidence. It does not implement reuse, write a cache, fork a project, add a service, or activate a production gate.",
        "",
        "## Verdict",
        "",
        "Reusable per-guarantee records cannot be justified from the historical evidence as it exists today. The input-overlap analysis finds a small upper-bound opportunity, but the conservative realized saving is **0 seconds** because none of the v0.3.2 artifacts is a signed trusted per-guarantee verification record with the input digests needed to rely on it. The pilot does **not** support a 70% saving claim.",
        "",
        "## Frozen sample",
        "",
        f"- Frozen at: `{manifest['frozen_at_utc']}`",
        f"- Samples: {len(manifest['samples'])} real PR base/head pairs ({sum(len(s['changed_files']) for s in manifest['samples'])} changed-file entries), using exact commit IDs in `sample-manifest.json`.",
        "- Rust: owned proofci-demo PRs 1-4 only. These are controls, not representative upstream history.",
        "- TypeScript: 22 purposively stratified PRs across umami, t3code, Uniswap/sdks, actualbudget/actual, date-fns, and remeda — upstreams represented by owned benchmark fixtures.",
        "- The upstream sample is intentionally enriched for target, dependency, runtime, caller-surface, and helper edits. It is useful for edge-class coverage, not for a population hit-rate estimate.",
        "",
        "## Method",
        "",
        "The classifier is intentionally conservative. A changed policy, contract/proof module, runtime/build/lockfile input, target file, or broad dependency prefix makes the affected guarantee unknown. A dependency change that cannot be assigned to one target is treated as shared and contaminates every guarantee because exact transitive call/type/macro/compiler evidence is unavailable. Tests and caller-side source edits remain verification inputs; they are not assumed irrelevant. A whole-input input-equivalence case requires that no changed file intersect this overlay. Path-only equality is never enough for a real hit: the signed record and exact input digests are still missing.",
        "",
        "## Classification",
        "",
        "| classification | PR samples | guarantee rows |",
        "|---|---:|---:|",
    ]
    total_samples = sum(agg["sample_classification_counts"].values())
    total_guarantees = sum(agg["guarantee_status_counts"].values())
    for sample_key, guarantee_key in (
        ("conservative_whole_input_hit_input_equivalence", "whole_input_hit_input_equivalence"),
        ("per_guarantee_candidate_conditional", "per_guarantee_candidate_conditional"),
        ("unknown_requires_full_verification", "unknown_requires_full_verification"),
    ):
        lines.append(f"| `{sample_key}` | {agg['sample_classification_counts'].get(sample_key, 0)}/{total_samples} | {agg['guarantee_status_counts'].get(guarantee_key, 0)}/{total_guarantees} |")
    lines += [
        "",
        "`conservative_whole_input_hit_input_equivalence` means only that no changed file intersects the conservative input overlay. It is not a reusable hit today: signed trusted records are absent. `per_guarantee_candidate_conditional` means the guarantee overlay appears unchanged, but the verdict still needs full verification for caller/coverage/strength controls or another affected guarantee; reuse would be conditional on exact dependency evidence that was not recorded.",
        "",
        "## Cost evidence and bounds",
        "",
        "The benchmarked v0.3.2 action commit is `66e5e8d6673b5c4627584f3e1f96884cfc751c95`; release tag commit `c6820b0ea57ae553edd53a35c52b1ee18211a905` is the immediately following version-pin commit. v0.3.2 overlaps TypeScript verification lanes, so phase durations are evidence about work performed, not additive wall time. This analysis uses only the report critical-path `total` for verifier cost and never sums overlapping phase durations. `Action − verifier` is reported as unattributed delivery plus shared work; the artifacts do not decompose checkout, provenance verification, image pull, verification startup, or report upload.",
        "",
        "| language | cold miss: median Action s | cold miss: median verifier s | median unattributed Action−verifier s | failing median verifier s | strict-input verifier s (%) | optimistic verifier upper bound s (%) | whole-image upper bound Action s (%) | conservative realized s today | signed trusted records |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for language in ("rust", "typescript"):
        row = agg["per_language"][language]
        cost = row["cost"]
        lines.append(
            f"| {language} | {fmt(cost['median_action_seconds'])} | {fmt(cost['median_verifier_seconds'])} | "
            f"{fmt(cost['median_unattributed_action_minus_verifier_seconds'])} | {fmt(cost['failing_median_verifier_seconds'])} | "
            f"{fmt(row['strict_input_verifier_seconds'])} ({row['strict_input_verifier_percent']}%) | "
            f"{fmt(row['optimistic_upper_bound_verifier_seconds'])} ({row['optimistic_upper_bound_verifier_percent']}%) | "
            f"{fmt(row['optimistic_upper_bound_whole_image_action_seconds'])} ({row['optimistic_upper_bound_whole_image_action_percent']}%) | "
            f"{fmt(row['conservative_realized_seconds_today'])} | 0/{row['samples']} |"
        )
    lines += [
        "",
        "The optimistic verifier upper bound counts the full critical-path verifier total for whole-input equivalence cases and a guarantee-weighted fraction of that total for conditional candidates. It is deliberately generous: for TypeScript the proof, bridge, contract, vacuity, equivalence, and mutation lanes overlap, so eliminating one lane may not shorten the critical path at all. The whole-image upper bound is even more generous and uses full median Action time for input-equivalence cases; a real record validator would still need checkout/provenance/input validation work whose cost is missing. The strict-input column counts only whole-input equivalence cases and gives conditional per-guarantee candidates zero; it is the strict input-overlap estimate if a correct trusted-record mechanism existed, not a realizable v0.3.2 saving.",
        "",
        "Percentages divide those totals by the full cold-cost baseline for the rows in scope: TypeScript is 22 × median cost (612.7 verifier seconds, 1694.0 Action seconds); Rust is 4 × median cost (116.2 verifier seconds, 374.0 Action seconds). Every unknown sample pays the full cold miss cost in this model. In the edit-class table the denominator is only the rows in that edit class, so a 100% upper bound inside a one-sample hit class is not a population saving estimate.",
        "",
        "### Median phase evidence (not additive)",
        "",
        "| language | extract | equivalence | bridge | contract | vacuity | proofs | mutation | critical-path total |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for language in ("rust", "typescript"):
        phases = agg["per_language"][language]["cost"]["phase_medians_seconds"]
        lines.append(
            f"| {language} | {fmt(phases.get('extract', 0))} | {fmt(phases.get('equivalence', 0))} | {fmt(phases.get('bridge', 0))} | "
            f"{fmt(phases.get('contract', 0))} | {fmt(phases.get('vacuity', 0))} | {fmt(phases.get('proofs', 0))} | "
            f"{fmt(phases.get('mutation', 0))} | {fmt(phases.get('total', 0))} |"
        )
    lines += [
        "",
        "These are medians of per-run measurements. They are shown side by side only; no overlapping lane is summed. For TypeScript their sum exceeds the critical-path total because v0.3.2 runs them concurrently. The benchmark has only four repetitions per cell, so the medians are cost evidence for this pilot rather than stable production performance guarantees.",
        "",
        "## By language and edit class",
        "",
        "| language/edit class | samples | unknown | conditional candidate guarantee rows | whole-input guarantee rows | image-avoidance upper-bound samples | strict-input verifier s (%) | optimistic verifier s (%) | whole-image Action s (%) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for key, row in agg["by_language_edit_class"].items():
        gc = row["guarantee_status_counts"]
        lines.append(
            f"| {key} | {row['samples']} | {row['sample_classifications'].get('unknown_requires_full_verification', 0)} | "
            f"{gc.get('per_guarantee_candidate_conditional', 0)} | {gc.get('whole_input_hit_input_equivalence', 0)} | {row['image_avoidance_upper_bound_samples']} | "
            f"{fmt(row['strict_input_verifier_seconds'])} ({row['strict_input_verifier_percent']}%) | "
            f"{fmt(row['optimistic_verifier_seconds'])} ({row['optimistic_verifier_percent']}%) | "
            f"{fmt(row['whole_image_action_seconds'])} ({row['whole_image_action_percent']}%) |"
        )
    lines += [
        "",
        "### Per-sample classifications",
        "",
        "W/C/U counts are whole-input, conditional-candidate, and unknown guarantee counts. The hit counts are path evidence used by the conservative overlay, not proof of semantic independence.",
        "",
        "| sample | edit class | classification | guarantees W/C/U | policy/proof/env hits | dep/shared hits | caller-or-other verification-only hits | affected units |",
        "|---|---|---|---|---:|---:|---:|---|",
    ]
    for row in results["classifications"]:
        gc = row["guarantee_status_counts"]
        units = ",".join(row["affected_units"]) or "none"
        lines.append(
            f"| `{row['id']}` | {row['edit_class']} | `{row['classification']}` | "
            f"{gc['whole_input_hit_input_equivalence']}/{gc['per_guarantee_candidate_conditional']}/{gc['unknown_requires_full_verification']} | "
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
        "The full v0.3.2 failing reports show the required asymmetry: in Rust the fee guarantees are unproven while both transfer guarantees remain verified; in TypeScript the pricing/tick guarantees are unproven while both spending-phase guarantees remain verified. That confirms per-guarantee outcomes can differ, but it does not supply the dependency digests that would let a later run trust those outcomes without rechecking their inputs.",
        "",
        "## Trusted-base and signed-record availability",
        "",
        "- Signed toolchain-image provenance verification: available as a benchmark input fact. The Action used normal signed image resolution, the copied digest files pin the exact full and language images, and report `replay_context.image_provenance` is `verified`. This is toolchain provenance only; it is not a signed record of any guarantee verdict.",
        "- Signed trusted base/per-guarantee verification records: **0% available** in every sampled case. `report.json` and `replay_context` are unsigned report metadata. They do not bind a guarantee outcome to a protected-base commit, policy/contract digest, extraction input digest, proof dependency graph, runtime/Node behavior identity, caller/coverage/strength inputs, or a signature.",
        "- Approved rechecks are also missing as machine-readable trust input: the artifacts do not encode an approver-authorized exact-head policy transition in a signed record.",
        "",
        "## Missing inputs preventing a defensible estimate",
        "",
        "| missing input | samples | projects |",
        "|---|---:|---:|",
    ]
    for key, count in sorted(results["missing_inputs"]["counts"].items()):
        lines.append(f"| {key} | {count['samples']} | {count['projects']} |")
    lines += [
        "",
        "In addition, upstream repositories never adopted ProofCI, so their rows are counterfactual: a protected `proofci.yaml`, contract, proof modules, planted-mutant policy, dependency manifests, and exact verification-root choice did not exist in that history. The analysis therefore reports upper bounds conditional on adoption rather than historical savings that actually occurred.",
        "",
        "## Representativeness",
        "",
        "- **Not representative for Rust.** The only Rust rows are the four owned demo PRs. They are excellent policy/helper/dependency controls but are synthetic and too few for a hit-rate estimate.",
        "- **Useful but biased for TypeScript.** The 22 upstream rows are real history and exact commits, but they were purposively selected to cover target, helper, dependency, caller-surface, runtime, packaging, and unrelated edit classes. They overrepresent interesting misses relative to a consecutive random sample.",
        "- **No pooling across languages.** Rust and TypeScript are reported separately throughout. The owned demo rows are not pooled into the upstream TypeScript evidence.",
        "- **Snapshot caveat.** GitHub PR base/head IDs are exact, but they are not necessarily the merge-queue or protected-base merge commit a production gate would verify.",
        "",
        "## Reproduce",
        "",
        "```sh",
        "cd experiments/verification-reuse-retrospective",
        "python3 analyze.py --check",
        "```",
        "",
        "The command uses only committed files in this directory, regenerates `results.json` and `report.md`, and exits nonzero if the frozen controls or output hashes change. No network, Docker, cache writer, fork, or external service is used.",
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
        "schema_version": 1,
        "manifest_sha256": hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
        "classifications": rows,
        "negative_controls": controls,
        "aggregate": aggregate_result,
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
