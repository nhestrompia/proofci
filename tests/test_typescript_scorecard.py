import contextlib
import importlib.util
import json
import os
import subprocess
import tempfile
import types
import unittest
from unittest import mock
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SPEC = importlib.util.spec_from_file_location("proofci_typescript_scorecard", ROOT / "typescript" / "survey" / "scorecard.py")
scorecard = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(scorecard)


def row(function, translated="yes", compiled="skipped", bridge="skipped", node="skipped", protected="unadopted"):
    result = scorecard.initial_row(function)
    for stage, state in (("translated", translated), ("compiled", compiled),
                         ("bridge_proved", bridge), ("node_compared", node),
                         ("protected_required", protected)):
        result["stages"][stage] = scorecard.cell(state)
    return result


class ScorecardAccountingTest(unittest.TestCase):
    def test_overlapping_successes_count_independently(self):
        rows = [row("a.ts::same", bridge="yes", node="yes"),
                row("b.ts::same", bridge="yes", node="yes")]
        score = scorecard.score_rows(rows)
        self.assertEqual(score["stages"]["bridge_proved"]["yes"], 2)
        self.assertEqual(score["stages"]["node_compared"]["yes"], 2)
        self.assertEqual(score["stages"]["compiled"]["yes"], 0)
        self.assertEqual(score["denominator"], 2)

    def test_node_score_preserves_execution_coverage_and_input_parity(self):
        differing = row("src/a.ts::f", node="no")
        differing["stages"]["node_compared"]["cases"] = {
            "agree": 0, "differ": 1, "failed": 0, "skipped": 0}
        score = scorecard.score_rows([differing])
        node = score["stages"]["node_compared"]
        self.assertEqual(node["yes"], 0)
        self.assertEqual(node["comparison_coverage"], {"rows": 1, "denominator": 1, "fraction": 1.0})
        self.assertEqual(node["comparison_parity"], {
            "matched": 0, "differed": 1, "denominator": 1, "fraction": 0.0})
        document = {
            "metadata": {"proofci_revision": "rev", "image": "image"},
            "workloads": [{
                "id": "diff-workload", "kind": "synthetic", "inventory": {"denominator": 1},
                "sample_coverage": 1.0, "score": score, "dependencies": {}, "latency": {},
                "protection": {}, "drift_checks": []}],
            "reproduce": {"commands": ""}}
        report = scorecard.markdown_report(document)
        row_line = next(line for line in report.splitlines() if line.startswith("| diff-workload |"))
        self.assertIn("1/1 rows compared (100.0%)", row_line)
        self.assertIn("1/1 inputs measured (100.0%)", row_line)
        self.assertIn("0/1 comparable inputs matched (0.0%)", row_line)
        self.assertIn("1 input differed", row_line)

    def test_node_score_aggregates_mixed_matched_and_differed_inputs(self):
        differing = row("src/a.ts::f", node="no")
        differing["stages"]["node_compared"]["cases"] = {
            "agree": 2, "differ": 1, "failed": 0, "skipped": 0}
        matching = row("src/a.ts::g", node="yes")
        matching["stages"]["node_compared"]["cases"] = {
            "agree": 4, "differ": 0, "failed": 0, "skipped": 0}
        node = scorecard.score_rows([differing, matching])["stages"]["node_compared"]
        self.assertEqual(node["comparison_coverage"]["rows"], 2)
        self.assertEqual(node["comparison_parity"], {
            "matched": 6, "differed": 1, "denominator": 7, "fraction": 6 / 7})

    def test_node_input_accounting_counts_all_rows_including_wholly_excluded_rows(self):
        mixed = row("src/a.ts::mixed", node="no")
        mixed["stages"]["node_compared"]["cases"] = {
            "agree": 2, "differ": 1, "failed": 3, "skipped": 4}
        wholly = row("src/a.ts::wholly", node="skipped")
        wholly["stages"]["node_compared"]["cases"] = {
            "agree": 0, "differ": 0, "failed": 5, "skipped": 6}
        node = scorecard.score_rows([mixed, wholly])["stages"]["node_compared"]
        accounting = node["input_accounting"]
        self.assertEqual(accounting["totals"], {
            "agree": 2, "differ": 1, "failed": 8, "skipped": 10, "total": 21})
        self.assertEqual(accounting["measured_coverage"], {
            "measured": 3, "counted_inputs": 21, "fraction": 3 / 21,
            "rows_with_counts": 2, "rows_without_counts": 0, "rows_with_invalid_counts": 0})
        self.assertEqual(node["comparison_parity"], {
            "matched": 2, "differed": 1, "denominator": 3, "fraction": 2 / 3})
        exclusions = accounting["exclusions"]
        self.assertEqual(exclusions["total"], 18)
        self.assertEqual(exclusions["by_cause"], [
            {"kind": "failed", "cause": "model could not evaluate the case", "count": 8},
            {"kind": "skipped", "cause": "Node outcome was unmodelled", "count": 10}])
        per_function = {entry["function"]: entry for entry in exclusions["per_function"]}
        self.assertEqual(per_function["src/a.ts::mixed"]["excluded"], 7)
        self.assertFalse(per_function["src/a.ts::mixed"]["wholly_excluded"])
        self.assertEqual(per_function["src/a.ts::wholly"], {
            "function": "src/a.ts::wholly", "state": "skipped", "generated": 11,
            "measured": 0, "excluded": 11, "failed": 5, "skipped": 6,
            "wholly_excluded": True})

    def test_node_input_accounting_zero_counts_stay_zero_and_unknown_fraction(self):
        zero = row("src/a.ts::zero", node="skipped")
        zero["stages"]["node_compared"]["cases"] = {
            "agree": 0, "differ": 0, "failed": 0, "skipped": 0}
        node = scorecard.score_rows([zero])["stages"]["node_compared"]
        accounting = node["input_accounting"]
        self.assertEqual(accounting["totals"], {
            "agree": 0, "differ": 0, "failed": 0, "skipped": 0, "total": 0})
        self.assertEqual(accounting["measured_coverage"]["measured"], 0)
        self.assertIsNone(accounting["measured_coverage"]["fraction"])
        self.assertEqual(accounting["measured_coverage"]["rows_with_counts"], 1)
        self.assertEqual(accounting["exclusions"]["total"], 0)
        self.assertEqual(accounting["exclusions"]["per_function"], [])
        self.assertIsNone(node["comparison_parity"]["fraction"])

    def test_node_infrastructure_is_separate_from_input_exclusions(self):
        reason = "the Node process that runs the comparison did not finish in time"
        detail = {"differ": [], "skipped": {}, "cases": {}}
        result = scorecard.node_stage("src/a.ts::infra", detail, infra=reason)
        self.assertEqual(result["state"], "timeout")
        self.assertTrue(result["infrastructure"])
        infrastructure = row("src/a.ts::infra", node="timeout")
        infrastructure["stages"]["node_compared"] = result
        node = scorecard.score_rows([infrastructure])["stages"]["node_compared"]
        self.assertEqual(node["input_accounting"]["infrastructure"], {
            "rows": 1, "functions": ["src/a.ts::infra"]})
        self.assertEqual(node["input_accounting"]["exclusions"]["total"], 0)

        legacy = row("src/a.ts::legacy", node="unavailable")
        legacy["stages"]["node_compared"]["reason"] = reason
        node = scorecard.score_rows([legacy], batches=[{"node_infra": reason}])["stages"]["node_compared"]
        self.assertEqual(node["input_accounting"]["infrastructure"], {
            "rows": 1, "functions": ["src/a.ts::legacy"]})

    def test_skips_and_timeouts_are_not_successes_or_unavailable(self):
        rows = [row("a.ts::skip", bridge="skipped"),
                row("b.ts::timeout", bridge="timeout"),
                row("c.ts::proved", bridge="yes")]
        states = scorecard.score_rows(rows)["stages"]["bridge_proved"]["states"]
        self.assertEqual(states["yes"], 1)
        self.assertEqual(states["skipped"], 1)
        self.assertEqual(states["timeout"], 1)
        self.assertEqual(states["unavailable"], 0)
        self.assertEqual(sum(states.values()), 3)

    def test_unavailable_and_unadopted_stay_explicit(self):
        rows = [row("a.ts::missing", translated="unavailable"),
                row("b.ts::foreign", protected="unadopted")]
        score = scorecard.score_rows(rows)
        self.assertEqual(score["stages"]["translated"]["states"]["unavailable"], 1)
        self.assertEqual(score["stages"]["protected_required"]["states"]["unadopted"], 2)

    def test_refusals_are_grouped_without_losing_the_construct(self):
        first = row("a.ts::x", translated="no")
        second = row("b.ts::y", translated="no")
        reason = "src/a.ts:12:4: `Proxy` is not supported yet\nHow to fix: remove it"
        first["stages"]["translated"]["reason"] = reason
        second["stages"]["translated"]["reason"] = reason.replace("12:4", "99:1")
        score = scorecard.score_rows([first, second])
        self.assertEqual(score["refusal_reasons"], [{"reason": "`_` is not supported yet", "count": 2}])


    def test_existing_lowercase_verified_required_guarantee_protects_function(self):
        rows = [scorecard.initial_row("src/a.ts::same")]
        protection = {"report": {"guarantees": [
            {"function": "src/a.ts::same", "required": True, "status": "verified"}
        ]}, "exit_code": 1, "seconds": 2}
        scorecard.apply_protection(rows, protection, "overlay-fixture")
        self.assertEqual(rows[0]["stages"]["protected_required"]["state"], "yes")

    def test_sample_selection_is_deterministic_and_preserves_denominator(self):
        targets = [f"src/f{i}.ts::f{i}" for i in range(50)]
        one = scorecard.select_sample(targets, 7, "seed")
        two = scorecard.select_sample(targets, 7, "seed")
        self.assertEqual(one, two)
        self.assertEqual(len(one), 7)
        self.assertEqual(len(set(one)), 7)
        self.assertTrue(set(one) <= set(targets))
        rows = [scorecard.initial_row(target) for target in one]
        self.assertEqual(scorecard.score_rows(rows)["denominator"], 7)

    def test_latency_reports_exact_sample_size(self):
        summary = scorecard.latency_summary([5, 1, 9, None, 3])
        self.assertEqual(summary["n"], 4)
        self.assertEqual(summary["median"], 4.0)
        self.assertEqual(summary["max"], 9.0)


class ScorecardStageClassificationTest(unittest.TestCase):
    def test_skipped_protection_measurement_is_not_negative_evidence(self):
        rows = [scorecard.initial_row("src/a.ts::same")]
        summary = scorecard.apply_protection(rows, None, "overlay-fixture")
        self.assertEqual(rows[0]["stages"]["protected_required"]["state"], "skipped")
        self.assertEqual(summary["state"], "skipped")
        self.assertNotEqual(rows[0]["stages"]["protected_required"].get("reason"),
                            "no existing required guarantee names this function")

    def test_reported_protection_error_is_unavailable_not_a_refusal(self):
        rows = [scorecard.initial_row("src/a.ts::same")]
        protection = {"report": {"error": "proofci local did not print JSON"}, "exit_code": 2}
        summary = scorecard.apply_protection(rows, protection, "overlay-fixture")
        self.assertEqual(rows[0]["stages"]["protected_required"]["state"], "unavailable")
        self.assertEqual(summary["state"], "unavailable")

    def test_timed_out_protection_measurement_is_timeout(self):
        rows = [scorecard.initial_row("src/a.ts::same")]
        protection = {"timeout": True, "error": "proofci local did not finish in 3600 seconds", "exit_code": None}
        scorecard.apply_protection(rows, protection, "overlay-fixture")
        self.assertEqual(rows[0]["stages"]["protected_required"]["state"], "timeout")

    def test_infrastructure_guarantee_is_unavailable_not_a_negative(self):
        rows = [scorecard.initial_row("src/a.ts::same")]
        protection = {"report": {"guarantees": [
            {"function": "src/a.ts::same", "required": True, "status": "error",
             "infrastructure": True, "reason": "the proof compiler did not start"}
        ]}, "exit_code": 1}
        scorecard.apply_protection(rows, protection, "overlay-fixture")
        self.assertEqual(rows[0]["stages"]["protected_required"]["state"], "unavailable")

    def test_unverified_required_guarantee_is_negative_evidence(self):
        rows = [scorecard.initial_row("src/a.ts::same")]
        protection = {"report": {"guarantees": [
            {"function": "src/a.ts::same", "required": True, "status": "unproven",
             "infrastructure": False, "reason": "no proof checked"}
        ]}, "exit_code": 1}
        scorecard.apply_protection(rows, protection, "overlay-fixture")
        self.assertEqual(rows[0]["stages"]["protected_required"]["state"], "no")

    def test_missing_guarantees_key_is_invalid_evidence_not_absence(self):
        rows = [scorecard.initial_row("src/a.ts::same")]
        protection = {"report": {"passed": False}, "exit_code": 1}
        scorecard.apply_protection(rows, protection, "overlay-fixture")
        self.assertEqual(rows[0]["stages"]["protected_required"]["state"], "unavailable")

    def test_node_disagreement_requires_counted_cases(self):
        cases = {"agree": 3, "differ": 1, "failed": 0, "skipped": 0}
        detail = {"differ": ["src/a.ts::f"], "skipped": {}, "cases": {"src/a.ts::f": cases}}
        result = scorecard.node_stage("src/a.ts::f", detail)
        self.assertEqual(result["state"], "no")
        self.assertIn("disagreement", result["reason"])

    def test_node_differ_without_function_cases_is_unavailable(self):
        detail = {"differ": ["src/a.ts::f"], "skipped": {}, "cases": {}}
        result = scorecard.node_stage("src/a.ts::f", detail)
        self.assertEqual(result["state"], "unavailable")
        self.assertNotEqual(result["state"], "no")

    def test_node_positive_requires_at_least_one_agreeing_comparison(self):
        detail = {"differ": [], "skipped": {}, "cases": {
            "src/a.ts::f": {"agree": 2, "differ": 0, "failed": 1, "skipped": 0}}}
        self.assertEqual(scorecard.node_stage("src/a.ts::f", detail)["state"], "yes")

    def test_node_case_counts_must_be_nonnegative_integers(self):
        reproduction = {"differ": [], "skipped": {}, "cases": {"f": {"agree": -1}}}
        result = scorecard.node_stage("f", reproduction)
        self.assertEqual(result["state"], "unavailable")
        self.assertIn("invalid", result["reason"])
        for value in (-1, True, False, "1", 1.5, 1.0, None):
            with self.subTest(value=value):
                detail = {"differ": [], "skipped": {}, "cases": {"f": {
                    "agree": value, "differ": 0, "failed": 0, "skipped": 0}}}
                result = scorecard.node_stage("f", detail)
                self.assertEqual(result["state"], "unavailable")
                self.assertIn("invalid", result["reason"])

    def test_node_case_counts_require_the_pinned_shape(self):
        for cases in ({"agree": 1, "differ": 0, "failed": 0},
                      {"agree": 1, "differ": 0, "failed": 0, "skipped": 0, "extra": 0},
                      ["agree"]):
            with self.subTest(cases=cases):
                detail = {"differ": [], "skipped": {}, "cases": {"f": cases}}
                result = scorecard.node_stage("f", detail)
                self.assertEqual(result["state"], "unavailable")
                self.assertIn("invalid", result["reason"])

    def test_node_zero_cases_without_a_skip_reason_is_unavailable(self):
        detail = {"differ": [], "skipped": {}, "cases": {
            "src/a.ts::f": {"agree": 0, "differ": 0, "failed": 0, "skipped": 0}}}
        result = scorecard.node_stage("src/a.ts::f", detail)
        self.assertEqual(result["state"], "unavailable")

    def test_node_declared_skip_and_model_only_cases_are_skipped(self):
        target = "src/a.ts::f"
        skipped_detail = {"differ": [], "skipped": {target: "generic bounds are not executable"}, "cases": {
            target: {"agree": 0, "differ": 0, "failed": 0, "skipped": 0}}}
        self.assertEqual(scorecard.node_stage(target, skipped_detail)["state"], "skipped")
        model_detail = {"differ": [], "skipped": {}, "cases": {
            target: {"agree": 0, "differ": 0, "failed": 2, "skipped": 1}}}
        self.assertEqual(scorecard.node_stage(target, model_detail)["state"], "skipped")

    def test_node_infrastructure_timeout_is_timeout(self):
        detail = {"differ": ["src/a.ts::f"], "skipped": {}, "cases": {}}
        result = scorecard.node_stage(
            "src/a.ts::f", detail,
            infra="the Node process that runs the comparison did not finish in time")
        self.assertEqual(result["state"], "timeout")

    def test_bridge_status_classification(self):
        self.assertEqual(scorecard.bridge_state("proved", "")["state"], "yes")
        self.assertEqual(scorecard.bridge_state(
            "tested", "the bridge proof did not finish in 120 seconds")["state"], "timeout")
        self.assertEqual(scorecard.bridge_state(
            "tested", "it relies on the assumed outside call `net`, which has no code to bridge")["state"], "skipped")
        self.assertEqual(scorecard.bridge_state(
            "tested", "the bridge is not installed in this toolchain image")["state"], "unavailable")
        self.assertEqual(scorecard.bridge_state(
            "tested", "the bridge theorem did not check: STUCK at the return")["state"], "no")
        self.assertEqual(scorecard.bridge_state(
            "tested", "the bridge could not be generated: callee rejected: unsupported construct")["state"], "no")


def minimal_lock():
    source = {"type": "proofci-example", "revision": "0123456789abcdef0123456789abcdef01234567",
              "path": "examples/fixture", "package": ".", "exclude": []}
    lock = {"version": 1, "seed": "seed", "sample_size": 1,
            "batch_size": 8, "bridge_timeout": 120, "bridge_budget": 900,
            "bridge_jobs": 4, "node_cases": None, "node_timeout": 300, "host_timeout": 7200,
            "proofci": {"revision": "proofrev", "image": "image", "image_digest": "digest"},
            "workloads": [{"id": "fixture", "label": "Fixture", "kind": "overlay-fixture", "adoption": "overlay",
                           "source": source, "lockfile": {}, "sample_size": 1,
                           "inventory": {"denominator": 1, "sha256": "inventoryhash", "files": 1},
                           "package_tree_sha256": "treehash", "sample": ["src/a.ts::f"],
                           "sample_coverage": 1.0, "selection_seed": "seed\0fixture"}]}
    lock["lock_sha256"] = scorecard.lock_payload_sha256(lock)
    return lock


def minimal_document(lock):
    workload = lock["workloads"][0]
    rows = [scorecard.initial_row(workload["sample"][0])]
    result = {"id": workload["id"], "label": workload["label"], "kind": workload["kind"],
              "source": workload["source"], "inventory": workload["inventory"], "sample": workload["sample"],
              "sample_coverage": workload["sample_coverage"], "package_tree_sha256": workload["package_tree_sha256"],
              "lockfile": workload["lockfile"], "dependencies": {"state": "not-needed"}, "drift_checks": [],
              "protection": {"state": "skipped"}, "rows": rows, "batches": [],
              "score": scorecard.score_rows(rows), "latency": scorecard.percentile_stage_rows(rows, [])}
    return {"schema": 1, "metadata": {"proofci_revision": lock["proofci"]["revision"],
                                      "image": lock["proofci"]["image"],
                                      "image_digest": lock["proofci"]["image_digest"],
                                      "lock_sha256": lock["lock_sha256"]},
            "selection": {"seed": lock["seed"]}, "workloads": [result],
            "latency": scorecard.summarize_latency([result]),
            "reproduce": {"commands": scorecard.reproduction_commands()}}


class ScorecardEvidenceValidationTest(unittest.TestCase):
    def test_validate_rejects_mixed_image_or_sample_before_reuse(self):
        lock = minimal_lock()
        document = minimal_document(lock)
        scorecard.validate_evidence_matches_lock(lock, document)
        mixed_image = json.loads(json.dumps(document))
        mixed_image["metadata"]["image"] = "other-image"
        with self.assertRaisesRegex(ValueError, "image"):
            scorecard.validate_evidence_matches_lock(lock, mixed_image)
        mixed_sample = json.loads(json.dumps(document))
        mixed_sample["workloads"][0]["sample"] = ["src/other.ts::g"]
        with self.assertRaisesRegex(ValueError, "sample"):
            scorecard.validate_evidence_matches_lock(lock, mixed_sample)

        hashed = json.loads(json.dumps(lock))
        hashed["lock_sha256"] = scorecard.lock_payload_sha256(hashed)
        bound = json.loads(json.dumps(document))
        bound["metadata"]["lock_sha256"] = hashed["lock_sha256"]
        scorecard.validate_evidence_matches_lock(hashed, bound)
        bound["metadata"]["lock_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "lock_sha256"):
            scorecard.validate_evidence_matches_lock(hashed, bound)

    def test_lock_digest_is_canonical_full_lock_except_self_hash(self):
        lock = minimal_lock()
        payload = json.loads(json.dumps(lock))
        payload.pop("lock_sha256")
        self.assertEqual(lock["lock_sha256"], scorecard.sha256_bytes(
            scorecard.stable_json(payload).encode()))

    def test_lock_digest_covers_every_measurement_affecting_field(self):
        lock = minimal_lock()
        document = minimal_document(lock)
        mutations = [
            ("seed", "other-seed"), ("sample_size", 2), ("batch_size", 4),
            ("bridge_timeout", 60), ("bridge_budget", 450), ("bridge_jobs", 1),
            ("node_cases", 1), ("node_timeout", 30), ("host_timeout", 60),
            ("created_at", "2026-01-01T00:00:00Z")]
        for field, value in mutations:
            with self.subTest(field=field):
                mutated = json.loads(json.dumps(lock))
                mutated[field] = value
                with self.assertRaisesRegex(ValueError, "payload hash mismatch"):
                    scorecard.validate_evidence_matches_lock(mutated, document)
        for field in ("revision", "image", "image_digest"):
            with self.subTest(field="proofci." + field):
                mutated = json.loads(json.dumps(lock))
                mutated["proofci"][field] = "changed"
                with self.assertRaisesRegex(ValueError, "payload hash mismatch"):
                    scorecard.validate_evidence_matches_lock(mutated, document)

    def test_validate_rejects_reused_rows_whose_node_state_contradicts_counts(self):
        lock = minimal_lock()
        base = minimal_document(lock)
        invalid_cases = [
            ("yes", {"agree": 0, "differ": 0, "failed": 0, "skipped": 0}, "agreement"),
            ("yes", {"agree": 1, "differ": 1, "failed": 0, "skipped": 0}, "agreement"),
            ("no", {"agree": 1, "differ": 0, "failed": 0, "skipped": 0}, "difference"),
            ("skipped", {"agree": 1, "differ": 0, "failed": 0, "skipped": 0}, "skipped"),
        ]
        for state, cases, message in invalid_cases:
            with self.subTest(state=state, cases=cases):
                document = json.loads(json.dumps(base))
                node = document["workloads"][0]["rows"][0]["stages"]["node_compared"]
                node["state"] = state
                node["cases"] = cases
                with self.assertRaisesRegex(ValueError, message):
                    scorecard.validate_evidence_matches_lock(lock, document)

    def test_validate_rejects_malformed_reused_rows_and_node_counts(self):
        lock = minimal_lock()
        base = minimal_document(lock)
        document = json.loads(json.dumps(base))
        document["workloads"][0]["rows"][0]["stages"]["node_compared"]["state"] = "perhaps"
        with self.assertRaisesRegex(ValueError, "state"):
            scorecard.validate_evidence_matches_lock(lock, document)
        for value in (-1, True, "1", 1.5, 1.0):
            with self.subTest(value=value):
                document = json.loads(json.dumps(base))
                node = document["workloads"][0]["rows"][0]["stages"]["node_compared"]
                node["state"] = "yes"
                node["cases"] = {"agree": value, "differ": 0, "failed": 0, "skipped": 0}
                with self.assertRaisesRegex(ValueError, "cases"):
                    scorecard.validate_evidence_matches_lock(lock, document)
        document = json.loads(json.dumps(base))
        node = document["workloads"][0]["rows"][0]["stages"]["node_compared"]
        node["state"] = "yes"
        node["cases"] = {"agree": 1, "differ": 0, "failed": 0}
        with self.assertRaisesRegex(ValueError, "cases"):
            scorecard.validate_evidence_matches_lock(lock, document)

    def test_validate_requires_stored_counts_for_positive_or_negative_node_rows(self):
        lock = minimal_lock()
        base = minimal_document(lock)
        for state in ("yes", "no"):
            with self.subTest(state=state):
                document = json.loads(json.dumps(base))
                document["workloads"][0]["rows"][0]["stages"]["node_compared"]["state"] = state
                with self.assertRaisesRegex(ValueError, "cases"):
                    scorecard.validate_evidence_matches_lock(lock, document)

    def test_validate_rejects_non_object_reused_rows_without_crashing(self):
        lock = minimal_lock()
        document = minimal_document(lock)
        document["workloads"][0]["rows"][0] = "not-a-row"
        with self.assertRaisesRegex(ValueError, "not an object"):
            scorecard.validate_evidence_matches_lock(lock, document)

    def test_lock_digest_migration_must_be_explicit_and_match_settings(self):
        lock = minimal_lock()
        document = minimal_document(lock)
        settings = {field: lock.get(field) for field in scorecard.MEASUREMENT_SETTING_FIELDS}
        settings["proofci"] = lock["proofci"]
        migration = {"reason": "digest coverage correction", "previous_algorithm": "workloads",
                     "current_algorithm": "full lock", "raw_evidence_reuse": "settings unchanged",
                     "legacy_workloads_sha256": scorecard.legacy_workloads_sha256(lock),
                     "canonical_lock_sha256": lock["lock_sha256"],
                     "measurement_settings": settings}
        document["metadata"]["lock_digest_migration"] = migration
        scorecard.validate_evidence_matches_lock(lock, document)
        for field in ("reason", "previous_algorithm", "current_algorithm", "raw_evidence_reuse"):
            with self.subTest(field=field):
                invalid = json.loads(json.dumps(document))
                del invalid["metadata"]["lock_digest_migration"][field]
                with self.assertRaisesRegex(ValueError, "migration"):
                    scorecard.validate_evidence_matches_lock(lock, invalid)
        invalid = json.loads(json.dumps(document))
        invalid["metadata"]["lock_digest_migration"]["measurement_settings"]["seed"] = "other"
        with self.assertRaisesRegex(ValueError, "seed"):
            scorecard.validate_evidence_matches_lock(lock, invalid)

    def test_regenerate_is_deterministic_and_reproduction_uses_checked_in_lock(self):
        lock = minimal_lock()
        document = minimal_document(lock)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lock_path = root / "scorecard.lock.json"
            evidence_path = root / "typescript-scorecard.json"
            lock_path.write_text(json.dumps(lock))
            evidence_path.write_text(json.dumps(document, indent=2) + "\n")
            evidence_path.with_suffix(".md").write_text("stale\n")
            first = scorecard.regenerate_evidence(lock_path, evidence_path)
            first_json = evidence_path.read_bytes()
            first_md = evidence_path.with_suffix(".md").read_bytes()
            second = scorecard.regenerate_evidence(lock_path, evidence_path)
            self.assertEqual(first, second)
            self.assertEqual(first_json, evidence_path.read_bytes())
            self.assertEqual(first_md, evidence_path.with_suffix(".md").read_bytes())
            commands = first["reproduce"]["commands"]
            self.assertNotIn("scorecard.py freeze", commands)
            self.assertIn("scorecard.py run", commands)
            self.assertIn("scorecard.py protect", commands)
            self.assertIn("scorecard.py check", commands)
            scorecard.check_evidence(lock_path, evidence_path)

    def test_check_rejects_stale_markdown(self):
        lock = minimal_lock()
        document = minimal_document(lock)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lock_path = root / "scorecard.lock.json"
            evidence_path = root / "typescript-scorecard.json"
            lock_path.write_text(json.dumps(lock))
            evidence_path.write_text(json.dumps(document))
            evidence_path.with_suffix(".md").write_text("stale\n")
            with self.assertRaisesRegex(ValueError, "markdown"):
                scorecard.check_evidence(lock_path, evidence_path)

    def test_protect_rejects_mixed_evidence_before_measuring_or_writing(self):
        lock = minimal_lock()
        document = minimal_document(lock)
        document["metadata"]["image"] = "other-image"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lock_path = root / "scorecard.lock.json"
            evidence_path = root / "typescript-scorecard.json"
            original = json.dumps(document, indent=2) + "\n"
            lock_path.write_text(json.dumps(lock))
            evidence_path.write_text(original)
            materialize = mock.Mock(side_effect=AssertionError("must not measure mismatched evidence"))
            with mock.patch.object(scorecard, "materialize_example", materialize):
                with self.assertRaisesRegex(ValueError, "image"):
                    scorecard.protect_existing_evidence(lock_path, evidence_path, root / "work", root)
            self.assertEqual(evidence_path.read_text(), original)
            materialize.assert_not_called()

    def test_checked_in_evidence_uses_the_pinned_node_detail_schema_honestly(self):
        lock_path = ROOT / "typescript" / "survey" / "scorecard.lock.json"
        evidence_path = ROOT / "typescript" / "survey" / "evidence" / "typescript-scorecard.json"
        lock = json.loads(lock_path.read_text())
        document = json.loads(evidence_path.read_text())
        scorecard.validate_evidence_matches_lock(lock, document)
        scorecard.check_evidence(lock_path, evidence_path)
        self.assertEqual(scorecard.main(["check"]), 0)
        mutated = json.loads(json.dumps(lock))
        mutated["node_cases"] = 1
        with self.assertRaisesRegex(ValueError, "payload hash mismatch"):
            scorecard.validate_evidence_matches_lock(mutated, document)

        metadata = document["metadata"]
        self.assertNotIn("lock_digest_migration", metadata)
        self.assertEqual(metadata["proofci_revision"], "e3779c7ce0f990b12d6267465bba2d6fd4626ce0")
        self.assertEqual(metadata["image_digest"],
                         "sha256:63ade29ef36d60907204d507967a108dffb7e41aa93b1464e655a9044b47e124")
        self.assertEqual(metadata["lock_sha256"], lock["lock_sha256"])
        by_id = {workload["id"]: workload for workload in document["workloads"]}
        locked_by_id = {workload["id"]: workload for workload in lock["workloads"]}
        expected_row_hashes = {
            "upstream-uniswap-liquidity-launcher": "ba47186ef5fa0bb745275105c32418742dfcecba2abc1147f9128245a7c1e9af",
            "upstream-remeda": "e9a0324736b1a1f7869334e53ffd36c840b97dd9c7f786bd39a6b9e30a6a1fd3",
            "overlay-uniswap-sdk": "421699139fb77b1273e3cd40359fa84bfd3ef04e0accfce74a7e3d65a94c1910",
            "overlay-remeda-purry": "5ca22b2c38bd1ee174d210d3b3727290bea493ef64b7d931ec24124ea169b274",
            "synthetic-ledger-control": "de02628d97ad45124b46c12c3cb480e03d74306d758cf1f7c5ad4a03a62aac53",
            "upstream-typebox-validation": "eb53fac24cb27e467a2982636908834b0a6bff2de01e5da8bf5de8039715a44e",
            "upstream-elysia-backend": "221b570d7e4d0eb5474f4d25e472ad749fbcf11e779d3b5a419a0d2cb7b9f465",
        }
        expected_inventory_hashes = {
            "upstream-uniswap-liquidity-launcher": "9f901b23da6cdfca7aae6f218ed4601ca5dd36b27a19c05467b45cee104cfeac",
            "upstream-remeda": "b0e3bed663db55fc38ecaecd5567d249ca17b72da119f0e1e1014bacd448a4ef",
            "overlay-uniswap-sdk": "b7f2a5c8252d6f2ecb178d84522703be36f497e127ccd83f6311c030e6f95c85",
            "overlay-remeda-purry": "79b6fb1f47e0f5b037f42ab73b822dc9128b69c45f62087b30765e9223f6fd61",
            "synthetic-ledger-control": "ed936650c9b71c5ca1836e97c29e6c3a90b2d5b314b0b378cfc21b88f3096893",
            "upstream-typebox-validation": "545e0ce7262aea9ab7532e7ea5b9c81301b0d44eef8442681ce7e4cfb8f92c02",
            "upstream-elysia-backend": "761b997f785980e4910225ef8b29fca1eafe18061bb052bb445b6721686ac033",
        }
        expected_raw_result_hashes = {
            "upstream-uniswap-liquidity-launcher": "949a9cabe93d07465737fabf87b0ccc707800aea5337b1f5eae8c4620cdb6296",
            "upstream-remeda": "146b078d646dca5b984312bc62c6e6ce923bec1757023377efd820e2cc733898",
            "overlay-uniswap-sdk": "5b4b34d7da9a52686a233855a2528f4d789b6aa7efc28ce3d18bfbc8e8029b0c",
            "overlay-remeda-purry": "dc9d7940036b8eeafe61449d877ab15b753425a7ee67cf4ff04bed001df57236",
            "synthetic-ledger-control": "66ed54669cbeda11210b17482495148a3e471c41363aab5dae9e8bb3a3ee975f",
            "upstream-typebox-validation": "19fbe7b4a09630012e474f6f089eacb84eb81dbf5abeef413a137f9337b07de4",
            "upstream-elysia-backend": "21dcb80b1471be30ce58fd1eb0b8a3012a0d7aef9c23f526bc390eb00e9834b5",
        }
        self.assertEqual(set(by_id), set(expected_row_hashes))
        for workload_id, expected in expected_row_hashes.items():
            rows_digest = scorecard.sha256_bytes(scorecard.stable_json(by_id[workload_id]["rows"]).encode())
            inventory_digest = scorecard.sha256_bytes(scorecard.stable_json(locked_by_id[workload_id]["inventory"]).encode())
            raw_result = {key: value for key, value in by_id[workload_id].items()
                          if key not in ("score", "latency")}
            raw_digest = scorecard.sha256_bytes(scorecard.stable_json(raw_result).encode())
            self.assertEqual(rows_digest, expected, workload_id)
            self.assertEqual(inventory_digest, expected_inventory_hashes[workload_id], workload_id)
            self.assertEqual(raw_digest, expected_raw_result_hashes[workload_id], workload_id)
        self.assertEqual({workload_id: locked_by_id[workload_id]["inventory"]["denominator"]
                          for workload_id in expected_row_hashes}, {
            "upstream-uniswap-liquidity-launcher": 105,
            "upstream-remeda": 163,
            "overlay-uniswap-sdk": 3,
            "overlay-remeda-purry": 3,
            "synthetic-ledger-control": 3,
            "upstream-typebox-validation": 494,
            "upstream-elysia-backend": 129,
        })
        self.assertEqual(locked_by_id["upstream-typebox-validation"]["category"], "validation")
        self.assertEqual(locked_by_id["upstream-typebox-validation"]["source"]["revision"],
                         "e0ec98c9dbbf6f6b8777f121a2da38f2d09cf2ed")
        self.assertEqual(locked_by_id["upstream-typebox-validation"]["lockfile"]["sha256"],
                         "7b9fbdf4ad124b549692c4244dce21483ddcd42f4080386cb04106e9ea173e4b")
        self.assertEqual(locked_by_id["upstream-elysia-backend"]["category"], "backend")
        self.assertEqual(locked_by_id["upstream-elysia-backend"]["source"]["revision"],
                         "e212071ad4197cadcb9d95027ba8b9d1dea9dd20")
        self.assertEqual(locked_by_id["upstream-elysia-backend"]["lockfile"]["sha256"],
                         "1e9ef9725947f7bd596aff14a34d388cfd938e052e03c3a9490b7596407acaff")

        for workload_id in ("upstream-typebox-validation", "upstream-elysia-backend"):
            result = by_id[workload_id]
            locked = locked_by_id[workload_id]
            self.assertEqual(len(result["rows"]), 32, workload_id)
            self.assertEqual(len(locked["sample"]), 32, workload_id)
            self.assertEqual(result["dependencies"]["state"], "installed", workload_id)
            self.assertEqual(result["dependencies"]["scripts"], "disabled", workload_id)
            self.assertEqual(result["container"]["exit_code"], 0, workload_id)
            self.assertTrue(all(check["passed"] for check in result["drift_checks"]), workload_id)
            self.assertEqual([len(batch.get("targets") or []) for batch in result.get("batches", [])],
                             [8, 8, 8, 8], workload_id)
            stages = result["score"]["stages"]
            self.assertEqual(stages["translated"]["yes"], 0, workload_id)
            self.assertEqual(stages["translated"]["states"]["no"], 32, workload_id)
            self.assertTrue(all(row["stages"]["translated"].get("reason") for row in result["rows"]), workload_id)
            self.assertTrue(result["score"]["refusal_reasons"], workload_id)
            for stage in ("compiled", "bridge_proved", "node_compared"):
                self.assertEqual(stages[stage]["yes"], 0, workload_id)
                self.assertEqual(stages[stage]["states"]["skipped"], 32, workload_id)
                self.assertEqual(stages[stage]["states"]["no"], 0, workload_id)
                self.assertEqual(stages[stage]["states"]["timeout"], 0, workload_id)
                self.assertEqual(stages[stage]["states"]["unavailable"], 0, workload_id)
            self.assertEqual(stages["protected_required"]["states"]["unadopted"], 32, workload_id)

        for workload in document["workloads"]:
            for row in workload["rows"]:
                node = row["stages"]["node_compared"]
                cases = node.get("cases")
                if node["state"] == "yes":
                    self.assertIsInstance(cases, dict, row["function"])
                    self.assertGreater(cases.get("agree", 0), 0, row["function"])
                if node["state"] == "no":
                    self.assertIsInstance(cases, dict, row["function"])
                    self.assertGreater(cases.get("differ", 0), 0, row["function"])
                if cases is not None:
                    self.assertEqual(set(cases), {"agree", "differ", "failed", "skipped"}, row["function"])
                    self.assertTrue(all(isinstance(value, int) and value >= 0 for value in cases.values()), row["function"])
                if workload["kind"] == "upstream":
                    self.assertEqual(row["stages"]["protected_required"]["state"], "unadopted", row["function"])
                self.assertNotIn("locked install failed", row["stages"]["translated"].get("reason", ""), row["function"])
        for workload_id in ("overlay-uniswap-sdk", "overlay-remeda-purry", "synthetic-ledger-control"):
            protected = by_id[workload_id]["score"]["stages"]["protected_required"]
            self.assertEqual(protected["yes"], 3, workload_id)
            self.assertEqual(protected["denominator"], 3, workload_id)
            self.assertEqual(by_id[workload_id]["protection"]["state"], "measured", workload_id)

        remeda_node = by_id["overlay-remeda-purry"]["score"]["stages"]["node_compared"]
        remeda_accounting = remeda_node["input_accounting"]
        self.assertEqual(remeda_accounting["totals"], {
            "agree": 979, "differ": 0, "failed": 221, "skipped": 0, "total": 1200})
        self.assertEqual(remeda_accounting["measured_coverage"]["measured"], 979)
        self.assertEqual(remeda_accounting["measured_coverage"]["counted_inputs"], 1200)
        self.assertEqual(remeda_node["comparison_parity"], {
            "matched": 979, "differed": 0, "denominator": 979, "fraction": 1.0})
        self.assertEqual(remeda_accounting["exclusions"]["per_function"], [{
            "function": "src/divide.ts::divide", "state": "yes", "generated": 400,
            "measured": 179, "excluded": 221, "failed": 221, "skipped": 0,
            "wholly_excluded": False}])
        uniswap_node = by_id["upstream-uniswap-liquidity-launcher"]["score"]["stages"]["node_compared"]
        uniswap_accounting = uniswap_node["input_accounting"]
        self.assertEqual(uniswap_accounting["totals"], {
            "agree": 400, "differ": 0, "failed": 0, "skipped": 0, "total": 400})
        self.assertEqual(uniswap_accounting["infrastructure"], {"rows": 0, "functions": []})
        self.assertEqual(uniswap_node["comparison_parity"], {
            "matched": 400, "differed": 0, "denominator": 400, "fraction": 1.0})
        markdown = evidence_path.with_suffix(".md").read_text()
        self.assertIn("## First and downstream blockers", markdown)
        self.assertIn("## Unmeasured stages and uncovered functions", markdown)
        self.assertIn("upstream-typebox-validation: translated 32/32", markdown)
        self.assertIn("upstream-elysia-backend: translated 32/32", markdown)
        self.assertIn("979/1200 inputs measured (81.6%)", markdown)
        self.assertIn("979/979 comparable inputs matched (100.0%)", markdown)
        self.assertIn("`src/divide.ts::divide`: 221/400 generated inputs excluded", markdown)
        self.assertIn("model could not evaluate the case", markdown)

class ScorecardCompareTest(unittest.TestCase):
    def comparison_document(self, rows, revision="rev-before", image="image-before",
                            digest="digest-before", lock="lock-before", denominator=None):
        rows = sorted(rows, key=lambda item: item["function"])
        for item in rows:
            node = item["stages"]["node_compared"]
            if node["state"] == "yes" and "cases" not in node:
                node["cases"] = {"agree": 1, "differ": 0, "failed": 0, "skipped": 0}
            elif node["state"] == "no" and "cases" not in node:
                node["cases"] = {"agree": 0, "differ": 1, "failed": 0, "skipped": 0}
        sample = [item["function"] for item in rows]
        workload = {"id": "fixture", "label": "Fixture", "kind": "overlay-fixture",
                    "source": {"type": "proofci-example", "revision": revision, "path": "examples/fixture"},
                    "inventory": {"denominator": denominator if denominator is not None else len(rows),
                                  "sha256": "inventory", "files": 1},
                    "sample": sample, "sample_coverage": 1.0,
                    "package_tree_sha256": "tree", "lockfile": {},
                    "dependencies": {"state": "not-needed"}, "drift_checks": [],
                    "rows": rows, "batches": [], "protection": {"state": "skipped"},
                    "score": scorecard.score_rows(rows),
                    "latency": scorecard.percentile_stage_rows(rows, [])}
        return {"schema": 1,
                "metadata": {"proofci_revision": revision, "image": image,
                             "image_digest": digest, "lock_sha256": lock},
                "selection": {"seed": "seed"}, "workloads": [workload],
                "latency": scorecard.summarize_latency([workload]),
                "reproduce": {"commands": ""}}

    def compare_pair(self, before_rows, after_rows, **kwargs):
        before = self.comparison_document(before_rows, **{key: value for key, value in kwargs.items()
                                                          if key in ("revision", "image", "digest", "lock", "denominator")})
        after_kwargs = dict(kwargs)
        after_kwargs.update(kwargs.get("after_overrides") or {})
        after_kwargs.pop("after_overrides", None)
        after = self.comparison_document(after_rows, **{key: value for key, value in after_kwargs.items()
                                                        if key in ("revision", "image", "digest", "lock", "denominator")})
        return scorecard.compare_scorecard_documents(before, after)

    def test_compare_reports_exact_stage_gains_and_blocker_shifts(self):
        before_row = row("src/a.ts::f", translated="no")
        before_row["stages"]["translated"]["reason"] = "`Proxy` is not supported yet"
        after_row = row("src/a.ts::f", translated="yes", compiled="yes", bridge="yes", node="yes")
        comparison = self.compare_pair([before_row], [after_row])
        translated = comparison["workloads"][0]["stages"]["translated"]
        self.assertEqual(translated["newly_gained"], [
            {"function": "src/a.ts::f", "before": "no", "after": "yes"}])
        self.assertEqual(translated["yes_delta"], 1)
        self.assertEqual(translated["regressed"], [])
        bridge = comparison["workloads"][0]["stages"]["bridge_proved"]
        self.assertEqual(bridge["newly_gained"][0]["function"], "src/a.ts::f")
        shifts = comparison["workloads"][0]["blockers"]["first"]["shifts"]
        self.assertTrue(any(item["direction"] == "shrank" and item["before"] == 1 and item["after"] == 0
                            for item in shifts))
        self.assertEqual(comparison["regression"]["count"], 0)

    def test_compare_reports_yes_to_measured_negative_timeout_and_unavailable_as_regressions(self):
        rows_before = []
        rows_after = []
        for index, state in enumerate(("no", "timeout", "unavailable")):
            before = row(f"src/a.ts::f{index}", translated="yes", compiled="yes", bridge="yes")
            after = row(f"src/a.ts::f{index}", translated="yes", compiled="yes", bridge=state)
            rows_before.append(before)
            rows_after.append(after)
        comparison = self.compare_pair(rows_before, rows_after)
        regressed = comparison["workloads"][0]["stages"]["bridge_proved"]["regressed"]
        self.assertEqual([item["after"] for item in regressed], ["no", "timeout", "unavailable"])
        self.assertEqual(comparison["regression"]["count"], 3)
        self.assertEqual(comparison["aggregate"]["stages"]["bridge_proved"]["yes_delta"], -3)

    def test_yes_to_skipped_or_unadopted_is_disclosed_but_not_a_regression(self):
        before_one = row("src/a.ts::skip", translated="yes", compiled="yes", bridge="yes")
        after_one = row("src/a.ts::skip", translated="yes", compiled="yes", bridge="skipped")
        before_two = row("src/a.ts::unadopted", translated="yes", compiled="yes", bridge="yes")
        after_two = row("src/a.ts::unadopted", translated="yes", compiled="yes", bridge="unadopted")
        comparison = self.compare_pair([before_one, before_two], [after_one, after_two])
        bridge = comparison["workloads"][0]["stages"]["bridge_proved"]
        self.assertEqual(len(bridge["positive_then_inconclusive"]), 2)
        self.assertEqual(bridge["regressed"], [])
        self.assertEqual(comparison["regression"]["count"], 0)

    def test_compare_reports_node_coverage_parity_and_newly_differing_inputs(self):
        before = row("src/a.ts::f", translated="yes", compiled="yes", node="no")
        before["stages"]["node_compared"]["cases"] = {"agree": 2, "differ": 1, "failed": 0, "skipped": 0}
        after = row("src/a.ts::f", translated="yes", compiled="yes", node="no")
        after["stages"]["node_compared"]["cases"] = {"agree": 1, "differ": 2, "failed": 0, "skipped": 0}
        comparison = self.compare_pair([before], [after])
        node = comparison["workloads"][0]["node_inputs"]
        self.assertEqual(node["newly_differing_inputs"], 1)
        self.assertEqual(node["newly_differing_functions"], [{
            "function": "src/a.ts::f", "before_differ": 1, "after_differ": 2, "delta": 1}])
        self.assertEqual(node["comparison_parity"]["before"]["fraction"], 2 / 3)
        self.assertEqual(node["comparison_parity"]["after"]["fraction"], 1 / 3)
        self.assertAlmostEqual(node["comparison_parity"]["fraction_delta"], -1 / 3)
        self.assertEqual(comparison["regression"]["newly_differing_inputs"], 1)

    def test_node_difference_on_previously_unmeasured_function_is_flagged(self):
        before = row("src/a.ts::f", translated="yes", compiled="yes", node="skipped")
        before["stages"]["node_compared"]["cases"] = {"agree": 0, "differ": 0, "failed": 2, "skipped": 0}
        after = row("src/a.ts::f", translated="yes", compiled="yes", node="no")
        after["stages"]["node_compared"]["cases"] = {"agree": 0, "differ": 2, "failed": 0, "skipped": 0}
        comparison = self.compare_pair([before], [after])
        self.assertEqual(comparison["workloads"][0]["node_inputs"]["newly_differing_inputs"], 2)
        self.assertEqual(comparison["regression"]["newly_differing_inputs"], 2)

    def test_compare_discloses_lock_revision_image_sample_and_denominator_mismatches(self):
        before = row("src/a.ts::f", translated="yes")
        after_rows = [row("src/a.ts::f", translated="yes"), row("src/a.ts::new", translated="no")]
        before_doc = self.comparison_document([before], revision="oldrev", image="oldimage",
                                              digest="olddigest", lock="oldlock", denominator=3)
        after_doc = self.comparison_document(after_rows, revision="newrev", image="newimage",
                                             digest="newdigest", lock="newlock", denominator=4)
        comparison = scorecard.compare_scorecard_documents(before_doc, after_doc)
        changed = {item["field"] for item in comparison["provenance"]["changes"]}
        self.assertEqual(changed, {"proofci_revision", "image", "image_digest", "lock_sha256"})
        workload = comparison["workloads"][0]
        self.assertFalse(workload["sample"]["match"])
        self.assertEqual(workload["sample"]["only_after"], ["src/a.ts::new"])
        self.assertEqual(workload["inventory_denominator"], {
            "before": 3, "after": 4, "delta": 1, "match": False})
        self.assertTrue(any("frozen sample changed" in warning for warning in comparison["warnings"]))
        self.assertTrue(any("inventory denominator changed" in warning for warning in comparison["warnings"]))
        self.assertEqual(workload["stages"]["translated"]["common_functions"], 1)

    def test_compare_validation_rejects_non_scorecard_json(self):
        valid = self.comparison_document([row("src/a.ts::f")])
        invalid = json.loads(json.dumps(valid))
        invalid["schema"] = 2
        with self.assertRaisesRegex(ValueError, "schema"):
            scorecard.compare_scorecard_documents(invalid, valid)
        bad_rows = json.loads(json.dumps(valid))
        bad_rows["workloads"][0]["rows"] = []
        with self.assertRaisesRegex(ValueError, "frozen sample"):
            scorecard.compare_scorecard_documents(valid, bad_rows)
        bad_counts = json.loads(json.dumps(valid))
        bad_counts["workloads"][0]["rows"][0]["stages"]["node_compared"]["cases"] = {
            "agree": -1, "differ": 0, "failed": 0, "skipped": 0}
        with self.assertRaisesRegex(ValueError, "cases"):
            scorecard.compare_scorecard_documents(valid, bad_counts)
        duplicate = json.loads(json.dumps(valid))
        duplicate["workloads"][0]["rows"].append(json.loads(json.dumps(
            duplicate["workloads"][0]["rows"][0])))
        duplicate["workloads"][0]["sample"].append("src/a.ts::f")
        with self.assertRaisesRegex(ValueError, "duplicate"):
            scorecard.compare_scorecard_documents(valid, duplicate)

    def test_compare_cli_writes_json_and_markdown_and_returns_zero_without_regression(self):
        before = self.comparison_document([row("src/a.ts::f", translated="yes")])
        after = self.comparison_document([row("src/a.ts::f", translated="yes")],
                                         revision="rev-after", image="image-after",
                                         digest="digest-after", lock="lock-after")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            before_path, after_path = root / "before.json", root / "after.json"
            json_path, markdown_path = root / "comparison.json", root / "comparison.md"
            before_path.write_text(json.dumps(before))
            after_path.write_text(json.dumps(after))
            code = scorecard.main(["compare", "--before", str(before_path), "--after", str(after_path),
                                   "--json", str(json_path), "--markdown", str(markdown_path),
                                   "--fail-on-regression"])
            self.assertEqual(code, 0)
            written = json.loads(json_path.read_text())
            markdown = markdown_path.read_text()
            self.assertEqual(written["schema"], 1)
            self.assertEqual(written["regression"]["count"], 0)
            self.assertIn("# TypeScript scorecard comparison", markdown)
            self.assertIn("## Aggregate stage deltas", markdown)
            self.assertIn("## Blocker shifts", markdown)
            self.assertIn("## Latency deltas", markdown)
            self.assertIn("proofci_revision", markdown)

    def test_compare_cli_fail_on_regression_exit_one_for_stage_regression(self):
        before = self.comparison_document([row("src/a.ts::f", translated="yes", compiled="yes", bridge="yes")])
        after = self.comparison_document([row("src/a.ts::f", translated="yes", compiled="yes", bridge="timeout")])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            before_path, after_path = root / "before.json", root / "after.json"
            before_path.write_text(json.dumps(before))
            after_path.write_text(json.dumps(after))
            code = scorecard.main(["compare", "--before", str(before_path), "--after", str(after_path),
                                   "--json", str(root / "comparison.json"), "--fail-on-regression"])
            self.assertEqual(code, 1)

    def test_compare_cli_fail_on_regression_exit_one_for_new_node_disagreement(self):
        before_row = row("src/a.ts::f", translated="yes", compiled="yes", node="no")
        before_row["stages"]["node_compared"]["cases"] = {"agree": 1, "differ": 1, "failed": 0, "skipped": 0}
        after_row = row("src/a.ts::f", translated="yes", compiled="yes", node="no")
        after_row["stages"]["node_compared"]["cases"] = {"agree": 0, "differ": 2, "failed": 0, "skipped": 0}
        before = self.comparison_document([before_row])
        after = self.comparison_document([after_row])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            before_path, after_path = root / "before.json", root / "after.json"
            before_path.write_text(json.dumps(before))
            after_path.write_text(json.dumps(after))
            code = scorecard.main(["compare", "--before", str(before_path), "--after", str(after_path),
                                   "--json", str(root / "comparison.json"), "--fail-on-regression"])
            self.assertEqual(code, 1)

    def test_compare_cli_positive_inconclusive_exit_zero(self):
        before = self.comparison_document([row("src/a.ts::f", translated="yes", compiled="yes", bridge="yes")])
        after = self.comparison_document([row("src/a.ts::f", translated="yes", compiled="yes", bridge="skipped")])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            before_path, after_path = root / "before.json", root / "after.json"
            before_path.write_text(json.dumps(before))
            after_path.write_text(json.dumps(after))
            code = scorecard.main(["compare", "--before", str(before_path), "--after", str(after_path),
                                   "--json", str(root / "comparison.json"), "--fail-on-regression"])
            self.assertEqual(code, 0)

    def test_compare_output_is_deterministic_for_identical_inputs(self):
        before = self.comparison_document([row("src/a.ts::f", translated="yes")])
        after = self.comparison_document([row("src/a.ts::f", translated="yes")],
                                         revision="rev-after", image="image-after",
                                         digest="digest-after", lock="lock-after")
        first = scorecard.compare_scorecard_documents(before, after)
        second = scorecard.compare_scorecard_documents(before, after)
        self.assertEqual(first, second)
        self.assertNotIn("generated_at", first)
        self.assertEqual(first["provenance"]["before"]["scorecard_sha256"],
                         scorecard.sha256_bytes(scorecard.stable_json(before).encode()))
        self.assertEqual(scorecard.markdown_comparison(first), scorecard.markdown_comparison(second))

    def test_compare_cli_newly_compared_function_with_disagreement_fails_gate(self):
        before = self.comparison_document([row("src/a.ts::f", translated="no", compiled="skipped", node="skipped")])
        after_row = row("src/a.ts::f", translated="yes", compiled="yes", node="no")
        after_row["stages"]["node_compared"]["cases"] = {"agree": 193, "differ": 7, "failed": 0, "skipped": 0}
        after = self.comparison_document([after_row])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            before_path, after_path = root / "before.json", root / "after.json"
            before_path.write_text(json.dumps(before))
            after_path.write_text(json.dumps(after))
            code = scorecard.main(["compare", "--before", str(before_path), "--after", str(after_path),
                                   "--json", str(root / "comparison.json"), "--fail-on-regression"])
            self.assertEqual(code, 1)
            report = json.loads((root / "comparison.json").read_text())
            self.assertEqual(report["regression"]["newly_differing_inputs"], 7)
            self.assertEqual(report["regression"]["newly_differing_functions"][0]["function"], "src/a.ts::f")

    def test_compare_reports_latency_deltas(self):
        before_row = row("src/a.ts::f", translated="yes")
        after_row = row("src/a.ts::f", translated="yes")
        before = self.comparison_document([before_row])
        after = self.comparison_document([after_row])
        for document, median in ((before, 2.0), (after, 5.5)):
            workload = document["workloads"][0]
            workload["latency"] = {"translation_batch_wall": {"n": 2, "median": median, "p90": median + 1, "max": median + 2}}
        comparison = scorecard.compare_scorecard_documents(before, after)
        latency = comparison["workloads"][0]["latency"]["translation_batch_wall"]
        self.assertEqual(latency["delta"], {"n": 0, "median": 3.5, "p90": 3.5, "max": 3.5})


class ScorecardGitMaterializationTest(unittest.TestCase):
    def test_git_input_is_archived_from_pinned_object_not_mutable_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            origin = root / "origin"
            origin.mkdir()
            subprocess.run(["git", "init", "-q"], cwd=origin, check=True)
            (origin / "file.txt").write_text("pinned\n")
            subprocess.run(["git", "add", "file.txt"], cwd=origin, check=True)
            subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                            "commit", "-q", "-m", "pinned"], cwd=origin, check=True)
            revision = subprocess.check_output(["git", "-C", str(origin), "rev-parse", "HEAD"], text=True).strip()
            cache = root / "cache"
            cache.mkdir()
            mutable = cache / "fixture"
            subprocess.run(["git", "clone", "-q", str(origin), str(mutable)], check=True)
            subprocess.run(["git", "-C", str(mutable), "checkout", "-q", revision], check=True)
            (mutable / "file.txt").write_text("contaminated\n")
            dest = root / "dest"
            scorecard.materialize_git({"url": str(origin), "revision": revision, "id": "fixture"}, cache, dest)
            self.assertEqual((dest / "file.txt").read_text(), "pinned\n")
            self.assertFalse((dest / ".git").exists())


class ScorecardMeasurementAttributionTest(unittest.TestCase):
    def test_batch_compile_failure_is_split_before_attributing_functions(self):
        from proofci import bridge, lean, typescript

        targets = ["src/good1.ts::good1", "src/good2.ts::good2", "src/bad.ts::bad"]

        def fake_extract(checkout, package, work, functions, vendor_dir=None):
            extraction = types.SimpleNamespace(
                module="Fixture", lean_file=work / "Fixture.lean", failures={},
                signatures={target: {"file": target.split("::", 1)[0], "name": target.rsplit("::", 1)[1]}
                            for target in functions},
                assumed={}, assumptions={}, effects={}, effect_list=[], service_list=[], files=[], imports={},
                checkout=checkout, binds=(), root=checkout, policy=checkout, effect_entries=[])
            extraction.targets = list(functions)
            return extraction

        def fake_assemble(root, extracted_file, module, contract_dir, proofs_dir):
            extraction = fake_assemble.extractions.pop(0)
            return types.SimpleNamespace(root=root, crate_module=module, targets=extraction.targets)

        extract_calls = []
        def recording_extract(*args, **kwargs):
            extract_calls.append(list(args[3]))
            extraction = fake_extract(*args, **kwargs)
            fake_assemble.extractions.append(extraction)
            return extraction
        fake_assemble.extractions = []

        def fake_build(ws):
            if "src/bad.ts::bad" in ws.targets:
                return "Lean error inside bad"
            if len(ws.targets) > 1:
                return "one batch member broke the shared compile"
            return None

        def fake_bridge_run(extraction, work, functions, **kwargs):
            return {target: types.SimpleNamespace(status=bridge.PROVED, reason="", seconds=0.1)
                    for target in functions}

        def fake_differential(*args, **kwargs):
            extraction = args[4]
            detail = kwargs.get("detail")
            if detail is not None:
                detail.update(differ=[], skipped={}, cases={
                    target: {"agree": 1, "differ": 0, "failed": 0, "skipped": 0}
                    for target in extraction.targets})
            return [], [], None

        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(typescript, "extract", side_effect=recording_extract), \
                mock.patch.object(lean, "assemble", side_effect=fake_assemble), \
                mock.patch.object(lean, "build_translation", side_effect=fake_build), \
                mock.patch.object(bridge, "run", side_effect=fake_bridge_run), \
                mock.patch.object(typescript, "differential", side_effect=fake_differential):
            result = scorecard.measure_in_image({
                "checkout": tmp, "package": ".", "work": str(Path(tmp) / "work"),
                "targets": targets, "batch_size": 3, "bridge_jobs": 1})
        rows = {row["function"]: row for row in result["rows"]}
        self.assertEqual(rows["src/good1.ts::good1"]["stages"]["compiled"]["state"], "yes")
        self.assertEqual(rows["src/good2.ts::good2"]["stages"]["compiled"]["state"], "yes")
        self.assertEqual(rows["src/bad.ts::bad"]["stages"]["compiled"]["state"], "no")
        self.assertEqual(rows["src/good1.ts::good1"]["stages"]["node_compared"]["state"], "yes")
        self.assertEqual(rows["src/bad.ts::bad"]["stages"]["node_compared"]["state"], "skipped")
        self.assertGreater(len(extract_calls), 1)
        self.assertNotIn("one batch member broke the shared compile",
                         rows["src/good1.ts::good1"]["stages"]["compiled"].get("reason", ""))

    def test_legacy_batch_refusals_split_but_infrastructure_failures_do_not(self):
        from proofci import typescript
        from proofci.extract import InfrastructureFailure, Unsupported

        def measure_with(error):
            targets = ["src/good.ts::good", "src/other.ts::other"]
            calls = []

            def raising_extract(checkout, package, work, functions, vendor_dir=None):
                calls.append(list(functions))
                if isinstance(error, Unsupported) and len(functions) == 1:
                    raise Unsupported(f"refusal for {functions[0]}")
                raise error

            with tempfile.TemporaryDirectory() as tmp, mock.patch.object(typescript, "extract", side_effect=raising_extract):
                result = scorecard.measure_in_image({
                    "checkout": tmp, "package": ".", "work": str(Path(tmp) / "work"),
                    "targets": targets, "batch_size": 2, "bridge_jobs": 1})
            return result, calls

        # The scorecard runs the translator in the locked image. Older versions
        # can turn one unsupported signature into a batch-wide exception.
        result, calls = measure_with(Unsupported("unsupported signature"))
        targets = ["src/good.ts::good", "src/other.ts::other"]
        self.assertEqual(calls, [targets, [targets[0]], [targets[1]]])
        self.assertEqual(result["batches"][0]["translation"]["state"], "split")
        for row in result["rows"]:
            self.assertEqual(row["stages"]["translated"]["state"], "no")
            self.assertEqual(row["stages"]["translated"]["reason"], f"refusal for {row['function']}")
            self.assertEqual(row["stages"]["compiled"]["state"], "skipped")

        result, calls = measure_with(InfrastructureFailure("the TypeScript translator did not start: no CPU lane was available"))
        self.assertEqual(calls, [["src/good.ts::good", "src/other.ts::other"]])
        self.assertEqual(result["batches"][0]["translation"]["state"], "unavailable")
        for row in result["rows"]:
            self.assertEqual(row["stages"]["translated"]["state"], "unavailable")
            self.assertIn("did not start", row["stages"]["translated"]["reason"])

    def test_failed_locked_install_is_unavailable_and_never_measured_as_product_refusal(self):
        lock = {
            "seed": "seed", "proofci": {"revision": "proofrev", "image": "image", "image_digest": "digest"},
            "workloads": [{
                "id": "w", "label": "W", "kind": "upstream", "adoption": "none",
                "source": {"type": "proofci-example", "revision": "rev", "path": "example", "package": ".", "exclude": []},
                "lockfile": {"path": "package-lock.json", "manager": "npm", "sha256": "lockhash"},
                "sample_size": 1, "inventory": {"denominator": 1, "sha256": "inv", "files": 1},
                "package_tree_sha256": "tree", "sample": ["src/a.ts::f"], "sample_coverage": 1.0,
                "selection_seed": "seed\0w",
            }],
        }
        lock["lock_sha256"] = scorecard.lock_payload_sha256(lock)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lock_path = root / "lock.json"
            lock_path.write_text(json.dumps(lock))
            work = root / "work"
            work.mkdir()
            sentinel = work / "sentinel.txt"
            sentinel.write_text("keep")
            measure = mock.Mock(side_effect=AssertionError("measurement must not run after install failure"))
            with mock.patch.object(scorecard, "materialize_example", side_effect=lambda *args: (Path(args[-1]).mkdir(parents=True, exist_ok=True), Path(args[-1]))[1]), \
                    mock.patch.object(scorecard, "validate_drift", return_value=[{"name": "frozen", "passed": True, "detail": "ok"}]), \
                    mock.patch.object(scorecard, "install_locked", return_value={"state": "failed", "reason": "locked install failed", "log_tail": "npm error"}), \
                    mock.patch.object(scorecard, "measure_in_container", measure):
                document, json_path, _ = scorecard.run_scorecard(lock_path, work, root / "out", root)
            row = document["workloads"][0]["rows"][0]
            self.assertEqual(row["stages"]["translated"]["state"], "unavailable")
            self.assertIn("locked install failed", row["stages"]["translated"]["reason"])
            self.assertEqual(row["stages"]["compiled"]["state"], "skipped")
            self.assertEqual(document["workloads"][0]["score"]["stages"]["translated"]["states"]["no"], 0)
            measure.assert_not_called()
            self.assertEqual(sentinel.read_text(), "keep")
            self.assertTrue(json_path.is_file())


class ScorecardCorpusExpansionTest(unittest.TestCase):
    def add_migration(self, lock, document):
        settings = {field: lock.get(field) for field in scorecard.MEASUREMENT_SETTING_FIELDS}
        settings["proofci"] = lock["proofci"]
        document["metadata"]["lock_digest_migration"] = {
            "reason": "test migration", "previous_algorithm": "workloads",
            "current_algorithm": "full lock", "raw_evidence_reuse": "test reuse",
            "legacy_workloads_sha256": scorecard.legacy_workloads_sha256(lock),
            "canonical_lock_sha256": lock["lock_sha256"],
            "measurement_settings": settings}

    def expanded_fixture(self):
        lock = minimal_lock()
        document = minimal_document(lock)
        self.add_migration(lock, document)
        added_lock_workload = json.loads(json.dumps(lock["workloads"][0]))
        added_lock_workload.update({"id": "added-validation", "label": "Added validation",
                                    "category": "validation"})
        extended = json.loads(json.dumps(lock))
        extended["workloads"].append(added_lock_workload)
        extended["lock_sha256"] = scorecard.lock_payload_sha256(extended)
        added_result = json.loads(json.dumps(document["workloads"][0]))
        added_result.update({"id": "added-validation", "label": "Added validation",
                             "category": "validation"})
        expanded_document = json.loads(json.dumps(document))
        expanded_document["workloads"].append(added_result)
        expanded_document["metadata"]["lock_sha256"] = extended["lock_sha256"]
        extension = {
            "reason": "add a validation workload",
            "added_at": "2026-01-01T00:00:00Z",
            "added_workload_ids": ["added-validation"],
            "historical_lock_sha256": lock["lock_sha256"],
            "historical_rows": "historical rows reused"}
        expanded_document["metadata"]["lock_digest_migration"]["corpus_extension"] = extension
        return lock, document, extended, expanded_document

    def test_append_only_extension_validates_the_unchanged_historical_subset(self):
        lock, document, extended, expanded_document = self.expanded_fixture()
        scorecard.validate_evidence_matches_lock(lock, document)
        scorecard.validate_evidence_matches_lock(extended, expanded_document)

    def test_extension_rejects_historical_denominator_or_row_lock_drift(self):
        _, _, extended, expanded_document = self.expanded_fixture()
        mutated = json.loads(json.dumps(extended))
        mutated["workloads"][0]["inventory"]["denominator"] += 1
        mutated["lock_sha256"] = scorecard.lock_payload_sha256(mutated)
        with self.assertRaisesRegex(ValueError, "historical subset|canonical hash|legacy workload"):
            scorecard.validate_evidence_matches_lock(mutated, expanded_document)

    def test_extension_must_be_disclosed_when_the_lock_grows(self):
        _, _, extended, expanded_document = self.expanded_fixture()
        undocumented = json.loads(json.dumps(expanded_document))
        del undocumented["metadata"]["lock_digest_migration"]["corpus_extension"]
        with self.assertRaisesRegex(ValueError, "canonical hash"):
            scorecard.validate_evidence_matches_lock(extended, undocumented)

    def test_extension_requires_append_only_locked_order(self):
        _, _, extended, expanded_document = self.expanded_fixture()
        reordered = json.loads(json.dumps(extended))
        reordered["workloads"] = [reordered["workloads"][1], reordered["workloads"][0]]
        reordered["lock_sha256"] = scorecard.lock_payload_sha256(reordered)
        with self.assertRaisesRegex(ValueError, "append-only"):
            scorecard.validate_evidence_matches_lock(reordered, expanded_document)

    def test_expansion_config_accepts_null_historical_lockfile_and_rejects_input_drift(self):
        lock = minimal_lock()
        historical = lock["workloads"][0]
        config = {"version": 1, "seed": lock["seed"], "sample_size": lock["sample_size"],
                  "proofci": lock["proofci"],
                  "workloads": [{"id": historical["id"], "label": historical["label"],
                                 "kind": historical["kind"], "adoption": historical["adoption"],
                                 "source": historical["source"], "lockfile": None,
                                 "sample_size": historical["sample_size"]}]}
        for field in scorecard.MEASUREMENT_SETTING_FIELDS:
            if field not in config:
                config[field] = lock.get(field)
        scorecard.expansion_config_matches_lock(config, lock)
        drifted = json.loads(json.dumps(config))
        drifted["workloads"][0]["source"]["exclude"] = ["^src/internal/"]
        with self.assertRaisesRegex(ValueError, "historical workload"):
            scorecard.expansion_config_matches_lock(drifted, lock)
        drifted = json.loads(json.dumps(config))
        drifted["sample_size"] += 1
        with self.assertRaisesRegex(ValueError, "sample_size"):
            scorecard.expansion_config_matches_lock(drifted, lock)
        omitted = json.loads(json.dumps(config))
        del omitted["workloads"][0]["source"]
        with self.assertRaisesRegex(ValueError, "omits historical workload"):
            scorecard.expansion_config_matches_lock(omitted, lock)

    def test_expansion_config_requires_historical_workloads_and_distinct_ids(self):
        lock = minimal_lock()
        historical = lock["workloads"][0]
        config = {"version": 1, "seed": lock["seed"], "sample_size": lock["sample_size"],
                  "batch_size": lock["batch_size"], "bridge_timeout": lock["bridge_timeout"],
                  "bridge_budget": lock["bridge_budget"], "bridge_jobs": lock["bridge_jobs"],
                  "node_cases": lock["node_cases"], "node_timeout": lock["node_timeout"],
                  "host_timeout": lock["host_timeout"], "proofci": lock["proofci"],
                  "workloads": []}
        with self.assertRaisesRegex(ValueError, "omits historical workload"):
            scorecard.expansion_config_matches_lock(config, lock)
        entry = {"id": historical["id"], "label": historical["label"],
                 "kind": historical["kind"], "adoption": historical["adoption"],
                 "source": historical["source"], "lockfile": None,
                 "sample_size": historical["sample_size"]}
        config["workloads"] = [entry, json.loads(json.dumps(entry))]
        with self.assertRaisesRegex(ValueError, "repeats workload"):
            scorecard.expansion_config_matches_lock(config, lock)

    def test_duplicate_expansion_refuses_before_freezing_or_measuring(self):
        lock = minimal_lock()
        config = {"version": 1, "seed": lock["seed"], "sample_size": lock["sample_size"],
                  "batch_size": lock["batch_size"], "bridge_timeout": lock["bridge_timeout"],
                  "bridge_budget": lock["bridge_budget"], "bridge_jobs": lock["bridge_jobs"],
                  "node_cases": lock["node_cases"], "node_timeout": lock["node_timeout"],
                  "host_timeout": lock["host_timeout"], "proofci": lock["proofci"],
                  "workloads": lock["workloads"]}
        with mock.patch.object(scorecard, "freeze_workloads") as freeze, \
                mock.patch.object(scorecard, "measure_locked_workload") as measure:
            with self.assertRaisesRegex(ValueError, "adds no workloads"):
                scorecard.freeze_corpus_extension(config, lock, ROOT)
        freeze.assert_not_called()
        measure.assert_not_called()

    def test_expand_freezes_sample_before_measurement_and_preserves_historical_rows(self):
        lock = minimal_lock()
        document = minimal_document(lock)
        self.add_migration(lock, document)
        original_rows = json.loads(json.dumps(document["workloads"][0]["rows"]))
        added_lock_workload = json.loads(json.dumps(lock["workloads"][0]))
        added_lock_workload.update({"id": "added-validation", "label": "Added validation",
                                    "category": "validation"})
        events = []

        def fake_freeze(config, old_lock, repo_root):
            events.append("freeze")
            extended = json.loads(json.dumps(old_lock))
            extended["workloads"].append(added_lock_workload)
            extended["lock_sha256"] = scorecard.lock_payload_sha256(extended)
            return extended, ["added-validation"]

        def fake_measure(extended_lock, workload, work_dir, repo_root, skip_protection=False):
            events.append("measure")
            self.assertEqual(workload["id"], "added-validation")
            result = json.loads(json.dumps(document["workloads"][0]))
            result.update({"id": "added-validation", "label": "Added validation",
                           "category": "validation"})
            return result

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lock_path = root / "scorecard.lock.json"
            evidence_path = root / "typescript-scorecard.json"
            config_path = root / "scorecard.config.json"
            lock_path.write_text(json.dumps(lock))
            evidence_path.write_text(json.dumps(document))
            config_path.write_text(json.dumps({"workloads": []}))
            evidence_path.with_suffix(".md").write_text("stale\n")
            with mock.patch.object(scorecard, "freeze_corpus_extension", side_effect=fake_freeze), \
                    mock.patch.object(scorecard, "measure_locked_workload", side_effect=fake_measure):
                scorecard.expand_scorecard(config_path, lock_path, evidence_path, root / "work", root,
                                           "add validation evidence")
            self.assertEqual(events, ["freeze", "measure"])
            final_lock = json.loads(lock_path.read_text())
            final_document = json.loads(evidence_path.read_text())
            self.assertEqual([item["id"] for item in final_lock["workloads"]],
                             ["fixture", "added-validation"])
            self.assertEqual(final_document["workloads"][0]["rows"], original_rows)
            extension = final_document["metadata"]["lock_digest_migration"]["corpus_extension"]
            self.assertEqual(extension["added_workload_ids"], ["added-validation"])
            self.assertEqual(extension["historical_lock_sha256"], lock["lock_sha256"])
            scorecard.validate_evidence_matches_lock(final_lock, final_document)
            markdown = evidence_path.with_suffix(".md").read_text()
            self.assertIn("Unmeasured stages and uncovered functions", markdown)
            self.assertIn("First and downstream blockers", markdown)

    def test_second_expansion_rebinds_the_historical_digest_to_the_prior_lock(self):
        lock, document, extended, expanded_document = self.expanded_fixture()
        second_lock_workload = json.loads(json.dumps(extended["workloads"][0]))
        second_lock_workload.update({"id": "added-backend", "label": "Added backend",
                                     "category": "backend"})
        events = []

        def fake_freeze(config, old_lock, repo_root):
            events.append("freeze")
            self.assertEqual(old_lock, extended)
            final = json.loads(json.dumps(old_lock))
            final["workloads"].append(second_lock_workload)
            final["lock_sha256"] = scorecard.lock_payload_sha256(final)
            return final, ["added-backend"]

        def fake_measure(extended_lock, workload, work_dir, repo_root, skip_protection=False):
            events.append("measure")
            self.assertEqual(workload["id"], "added-backend")
            result = json.loads(json.dumps(expanded_document["workloads"][0]))
            result.update({"id": "added-backend", "label": "Added backend",
                           "category": "backend"})
            return result

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lock_path = root / "scorecard.lock.json"
            evidence_path = root / "typescript-scorecard.json"
            config_path = root / "scorecard.config.json"
            lock_path.write_text(json.dumps(extended))
            evidence_path.write_text(json.dumps(expanded_document))
            config_path.write_text(json.dumps({"workloads": []}))
            with mock.patch.object(scorecard, "freeze_corpus_extension", side_effect=fake_freeze),                     mock.patch.object(scorecard, "measure_locked_workload", side_effect=fake_measure):
                scorecard.expand_scorecard(config_path, lock_path, evidence_path, root / "work", root,
                                           "add backend evidence")
            final_document = json.loads(evidence_path.read_text())
            migration = final_document["metadata"]["lock_digest_migration"]
            self.assertEqual(migration["canonical_lock_sha256"], extended["lock_sha256"])
            self.assertEqual(migration["corpus_extension"]["historical_lock_sha256"], extended["lock_sha256"])
            self.assertEqual(migration["corpus_extension"]["added_workload_ids"], ["added-backend"])
            self.assertEqual(events, ["freeze", "measure"])

    def test_first_and_downstream_blockers_are_reported_separately(self):
        blocked = row("src/a.ts::blocked", translated="no")
        blocked["stages"]["translated"]["reason"] = "src/a.ts:1:1: `Proxy` is not supported yet"
        downstream = row("src/a.ts::downstream", translated="yes", compiled="yes", bridge="no", node="skipped")
        downstream["stages"]["bridge_proved"]["reason"] = "the bridge theorem did not check: STUCK"
        downstream["stages"]["node_compared"]["reason"] = "every generated input left the model or was skipped"
        first = scorecard.first_blockers([blocked, downstream])
        self.assertEqual(len(first), 1)
        self.assertEqual(first[0]["state"], "no")
        self.assertIn("`_` is not supported yet", first[0]["reason"])
        bridge = scorecard.downstream_blockers([blocked, downstream], "bridge_proved")
        self.assertEqual(len(bridge), 1)
        self.assertEqual(bridge[0]["state"], "no")
        node = scorecard.downstream_blockers([blocked, downstream], "node_compared")
        self.assertEqual(len(node), 1)
        self.assertEqual(node[0]["state"], "skipped")


class ScorecardScratchTest(unittest.TestCase):
    def test_scratch_is_fresh_child_and_preserves_parent_contents_and_symlinks(self):
        with tempfile.TemporaryDirectory() as parent, tempfile.TemporaryDirectory() as outside:
            root = Path(parent) / "work"
            root.mkdir()
            sentinel = root / "sentinel.txt"
            sentinel.write_text("keep")
            target = Path(outside) / "outside.txt"
            target.write_text("outside")
            link = root / "linked"
            link.symlink_to(target)
            with contextlib.ExitStack() as stack:
                first = stack.enter_context(scorecard.temporary_scratch(root, "run"))
                second = stack.enter_context(scorecard.temporary_scratch(root, "run"))
                self.assertNotEqual(first, second)
                self.assertEqual(first.parent, root)
                self.assertTrue(first.is_dir())
                (first / "child.txt").write_text("scratch")
            self.assertFalse(first.exists())
            self.assertFalse(second.exists())
            self.assertEqual(sentinel.read_text(), "keep")
            self.assertTrue(link.is_symlink())
            self.assertEqual(os.readlink(link), str(target))
            self.assertEqual(target.read_text(), "outside")

    def test_tree_hash_does_not_follow_symlinked_directories(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            (root / "src" / "f.ts").write_text("export function f() {}\n")
            (root / "src" / "loop").symlink_to(root, target_is_directory=True)
            digest = scorecard.sha256_tree(root)
            self.assertEqual(digest, scorecard.sha256_tree(root))


class ScorecardCiCostTest(unittest.TestCase):
    def test_default_pr_ci_does_not_run_the_scorecard(self):
        workflow = (ROOT / ".github" / "workflows" / "ci.yml").read_text()
        forbidden = ("scorecard.py run", "scorecard.py freeze", "scorecard.py expand",
                     "scorecard.py protect", "survey/run.mjs", "survey/blockers.mjs")
        for command in forbidden:
            self.assertNotIn(command, workflow)


if __name__ == "__main__":
    unittest.main()


class ScorecardContainerLimitsTest(unittest.TestCase):
    def test_memory_and_cpu_caps_are_added_and_nothing_else_is_accepted(self):
        with mock.patch.dict(os.environ, {"PROOFCI_SCORECARD_LIMITS": "memory=3g,cpus=2"}):
            command = scorecard.docker_base("image", [], "none")
        self.assertEqual(command[command.index("--memory") + 1], "3g")
        self.assertEqual(command[command.index("--memory-swap") + 1], "3g")
        self.assertEqual(command[command.index("--cpus") + 1], "2")
        self.assertIn("--read-only", command)
        with mock.patch.dict(os.environ, {"PROOFCI_SCORECARD_LIMITS": ""}):
            self.assertNotIn("--memory", scorecard.docker_base("image", [], "none"))
        for bad in ("privileged=true", "memory=3g --privileged", "cpus=2;rm"):
            with mock.patch.dict(os.environ, {"PROOFCI_SCORECARD_LIMITS": bad}):
                with self.assertRaises(ValueError):
                    scorecard.docker_base("image", [], "none")
