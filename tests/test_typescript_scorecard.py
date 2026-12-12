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
        settings = {"seed": lock["seed"], "sample_size": lock["sample_size"],
                    "proofci": lock["proofci"]}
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
        mutated = json.loads(json.dumps(lock))
        mutated["node_cases"] = 1
        with self.assertRaisesRegex(ValueError, "payload hash mismatch"):
            scorecard.validate_evidence_matches_lock(mutated, document)
        migration = document["metadata"]["lock_digest_migration"]
        self.assertEqual(migration["legacy_workloads_sha256"], scorecard.legacy_workloads_sha256(lock))
        self.assertEqual(migration["canonical_lock_sha256"], lock["lock_sha256"])
        self.assertEqual(migration["measurement_settings"]["node_cases"], lock["node_cases"])
        self.assertIn("not reclassified", migration["raw_evidence_reuse"])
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
        by_id = {workload["id"]: workload for workload in document["workloads"]}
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
        uniswap_accounting = by_id["upstream-uniswap-liquidity-launcher"]["score"]["stages"]["node_compared"]["input_accounting"]
        self.assertEqual(uniswap_accounting["infrastructure"], {
            "rows": 1, "functions": ["src/addresses.ts::selectTokenFactory"]})
        markdown = evidence_path.with_suffix(".md").read_text()
        self.assertIn("979/1200 inputs measured (81.6%)", markdown)
        self.assertIn("979/979 comparable inputs matched (100.0%)", markdown)
        self.assertIn("`src/divide.ts::divide`: 221/400 generated inputs excluded", markdown)
        self.assertIn("model could not evaluate the case", markdown)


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
        forbidden = ("scorecard.py run", "scorecard.py freeze", "survey/run.mjs", "survey/blockers.mjs")
        for command in forbidden:
            self.assertNotIn(command, workflow)


if __name__ == "__main__":
    unittest.main()
