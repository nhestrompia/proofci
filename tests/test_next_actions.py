"""Bounded next actions in the machine-readable report."""

import json
import unittest

from proofci import check
from proofci import summary


class NextActionTests(unittest.TestCase):
    def report(self, outcome):
        return check.Report(outcomes=[outcome], language="typescript").to_json()

    def test_a_broken_proof_points_to_the_obligation_goal_and_exact_cause(self):
        reason = ("Proofs.lean:20:4: error: unsolved goals\n"
                  "case h\nx : Nat\n⊢ x = x")
        outcome = check.Outcome(
            "pricing", "on-a-tick", "src/price.ts::floor", "floor_on_tick", True,
            check.UNPROVEN, reason=reason,
            statement="floor x ⦃ r => r = x ⦄",
            statement_view="floor(x) = x",
            hypotheses=["x positive"],
            proof_cause={
                "kind": "helper-failure", "name": "floor_helper", "file": "Proofs.lean",
                "line": 4, "column": 2, "goal": "⊢ helper_goal", "attribution": "exact",
                "dependency_chain": ["floor_helper", "floor_on_tick"],
            })
        data = self.report(outcome)
        action, = data["next_actions"]
        self.assertEqual(action["code"], "proof-failed")
        self.assertEqual(action["category"], "proof-failure")
        self.assertEqual(action["guarantee"], "pricing/on-a-tick")
        self.assertEqual(action["theorem"], "floor_on_tick")
        self.assertEqual((action["file"], action["line"], action["column"]), ("Proofs.lean", 4, 2))
        self.assertEqual(action["goal"], "⊢ helper_goal")
        self.assertEqual(action["obligation"]["statement"], "floor x ⦃ r => r = x ⦄")
        self.assertEqual(action["obligation"]["hypotheses"], ["x positive"])
        self.assertEqual(action["proof_cause"]["name"], "floor_helper")
        self.assertEqual(action["proof_cause"]["line"], 4)
        self.assertEqual(action["proof_cause"]["attribution"], "exact")
        self.assertEqual(action["action"],
                         "run `proofci dev --repo . --json` and fix the reported proof goal; do not weaken the contract")
        text = summary.markdown(data)
        self.assertIn("the failure is attributed to `floor_helper` at `Proofs.lean:4`", text)

    def test_a_behavior_difference_references_replay_without_copying_its_payload(self):
        outcome = check.Outcome("t", "g", "src/a.ts::f", "g", True, check.VERIFIED)
        command = "proofci local --repo . --replay 'pcr1.token' --base " + "a" * 40
        report = check.Report(
            outcomes=[outcome], language="typescript",
            behavior=[{"function": "src/a.ts::f", "compared": True, "count": 2, "tested": 10,
                       "differences": ["src/a.ts::f(0) — base returned 0, pull request returned 1"],
                       "accepted": False, "blocking": True}],
            reproductions=[{"function": "src/a.ts::f", "payload": "pcr1.token", "command": command,
                            "input": "[0]", "baseOutcome": "returned 0", "headOutcome": "returned 1"}]).to_json()
        action, = report["next_actions"]
        self.assertEqual(action["code"], "behavior-differs")
        self.assertEqual(action["function"], "src/a.ts::f")
        self.assertEqual(action["count"], 2)
        self.assertEqual(action["tested"], 10)
        self.assertEqual(action["replay"]["state"], "command")
        self.assertEqual(action["replay"]["command"], command)
        self.assertEqual(action["replay"]["reproduction_index"], 0)
        self.assertNotIn("payload", action["replay"])
        self.assertIn("validated replay command below", "\n".join(summary.markdown(report).splitlines()))

    def test_model_refusal_unsupported_and_infrastructure_have_distinct_actions(self):
        outcomes = [
            check.Outcome("t", "unsupported", "src/a.ts::f", "g", True, check.UNSUPPORTED,
                          reason="`any` is not supported yet", hint="write the real type"),
            check.Outcome("t", "infra", "src/a.ts::h", "h", True, check.ERROR,
                          reason="the proof runner did not start", infrastructure=True),
        ]
        report = check.Report(outcomes=outcomes, language="typescript",
                              disagreements=["src/a.ts::f(1): Lean returned 0, Node returned 1"]).to_json()
        by_code = {action["code"]: action for action in report["next_actions"]}
        self.assertEqual(by_code["model-disagreement"]["category"], "model-limit")
        self.assertIn("do not treat it as candidate misconduct", by_code["model-disagreement"]["action"])
        self.assertEqual(by_code["unsupported"]["hint"], "write the real type")
        self.assertEqual(by_code["unsupported"]["guarantee"], "t/unsupported")
        self.assertEqual(by_code["infrastructure-error"]["category"], "infrastructure")
        self.assertIn("instead of changing the proof or code", by_code["infrastructure-error"]["action"])
        self.assertNotIn("code is wrong", by_code["infrastructure-error"]["action"])

    def test_a_model_disagreement_is_not_repeated_as_an_unsupported_construct(self):
        outcome = check.Outcome(
            "t", "g", "src/a.ts::f", "g", True, check.UNSUPPORTED,
            reason="ProofCI's model of this code disagrees with Node, so a proof about it would mean nothing")
        report = check.Report(outcomes=[outcome], language="typescript",
                              disagreements=["src/a.ts::f(1): Lean returned 0, Node returned 1"]).to_json()
        self.assertEqual([action["code"] for action in report["next_actions"]], ["model-disagreement"])

    def test_required_failure_precedes_optional_failures_before_truncation(self):
        outcomes = [check.Outcome("fees", f"rule{i}", "src/a.ts::f", f"proof{i}",
                                  i == 8, check.UNPROVEN, reason="unsolved goals")
                    for i in range(9)]
        report = check.Report(outcomes=outcomes).to_json()
        self.assertFalse(report["passed"])
        self.assertEqual(report["next_actions_truncated"], 1)
        self.assertEqual([a["guarantee"] for a in report["next_actions"]],
                         ["fees/rule8"] + [f"fees/rule{i}" for i in range(7)])
        section = summary.markdown(report).split("### Next actions", 1)[1]
        self.assertLess(section.index("fees/rule8"), section.index("fees/rule0"))

    def test_behavior_infrastructure_failure_blocks_even_with_advisory_policy(self):
        ok = check.Outcome("fees", "cap", "src/a.ts::f", "cap", True, check.VERIFIED)
        report = check.Report(outcomes=[ok], behavior=[{
            "function": "src/a.ts::f", "infrastructure": True, "blocking": False,
            "reason": "comparison crashed", "compared": False, "accepted": False,
        }]).to_json()
        self.assertFalse(report["passed"])
        action, = report["next_actions"]
        self.assertTrue(action["blocking"])

    def test_an_optional_proof_failure_is_actionable_but_not_blocking(self):
        outcome = check.Outcome("t", "advisory", "src/a.ts::f", "g", False, check.UNPROVEN,
                                reason="the proof does not check")
        report = check.Report(outcomes=[outcome], language="typescript").to_json()
        action, = report["next_actions"]
        self.assertEqual(action["code"], "proof-failed")
        self.assertFalse(action["blocking"])

    def test_actions_and_evidence_are_bounded(self):
        outcomes = [
            check.Outcome("t", f"g{i}", "src/a.ts::f", f"th{i}", True, check.UNPROVEN,
                          reason="x" * 5000)
            for i in range(12)]
        report = check.Report(outcomes=outcomes, language="typescript").to_json()
        self.assertEqual(len(report["next_actions"]), 8)
        self.assertEqual(report["next_actions_truncated"], 4)
        self.assertTrue(all(len(action.get("evidence", "")) <= 4000 for action in report["next_actions"]))
        json.dumps(report["next_actions"])
        text = summary.markdown(report)
        self.assertIn("5 more bounded next actions are in the report JSON", text)
        self.assertIn("4 further derived actions were omitted by the report bound", text)

    def test_missing_comparison_evidence_is_not_called_a_behavior_change(self):
        report = check.Report(
            outcomes=[check.Outcome("t", "g", "src/a.ts::f", "g", True, check.VERIFIED)],
            language="typescript",
            behavior=[{"function": "src/a.ts::f", "compared": False, "blocking": True, "accepted": False,
                       "reason": "src/a.ts::f ran out of the comparison time budget"}]).to_json()
        action, = report["next_actions"]
        self.assertEqual(action["code"], "behavior-uncompared")
        self.assertIn("missing comparison evidence is not a behavior difference", action["action"])
        self.assertNotIn("larger budget", action["action"])
        text = summary.markdown(report)
        self.assertIn("Missing comparison evidence is not a behavior difference", text)
        self.assertNotIn("larger budget", text)

    def test_infrastructure_comparison_gaps_are_not_duplicated_as_behavior_gaps(self):
        report = check.Report(
            outcomes=[check.Outcome("t", "g", "src/a.ts::f", "g", True, check.VERIFIED)],
            language="typescript",
            behavior=[{"function": "src/a.ts::f", "compared": False, "blocking": True, "accepted": False,
                       "infrastructure": True, "reason": "the Node process that runs the comparison did not finish in time"}]).to_json()
        self.assertEqual([action["code"] for action in report["next_actions"]], ["infrastructure-error"])
        self.assertIn("rerun the job", report["next_actions"][0]["action"])

    def test_an_optional_infrastructure_failure_is_not_marked_blocking(self):
        outcome = check.Outcome("t", "advisory", "src/a.ts::f", "g", False, check.ERROR,
                                reason="the proof runner did not start", infrastructure=True)
        report = check.Report(outcomes=[outcome], language="typescript").to_json()
        action, = report["next_actions"]
        self.assertEqual(action["code"], "infrastructure-error")
        self.assertFalse(action["blocking"])

    def test_overlapping_behavior_rows_produce_one_action_per_function_and_result(self):
        row = {"function": "src/a.ts::f", "compared": True, "count": 1, "blocking": True, "accepted": False,
               "differences": ["src/a.ts::f(0) — base returned 0, pull request returned 1"]}
        report = check.Report(
            outcomes=[check.Outcome("t", "g", "src/a.ts::f", "g", True, check.VERIFIED)],
            language="typescript",
            behavior=[row, dict(row, broad=True)]).to_json()
        actions = [action for action in report["next_actions"] if action["code"] == "behavior-differs"]
        self.assertEqual(len(actions), 1)

    def test_exact_comparison_totals_render_even_when_everything_is_clean(self):
        report = check.Report(
            outcomes=[check.Outcome("t", "g", "src/a.ts::f", "g", True, check.VERIFIED)],
            language="typescript",
            behavior_summary={
                "version": 1,
                "required": {"status": "complete", "compared": 2, "same": 2, "differ": 0,
                             "not_compared": 0, "records": 2},
                "broad": {"status": "complete", "exports": 4, "compared": 3, "same": 3, "differ": 0,
                          "skipped": 1, "not_compared": 1},
                "total": {"compared": 5, "same": 5, "differ": 0},
            }).to_json()
        text = summary.markdown(report)
        self.assertIn("5 completed comparisons in total, 0 differ", text)
        self.assertIn("required phase 2 completed (2 same, 0 differ), 0 not compared, complete", text)
        self.assertIn("broad sweep 3 of 4 enumerated exports completed (3 same, 0 differ), 1 skipped, complete", text)
        self.assertNotIn("Base comparison records", text)

    def test_disabled_or_not_run_broad_status_is_explicit(self):
        report = check.Report(
            outcomes=[check.Outcome("t", "g", "src/a.ts::f", "g", True, check.VERIFIED)],
            language="typescript",
            behavior_summary={
                "required": {"status": "not-run", "compared": 0, "same": 0, "differ": 0,
                             "not_compared": 0, "records": 0},
                "broad": {"status": "disabled", "exports": 0, "compared": 0, "same": 0, "differ": 0,
                          "skipped": 0, "not_compared": 0},
                "total": {"compared": 0, "same": 0, "differ": 0},
            }).to_json()
        text = summary.markdown(report)
        self.assertIn("required phase not run", text)
        self.assertIn("broad sweep disabled", text)

    def test_partial_totals_and_legacy_reports_keep_their_own_wording(self):
        totals = {
            "required": {"status": "partial", "compared": 1, "same": 1, "differ": 0,
                         "not_compared": 1, "records": 2},
            "broad": {"status": "partial", "exports": 3, "compared": 1, "same": 1, "differ": 0,
                      "skipped": 2, "not_compared": 2},
        }
        report = check.Report(
            outcomes=[check.Outcome("t", "g", "src/a.ts::f", "g", True, check.VERIFIED)],
            language="typescript", behavior_summary=totals).to_json()
        text = summary.markdown(report)
        self.assertIn("required phase 1 completed (1 same, 0 differ), 1 not compared, partial", text)
        self.assertIn("broad sweep 1 of 3 enumerated exports completed (1 same, 0 differ), 2 skipped, partial", text)

        legacy = dict(report)
        legacy.pop("behavior_summary")
        legacy["behavior"] = [
            {"function": "a", "compared": True, "differences": [], "count": 0, "tested": 10, "accepted": True},
            {"function": "b", "compared": False, "reason": "new", "count": 0, "accepted": False},
        ]
        legacy_text = summary.markdown(legacy)
        self.assertIn("1 compared, 0 differ, 1 not compared across 10 generated input cases", legacy_text)


if __name__ == "__main__":
    unittest.main()
