"""Assurance-delta report data and its reviewer-facing rendering."""

import json
import unittest

from proofci import summary
from proofci.bridge import FunctionStatus, PROVED, TESTED
from proofci.check import Outcome, Report


def spec(function, theorem, required=True):
    return {"function": function, "theorem": theorem, "required": required}


def outcome(gid, theorem, status="verified", claim="claim"):
    target, _, guarantee = gid.rpartition("/")
    function = target
    return Outcome(target, guarantee, function, theorem, True, status, claim=claim)


def context(base, head, base_contract=None, head_contract=None, first=False):
    return {
        "first_adoption": first,
        "base": base if base is None or "guarantees" in base else {"guarantees": base},
        "head": head if head is None or "guarantees" in head else {"guarantees": head},
        "base_contract": base_contract or {},
        "head_contract": head_contract or {},
    }


def report_for(ctx, outcomes, first=False):
    report = Report(language="typescript", first_adoption=first)
    report.outcomes = outcomes
    report.assurance_context = ctx
    return report


class AssuranceDeltaTest(unittest.TestCase):
    def test_added_removed_modified_and_unchanged_guarantees(self):
        base = {
            "src/a.ts::same/spec": spec("src/a.ts::same", "same_spec"),
            "src/a.ts::changed/spec": spec("src/a.ts::changed", "changed_spec"),
            "src/a.ts::gone/spec": spec("src/a.ts::gone", "gone_spec"),
        }
        head = {
            "src/a.ts::same/spec": spec("src/a.ts::same", "same_spec"),
            "src/a.ts::changed/spec": spec("src/a.ts::changed", "changed_spec"),
            "src/a.ts::new/spec": spec("src/a.ts::new", "new_spec", False),
        }
        base_contract = {
            "same_spec": {"claim": "same", "statement": "theorem same_spec : True"},
            "changed_spec": {"claim": "old claim", "statement": "theorem changed_spec : True"},
        }
        head_contract = {
            "same_spec": {"claim": "same", "statement": "theorem same_spec : True"},
            "changed_spec": {"claim": "new claim", "statement": "theorem changed_spec : 1 = 1"},
            "new_spec": {"claim": "new", "statement": "theorem new_spec : True"},
        }
        outcomes = [
            outcome("src/a.ts::same/spec", "same_spec"),
            outcome("src/a.ts::changed/spec", "changed_spec", claim="new claim"),
            outcome("src/a.ts::new/spec", "new_spec", status="unproven", claim="new"),
        ]
        data = report_for(context(base, head, base_contract, head_contract), outcomes).to_json()
        delta = data["assurance_delta"]
        self.assertEqual(delta["status"], "compared")
        self.assertEqual([g["target"] for g in delta["guarantees"]["added"]], ["src/a.ts::new"])
        self.assertEqual(delta["guarantees"]["added"][0]["status"], "unproven")
        self.assertEqual([g["target"] for g in delta["guarantees"]["removed"]], ["src/a.ts::gone"])
        self.assertEqual(delta["guarantees"]["unchanged"], 1)
        modified = delta["guarantees"]["modified"]
        self.assertEqual(len(modified), 1)
        self.assertEqual(modified[0]["target"], "src/a.ts::changed")
        self.assertIn("statement_changed", modified[0]["kinds"])
        self.assertIn("claim_changed", modified[0]["kinds"])
        # A proposition diff is evidence of change, not proof of logical direction.
        self.assertEqual(modified[0]["change"], "changed")

    def test_required_flag_delta_has_explicit_enforcement_direction(self):
        gid = "src/a.ts::f/spec"
        base = {gid: spec("src/a.ts::f", "f_spec", True)}
        head = {gid: spec("src/a.ts::f", "f_spec", False)}
        contract = {"f_spec": {"claim": "same", "statement": "theorem f_spec : True"}}
        data = report_for(context(base, head, contract, contract), [outcome(gid, "f_spec")]).to_json()
        modified = data["assurance_delta"]["guarantees"]["modified"][0]
        self.assertEqual(modified["change"], "weakened_enforcement")
        self.assertEqual(modified["kinds"], ["optional_changed"])

    def test_bridge_downgrade_is_structured_and_highlighted(self):
        gid = "src/a.ts::f/spec"
        both = {gid: spec("src/a.ts::f", "f_spec")}
        report = report_for(context(both, both), [outcome(gid, "f_spec")])
        report.functions = [
            FunctionStatus("src/a.ts::f", TESTED, node={"agree": 12}),
            FunctionStatus("src/a.ts::ok", PROVED, node={"agree": 8}),
        ]
        report.downgrades = [{
            "function": "src/a.ts::f", "was": PROVED, "now": TESTED,
            "accepted": False, "reason": "the bridge proof did not finish",
        }]
        data = report.to_json()
        bridges = data["assurance_delta"]["bridges"]
        self.assertEqual((bridges["proved"], bridges["tested"], bridges["failed"]), (1, 1, 0))
        self.assertEqual(bridges["downgrades"], [{
            "function": "src/a.ts::f", "was": PROVED, "now": TESTED, "accepted": False,
        }])
        text = summary.markdown(data)
        self.assertIn("### Assurance delta", text)
        self.assertIn("#### Bridge downgrades", text)
        self.assertIn("`src/a.ts::f` | proved | tested | no", text)

    def test_policy_tightening_relaxation_and_mixed_posture(self):
        gid = "src/a.ts::f/spec"
        both = {gid: spec("src/a.ts::f", "f_spec")}

        def delta(base_policy, head_policy):
            base = {"guarantees": both, **base_policy}
            head = {"guarantees": both, **head_policy}
            report = report_for(context(base, head), [outcome(gid, "f_spec")])
            return report.to_json()["assurance_delta"]["policy"]

        tightened = delta(
            {"require_strength": False, "behavior": "report"},
            {"require_strength": True, "behavior": "block"})
        self.assertEqual(tightened["posture"], "tightened")
        self.assertEqual({d["field"] for d in tightened["details"]}, {"require_strength", "behavior"})
        relaxed = delta(
            {"require_bridge": True, "accept_downgrades": []},
            {"require_bridge": False, "accept_downgrades": ["src/a.ts::f"]})
        self.assertEqual(relaxed["posture"], "relaxed")
        mixed = delta(
            {"require_general": True, "behavior": "report"},
            {"require_general": False, "behavior": "block"})
        self.assertEqual(mixed["posture"], "mixed")
        report = report_for(context({"guarantees": both, "require_strength": False},
                                    {"guarantees": both, "require_strength": True}), [outcome(gid, "f_spec")])
        self.assertIn("| `require_strength` | false | true | tightened |", summary.markdown(report.to_json()))

    def test_initial_adoption_is_honest_and_marks_every_head_guarantee_new(self):
        gid = "src/a.ts::f/spec"
        ctx = context({}, {gid: spec("src/a.ts::f", "f_spec")}, first=True)
        data = report_for(ctx, [outcome(gid, "f_spec")], first=True).to_json()
        delta = data["assurance_delta"]
        self.assertEqual(delta["status"], "initial_adoption")
        self.assertEqual(len(delta["guarantees"]["added"]), 1)
        self.assertEqual(delta["policy"], {"posture": "not_compared", "details": []})
        text = summary.markdown(data)
        self.assertIn("Initial adoption: the base has no ProofCI baseline", text)
        self.assertNotIn("Removed guarantees", text.split("### Assurance delta", 1)[1].split("#### Added", 1)[0])

    def test_missing_head_manifest_is_not_compared(self):
        gid = "src/a.ts::f/spec"
        ctx = context({gid: spec("src/a.ts::f", "f_spec")}, None)
        report = report_for(ctx, [])
        delta = report.to_json()["assurance_delta"]
        self.assertEqual(delta["status"], "not_compared")
        self.assertIn("no valid proofci.yaml", summary.markdown(report.to_json()))

    def test_not_compared_bridge_count_is_disjoint_from_tested(self):
        gid = "src/a.ts::f/spec"
        both = {gid: spec("src/a.ts::f", "f_spec")}
        report = report_for(context(both, both), [outcome(gid, "f_spec")])
        report.functions = [FunctionStatus("src/a.ts::f", TESTED, not_compared="the Node comparison did not run")]
        bridges = report.to_json()["assurance_delta"]["bridges"]
        self.assertEqual((bridges["tested"], bridges["not_compared"]), (0, 1))

    def test_baseline_unavailable_is_not_invented(self):
        report = Report(language="typescript")
        report.outcomes = []
        report.assurance_context = {"base": None, "head": None}
        delta = report.to_json()["assurance_delta"]
        self.assertEqual(delta["status"], "baseline_unavailable")
        self.assertEqual(delta["policy"]["posture"], "not_compared")
        self.assertIn("No base baseline was available", summary.markdown(report.to_json()))

    def test_mutation_summary_counts_committed_and_planted_escapes(self):
        gid = "src/a.ts::f/spec"
        both = {gid: spec("src/a.ts::f", "f_spec")}
        report = report_for(context(both, both), [outcome(gid, "f_spec")])
        report.mutants = [
            {"outcome": "killed"}, {"outcome": "survived"}, {"outcome": "skipped"},
        ]
        report.escapes = [{"guarantee": gid}]
        mutation = report.to_json()["assurance_delta"]["mutation"]
        self.assertEqual(mutation, {"killed": 1, "survived": 1, "escaped": 1, "not_run": 1})

    def test_comment_sanitizes_delta_text_and_stays_bounded(self):
        gid = "src/a.ts::f/spec"
        ctx = context({}, {gid: spec("src/a.ts::f", "f_spec")}, first=True)
        hostile = "@everyone <script>alert(1)</script> [x](y)"
        report = report_for(ctx, [outcome(gid, "f_spec", claim=hostile)], first=True)
        report.notes = []
        text = summary.comment(report.to_json(), "https://github.test/run")
        self.assertLessEqual(len(text), summary.COMMENT_LIMIT)
        self.assertIn("### Assurance delta", text)
        self.assertNotIn("@everyone", text)
        self.assertNotIn("<script>", text)
        self.assertIn("@\u200beveryone", text)
        self.assertIn("&lt;script&gt;", text)

    def test_delta_json_is_deterministic(self):
        base = {
            "src/a.ts::z/spec": spec("src/a.ts::z", "z_spec"),
            "src/a.ts::a/spec": spec("src/a.ts::a", "a_spec"),
        }
        head = dict(base)
        report = report_for(context(base, head), [
            outcome("src/a.ts::z/spec", "z_spec"), outcome("src/a.ts::a/spec", "a_spec"),
        ])
        one = json.dumps(report.to_json()["assurance_delta"], sort_keys=True)
        two = json.dumps(report.to_json()["assurance_delta"], sort_keys=True)
        self.assertEqual(one, two)
        self.assertEqual(report.to_json()["assurance_delta"]["guarantees"]["unchanged"], 2)


if __name__ == "__main__":
    unittest.main()
