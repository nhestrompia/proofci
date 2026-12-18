"""Transparent contract-quality grades and the evidence behind them."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import check, contract, quality  # noqa: E402

GOOD = "theorem fee_capped (amount : Js.Num) : calculateFee amount ⦃ r => 0 ≤ r.val ⦄"


def entry(**extra):
    base = {"target": "fees", "guarantee": "capped", "function": "src/ledger.ts::calculateFee",
            "theorem": "fee_capped", "statement": GOOD, "status": "verified"}
    base.update(extra)
    return base


class StatementSignals(unittest.TestCase):
    def assert_vacuous(self, statement, signal):
        row = quality.assess_guarantee(entry(statement=statement))
        self.assertEqual(row["grade"], "vacuous", row)
        self.assertTrue(row["signals"][signal], row["signals"])
        self.assertIn(row["severity"], ("error", "warn"))
        self.assertTrue(row["explanation"])

    def test_false_placeholder_is_vacuous(self):
        self.assert_vacuous("theorem fee_capped : False", "false_placeholder")

    def test_true_is_vacuous(self):
        self.assert_vacuous("theorem fee_capped (amount : Js.Num) : True", "trivial_true")

    def test_reflexive_equality_is_vacuous(self):
        self.assert_vacuous("theorem fee_capped (amount : Js.Num) : amount = amount", "reflexive_equality")
        self.assert_vacuous("theorem fee_capped (r : Js.Num) : r.val + 1 = r.val + 1", "reflexive_equality")

    def test_reflexive_implication_is_vacuous(self):
        self.assert_vacuous("theorem fee_capped (r : Js.Num) : 0 ≤ r.val → 0 ≤ r.val", "reflexive_implication")

    def test_impossible_implication_and_hypothesis_are_vacuous(self):
        self.assert_vacuous("theorem fee_capped (r : Js.Num) : False → 0 ≤ r.val", "vacuous_implication")
        self.assert_vacuous("theorem fee_capped (r : Js.Num) (h : False) : 0 ≤ r.val", "vacuous_hypothesis")
        self.assert_vacuous("theorem fee_capped (r : Js.Num) (h : 0 = 1) : 0 ≤ r.val", "vacuous_hypothesis")

    def test_reflexive_or_true_postcondition_is_vacuous(self):
        self.assert_vacuous("theorem x (r : Js.Num) : f r ⦃ r => r = r ⦄", "reflexive_equality")
        self.assert_vacuous("theorem x (r : Js.Num) : f r ⦃ r => True ⦄", "postcondition_true_literal")

    def test_non_reflexive_equalities_sharing_a_prefix_are_not_vacuous(self):
        for statement in (
            "theorem x (a : Int) : f a ⦃ r => r = r + 1 ⦄",
            "theorem x (s : Js.Str) : f s ⦃ r => r = r.trim ⦄",
            "theorem x (a : Rec) : f a ⦃ r => r.id = a.id ⦄",
        ):
            signals = quality.statement_signals(statement)
            self.assertFalse(signals["reflexive_equality"], statement)
            self.assertFalse(signals["trivial_or_vacuous"], statement)

    def test_false_inside_a_hypothesis_is_not_misread_as_the_false_placeholder(self):
        row = quality.assess_guarantee(entry(statement="theorem x (h : False) : 0 ≤ (1 : Int)"))
        self.assertFalse(row["signals"]["false_placeholder"])
        self.assertTrue(row["signals"]["vacuous_hypothesis"])


class Grades(unittest.TestCase):
    def test_example_scope_is_weak(self):
        row = quality.assess_guarantee(entry(scope="example", bridge="tested", node_cases=20))
        self.assertEqual(row["grade"], "weak")
        self.assertTrue(row["signals"]["example_scope"])
        self.assertIn("fixed example", row["explanation"])

    def test_zero_killed_behavioral_mutants_is_a_warning_not_failure(self):
        row = quality.assess_guarantee(entry(bridge="tested", node_cases=20,
                                             mutants_tested=3, mutants_killed=0, mutants_survived=3))
        self.assertEqual(row["grade"], "weak")
        self.assertEqual(row["severity"], "warn")
        self.assertTrue(row["signals"]["zero_mutants_killed"])
        self.assertIn("killed 0", row["explanation"])

    def test_sorry_or_admit_in_the_proof_is_weak(self):
        proofs = "theorem fee_capped (amount : Js.Num) :\n    calculateFee amount ⦃ r => 0 ≤ r.val ⦄ := by\n  sorry\n"
        row = quality.assess_guarantee(entry(bridge="proved", mutants_tested=1, mutants_killed=1),
                                       proofs_text=proofs)
        self.assertEqual(row["grade"], "weak")
        self.assertTrue(row["signals"]["proof_placeholder"])
        self.assertIn("sorry", row["explanation"])

    def test_axiom_in_the_proof_is_a_placeholder(self):
        row = quality.assess_guarantee(entry(bridge="proved", mutants_tested=1, mutants_killed=1),
                                       proofs_text="axiom cheat : False\n")
        self.assertEqual(row["grade"], "weak")
        self.assertTrue(row["signals"]["proof_placeholder"])

    def test_adequate_tested_general_with_mutation_not_run(self):
        row = quality.assess_guarantee(entry(bridge="tested", node_cases=120))
        self.assertEqual(row["grade"], "adequate")
        self.assertFalse(row["signals"]["formal_bridge"])
        self.assertTrue(row["signals"]["differential_evidence"])
        self.assertTrue(row["signals"]["mutation_not_run"])

    def test_adequate_tested_general_with_a_mutant_killed(self):
        report = {"language": "typescript", "guarantees": [],
                  "mutants": [{"function": "src/ledger.ts::calculateFee", "outcome": "killed",
                               "killed_by": ["fee_capped"]}]}
        row = quality.assess_guarantee(entry(bridge="tested", node_cases=120), report=report)
        self.assertEqual(row["grade"], "adequate")
        self.assertEqual(row["signals"]["mutants_killed"], 1)
        self.assertFalse(row["signals"]["formal_bridge"])

    def test_strong_requires_formal_bridge_nonvacuity_and_a_killed_mutant(self):
        report = {"language": "typescript",
                  "mutants": [{"function": "src/ledger.ts::calculateFee", "outcome": "killed",
                               "killed_by": ["fee_capped"]}]}
        row = quality.assess_guarantee(entry(bridge="proved"), report=report)
        self.assertEqual(row["grade"], "strong")
        self.assertEqual(row["severity"], "info")
        self.assertTrue(row["signals"]["formal_bridge"])
        self.assertTrue(row["signals"]["non_trivial_statement"])
        self.assertGreater(row["signals"]["mutants_killed"], 0)

    def test_tested_never_becomes_strong(self):
        report = {"language": "typescript",
                  "mutants": [{"function": "src/ledger.ts::calculateFee", "outcome": "killed",
                               "killed_by": ["fee_capped"]}]}
        row = quality.assess_guarantee(entry(bridge="tested", node_cases=20), report=report)
        self.assertEqual(row["grade"], "adequate")
        self.assertFalse(row["signals"]["formal_bridge"])

    def test_rust_formal_extraction_can_be_strong(self):
        row = quality.assess_guarantee(entry(bridge=None), report={"language": "rust",
            "mutants": [{"function": "src/ledger.ts::calculateFee", "outcome": "killed", "killed_by": ["fee_capped"]}]},
            language="rust")
        self.assertEqual(row["grade"], "strong")

    def test_a_mutant_killed_only_by_another_theorem_survives_this_one(self):
        report = {"language": "typescript",
                  "mutants": [{"function": "src/ledger.ts::calculateFee", "outcome": "killed",
                               "killed_by": ["other_theorem"]}]}
        row = quality.assess_guarantee(entry(bridge="tested", node_cases=20), report=report)
        self.assertEqual(row["signals"]["mutants_tested"], 1)
        self.assertEqual(row["signals"]["mutants_killed"], 0)
        self.assertEqual(row["signals"]["mutants_survived"], 1)
        self.assertEqual(row["grade"], "weak")

    def test_committed_surviving_mutants_are_not_double_counted_with_escape_rows(self):
        report = {
            "language": "typescript",
            "mutants": [{"function": "src/ledger.ts::calculateFee", "outcome": "survived"}],
            "escapes": [{"theorem": "fee_capped", "defects": [{"kind": "add-to-sub", "mutant": "m1"}]}],
        }
        row = quality.assess_guarantee(entry(bridge="tested", node_cases=20), report=report)
        self.assertEqual(row["signals"]["mutants_tested"], 1)
        self.assertEqual(row["signals"]["mutants_survived"], 1)
        self.assertEqual(row["grade"], "weak")


class ReportIntegration(unittest.TestCase):
    def test_report_json_carries_per_guarantee_quality_and_counts(self):
        outcome = check.Outcome("fees", "capped", "src/ledger.ts::calculateFee", "fee_capped", True, "verified",
                                bridge="proved", statement=GOOD)
        report = check.Report(outcomes=[outcome], language="typescript",
                              mutants=[{"function": "src/ledger.ts::calculateFee", "outcome": "killed",
                                        "killed_by": ["fee_capped"]}]).to_json()
        self.assertEqual(report["contract_quality"]["counts"]["strong"], 1)
        q = report["guarantees"][0]["quality"]
        self.assertEqual(q["grade"], "strong")
        self.assertIn("signals", q)
        self.assertTrue(q["signals"]["formal_bridge"])

    def test_embedded_quality_is_preserved_when_reassessing_a_saved_report(self):
        signals = {"proof_placeholder": True, "mutants_tested": 0, "mutants_killed": 0,
                   "formal_bridge": True, "non_trivial_statement": True}
        row = entry(bridge="proved", quality={"grade": "weak", "severity": "warn",
                                              "signals": signals, "explanation": "proof contains sorry"})
        report = quality.attach({"language": "typescript", "guarantees": [row]})
        q = report["guarantees"][0]["quality"]
        self.assertEqual(q["grade"], "weak")
        self.assertTrue(q["signals"]["proof_placeholder"])
        self.assertEqual(report["contract_quality"]["counts"]["weak"], 1)

    def test_proof_placeholder_detection_ignores_comments(self):
        text = "-- theorem fake : True := by sorry\ntheorem real : True := by\n  trivial\n"
        found = contract.proof_placeholders(text)
        self.assertFalse(found["present"])


if __name__ == "__main__":
    unittest.main()
