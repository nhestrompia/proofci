"""`proofci explain` report and static-repository modes."""

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import cli, explain  # noqa: E402

STATEMENT = "theorem fee_capped (amount : Js.Num) : calculateFee amount ⦃ r => 0 ≤ r.val ⦄"


def guarantee(**extra):
    row = {"target": "fees", "guarantee": "capped", "function": "src/ledger.ts::calculateFee",
           "theorem": "fee_capped", "required": True, "status": "verified", "scope": "general",
           "statement": STATEMENT, "bridge": "proved", "hypotheses": ["hdomain : 0 ≤ amount.val"],
           "assumes": ["Js.total"], "assumed": [], "effects": []}
    row.update(extra)
    return row


def report(**extra):
    data = {"version": 1, "passed": False, "language": "typescript",
            "require_bridge": ["src/ledger.ts::calculateFee"],
            "guarantees": [guarantee()],
            "functions": [{"function": "src/ledger.ts::calculateFee", "status": "proved", "node_cases": 0}],
            "mutants": [], "escapes": [], "behavior": [], "disagreements": [], "reproductions": [],
            "next_actions": [{"code": "proof-failed", "function": "src/ledger.ts::calculateFee",
                              "action": "run proofci dev --repo . --json"}]}
    data.update(extra)
    return data


class ReportMode(unittest.TestCase):
    def test_proved_bridge_is_formal_and_strong_with_a_killed_mutant(self):
        data = report(passed=True, mutants=[{"function": "src/ledger.ts::calculateFee", "outcome": "killed",
                                             "killed_by": ["fee_capped"]}])
        doc = explain.explain_report_document(data)
        row = doc["guarantees"][0]
        self.assertEqual(row["bridge"]["status"], "proved")
        self.assertTrue(row["bridge"]["formal"])
        self.assertEqual(row["quality"]["grade"], "strong")
        self.assertTrue(row["bridge"]["require_bridge"])
        self.assertEqual(doc["summary"]["contract_quality_counts"]["strong"], 1)
        self.assertEqual(doc["next_actions"][0]["code"], "proof-failed")

    def test_tested_bridge_is_truthfully_not_a_formal_proof(self):
        data = report(guarantees=[guarantee(bridge="tested", node_cases=37)],
                      functions=[{"function": "src/ledger.ts::calculateFee", "status": "tested", "node_cases": 37}])
        doc = explain.explain_report_document(data)
        bridge = doc["guarantees"][0]["bridge"]
        self.assertEqual(bridge["status"], "tested")
        self.assertFalse(bridge["formal"])
        self.assertTrue(bridge["differential"])
        self.assertIn("not a formal bridge proof", bridge["meaning"])
        human = explain._human_report(doc)
        self.assertIn("tested — differential evidence only", human)
        self.assertIn("not a formal bridge proof", human)
        self.assertIn("Node cases: 37", human)

    def test_surviving_mutants_and_example_scope_are_explicit(self):
        data = report(guarantees=[guarantee(bridge="tested", node_cases=10, scope="example")],
                      mutants=[{"function": "src/ledger.ts::calculateFee", "outcome": "survived"}])
        doc = explain.explain_report_document(data)
        row = doc["guarantees"][0]
        self.assertEqual(row["quality"]["grade"], "weak")
        self.assertEqual(row["mutation"]["tested"], 1)
        self.assertEqual(row["mutation"]["killed"], 0)
        self.assertEqual(row["mutation"]["survived"], 1)
        self.assertTrue(row["evidence"]["scope"] == "example")
        human = explain._human_report(doc)
        self.assertIn("scope: example", human)
        self.assertIn("tested=1 killed=0 survived=1", human)

    def test_vacuous_contract_is_graded_and_explained(self):
        data = report(guarantees=[guarantee(statement="theorem fee_capped : False")])
        doc = explain.explain_report_document(data)
        row = doc["guarantees"][0]
        self.assertEqual(row["quality"]["grade"], "vacuous")
        self.assertTrue(row["quality"]["signals"]["false_placeholder"])
        self.assertIn("False", row["quality"]["explanation"])
        self.assertEqual(doc["summary"]["vacuous"], 1)

    def test_counterexample_and_assumption_evidence_is_preserved(self):
        data = report(
            disagreements=["src/ledger.ts::calculateFee(100): Lean returned 1, Node returned 0"],
            behavior=[{"function": "src/ledger.ts::calculateFee", "compared": True,
                       "differences": ["input 100: base returned 1, head returned 0"], "count": 1}],
            reproductions=[{"function": "src/ledger.ts::calculateFee", "payload": "payload"}])
        doc = explain.explain_report_document(data)
        self.assertEqual(doc["disagreements"], data["disagreements"])
        self.assertEqual(doc["reproductions"], data["reproductions"])
        row = doc["guarantees"][0]
        self.assertEqual(row["assumptions"]["models"], ["Js.total"])
        self.assertEqual(row["proof"]["hypotheses"], ["hdomain : 0 ≤ amount.val"])
        human = explain._human_report(doc)
        self.assertIn("model counterexamples", human)
        self.assertIn("Lean returned 1, Node returned 0", human)
        self.assertIn("behaviour counterexamples", human)

    def test_target_filter_matches_target_guarantee_function_or_theorem(self):
        other = guarantee(target="totals", guarantee="exact", function="src/ledger.ts::sumAmounts", theorem="sum_exact")
        data = report(guarantees=[guarantee(), other])
        doc = explain.explain_report_document(data, "fee_capped")
        self.assertEqual(len(doc["guarantees"]), 1)
        self.assertEqual(doc["guarantees"][0]["theorem"], "fee_capped")
        doc = explain.explain_report_document(data, "totals/exact")
        self.assertEqual([g["theorem"] for g in doc["guarantees"]], ["sum_exact"])
        with self.assertRaises(explain.ExplainError):
            explain.explain_report_document(data, "missing")

    def test_target_filter_keeps_only_matching_behavior(self):
        data = report(
            behavior=[{"function": "src/ledger.ts::calculateFee", "count": 1},
                      {"function": "src/other.ts::other", "count": 2}],
            reproductions=[{"function": "src/ledger.ts::calculateFee", "payload": "one"},
                           {"function": "src/other.ts::other", "payload": "two"}],
            disagreements=["src/ledger.ts::calculateFee differs", "src/other.ts::other differs"])
        doc = explain.explain_report_document(data, "fee_capped")
        self.assertEqual([b["function"] for b in doc["behavior"]], ["src/ledger.ts::calculateFee"])
        self.assertEqual([r["function"] for r in doc["reproductions"]], ["src/ledger.ts::calculateFee"])
        self.assertEqual(doc["disagreements"], ["src/ledger.ts::calculateFee differs"])


class StaticRepoMode(unittest.TestCase):
    def repo(self, proof_text, contract_statement=STATEMENT):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        lean = root / "proofci"
        lean.mkdir()
        (root / "proofci.yaml").write_text(
            "version: 1\nlanguage: typescript\npackage: .\nrequire_bridge: true\nrequire_general: true\n"
            "targets:\n  - id: fees\n    function: src/ledger.ts::calculateFee\n"
            "    guarantees:\n      - id: capped\n        theorem: fee_capped\n")
        (lean / "Contract.lean").write_text(
            "import Bank\nopen Aeneas Aeneas.Std Result\n\n/-- The fee is non-negative. -/\n"
            + contract_statement + " := by sorry\n")
        (lean / "Proofs.lean").write_text(proof_text)
        return root

    def test_repo_mode_explains_manifest_contract_quality_policy_and_placeholders(self):
        root = self.repo("import Bank\ntheorem fee_capped : True := by\n  sorry\n")
        doc = explain.explain_repo_document(root)
        self.assertEqual(doc["language"], "typescript")
        self.assertTrue(doc["policy"]["require_bridge"])
        self.assertTrue(doc["policy"]["require_general"])
        row = doc["guarantees"][0]
        self.assertTrue(row["contract"]["present"])
        self.assertEqual(row["contract"]["claim"], "The fee is non-negative.")
        self.assertTrue(row["proof"]["placeholder"])
        self.assertEqual(row["quality"]["grade"], "weak")
        self.assertIn("sorry", row["quality"]["explanation"])
        self.assertTrue(doc["next_commands"])
        human = explain._human_repo(doc)
        self.assertIn("static adoption inspection", human)
        self.assertIn("placeholder", human)
        self.assertIn("require_bridge=True", human)

    def test_repo_mode_distinguishes_a_real_proof_from_a_placeholder(self):
        sorry_repo = self.repo("theorem fee_capped : True := by\n  sorry\n")
        real_repo = self.repo("theorem fee_capped : True := by\n  trivial\n")
        sorry_row = explain.explain_repo_document(sorry_repo)["guarantees"][0]
        real_row = explain.explain_repo_document(real_repo)["guarantees"][0]
        self.assertTrue(sorry_row["proof"]["placeholder"])
        self.assertFalse(real_row["proof"]["placeholder"])
        # Static inspection is honest about missing bridge/mutation evidence: neither
        # mode upgrades merely because a proof file exists.
        self.assertEqual(real_row["quality"]["grade"], "weak")
        self.assertIn("neither a formal bridge nor differential evidence", real_row["quality"]["explanation"])

    def test_missing_contract_theorem_is_reported(self):
        root = self.repo("theorem unrelated : True := by\n  trivial\n",
                         contract_statement="theorem another_name (amount : Js.Num) : calculateFee amount ⦃ r => 0 ≤ r.val ⦄")
        doc = explain.explain_repo_document(root)
        row = doc["guarantees"][0]
        self.assertFalse(row["contract"]["present"])
        self.assertEqual(doc["summary"]["missing_contract_theorems"], 1)

    def test_repo_target_filter_and_no_match_error(self):
        root = self.repo("theorem fee_capped : True := by\n  trivial\n")
        doc = explain.explain_repo_document(root, "fees/capped")
        self.assertEqual(len(doc["guarantees"]), 1)
        with self.assertRaises(explain.ExplainError):
            explain.explain_repo_document(root, "missing")


class Cli(unittest.TestCase):
    def run_cli(self, args):
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            status = cli.main(args)
        return status, out.getvalue(), err.getvalue()

    def write_report(self, root, data):
        path = root / "report.json"
        path.write_text(json.dumps(data))
        return path

    def test_report_json_mode(self):
        with tempfile.TemporaryDirectory() as td:
            path = self.write_report(Path(td), report())
            status, out, err = self.run_cli(["explain", "--report", str(path), "--json"])
            self.assertEqual(status, 0, err)
            data = json.loads(out)
            self.assertEqual(data["mode"], "report")
            self.assertIn("contract_quality_counts", data["summary"])
            self.assertEqual(data["guarantees"][0]["bridge"]["status"], "proved")

    def test_report_mode_with_target_filter(self):
        with tempfile.TemporaryDirectory() as td:
            path = self.write_report(Path(td), report())
            status, out, err = self.run_cli(["explain", "fee_capped", "--report", str(path), "--json"])
            self.assertEqual(status, 0, err)
            self.assertEqual(len(json.loads(out)["guarantees"]), 1)

    def test_missing_report_exits_two(self):
        with tempfile.TemporaryDirectory() as td:
            status, out, err = self.run_cli(["explain", "--report", str(Path(td) / "missing.json")])
            self.assertEqual(status, 2)
            self.assertIn("does not exist", err)

    def test_malformed_report_exits_two(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "report.json"
            path.write_text("{not json")
            status, out, err = self.run_cli(["explain", "--report", str(path)])
            self.assertEqual(status, 2)
            self.assertIn("malformed report JSON", err)

    def test_schema_but_wrong_shape_report_exits_two(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "report.json"
            path.write_text(json.dumps(["not", "an", "object"]))
            status, out, err = self.run_cli(["explain", "--report", str(path)])
            self.assertEqual(status, 2)
            self.assertIn("malformed report JSON", err)

    def test_missing_repo_manifest_exits_two(self):
        with tempfile.TemporaryDirectory() as td:
            status, out, err = self.run_cli(["explain", "--repo", td])
            self.assertEqual(status, 2)
            self.assertIn("proofci.yaml not found", err)

    def test_static_repo_json_mode(self):
        helper = StaticRepoMode()
        helper.setUp if hasattr(helper, "setUp") else None
        # Build the same small fixture without sharing cleanup state across test instances.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "proofci").mkdir()
            (root / "proofci.yaml").write_text(
                "version: 1\nlanguage: typescript\npackage: .\ntargets:\n"
                "  - id: fees\n    function: src/ledger.ts::calculateFee\n"
                "    guarantees:\n      - id: capped\n        theorem: fee_capped\n")
            (root / "proofci" / "Contract.lean").write_text("/-- claim -/\n" + STATEMENT + " := by sorry\n")
            (root / "proofci" / "Proofs.lean").write_text("theorem fee_capped : True := by\n  sorry\n")
            status, out, err = self.run_cli(["explain", "--repo", str(root), "--json"])
            self.assertEqual(status, 0, err)
            data = json.loads(out)
            self.assertEqual(data["mode"], "repo")
            self.assertEqual(data["guarantees"][0]["quality"]["grade"], "weak")


if __name__ == "__main__":
    unittest.main()
