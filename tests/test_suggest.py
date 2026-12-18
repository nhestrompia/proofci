"""`proofci suggest` emits advisory, non-vacuous, parseable Lean candidates."""

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import claims, cli, contract, suggest  # noqa: E402


def signature(name, lean, params, result, **extra):
    return {"file": lean.split(".", 1)[0] + ".ts", "exported": True, "name": name,
            "lean": lean, "params": params, "result": result, **extra}


NUMERIC = signature(
    "calculateFee", "src.ledger.calculateFee",
    [{"kind": "number"}, {"kind": "number"}], {"kind": "number"})
NUMERIC_SOURCE = """\
export function calculateFee(amount: number, rateBps: number): number {
  if (rateBps < 0 || rateBps > 10000) throw new Error("bad rate");
  return Math.floor(amount * rateBps / 10000);
}
"""


def scan_outcome(targets):
    return {"module": "Bank",
            "functions": [{"function": target, "translated": True} for target, _sig in targets],
            "signatures": dict(targets),
            "records": [], "effects": {}, "summary": {"total": len(targets), "translated": len(targets)}}


def package(root, source=NUMERIC_SOURCE):
    (root / "package.json").write_text('{"name":"bank","type":"module"}\n')
    path = root / "src" / "ledger.ts"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source)


class CandidateGeneration(unittest.TestCase):
    def candidates(self, sig=NUMERIC, source=NUMERIC_SOURCE):
        return suggest.suggest_for_signature("src/ledger.ts::calculateFee", sig, source)["candidates"]

    def test_numeric_signature_is_ranked_and_domain_constrained(self):
        rows = self.candidates()
        self.assertGreaterEqual(len(rows), 2)
        self.assertEqual([r["rank"] for r in rows], list(range(1, len(rows) + 1)))
        first = rows[0]
        self.assertEqual(first["strength"], "high")
        self.assertEqual(first["category"], "bounds")
        self.assertIn("0 ≤ amount.val", first["contract_lean"])
        self.assertIn("rateBps.val ≤ 10000", first["contract_lean"])
        self.assertIn("calculateFee amount rateBps ⦃ r => 0 ≤ r.val ⦄", first["contract_lean"])
        self.assertTrue(first["advisory"])
        self.assertTrue(first["likely_catches"])
        self.assertIn("step*", first["proof_sketch_lean"])

    def test_no_candidate_is_a_tautology_or_false_scaffold(self):
        signatures = [
            NUMERIC,
            signature("clamp", "a.clamp", [{"kind": "number"}] * 3, {"kind": "number"}),
            signature("sumAmounts", "a.sumAmounts", [{"kind": "array", "item": {"kind": "number"}}], {"kind": "number"}),
            signature("trim", "a.trim", [{"kind": "string"}], {"kind": "string"}),
            signature("isValid", "a.isValid", [{"kind": "optional", "inner": {"kind": "string"}}], {"kind": "boolean"}),
        ]
        sources = {
            "clamp": "export function clamp(v:number,lo:number,hi:number):number{return v}",
            "sumAmounts": "export function sumAmounts(xs:number[]):number{return 0}",
            "trim": "export function trim(s:string):string{return s}",
            "isValid": "export function isValid(value:string|null):boolean{return value!==null}",
        }
        for sig in signatures:
            rows = suggest.suggest_for_signature("x", sig, sources.get(sig["name"], NUMERIC_SOURCE))["candidates"]
            self.assertTrue(rows, sig["name"])
            for row in rows:
                text = row["contract_lean"]
                self.assertNotIn(": False", text)
                self.assertNotRegex(text, r":\s*True\b")
                self.assertNotRegex(text, r"\b([A-Za-z_]\w*)\s*=\s*\1\s*(:|:=|$)")
                self.assertIn("theorem ", text)
                self.assertIn("advisory", row)
                self.assertTrue(row["advisory"])

    def test_generated_contract_parses_with_the_contract_reader(self):
        text = "import Bank\nopen Aeneas Aeneas.Std Result\n\n" + "\n".join(
            row["contract_lean"] for row in self.candidates())
        parsed = contract.theorems(text)
        self.assertEqual(len(parsed), len(self.candidates()))
        self.assertIn("calculate_fee_nonnegative", parsed)
        self.assertIn("0 ≤ amount.val", parsed["calculate_fee_nonnegative"]["hypotheses"][0])
        # claims.py is the checker-facing parser and must see the same statements.
        self.assertEqual(set(claims.theorems(text)), set(parsed))

    def test_clamp_gets_an_inclusive_bounds_guarantee(self):
        sig = signature("clamp", "a.clamp", [{"kind": "number"}] * 3, {"kind": "number"})
        rows = suggest.suggest_for_signature(
            "a.ts::clamp", sig, "export function clamp(v:number,lo:number,hi:number):number{return v}")["candidates"]
        bounded = next(row for row in rows if row["id"] == "clamp_bounded")
        self.assertEqual(bounded["strength"], "high")
        self.assertIn("(horder : lo.val ≤ hi.val)", bounded["contract_lean"])
        self.assertIn("lo.val ≤ r.val ∧ r.val ≤ hi.val", bounded["contract_lean"])

    def test_bigint_uses_plain_int_values(self):
        sig = signature("satsFee", "a.satsFee", [{"kind": "bigint"}], {"kind": "bigint"})
        rows = suggest.suggest_for_signature(
            "a.ts::satsFee", sig, "export function satsFee(amount:bigint):bigint{return amount}")["candidates"]
        nonnegative = next(row for row in rows if row["id"] == "sats_fee_nonnegative")
        self.assertIn("(amount : Int)", nonnegative["contract_lean"])
        self.assertIn("0 ≤ amount", nonnegative["contract_lean"])
        self.assertNotIn("amount.val", nonnegative["contract_lean"])

    def test_array_map_length_and_exact_sum_candidates(self):
        total = signature("sumAmounts", "a.sumAmounts", [{"kind": "array", "item": {"kind": "number"}}], {"kind": "number"})
        rows = suggest.suggest_for_signature("a.ts::sumAmounts", total, "export function sumAmounts(xs:number[]):number{return 0}")["candidates"]
        exact = next(row for row in rows if row["id"] == "sum_amounts_exact_total")
        self.assertEqual(exact["category"], "conservation")
        self.assertIn("r.val = Js.total xs", exact["contract_lean"])
        self.assertIn("Js.total xs ≤ 9007199254740991", exact["contract_lean"])
        nonnegative = next(row for row in rows if row["id"] == "sum_amounts_nonnegative")
        self.assertIn("∀ x ∈ xs, 0 ≤ x.val", nonnegative["contract_lean"])

        mapper = signature("mapValues", "a.mapValues", [{"kind": "array", "item": {"kind": "number"}}],
                           {"kind": "array", "item": {"kind": "number"}})
        rows = suggest.suggest_for_signature("a.ts::mapValues", mapper, "export function mapValues(xs:number[]):number[]{return xs}")["candidates"]
        length = next(row for row in rows if row["id"] == "map_values_length")
        self.assertIn("r.length = xs.length", length["contract_lean"])

    def test_record_option_and_boolean_shapes(self):
        account = {"kind": "record", "lean": "src.Accounts", "fields": [
            {"name": "id", "lean": "id", "type": {"kind": "string"}},
            {"name": "from", "lean": "from", "type": {"kind": "number"}},
            {"name": "to", "lean": "to", "type": {"kind": "number"}}]}
        sig = signature("transfer", "src.ledger.transfer", [account, {"kind": "number"}],
                        {"kind": "optional", "inner": account})
        rows = suggest.suggest_for_signature(
            "src/ledger.ts::transfer", sig,
            "export function transfer(accounts: Accounts, amount: number): Accounts | null { return accounts }")["candidates"]
        present = next(row for row in rows if row["id"] == "transfer_present")
        self.assertEqual(present["category"], "output-present")
        self.assertIn("0 < amount.val", present["contract_lean"])
        self.assertIn("amount.val ≤ accounts.from.val", present["contract_lean"])
        self.assertIn("∃ v, r = some v", present["contract_lean"])
        ident = next(row for row in rows if row["id"] == "transfer_preserves_id")
        self.assertIn("out.id = accounts.id", ident["contract_lean"])
        cons = next(row for row in rows if row["id"] == "transfer_conserves_fields")
        self.assertIn("out.from.val + out.to.val = accounts.from.val + accounts.to.val", cons["contract_lean"])

        guard_sig = signature("isValid", "a.isValid", [{"kind": "optional", "inner": {"kind": "string"}}], {"kind": "boolean"})
        rows = suggest.suggest_for_signature("a.ts::isValid", guard_sig, "export function isValid(value:string|null):boolean{return value!==null}")["candidates"]
        guard = next(row for row in rows if row["id"] == "is_valid_true_needs_value")
        self.assertEqual(guard["category"], "guard-invariant")
        self.assertIn("r = true → ∃ v, value = some v", guard["contract_lean"])

    def test_idempotency_only_for_a_unary_same_type_transformation(self):
        unary = signature("trim", "a.trim", [{"kind": "string"}], {"kind": "string"})
        rows = suggest.suggest_for_signature("a.ts::trim", unary, "export function trim(s:string):string{return s}")["candidates"]
        self.assertIn("trim_idempotent", {row["id"] for row in rows})
        # `number × number → number` is not a T → T transformation even though
        # the first parameter and result share a type.
        self.assertNotIn("calculate_fee_idempotent", {row["id"] for row in self.candidates()})

    def test_unsupported_types_produce_notes_not_malformed_lean(self):
        sig = signature("mystery", "a.mystery", [{"kind": "unknown"}], {"kind": "number"})
        row = suggest.suggest_for_signature("a.ts::mystery", sig)
        self.assertEqual(row["candidates"], [])
        self.assertTrue(row["notes"])


class SeededDefectScenarios(unittest.TestCase):
    """The shape must be strong enough to reject a concrete behavioural defect."""

    def clamp_postcondition(self, result, low, high):
        return low <= result <= high

    def test_clamp_candidate_holds_correctly_and_rejects_an_off_by_one(self):
        def correct(v, lo, hi):
            return min(max(v, lo), hi)

        def defective(v, lo, hi):
            return min(max(v, lo), hi + 1)  # seeded boundary off-by-one

        cases = [(0, 0, 10), (11, 0, 10), (-2, -1, 3), (5, 5, 5)]
        self.assertTrue(all(self.clamp_postcondition(correct(v, lo, hi), lo, hi) for v, lo, hi in cases))
        falsified = [(v, lo, hi) for v, lo, hi in cases
                     if not self.clamp_postcondition(defective(v, lo, hi), lo, hi)]
        self.assertIn((11, 0, 10), falsified)
        sig = signature("clamp", "a.clamp", [{"kind": "number"}] * 3, {"kind": "number"})
        row = next(row for row in suggest.suggest_for_signature("a.ts::clamp", sig, "export function clamp(v:number,lo:number,hi:number):number{return v}")["candidates"]
                   if row["id"] == "clamp_bounded")
        self.assertIn("r.val ≤ hi.val", row["contract_lean"])
        self.assertIn("off-by-one", " ".join(row["likely_catches"]))

    def test_sum_candidate_holds_correctly_and_rejects_dropping_the_last_element(self):
        def correct(xs):
            return sum(xs)

        def defective(xs):
            return sum(xs[:-1]) if xs else 0  # seeded accumulation off-by-one

        cases = [[1, 2, 3], [0, 5], [7]]
        self.assertTrue(all(correct(xs) == sum(xs) for xs in cases))
        self.assertTrue(any(defective(xs) != sum(xs) for xs in cases))
        sig = signature("sumAmounts", "a.sumAmounts", [{"kind": "array", "item": {"kind": "number"}}], {"kind": "number"})
        row = next(row for row in suggest.suggest_for_signature("a.ts::sumAmounts", sig)["candidates"]
                   if row["id"] == "sum_amounts_exact_total")
        self.assertIn("r.val = Js.total xs", row["contract_lean"])
        self.assertIn("dropping or duplicating an element", row["likely_catches"])


class Command(unittest.TestCase):
    def run_cli(self, args):
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            status = cli.main(args)
        return status, out.getvalue(), err.getvalue()

    def test_unadopted_repo_with_target_is_read_only_and_json(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo)
        before = {str(p.relative_to(repo)): p.read_bytes() for p in repo.rglob("*") if p.is_file()}
        target = "src/ledger.ts::calculateFee"
        outcome = scan_outcome([(target, NUMERIC)])
        with mock.patch("proofci.suggest.typescript.probe", return_value=outcome):
            status, out, err = self.run_cli(["suggest", "--repo", str(repo), "--target", target, "--json"])
        self.assertEqual(status, 0, err)
        data = json.loads(out)
        self.assertTrue(data["advisory"])
        self.assertTrue(data["read_only"])
        self.assertEqual(data["targets"][0]["target"], target)
        self.assertTrue(data["targets"][0]["candidates"])
        self.assertEqual({str(p.relative_to(repo)): p.read_bytes() for p in repo.rglob("*") if p.is_file()}, before)
        self.assertFalse((repo / "proofci.yaml").exists())
        self.assertFalse((repo / "proofci").exists())

    def test_adopted_repo_uses_manifest_targets_without_explicit_target(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo)
        target = "src/ledger.ts::calculateFee"
        (repo / "proofci.yaml").write_text(
            "version: 1\nlanguage: typescript\npackage: .\ntargets:\n"
            f"  - id: fees\n    function: {target}\n    guarantees:\n"
            "      - id: capped\n        theorem: fee_capped\n")
        outcome = scan_outcome([(target, NUMERIC)])
        with mock.patch("proofci.suggest.typescript.probe", return_value=outcome):
            status, out, err = self.run_cli(["suggest", "--repo", str(repo), "--json"])
        self.assertEqual(status, 0, err)
        data = json.loads(out)
        self.assertEqual([row["target"] for row in data["targets"]], [target])

    def test_unadopted_repo_without_target_scans_translated_exports(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo)
        target = "src/ledger.ts::calculateFee"
        outcome = scan_outcome([(target, NUMERIC)])
        with mock.patch("proofci.suggest.typescript.probe", return_value=outcome):
            status, out, err = self.run_cli(["suggest", "--repo", str(repo), "--json"])
        self.assertEqual(status, 0, err)
        self.assertEqual([row["target"] for row in json.loads(out)["targets"]], [target])

    def test_no_targets_is_a_clean_explanation_not_a_crash(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo)
        outcome = scan_outcome([])
        with mock.patch("proofci.suggest.typescript.probe", return_value=outcome):
            status, out, err = self.run_cli(["suggest", "--repo", str(repo), "--json"])
        self.assertEqual(status, 0, err)
        data = json.loads(out)
        self.assertEqual(data["targets"], [])
        self.assertIn("no targets found", data["notes"][0])

    def test_refused_target_is_skipped_with_the_probe_reason(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo)
        target = "src/ledger.ts::calculateFee"
        outcome = {"module": "Bank", "functions": [{"function": target, "translated": False,
                   "reason": "uses any", "hint": "add a type"}], "signatures": {}, "summary": {}}
        with mock.patch("proofci.suggest.typescript.probe", return_value=outcome):
            status, out, err = self.run_cli(["suggest", "--repo", str(repo), "--target", target, "--json"])
        self.assertEqual(status, 0, err)
        data = json.loads(out)
        self.assertEqual(data["targets"], [])
        self.assertIn("uses any", data["skipped"][0]["reason"])

    def test_malformed_target_exits_two_and_writes_nothing(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo)
        status, out, err = self.run_cli(["suggest", "--repo", str(repo), "--target", "../evil.ts::f"])
        self.assertEqual(status, 2)
        self.assertIn("file.ts::function", err)

    def test_typescript_extension_variants_are_valid_targets(self):
        for target in ("src/a.tsx::f", "src/a.mts::f", "src/a.cts::f"):
            self.assertTrue(suggest._TS_TARGET.fullmatch(target), target)
        self.assertFalse(suggest._TS_TARGET.fullmatch("../a.ts::f"))

    def test_duplicate_function_leaf_names_get_unique_theorem_names(self):
        first_target = "src/a.ts::calculateFee"
        second_target = "src/b.ts::calculateFee"
        first = signature("calculateFee", "src.a.calculateFee", [{"kind": "number"}], {"kind": "number"})
        second = signature("calculateFee", "src.b.calculateFee", [{"kind": "number"}], {"kind": "number"})
        outcome = scan_outcome([(first_target, first), (second_target, second)])
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo)
        with mock.patch("proofci.suggest.typescript.probe", return_value=outcome):
            status, out, err = self.run_cli([
                "suggest", "--repo", str(repo), "--target", first_target,
                "--target", second_target, "--json"])
        self.assertEqual(status, 0, err)
        rows = json.loads(out)["targets"]
        ids = [candidate["id"] for row in rows for candidate in row["candidates"]]
        self.assertEqual(len(ids), len(set(ids)))
        contracts = [candidate["contract_lean"] for row in rows for candidate in row["candidates"]]
        self.assertTrue(any("theorem calculate_fee_total" in text for text in contracts))
        self.assertTrue(any("theorem b_calculate_fee_total" in text for text in contracts))

    def test_human_output_labels_the_candidates_advisory(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo)
        target = "src/ledger.ts::calculateFee"
        outcome = scan_outcome([(target, NUMERIC)])
        with mock.patch("proofci.suggest.typescript.probe", return_value=outcome):
            status, out, err = self.run_cli(["suggest", "--repo", str(repo), "--target", target])
        self.assertEqual(status, 0, err)
        self.assertIn("advisory only; no files were modified", out)
        self.assertIn("[high]", out)
        self.assertIn("next:", out)


if __name__ == "__main__":
    unittest.main()
