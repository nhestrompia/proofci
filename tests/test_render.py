"""`statements.render` turns a contract theorem's statement back into syntax a
reviewer reads like the source: `f(args) returns r with r <= 500`. Statements it
cannot render faithfully fall back to the raw Lean, labelled as such."""

import glob
import os
import unittest

import yaml

from proofci import claims, statements

ROOT = os.path.join(os.path.dirname(__file__), "..")


def real_statements():
    """(name, function, language, statement) over every example and fixture."""
    found = {}
    manifests = sorted(glob.glob(os.path.join(ROOT, "examples", "*", "proofci.yaml")))
    manifests += sorted(glob.glob(os.path.join(ROOT, "tests", "fixtures", "*", "proofci.yaml")))
    for manifest_path in manifests:
        contract = os.path.join(os.path.dirname(manifest_path), "proofci",
                                "Contract.lean")
        if not os.path.isfile(contract):
            continue
        manifest = yaml.safe_load(open(manifest_path))
        language = manifest.get("language", "rust")
        functions = {}
        for target in manifest.get("targets") or []:
            for guarantee in target.get("guarantees") or []:
                functions[guarantee.get("theorem", "").rsplit(".", 1)[-1]] = \
                    target["function"]
        with open(contract) as handle:
            for name, theorem in claims.theorems(handle.read()).items():
                function = functions.get(name.rsplit(".", 1)[-1])
                if function:
                    found.setdefault(name, []).append(
                        (function, language, theorem["statement"]))
    return found


class RenderTest(unittest.TestCase):
    cases = real_statements()

    def expect(self, name, rendered):
        renders = [statements.render(statement, function, language)
                   for function, language, statement in self.cases[name]]
        self.assertIn(rendered, renders)

    def test_rust_withdraw_rejects_overdraft(self):
        self.expect("withdraw_rejects_overdraft",
                    "for all balance, amount where balance < amount: "
                    "withdraw(balance, amount) returns None")

    def test_rust_withdraw_exact(self):
        # `balance.val - amount.val` is guarded by `h : amount.val ≤ balance.val`,
        # so it renders as `balance - amount` with the exact-integer marker.
        self.expect("withdraw_exact",
                    "for all balance, amount where amount ≤ balance: "
                    "withdraw(balance, amount) returns (without panicking/throwing) "
                    "r with there exists b such that r = Some(b) && "
                    "b = balance - amount (exact integers)")

    def test_rust_fee_capped(self):
        self.expect("fee_capped",
                    "for all amount, fee_bps: calculate_fee(amount, fee_bps) "
                    "returns (without panicking/throwing) fee with fee ≤ amount")

    def test_typescript_fee_capped(self):
        self.expect("fee_capped",
                    "for all amount, rate where amount * rate ≤ 9007199254740991 "
                    "(exact integers) and -9007199254740991 ≤ amount * rate "
                    "(exact integers): calculateFee(amount, rate) returns "
                    "(without panicking/throwing) fee with fee ≤ 500")

    def test_menu_price_exact_is_an_example_call(self):
        self.expect("menu_price_exact",
                    "totalWithTax(12.99, 2, 10, 20) returns "
                    "(without panicking/throwing) r with r = 28.06")

    def test_nan_propagates(self):
        # The NaN bit pattern must read as NaN, not a finite hex literal.
        self.expect("nan_propagates",
                    "for all quantity, discount, tax: "
                    "totalWithTax(NaN, quantity, discount, tax) "
                    "returns (without panicking/throwing) r with isNaN(r) = true")

    def test_wrap_longitude_cons_and_bounds(self):
        self.expect("wrap_longitude_in_range",
                    "for all x, rest where -540 ≤ x && x ≤ 540: "
                    "wrapLongitude([x, ...rest]) returns (without panicking/throwing) "
                    "r with -180 ≤ r && r ≤ 180")

    def test_option_and_tuple_results(self):
        self.expect("total_one", "for all v: total(Some(v, None)) returns v")
        self.expect("prepend_links",
                    "for all list, value: prepend(list, value) returns (value, list)")

    def test_failed_settled_renders_as_fails_with_tag(self):
        rendered = statements.render(
            'theorem overdraft (b : Js.Num) (a : Js.Num) : withdraw b a ⦃ r => '
            'r = Js.Settled.failed (Proofci.Effects.Failure.Overdraft '
            '⟨js!"Overdraft", js!"overdraft"⟩) ⦄',
            "ledger::withdraw")
        self.assertEqual("for all b, a: withdraw(b, a) returns "
                         "(without panicking/throwing) r with "
                         "r = fails with Overdraft", rendered)

    def test_unguarded_val_subtraction_renders_max(self):
        # `a.val - b.val` with no `b ≤ a` hypothesis truncates at 0: shown as
        # max(0, a - b), not the source's panicking/float subtraction.
        rendered = statements.render(
            "theorem t (a b : Std.U64) : f a b ⦃ r => r.val = a.val - b.val ⦄",
            "m::f")
        self.assertEqual("for all a, b: f(a, b) returns (without panicking/throwing) "
                         "r with r = max(0, a - b) (exact integers)", rendered)

    def test_nat_division_falls_back_to_raw_lean(self):
        for statement in [
            "theorem t (a b : Std.U64) : f a b ⦃ r => r.val = a.val / b.val ⦄",
            "theorem t (a b : Nat) : f a b ⦃ r => r = a % b ⦄",
        ]:
            self.assertEqual("raw Lean: " + statement,
                             statements.render(statement, "m::f"))

    def test_subtraction_with_wider_operands_falls_back(self):
        # `a - b * c`: the `-` binds wider than `*`; rather than guess the
        # grouping, the statement shows raw Lean.
        statement = ("theorem t (a b c : Std.U64) : f a b c "
                     "⦃ r => r.val = a.val - b.val * c.val ⦄")
        self.assertEqual("raw Lean: " + statement,
                         statements.render(statement, "m::f"))

    def test_chained_subtraction_nests_max(self):
        rendered = statements.render(
            "theorem t (a b c : Std.U64) : f a b c "
            "⦃ r => r.val = a.val - b.val - c.val ⦄",
            "m::f")
        self.assertIn("r = max(0, max(0, a - b) - c) (exact integers)", rendered)

    def test_disjunctive_guard_does_not_lift_clamp(self):
        # `b ≤ a ∨ a = 0` does not prove the subtraction non-negative.
        rendered = statements.render(
            "theorem t (a b : Std.U64) (h : b.val ≤ a.val ∨ a.val = 0) : "
            "f a b ⦃ r => r.val = a.val - b.val ⦄",
            "m::f")
        self.assertIn("r = max(0, a - b) (exact integers)", rendered)

    def test_integer_literal_divided_by_val_falls_back(self):
        statement = ("theorem t (a : Std.U64) : f a "
                     "⦃ r => r.val = 100 / a.val ⦄")
        self.assertEqual("raw Lean: " + statement,
                         statements.render(statement, "m::f"))

    def test_js_num_val_subtraction_is_signed_not_clamped(self):
        # `Js.Num.val : Int` is signed: no max(0, …), just the marker.
        rendered = statements.render(
            "theorem t (a b : Js.Num) : f a b ⦃ r => r.val = a.val - b.val ⦄",
            "m::f")
        self.assertIn("r = a - b (exact integers)", rendered)
        self.assertNotIn("max(0,", rendered)

    def test_exponent_operands_fall_back(self):
        for statement in [
            "theorem t (a b : Std.U64) : f a b ⦃ r => r.val = a.val - b.val - 2 ^ 2 ⦄",
            "theorem t (a b : Std.U64) : f a b ⦃ r => r.val = a.val ^ b.val - a.val ⦄",
        ]:
            self.assertEqual("raw Lean: " + statement,
                             statements.render(statement, "m::f"))

    def test_val_toNat_projection_is_clamped(self):
        # `x.val.toNat` on a signed Js.Num converts to Nat: an all-Nat
        # subtraction clamps, but next to an Int operand it coerces to Int.
        rendered = statements.render(
            "theorem t (a b : Js.Num) : f a b "
            "⦃ r => r.val = a.val.toNat - b.val.toNat ⦄",
            "m::f")
        self.assertIn("r = max(0, a.toNat - b.toNat) (exact integers)",
                      rendered)
        rendered = statements.render(
            "theorem t (a b : Js.Num) : f a b "
            "⦃ r => r.val = a.val - b.val.toNat ⦄",
            "m::f")
        self.assertIn("r = a - b.toNat (exact integers)", rendered)
        self.assertNotIn("max(0,", rendered)

    def test_quoted_literals_are_opaque(self):
        rendered = statements.render(
            'theorem t : f ⦃ r => r = Js.Settled.fulfilled (js!"none") ⦄',
            "src/f.ts::f")
        self.assertIn('"none"', rendered)
        self.assertNotIn("None", rendered)

    def test_predicate_hypothesis_is_shown_not_dropped(self):
        # `h : Even x.val` names a bound value, so it is a condition, not an input.
        rendered = statements.render(
            "theorem t (x : Js.Num) (h : Even x.val) : f x ⦃ r => r = x ⦄",
            "src/f.ts::f")
        self.assertEqual("for all x where h: Even(x): f(x) returns "
                         "(without panicking/throwing) r with r = x", rendered)
        self.assertNotIn("for all h", rendered)

    def test_unrenderable_statement_falls_back_to_raw_lean(self):
        for function, language, statement in self.cases["resolveProjectId_result"]:
            rendered = statements.render(statement, function, language)
            self.assertTrue(rendered.startswith("raw Lean: "))
            self.assertIn(statement, rendered)

    def test_every_render_is_one_line_and_never_lies(self):
        for name, entries in self.cases.items():
            for function, language, statement in entries:
                with self.subTest(theorem=name):
                    rendered = statements.render(statement, function, language)
                    self.assertNotIn("\n", rendered)
                    self.assertNotIn("⦃", rendered)
                    if not rendered.startswith("raw Lean: "):
                        self.assertNotIn("theorem ", rendered)
                        self.assertIn("(", rendered)


if __name__ == "__main__":
    unittest.main()
