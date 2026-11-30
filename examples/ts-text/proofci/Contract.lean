import TsText
open Aeneas Aeneas.Std Result src.text

/-- Splitting on a separator and re-joining with it is the identity. -/
theorem rejoin_identity (s : Js.Str) :
    rejoin s ⦃ r => r = s ⦄ := by sorry

/-- `take` returns at most `n` characters, and never more than the string holds. -/
theorem take_length (s : Js.Str) (n : Js.Num) (hn : 0 ≤ n.val) :
    take s n ⦃ r => r.length = Nat.min n.val.toNat s.length ⦄ := by sorry

/-- `take` returns a prefix of the input. -/
theorem take_is_prefix (s : Js.Str) (n : Js.Num) (hn : 0 ≤ n.val) :
    take s n ⦃ r => r <+: s ⦄ := by sorry

/-- Every output price is the input price plus the tax. -/
theorem addTax_pointwise (prices : List Js.Num) (tax : Js.Num)
    (h : ∀ x ∈ prices, -9007199254740991 ≤ x.val + tax.val ∧ x.val + tax.val ≤ 9007199254740991) :
    addTax prices tax ⦃ r => r.map (·.val) = prices.map (fun p => p.val + tax.val) ⦄ := by sorry
