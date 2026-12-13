import CapRules
open Aeneas Aeneas.Std Result cap_rules

theorem fee_within_cap_spec (fee cap : Std.U64) :
    fee_within_cap fee cap ⦃ r =>
      (fee.val ≤ cap.val → r = true) ∧
      (cap.val < fee.val → r = false) ⦄ := by
  unfold fee_within_cap
  step*
