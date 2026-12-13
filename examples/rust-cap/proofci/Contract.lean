import CapRules
open Aeneas Aeneas.Std Result cap_rules

/-- The cap is inclusive: exactly at or below it is admitted, and above it is rejected. -/
theorem fee_within_cap_spec (fee cap : Std.U64) :
    fee_within_cap fee cap ⦃ r =>
      (fee.val ≤ cap.val → r = true) ∧
      (cap.val < fee.val → r = false) ⦄ := by sorry
