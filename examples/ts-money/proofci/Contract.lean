import TsMoney
open Aeneas Aeneas.Std Result src.money

/-- `lineTotal` is `price × quantity` rounded half-up to cents. The post pins
the value to `roundQuot` under `halfUp`, so a `ROUND_DOWN` mutant or a
`times`→`plus` mutant cannot satisfy it: either the product already had at
most two fraction digits (`r = v`) or it is the half-up rescale of `v`. -/
theorem line_total_rounds (price quantity : Js.Dec) :
    lineTotal price quantity ⦃ r => r.exp ≤ 2 ∧
      ∃ v : Js.Dec, v.toRat = price.toRat * quantity.toRat ∧
        (v.exp ≤ 2 → r = v) ∧
        (2 < v.exp → r.toRat =
          (Js.Dec.roundQuot v.scaled (10 ^ (v.exp - 2)) Js.RMode.halfUp : Int) / 100) ⦄ := by
  sorry

/-- `taxOnDiscounted` ends in `decimalPlaces(2, ROUND_HALF_UP)`: the returned
decimal has at most two fraction digits and is the half-up rescale of the
unrounded quotient `v` — again `roundQuot` under `halfUp`, not any other mode. -/
theorem tax_rounds_half_up (amount discountPct taxPct : Js.Dec) :
    taxOnDiscounted amount discountPct taxPct ⦃ r => r.exp ≤ 2 ∧
      ∃ v : Js.Dec,
        (v.exp ≤ 2 → r = v) ∧
        (2 < v.exp → r.toRat =
          (Js.Dec.roundQuot v.scaled (10 ^ (v.exp - 2)) Js.RMode.halfUp : Int) / 100) ⦄ := by
  sorry

/-- `splitAmount` returns `[share, last]` whose parts sum exactly to the
total: the share is the floored 2-place quotient and `last` carries the
remainder, so `share × (parts − 1) + last = total` as rationals. Dropping the
remainder distribution cannot satisfy this. -/
theorem split_parts_sum (total parts : Js.Dec) (hp : parts.scaled ≠ 0) :
    splitAmount total parts ⦃ r => ∃ s l : Js.Dec, r = [s, l] ∧
      s.toRat * (parts.toRat - 1) + l.toRat = total.toRat ⦄ := by
  sorry
