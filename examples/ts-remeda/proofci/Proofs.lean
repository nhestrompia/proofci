import TsRemeda
open Aeneas Aeneas.Std Result src.clamp src.divide src.join

/-- `clamp` returns the value or one of the limits — never anything else. -/
theorem clamp_bounded (value : Js.Num) (limits : Limits) :
    clamp value limits ⦃ r =>
      r = value ∨ limits.min = some r ∨ limits.max = some r ⦄ := by
  unfold clamp
  cases hmin : limits.min <;> cases hmax : limits.max <;>
    simp_all [WP.spec_ok] <;>
    (try split) <;> (try split) <;> simp_all [WP.spec_ok]

/-- The data-last form `clamp(limits)(value)` computes the same clamp: `clamp.last`
    unfolds to `clamp` with the arguments reordered. -/
theorem clamp_last_bounded (value : Js.Num) (limits : Limits) :
    clamp.last limits value ⦃ r =>
      r = value ∨ limits.min = some r ∨ limits.max = some r ⦄ := by
  unfold clamp.last
  exact clamp_bounded value limits

/-- Dividing a non-zero number by itself is one. -/
theorem divide_by_self (value : Js.Num) (nonzero : value.val ≠ 0) :
    divide value value ⦃ r => r.val = 1 ⦄ := by
  unfold divide
  step* <;> simp_all [WP.spec_ok, Js.div, Int.emod_self, Int.ediv_self]
  exact Js.mk_spec 1 (by omega) (by omega)

/-- The data-last form `divide(divisor)(value)` computes the same quotient. -/
theorem divide_last_by_self (value : Js.Num) (nonzero : value.val ≠ 0) :
    divide.last value value ⦃ r => r.val = 1 ⦄ := by
  unfold divide.last
  exact divide_by_self value nonzero

/-- Joining a single element is the element, whatever the glue. -/
theorem join_singleton_id (x : Js.Str) (glue : Js.Str) :
    join [x] glue ⦃ r => r = x ⦄ := by
  simp [join, WP.spec_ok]

/-- The data-last form `join(glue)(data)` joins a single element to itself. -/
theorem join_last_singleton (x : Js.Str) (glue : Js.Str) :
    join.last glue [x] ⦃ r => r = x ⦄ := by
  unfold join.last
  exact join_singleton_id x glue
