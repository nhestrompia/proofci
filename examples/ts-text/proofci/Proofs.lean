import TsText
open Aeneas Aeneas.Std Result src.text

/-- Splitting and re-joining with the same separator is the identity: one rewrite
    with `Js.join_split`. -/
theorem rejoin_identity (s : Js.Str) :
    rejoin s ⦃ r => r = s ⦄ := by
  simp [rejoin, WP.spec_ok]

theorem take_length (s : Js.Str) (n : Js.Num) (hn : 0 ≤ n.val) :
    take s n ⦃ r => r.length = Nat.min n.val.toNat s.length ⦄ := by
  unfold take
  simp only [WP.spec_ok, Js.slice_length_eq]
  have h0 : Js.bound s.length (Js.lit 0) = 0 := by simp [Js.bound]
  rw [h0]
  simp only [Js.bound]
  rw [ite_eq_right (by omega)]
  js_omega

theorem take_is_prefix (s : Js.Str) (n : Js.Num) (hn : 0 ≤ n.val) :
    take s n ⦃ r => r <+: s ⦄ := by
  unfold take
  simp only [WP.spec_ok, Js.slice]
  have h0 : Js.bound s.length (Js.lit 0) = 0 := by simp [Js.bound]
  rw [h0]
  simp
  exact ⟨s.drop (Js.bound s.length n), List.take_append_drop _ _⟩

/-- The arithmetic callback is a `do`-block lambda: `Js.map_spec_val` takes the
    premise as a spec, so `step*` walks the callback and `js_omega` closes the
    bounds — no `mk_ok`/`dite` dance. -/
theorem addTax_pointwise (prices : List Js.Num) (tax : Js.Num)
    (h : ∀ x ∈ prices, -9007199254740991 ≤ x.val + tax.val ∧ x.val + tax.val ≤ 9007199254740991) :
    addTax prices tax ⦃ r => r.map (·.val) = prices.map (fun p => p.val + tax.val) ⦄ := by
  unfold addTax
  apply Js.spec_bind' (Pₘ := fun ys => ys.map (·.val) = prices.map (fun p => p.val + tax.val))
  · apply Js.map_spec_val
    intro x hx
    have hxb := h x hx
    step* <;> js_omega
  · intro ys hys
    simpa [WP.spec_ok] using hys
