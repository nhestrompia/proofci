import TsMoney
open Aeneas Aeneas.Std Result src.money

theorem line_total_rounds (price quantity : Js.Dec) :
    lineTotal price quantity ⦃ r => r.exp ≤ 2 ∧
      ∃ v : Js.Dec, v.toRat = price.toRat * quantity.toRat ∧
        (v.exp ≤ 2 → r = v) ∧
        (2 < v.exp → r.toRat =
          (Js.Dec.roundQuot v.scaled (10 ^ (v.exp - 2)) Js.RMode.halfUp : Int) / 100) ⦄ := by
  unfold lineTotal
  simp only [Std.bind_ok]
  apply Js.spec_bind' (Js.Dec.mul_toRat_step price quantity)
  intro tmp3 htmp3
  apply Js.spec_bind' (Js.Dec.dp_step tmp3 2 (by omega) Js.RMode.halfUp)
  intro tmp4 hdp
  simp only [WP.spec_ok]
  obtain ⟨hexp, hsmall, hbig⟩ := hdp
  exact ⟨hexp, tmp3, htmp3, hsmall, hbig⟩

theorem tax_rounds_half_up (amount discountPct taxPct : Js.Dec) :
    taxOnDiscounted amount discountPct taxPct ⦃ r => r.exp ≤ 2 ∧
      ∃ v : Js.Dec,
        (v.exp ≤ 2 → r = v) ∧
        (2 < v.exp → r.toRat =
          (Js.Dec.roundQuot v.scaled (10 ^ (v.exp - 2)) Js.RMode.halfUp : Int) / 100) ⦄ := by
  unfold taxOnDiscounted
  simp only [Std.bind_ok]
  apply Js.spec_bind' (Js.Dec.ofNum_step _)
  intro tmp1 h1
  have h100 : tmp1.scaled ≠ 0 := by
    intro hz
    have hz' : tmp1.toRat = 0 := by simp [Js.Dec.toRat, hz]
    rw [h1.1] at hz'
    norm_num at hz'
  apply Js.spec_bind' (Js.Dec.sub_toRat_step _ _)
  intro tmp5 _
  apply Js.spec_bind' (Js.Dec.div_step _ _ h100)
  intro tmp8 _
  apply Js.spec_bind' (Js.Dec.mul_toRat_step _ _)
  intro tmp10 _
  apply Js.spec_bind' (Js.Dec.mul_toRat_step _ _)
  intro tmp13 _
  apply Js.spec_bind' (Js.Dec.div_step _ _ h100)
  intro tmp16 _
  apply Js.spec_bind' (Js.Dec.dp_step tmp16 2 (by omega) Js.RMode.halfUp)
  intro tmp17 hdp
  simp only [WP.spec_ok]
  obtain ⟨hexp, hsmall, hbig⟩ := hdp
  exact ⟨hexp, tmp16, hsmall, hbig⟩

theorem split_parts_sum (total parts : Js.Dec) (hp : parts.scaled ≠ 0) :
    splitAmount total parts ⦃ r => ∃ s l : Js.Dec, r = [s, l] ∧
      s.toRat * (parts.toRat - 1) + l.toRat = total.toRat ⦄ := by
  unfold splitAmount
  simp only [Std.bind_ok]
  apply Js.spec_bind' (Js.Dec.div_step total parts hp)
  intro tmp3 _
  apply Js.spec_bind' (Js.Dec.dp_step tmp3 2 (by omega) Js.RMode.floor)
  intro tmp4 _
  apply Js.spec_bind' (Js.Dec.ofNum_step _)
  intro tmp8 h8
  apply Js.spec_bind' (Js.Dec.sub_toRat_step parts tmp8)
  intro tmp10 h10
  apply Js.spec_bind' (Js.Dec.mul_toRat_step tmp4 tmp10)
  intro tmp12 h12
  apply Js.spec_bind' (Js.Dec.sub_toRat_step total tmp12)
  intro tmp14 h14
  simp only [WP.spec_ok]
  have h81 : tmp8.toRat = 1 := h8.1
  exact ⟨tmp4, tmp14, rfl, by rw [h14, h12, h10, h81]; ring⟩
