import Core
import Spike.Rules
import Spike.Safe
import Spike.LoopInd
open Aeneas Aeneas.Std Result Lean Elab Tactic Meta

/-! The general bridge. `TyRep h a v` says value `v` in heap `h` stands for typed value `a`.
A proof walks Core one statement at a time: `V s x a` says variable `x` holds `a`, and
`SimE` says an expression reads as a typed value in any extension of the state. The typed
function's steps are ordinary hypotheses, so no step looks at the rest of the program. -/
namespace Core.F64

theorem le_isInt {x y : F64} {a b : Int} (hx : Core.F64.IsInt x a) (hy : Core.F64.IsInt y b) : x.le y = decide (a ≤ b) := by
  have h : x.le y = (x.lt y || x.eq y) := rfl
  rw [h, lt_isInt hx hy, eq_isInt hx hy]
  by_cases hab : a ≤ b
  · have : a < b ∨ a = b := by omega
    rcases this with h | h <;> simp [h]; omega
  · have h1 : ¬ a < b := by omega
    have h2 : ¬ a = b := by omega
    simp [h1, h2, hab]

theorem isFin_of_isInt {x : F64} {a : Int} (h : Core.F64.IsInt x a) : x.isFin = true := by
  unfold Core.F64.IsInt at h
  rcases h with rfl | ⟨_, rfl⟩ <;> rfl
theorem not_nan_of_isInt {x : F64} {a : Int} (h : Core.F64.IsInt x a) : x.isNan = false := by
  unfold Core.F64.IsInt at h
  rcases h with rfl | ⟨_, rfl⟩ <;> rfl
theorem isInt'_of_isInt {x : F64} {a : Int} (h : Core.F64.IsInt x a) : x.isInt' = true := by
  unfold Core.F64.IsInt at h
  rcases h with rfl | ⟨_, rfl⟩
  · simp only [F64.ofInt, F64.isInt', Nat.mul_mod_left]; rfl
  · simp only [F64.isInt', Nat.zero_mod]; rfl
theorem isSafe_of_isInt {x : F64} {a : Js.Num} (h : Core.F64.IsInt x a.val) : x.isSafe = true := by
  unfold Core.F64.IsInt at h
  rcases h with rfl | ⟨_, rfl⟩
  · have hb : a.val.natAbs ≤ 9007199254740991 := by
      have h1 := a.lo; have h2 := a.hi; omega
    have hu : 0 < F64.unit := by rw [F64.unit]; exact Nat.pow_pos (by decide)
    simp only [F64.ofInt, F64.isSafe, Nat.mul_mod_left, Nat.mul_div_left _ hu, hb]; rfl
  · simp only [F64.isSafe, Nat.zero_mod, Nat.zero_div]; rfl

theorem isInt_zero (s : Bool) : Core.F64.IsInt (fin s 0) 0 := by
  cases s
  · exact Or.inl (by simp [ofInt])
  · exact Or.inr ⟨rfl, rfl⟩

theorem neg_isInt {y : F64} {b : Int} (h : Core.F64.IsInt y b) : Core.F64.IsInt y.neg (-b) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · by_cases hb : b = 0
    · subst hb; simpa [ofInt, neg] using isInt_zero true
    · exact Or.inl (neg_ofInt_nonzero hb)
  · simpa [neg] using isInt_zero false

theorem sub_isInt {x y : F64} {a b : Int} (hx : Core.F64.IsInt x a) (hy : Core.F64.IsInt y b)
    (hlo : -9007199254740991 ≤ a - b) (hhi : a - b ≤ 9007199254740991) : Core.F64.IsInt (x.sub y) (a - b) := by
  have := add_isInt hx (neg_isInt hy) (by omega) (by omega)
  simpa [sub, Int.sub_eq_add_neg] using this

theorem mul_isInt' {x y : F64} {a b : Int} (hx : Core.F64.IsInt x a) (hy : Core.F64.IsInt y b)
    (hlo : -9007199254740991 ≤ a * b) (hhi : a * b ≤ 9007199254740991) : Core.F64.IsInt (x.mul y) (a * b) := by
  rcases hx with rfl | ⟨rfl, rfl⟩ <;> rcases hy with rfl | ⟨rfl, rfl⟩
  · exact mul_isInt hlo hhi
  · simpa [ofInt, mul, round_zero] using isInt_zero _
  · simpa [ofInt, mul, round_zero] using isInt_zero _
  · simpa [mul, round_zero] using isInt_zero _

end Core.F64

namespace Core

theorem bind_ok_inv' {α β : Type} {x : Result α} {f : α → Result β} {r : β} (h : Aeneas.Std.bind x f = ok r) :
    ∃ a, x = ok a ∧ f a = ok r := by
  revert h
  refine Result.cases (motive := fun x => Aeneas.Std.bind x f = ok r → ∃ a, x = ok a ∧ f a = ok r) x ?_ ?_ ?_
  · intro a h; exact ⟨a, rfl, by simpa using h⟩
  · intro i k h; simp at h
  · intro h; simp at h

theorem add_val {x y r : Js.Num} (h : Js.add x y = ok r) : r.val = x.val + y.val := by
  simp only [Js.add, Js.mk] at h; split at h <;> simp_all; subst h; rfl
theorem sub_val {x y r : Js.Num} (h : Js.sub x y = ok r) : r.val = x.val - y.val := by
  simp only [Js.sub, Js.mk] at h; split at h <;> simp_all; subst h; rfl
theorem mul_val {x y r : Js.Num} (h : Js.mul x y = ok r) : r.val = x.val * y.val := by
  simp only [Js.mul, Js.mk] at h; split at h <;> simp_all; subst h; rfl
theorem len_val {α} {xs : List α} {r : Js.Num} (h : Js.len xs = ok r) : r.val = xs.length := by
  simp only [Js.len, Js.mk] at h; split at h <;> simp_all; subst h; rfl
theorem bdiv_val' {x y r : Int} (h : Js.bdiv x y = ok r) : y ≠ 0 ∧ r = x.tdiv y := by
  simp only [Js.bdiv] at h; split at h <;> simp_all
theorem brem_val' {x y r : Int} (h : Js.brem x y = ok r) : y ≠ 0 ∧ r = x.tmod y := by
  simp only [Js.brem] at h; split at h <;> simp_all

class TyRep (α : Type) where
  rep : Heap → α → Val → Prop
  mono {h h' : Heap} {a : α} {v : Val} : h <+: h' → rep h a v → rep h' a v
open TyRep (rep mono)

theorem lookup_mono {h h' : Heap} (hp : h <+: h') {l : Nat} {o : Obj} (hl : h[l]? = some o) : h'[l]? = some o := by
  obtain ⟨t, rfl⟩ := hp
  have : l < h.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hl
    cases hl
  rw [List.getElem?_append_left this]; exact hl

instance : TyRep Js.Num := ⟨fun _ a v => ∃ x, v = .num x ∧ Core.F64.IsInt x a.val, fun _ h => h⟩
instance : TyRep Int := ⟨fun _ a v => v = .big a, fun _ h => h⟩
instance : TyRep Bool := ⟨fun _ a v => v = .bool a, fun _ h => h⟩
/-- Which nullish value a type allows. The translator keeps this, and `===` depends on it. -/
inductive Nothing where
  | undef | null | both
  deriving DecidableEq, Repr
def nothingOk : Nothing → Val → Prop
  | .undef, v => v = .undef
  | .null, v => v = .null
  | .both, v => v = .undef ∨ v = .null
theorem nothing_nullish {k v} (h : nothingOk k v) : nullish v = true := by
  cases k <;> simp only [nothingOk] at h
  · subst h; rfl
  · subst h; rfl
  · rcases h with rfl | rfl <;> rfl
/-- An option whose encoding is fixed by the declared type. -/
def Opt (_k : Nothing) (α : Type) : Type := Option α
def optRep {α} [TyRep α] (k : Nothing) (h : Heap) : Option α → Val → Prop
  | none, v => nothingOk k v
  | some x, v => rep h x v
theorem optRep_mono {α} {_ : TyRep α} {k} {h h' : Heap} (hp : h <+: h') {a : Option α} {v} (r : optRep k h a v) : optRep k h' a v := by
  cases a with
  | none => exact r
  | some x => exact mono hp r
instance {k α} [TyRep α] : TyRep (Opt k α) := ⟨optRep k, fun hp r => optRep_mono hp r⟩
instance {α} [TyRep α] : TyRep (Option α) := inferInstanceAs (TyRep (Opt .both α))
instance {α} [TyRep α] : TyRep (List α) where
  rep h xs v := ∃ l vs, v = .ref l ∧ h[l]? = some (.array vs) ∧ List.Forall₂ (rep h) xs vs
  mono hp := by
    rintro ⟨l, vs, rfl, hl, hf⟩
    exact ⟨l, vs, rfl, lookup_mono hp hl, hf.imp fun _ _ hr => mono hp hr⟩
instance (priority := high) : TyRep (List Nat) := ⟨fun _ a v => v = .str a, fun _ h => h⟩

/-- `s'` has the same variables and at least the same heap. -/
def Ext (s s' : St) : Prop := s'.env = s.env ∧ s.heap <+: s'.heap
theorem Ext.refl (s) : Ext s s := ⟨rfl, List.prefix_refl _⟩
theorem Ext.trans {a b c} (h : Ext a b) (k : Ext b c) : Ext a c := ⟨k.1.trans h.1, h.2.trans k.2⟩

def SimE (p : Prog) (s : St) (e : Expr) {α} [TyRep α] (a : α) : Prop :=
  ∀ s₁, Ext s s₁ → ∃ v s₂, Evals p s₁ e v s₂ ∧ Ext s₁ s₂ ∧ rep s₂.heap a v

/-- `e` is truthy exactly when `P` holds. -/
def SimB (p : Prog) (s : St) (e : Expr) (P : Prop) : Prop :=
  ∀ s₁, Ext s s₁ → ∃ v s₂, Evals p s₁ e v s₂ ∧ Ext s₁ s₂ ∧ (truthy v = true ↔ P)

/-- `e` gives exactly the boolean `decide P`. -/
def SimC (p : Prog) (s : St) (e : Expr) (P : Prop) [Decidable P] : Prop :=
  ∀ s₁, Ext s s₁ → ∃ s₂, Evals p s₁ e (.bool (decide P)) s₂ ∧ Ext s₁ s₂

def V (s : St) (x : String) {α} [TyRep α] (a : α) : Prop := ∃ v, s.env x = some v ∧ rep s.heap a v

def Upd (s s' : St) (x : String) : Prop := s.heap <+: s'.heap ∧ ∀ y, y ≠ x → s'.env y = s.env y

theorem V.upd {s s' x y α} {_ : TyRep α} {a : α} (k : Upd s s' x) (hne : y ≠ x) (h : V s y a) : V s' y a := by
  obtain ⟨v, he, hr⟩ := h
  exact ⟨v, by rw [k.2 y hne]; exact he, mono k.1 hr⟩
theorem V.ext {s s' y α} {_ : TyRep α} {a : α} (k : Ext s s') (h : V s y a) : V s' y a := by
  obtain ⟨v, he, hr⟩ := h
  exact ⟨v, by rw [k.1]; exact he, mono k.2 hr⟩

theorem SimB.of_c {p s e P} {_ : Decidable P} (h : SimC p s e P) : SimB p s e P := by
  intro s₁ hx
  obtain ⟨s₂, he, hk⟩ := h s₁ hx
  exact ⟨_, s₂, he, hk, by simp [truthy]⟩
theorem SimE.of_c {p s e P} {_ : Decidable P} (h : SimC p s e P) : SimE p s e (decide P) := by
  intro s₁ hx
  obtain ⟨s₂, he, hk⟩ := h s₁ hx
  exact ⟨_, s₂, he, hk, rfl⟩

/-! Reading -/

theorem SimE.var {p s x α} {_ : TyRep α} {a : α} (h : V s x a) : SimE p s (.var x) a := by
  intro s₁ hx
  obtain ⟨v, he, hr⟩ := h
  exact ⟨v, s₁, Evals.var (by rw [hx.1]; exact he), Ext.refl _, mono hx.2 hr⟩

theorem SimE.lit_num {p s} (a : Js.Num) {n : Int} (h : a.val = n) : SimE p s (.lit (.num (F64.ofInt n))) a := by
  subst h
  intro s₁ _
  exact ⟨_, s₁, Evals.lit _ _ _, Ext.refl _, _, rfl, Or.inl rfl⟩
theorem SimE.lit_big {p s} (n : Int) : SimE p s (.lit (.big n)) n := fun s₁ _ =>
  ⟨_, s₁, Evals.lit _ _ _, Ext.refl _, rfl⟩
theorem SimE.lit_bool {p s} (b : Bool) : SimE p s (.lit (.bool b)) b := fun s₁ _ =>
  ⟨_, s₁, Evals.lit _ _ _, Ext.refl _, rfl⟩
theorem SimE.lit_str {p s} (c : List Nat) : SimE p s (.lit (.str c)) c := fun s₁ _ =>
  ⟨_, s₁, Evals.lit _ _ _, Ext.refl _, rfl⟩
theorem SimE.lit_undef {p s k α} [TyRep α] (hk : nothingOk k .undef) : SimE (α := Opt k α) p s (.lit .undef) Option.none := fun s₁ _ =>
  ⟨_, s₁, Evals.lit _ _ _, Ext.refl _, hk⟩
theorem SimE.lit_null {p s k α} [TyRep α] (hk : nothingOk k .null) : SimE (α := Opt k α) p s (.lit .null) Option.none := fun s₁ _ =>
  ⟨_, s₁, Evals.lit _ _ _, Ext.refl _, hk⟩
theorem SimE.some {p s e k α} {_ : TyRep α} {a : α} (h : SimE p s e a) : SimE (α := Opt k α) p s e (Option.some a) := h
theorem SimE.conv {p s e α} {_ : TyRep α} {a b : α} (h : SimE p s e a) (hab : a = b) : SimE p s e b := hab ▸ h

def Fn.env0 (fn : Fn) (args : List Val) : Env :=
  let env : Env := (fn.params.zip args).foldl (fun e (x, v) => e.put x v) (fun _ => none)
  fn.params.foldl (fun e x => if (e x).isSome then e else e.put x .undef) env

theorem Runs.of {p fn args h v s'} (hb : ExecsL p ⟨fn.env0 args, h⟩ fn.body (.ret v) s') :
    Runs p fn args h v s' := by
  obtain ⟨F, hF⟩ := hb
  exact ⟨F + 1, fun f hf => by
    obtain ⟨g, rfl, hg⟩ := succ_of_le hf
    simp only [run]
    have := hF g hg
    simp only [Fn.env0] at this
    simp only [this]⟩

/-- A general binary step on typed operands. -/
theorem sim_bin {p s op x y α β γ} {_ : TyRep α} {_ : TyRep β} {_ : TyRep γ} {a : α} {b : β} {r : γ}
    (hx : SimE p s x a) (hy : SimE p s y b)
    (hf : ∀ h v w, rep h a v → rep h b w → ∃ u, binary op v w = some u ∧ rep h r u) :
    SimE p s (.bin op x y) r := by
  intro s₁ h₁
  obtain ⟨v, s₂, ex, h₂, rv⟩ := hx s₁ h₁
  obtain ⟨w, s₃, ey, h₃, rw⟩ := hy s₂ (h₁.trans h₂)
  obtain ⟨u, hb, ru⟩ := hf _ v w (mono h₃.2 rv) rw
  exact ⟨u, s₃, Evals.bin ex ey hb, h₂.trans h₃, ru⟩

theorem binary_ne_of_eq {v w b} (h : binary .eq v w = some (.bool b)) : binary .ne v w = some (.bool (!b)) := by
  cases v <;> cases w <;> simp_all [binary] <;> (try subst h) <;> simp_all
/-- Every rule for `===` gives the rule for `!==`, whatever the types. -/
theorem SimC.ne_of_eq {p s x y P} [Decidable P] (h : SimC p s (.bin .eq x y) P) : SimC p s (.bin .ne x y) (¬P) := by
  intro s₁ hx
  obtain ⟨s₂, ⟨F, hF⟩, hk⟩ := h s₁ hx
  refine ⟨s₂, ⟨F + 1, fun f hf => ?_⟩, hk⟩
  obtain ⟨g, rfl, hg⟩ := succ_of_le hf
  have he := hF (g + 1) (by omega)
  simp only [eval] at he ⊢
  cases ha : eval g p s₁ x with
  | ok v t =>
    simp only [ha] at he ⊢
    cases hb : eval g p t y with
    | ok w u =>
      simp only [hb] at he ⊢
      cases hq : binary .eq v w with
      | none => simp [hq] at he
      | some r =>
        simp only [hq] at he
        have hr : r = .bool (decide P) ∧ u = s₂ := by simpa using he
        obtain ⟨rfl, rfl⟩ := hr
        simp [binary_ne_of_eq hq]
    | thrown _ _ => simp [hb] at he
    | stuck => simp [hb] at he
  | thrown _ _ => simp [ha] at he
  | stuck => simp [ha] at he
theorem sim_cmp {p s op x y α β} {_ : TyRep α} {_ : TyRep β} {a : α} {b : β} {P : Prop} [Decidable P]
    (hx : SimE p s x a) (hy : SimE p s y b)
    (hf : ∀ h v w, rep h a v → rep h b w → binary op v w = some (.bool (decide P))) :
    SimC p s (.bin op x y) P := by
  intro s₁ h₁
  obtain ⟨v, s₂, ex, h₂, rv⟩ := hx s₁ h₁
  obtain ⟨w, s₃, ey, h₃, rw⟩ := hy s₂ (h₁.trans h₂)
  exact ⟨s₃, Evals.bin ex ey (hf _ v w (mono h₃.2 rv) rw), h₂.trans h₃⟩

theorem SimE.add {p s x y a b r} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.add a b = ok r) :
    SimE p s (.bin .add x y) r := by
  refine sim_bin hx hy ?_
  rintro _ _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  have hv := add_val h
  have := F64.add_isInt hx hy (hv ▸ r.lo) (hv ▸ r.hi)
  exact ⟨_, rfl, _, rfl, hv ▸ this⟩

theorem SimE.sub {p s x y a b r} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.sub a b = ok r) :
    SimE p s (.bin .sub x y) r := by
  refine sim_bin hx hy ?_
  rintro _ _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  have hv := sub_val h
  have := F64.sub_isInt hx hy (hv ▸ r.lo) (hv ▸ r.hi)
  exact ⟨_, rfl, _, rfl, hv ▸ this⟩

theorem SimE.mul {p s x y a b r} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.mul a b = ok r) :
    SimE p s (.bin .mul x y) r := by
  refine sim_bin hx hy ?_
  rintro _ _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  have hv := mul_val h
  have hlo : -9007199254740991 ≤ a.val * b.val := hv ▸ r.lo
  have hhi : a.val * b.val ≤ 9007199254740991 := hv ▸ r.hi
  exact ⟨_, rfl, _, rfl, hv ▸ F64.mul_isInt' hx hy hlo hhi⟩

theorem div_val {x y r : Js.Num} (h : Js.div x y = ok r) : y.val ≠ 0 ∧ x.val = y.val * r.val := by
  simp only [Js.div] at h
  split at h
  · simp at h
  · split at h
    · rename_i h0 hm
      simp only [Js.mk] at h
      split at h
      · simp only [ok.injEq] at h
        subst h
        exact ⟨h0, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hm)).symm⟩
      · simp at h
    · simp at h

theorem SimE.div {p s x y a b r} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.div a b = ok r) :
    SimE p s (.bin .div x y) r := by
  refine sim_bin hx hy ?_
  rintro _ _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  obtain ⟨hb, hv⟩ := div_val h
  exact ⟨_, rfl, _, rfl, F64.div_isInt (hv ▸ hx) hy hb r.lo r.hi⟩

theorem SimE.math {p s e} {f : F64 → F64} {a : Js.Num} (hf : ∀ {x n}, Core.F64.IsInt x n → Core.F64.IsInt (f x) n) (hx : SimE p s e a) :
    SimE p s (.math f e) a := by
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, x, rfl, hi⟩ := hx s₁ h₁
  exact ⟨_, s₂, Evals.math ev, h₂, _, rfl, hf hi⟩

theorem rem_val {x y r : Js.Num} (h : Js.rem x y = ok r) : y.val ≠ 0 ∧ r.val = Int.tmod x.val y.val := by
  simp only [Js.rem] at h
  split at h
  · simp at h
  · rename_i h0
    simp only [Js.mk] at h
    split at h
    · simp only [ok.injEq] at h
      subst h
      exact ⟨h0, rfl⟩
    · simp at h

theorem SimE.rem {p s x y a b r} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.rem a b = ok r) :
    SimE p s (.bin .rem x y) r := by
  refine sim_bin hx hy ?_
  rintro _ _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  obtain ⟨hb, hv⟩ := rem_val h
  exact ⟨_, rfl, _, rfl, hv ▸ F64.rem_isInt hx hy hb⟩

theorem floorDiv_val {x y r : Js.Num} (h : Js.floorDiv x y = ok r) : y.val ≠ 0 ∧ r.val = Int.fdiv x.val y.val := by
  simp only [Js.floorDiv] at h
  split at h
  · simp at h
  · rename_i h0
    simp only [Js.mk] at h
    split at h
    · simp only [ok.injEq] at h
      subst h
      exact ⟨h0, rfl⟩
    · simp at h

theorem ceilDiv_val {x y r : Js.Num} (h : Js.ceilDiv x y = ok r) : y.val ≠ 0 ∧ r.val = -Int.fdiv (-x.val) y.val := by
  simp only [Js.ceilDiv] at h
  split at h
  · simp at h
  · rename_i h0
    simp only [Js.mk] at h
    split at h
    · simp only [ok.injEq] at h
      subst h
      exact ⟨h0, rfl⟩
    · simp at h

theorem truncDiv_val {x y r : Js.Num} (h : Js.truncDiv x y = ok r) : y.val ≠ 0 ∧ r.val = Int.tdiv x.val y.val := by
  simp only [Js.truncDiv] at h
  split at h
  · simp at h
  · rename_i h0
    simp only [Js.mk] at h
    split at h
    · simp only [ok.injEq] at h
      subst h
      exact ⟨h0, rfl⟩
    · simp at h

/-- `Math.floor`, `ceil` or `trunc` of a quotient, whatever the divisor. -/
theorem sim_roundDiv {p s x y} {a b r : Js.Num} {f : F64 → F64} (hx : SimE p s x a) (hy : SimE p s y b)
    (hf : ∀ {u w : F64}, Core.F64.IsInt u a.val → Core.F64.IsInt w b.val → Core.F64.IsInt (f (u.div w)) r.val) :
    SimE p s (.math f (.bin .div x y)) r := by
  intro s₁ h₁
  obtain ⟨v, s₂, ex, h₂, rv⟩ := hx s₁ h₁
  obtain ⟨w, s₃, ey, h₃, rw⟩ := hy s₂ (h₁.trans h₂)
  obtain ⟨u, rfl, hu⟩ := mono h₃.2 rv
  obtain ⟨w', rfl, hw⟩ := rw
  exact ⟨_, s₃, Evals.math (Evals.bin ex ey rfl), h₂.trans h₃, _, rfl, hf hu hw⟩

theorem SimE.floorDiv {p s x y a b r} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.floorDiv a b = ok r) :
    SimE p s (.math F64.floor (.bin .div x y)) r := by
  obtain ⟨hb, hv⟩ := floorDiv_val h
  exact sim_roundDiv hx hy fun hu hw => hv ▸ F64.floorDiv_isInt hu hw hb a.lo a.hi b.lo b.hi

theorem SimE.ceilDiv {p s x y a b r} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.ceilDiv a b = ok r) :
    SimE p s (.math F64.ceil (.bin .div x y)) r := by
  obtain ⟨hb, hv⟩ := ceilDiv_val h
  exact sim_roundDiv hx hy fun hu hw => hv ▸ F64.ceilDiv_isInt hu hw hb a.lo a.hi b.lo b.hi

theorem SimE.truncDiv {p s x y a b r} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.truncDiv a b = ok r) :
    SimE p s (.math F64.trunc (.bin .div x y)) r := by
  obtain ⟨hb, hv⟩ := truncDiv_val h
  exact sim_roundDiv hx hy fun hu hw => hv ▸ F64.truncDiv_isInt hu hw hb a.lo a.hi b.lo b.hi

theorem SimE.neg {p s e} {a r : Js.Num} (hx : SimE p s e a) (h : Js.neg a = ok r) : SimE p s (.neg e) r := by
  have hv : r.val = -a.val := by simp only [Js.neg, Js.mk] at h; split at h <;> simp_all; subst h; rfl
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, x, rfl, hi⟩ := hx s₁ h₁
  exact ⟨_, s₂, Evals.neg ev, h₂, _, rfl, hv ▸ F64.neg_isInt hi⟩

theorem SimE.badd {p s x y} {a b : Int} (hx : SimE p s x a) (hy : SimE p s y b) : SimE p s (.bin .add x y) (a + b) := by
  refine sim_bin hx hy ?_; rintro _ _ _ rfl rfl; exact ⟨_, rfl, rfl⟩
theorem SimE.bsub {p s x y} {a b : Int} (hx : SimE p s x a) (hy : SimE p s y b) : SimE p s (.bin .sub x y) (a - b) := by
  refine sim_bin hx hy ?_; rintro _ _ _ rfl rfl; exact ⟨_, rfl, rfl⟩
theorem SimE.bmul {p s x y} {a b : Int} (hx : SimE p s x a) (hy : SimE p s y b) : SimE p s (.bin .mul x y) (a * b) := by
  refine sim_bin hx hy ?_; rintro _ _ _ rfl rfl; exact ⟨_, rfl, rfl⟩
theorem SimE.bdiv {p s x y} {a b r : Int} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.bdiv a b = ok r) :
    SimE p s (.bin .div x y) r := by
  refine sim_bin hx hy ?_; rintro _ _ _ rfl rfl
  obtain ⟨hb, rfl⟩ := bdiv_val' h
  exact ⟨_, by simp [binary, hb], rfl⟩
theorem SimE.brem {p s x y} {a b r : Int} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.brem a b = ok r) :
    SimE p s (.bin .rem x y) r := by
  refine sim_bin hx hy ?_; rintro _ _ _ rfl rfl
  obtain ⟨hb, rfl⟩ := brem_val' h
  exact ⟨_, by simp [binary, hb], rfl⟩
theorem SimE.concat {p s x y} {a b : List Nat} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimE p s (.bin .add x y) (a ++ b) := by
  refine sim_bin hx hy ?_; rintro _ _ _ rfl rfl; exact ⟨_, rfl, rfl⟩

/-! Comparing -/

theorem SimC.lt {p s x y} {a b : Js.Num} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .lt x y) (a.val < b.val) :=
  sim_cmp hx hy (by rintro _ _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩; simp [binary, F64.lt_isInt hx hy])
theorem SimC.gt {p s x y} {a b : Js.Num} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .gt x y) (a.val > b.val) :=
  sim_cmp hx hy (by rintro _ _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩; simp [binary, F64.lt_isInt hy hx])
theorem SimC.le {p s x y} {a b : Js.Num} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .le x y) (a.val ≤ b.val) :=
  sim_cmp hx hy (by rintro _ _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩; simp [binary, F64.le_isInt hx hy])
theorem SimC.ge {p s x y} {a b : Js.Num} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .ge x y) (a.val ≥ b.val) :=
  sim_cmp hx hy (by rintro _ _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩; simp [binary, F64.le_isInt hy hx])
theorem SimC.eq {p s x y} {a b : Js.Num} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .eq x y) (a.val = b.val) :=
  sim_cmp hx hy (by rintro _ _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩; simp [binary, F64.eq_isInt hx hy])
theorem SimC.ne {p s x y} {a b : Js.Num} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .ne x y) (a.val ≠ b.val) :=
  sim_cmp hx hy (by rintro _ _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩; simp [binary, F64.eq_isInt hx hy])

theorem SimC.eq_str {p s x y} {a b : List Nat} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .eq x y) (a = b) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.ne_str {p s x y} {a b : List Nat} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .ne x y) (a ≠ b) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.eq_bool {p s x y} {a b : Bool} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .eq x y) (a = b) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.ne_bool {p s x y} {a b : Bool} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .ne x y) (a ≠ b) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.lt_big {p s x y} {a b : Int} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .lt x y) (a < b) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.gt_big {p s x y} {a b : Int} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .gt x y) (a > b) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.le_big {p s x y} {a b : Int} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .le x y) (a ≤ b) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.ge_big {p s x y} {a b : Int} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .ge x y) (a ≥ b) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.eq_big {p s x y} {a b : Int} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .eq x y) (a = b) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.ne_big {p s x y} {a b : Int} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .ne x y) (a ≠ b) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])

theorem strLt_same (a b : List Nat) : Core.strLt a b = Js.strLt a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [Core.strLt, Js.strLt, ih]
      by_cases hxy : x = y
      · subst hxy; simp
      · have : (x < y ∨ x = y ∧ Js.strLt xs ys = true) ↔ x < y := by simp [hxy]
        simp [hxy, this]
theorem SimB.lt_str {p s x y} {a b : List Nat} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .lt x y) (Js.strLt a b = true) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary, strLt_same])
theorem SimB.gt_str {p s x y} {a b : List Nat} (hx : SimE p s x a) (hy : SimE p s y b) : SimC p s (.bin .gt x y) (Js.strLt b a = true) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary, strLt_same])

/-! Truth -/

theorem SimB.bool {p s e} {a : Bool} (h : SimE p s e a) : SimB p s e (a = true) := by
  intro s₁ hx
  obtain ⟨v, s₂, he, hk, rfl⟩ := h s₁ hx
  exact ⟨_, s₂, he, hk, by simp [truthy]⟩
theorem SimB.str {p s e} {a : List Nat} (h : SimE p s e a) : SimB p s e (a ≠ []) := by
  intro s₁ hx
  obtain ⟨v, s₂, he, hk, rfl⟩ := h s₁ hx
  exact ⟨_, s₂, he, hk, by cases a <;> simp [truthy]⟩
theorem SimB.num {p s e} {a : Js.Num} (h : SimE p s e a) : SimB p s e (a.val ≠ 0) := by
  intro s₁ hx
  obtain ⟨v, s₂, he, hk, x, rfl, hi⟩ := h s₁ hx
  refine ⟨_, s₂, he, hk, ?_⟩
  rcases hi with rfl | ⟨h0, rfl⟩
  · generalize a.val = n
    by_cases hn : n = 0
    · subst hn; simp [truthy, F64.ofInt]
    · have : n.natAbs * F64.unit ≠ 0 := Nat.mul_ne_zero (by omega) (by have := F64.unit_pos; omega)
      simp only [truthy, F64.ofInt, hn, ne_eq, not_false_eq_true, iff_true]
      split <;> simp_all
  · simp [truthy, h0]
theorem SimB.big {p s e} {a : Int} (h : SimE p s e a) : SimB p s e (a ≠ 0) := by
  intro s₁ hx
  obtain ⟨v, s₂, he, hk, rfl⟩ := h s₁ hx
  exact ⟨_, s₂, he, hk, by simp [truthy]⟩
theorem nullish_not_truthy {v} (h : nullish v = true) : truthy v = false := by
  cases v <;> simp_all [nullish, truthy]
theorem SimB.none {p s e k α} {_ : TyRep α} {a : Opt k α} (h : SimE p s e a) (ha : a = Option.none) : SimB p s e False := by
  intro s₁ hx
  subst ha
  obtain ⟨v, s₂, he, hk, rv⟩ := h s₁ hx
  refine ⟨v, s₂, he, hk, ?_⟩
  simp [nullish_not_truthy (nothing_nullish rv)]

/-- Values that are always objects. -/
class IsObj (α : Type) [TyRep α] : Prop where
  ref {h : Heap} {a : α} {v : Val} : rep h a v → ∃ l, v = .ref l
instance {α} [TyRep α] : IsObj (List α) := ⟨fun ⟨l, _, h, _⟩ => ⟨l, h⟩⟩

theorem SimB.obj {p s e α} {_ : TyRep α} {a : α} (h : SimE p s e a) (hobj : IsObj α) : SimB p s e True := by
  intro s₁ hx
  obtain ⟨v, s₂, he, hk, rv⟩ := h s₁ hx
  obtain ⟨l, rfl⟩ := IsObj.ref rv
  exact ⟨_, s₂, he, hk, by simp [truthy]⟩
/-- Values that can't be falsy, whatever they hold. -/
class AlwaysTruthy (α : Type) [TyRep α] : Prop where
  ok {h : Heap} {a : α} {v : Val} : rep h a v → truthy v = true
instance {α} [TyRep α] [IsObj α] : AlwaysTruthy α := ⟨fun h => by obtain ⟨l, rfl⟩ := IsObj.ref h; rfl⟩
theorem SimB.always {p s e α} {_ : TyRep α} {a : α} (h : SimE p s e a) (ht : AlwaysTruthy α) : SimB p s e True := by
  intro s₁ hx
  obtain ⟨v, s₂, he, hk, rv⟩ := h s₁ hx
  exact ⟨_, s₂, he, hk, by simp [ht.ok rv]⟩
theorem SimB.iff {p s e P Q} (h : SimB p s e P) (hq : P ↔ Q) : SimB p s e Q := by
  intro s₁ hx
  obtain ⟨v, s₂, he, hk, ht⟩ := h s₁ hx
  exact ⟨v, s₂, he, hk, ht.trans hq⟩
theorem SimC.iff {p s e P Q} {_ : Decidable P} {_ : Decidable Q} (h : SimC p s e P) (hq : P ↔ Q) : SimC p s e Q := by
  intro s₁ hx
  obtain ⟨s₂, he, hk⟩ := h s₁ hx
  have : decide P = decide Q := by simp [hq]
  exact ⟨s₂, this ▸ he, hk⟩
theorem SimE.some_inv {p s e k α} {_ : TyRep α} {a : α} (h : SimE (α := Opt k α) p s e (Option.some a)) : SimE p s e a := h
theorem SimE.unwrap {p s e k α} {_ : TyRep α} {x : Opt k α} {a : α} (h : SimE p s e x) (hx : x = Option.some a) : SimE p s e a := by
  subst hx; exact h
theorem SimE.of_eq_some {p s e k α} {_ : TyRep α} {x : Opt k α} {a : α} (hx : x = Option.some a) (h : SimE p s e a) : SimE p s e x := by
  subst hx; exact h
theorem SimE.of_eq_none {p s e k α} {_ : TyRep α} {x : Opt k α} (h : SimE (α := Opt k α) p s e Option.none) (hx : x = Option.none) : SimE p s e x := by
  subst hx; exact h
/-- A value whose type allows one nullish form also fits a type that allows both. -/
theorem up_rep {k k' α} {_ : TyRep α} (hk : ∀ v, nothingOk k v → nothingOk k' v) {a : Option α} {h v}
    (r : optRep k h a v) : optRep k' h a v := by
  cases a with
  | none => exact hk v r
  | some x => exact r
theorem SimE.up {p s e k k' α} {_ : TyRep α} (hk : ∀ v, nothingOk k v → nothingOk k' v) {a : Option α}
    (h : SimE (α := Opt k α) p s e a) : SimE (α := Opt k' α) p s e a := by
  intro s₁ hx
  obtain ⟨v, s₂, ev, hk', rv⟩ := h s₁ hx
  exact ⟨v, s₂, ev, hk', up_rep hk rv⟩
theorem up_undef (v) (h : nothingOk .undef v) : nothingOk .both v := Or.inl h
theorem up_null (v) (h : nothingOk .null v) : nothingOk .both v := Or.inr h

theorem SimB.not {p s e P} (h : SimB p s e P) : SimB p s (.not e) (¬P) := by
  intro s₁ hx
  obtain ⟨v, s₂, he, hk, ht⟩ := h s₁ hx
  refine ⟨_, s₂, Evals.not he, hk, ?_⟩
  cases htv : truthy v
  · have : ¬P := fun hp => by simp [ht.mpr hp] at htv
    simp [truthy, this]
  · simp [truthy, ht.mp htv]
theorem SimC.not {p s e P} (h : SimB p s e P) [Decidable P] : SimC p s (.not e) (¬P) := by
  intro s₁ hx
  obtain ⟨v, s₂, he, hk, ht⟩ := h s₁ hx
  refine ⟨s₂, ?_, hk⟩
  have : (!truthy v) = decide (¬P) := by
    cases htv : truthy v
    · have : ¬P := fun hp => by simp [ht.mpr hp] at htv
      simp [this]
    · simp [ht.mp htv]
  rw [← this]; exact Evals.not he
theorem SimB.isNullish_none {p s e k α} {_ : TyRep α} {a : Opt k α} (h : SimE p s e a) (ha : a = Option.none) : SimC p s (.isNullish e) True := by
  intro s₁ hx
  subst ha
  obtain ⟨v, s₂, he, hk, rv⟩ := h s₁ hx
  refine ⟨s₂, ?_, hk⟩
  have : nullish v = decide True := by simpa using nothing_nullish rv
  rw [← this]; exact Evals.isNullish he

/-- A non-nullish value: everything a typed value can be except an absent option. -/
class NotNull (α : Type) [TyRep α] : Prop where
  ok {h : Heap} {a : α} {v : Val} : rep h a v → nullish v = false
instance : NotNull Js.Num := ⟨by rintro _ _ _ ⟨x, rfl, -⟩; rfl⟩
instance : NotNull Int := ⟨by rintro _ _ _ rfl; rfl⟩
instance : NotNull Bool := ⟨by rintro _ _ _ rfl; rfl⟩
instance : NotNull (List Nat) := ⟨by rintro _ _ _ rfl; rfl⟩
instance {α} [TyRep α] [IsObj α] : NotNull α := ⟨fun h => by obtain ⟨l, rfl⟩ := IsObj.ref h; rfl⟩
theorem SimB.isNullish_some {p s e α} {_ : TyRep α} {a : α} (h : SimE p s e a) (hn : NotNull α) : SimC p s (.isNullish e) False := by
  intro s₁ hx
  obtain ⟨v, s₂, he, hk, rv⟩ := h s₁ hx
  refine ⟨s₂, ?_, hk⟩
  have : nullish v = decide False := by rw [NotNull.ok rv]; rfl
  rw [← this]; exact Evals.isNullish he

theorem SimC.eq_undef_none {p s e α} {_ : TyRep α} {a : Opt .undef α} (h : SimE p s e a) (ha : a = Option.none) :
    SimC p s (.bin .eq e (.lit .undef)) True := by
  subst ha
  exact sim_cmp h (SimE.lit_undef (k := .undef) (α := α) rfl) (fun _ _ _ h1 h2 => by cases h1; cases h2; rfl)
theorem SimC.eq_null_none {p s e α} {_ : TyRep α} {a : Opt .null α} (h : SimE p s e a) (ha : a = Option.none) :
    SimC p s (.bin .eq e (.lit .null)) True := by
  subst ha
  exact sim_cmp h (SimE.lit_null (k := .null) (α := α) rfl) (fun _ _ _ h1 h2 => by cases h1; cases h2; rfl)
theorem SimC.eq_nothing_some {p s e w α} {_ : TyRep α} {a : α} (hw : nullish w = true) (h : SimE p s e a) (hn : NotNull α) :
    SimC p s (.bin .eq e (.lit w)) False := by
  intro s₁ hx
  obtain ⟨v, s₂, ev, hk, rv⟩ := h s₁ hx
  have hne : v ≠ w := fun he => by subst he; simp [NotNull.ok rv] at hw
  have hb : binary .eq v w = some (.bool (decide False)) := by
    cases v <;> cases w <;> simp_all [binary, nullish]
  exact ⟨s₂, Evals.bin ev (Evals.lit _ _ _) hb, hk⟩
theorem SimC.ne_nothing_some {p s e w α} {_ : TyRep α} {a : α} (hw : nullish w = true) (h : SimE p s e a) (hn : NotNull α) :
    SimC p s (.bin .ne e (.lit w)) True := by
  intro s₁ hx
  obtain ⟨v, s₂, ev, hk, rv⟩ := h s₁ hx
  have hne : v ≠ w := fun he => by subst he; simp [NotNull.ok rv] at hw
  have hb : binary .ne v w = some (.bool (decide True)) := by
    cases v <;> cases w <;> simp_all [binary, nullish]
  exact ⟨s₂, Evals.bin ev (Evals.lit _ _ _) hb, hk⟩
theorem SimC.ne_undef_none {p s e α} {_ : TyRep α} {a : Opt .undef α} (h : SimE p s e a) (ha : a = Option.none) :
    SimC p s (.bin .ne e (.lit .undef)) False := by
  subst ha
  exact sim_cmp h (SimE.lit_undef (k := .undef) (α := α) rfl) (fun _ _ _ h1 h2 => by cases h1; cases h2; rfl)
theorem SimC.ne_null_none {p s e α} {_ : TyRep α} {a : Opt .null α} (h : SimE p s e a) (ha : a = Option.none) :
    SimC p s (.bin .ne e (.lit .null)) False := by
  subst ha
  exact sim_cmp h (SimE.lit_null (k := .null) (α := α) rfl) (fun _ _ _ h1 h2 => by cases h1; cases h2; rfl)

/-- Values with one encoding each, none of them a number or nullish, so `===` is equality. -/
class Inj (α : Type) [TyRep α] : Prop where
  inj {h : Heap} {a b : α} {v w : Val} : rep h a v → rep h b w → (v = w ↔ a = b)
  notNum {h : Heap} {a : α} {v : Val} : rep h a v → ∀ x, v ≠ .num x
  notNull {h : Heap} {a : α} {v : Val} : rep h a v → nullish v = false
instance : Inj (List Nat) := ⟨by rintro _ _ _ _ _ rfl rfl; simp, by rintro _ _ _ rfl; simp, by rintro _ _ _ rfl; rfl⟩
instance : Inj Bool := ⟨by rintro _ _ _ _ _ rfl rfl; simp, by rintro _ _ _ rfl; simp, by rintro _ _ _ rfl; rfl⟩
instance : Inj Int := ⟨by rintro _ _ _ _ _ rfl rfl; simp, by rintro _ _ _ rfl; simp, by rintro _ _ _ rfl; rfl⟩

theorem binary_eq_of_not_num {v w : Val} (hv : ∀ x, v ≠ .num x) : binary .eq v w = some (.bool (decide (v = w))) := by
  cases v <;> cases w <;> first | rfl | (exact absurd rfl (hv _))
theorem SimC.eq_opt {p s x y k α} {_ : TyRep α} {a : Opt k α} {b : α}
    (hx : SimE p s x a) (hy : SimE p s y b) (hi : Inj α) : @SimC p s (.bin .eq x y) (a = Option.some b) (Classical.propDecidable _) := by
  intro s₁ h₁
  obtain ⟨v, s₂, ex, h₂, rv⟩ := hx s₁ h₁
  obtain ⟨w, s₃, ey, h₃, rw⟩ := hy s₂ (h₁.trans h₂)
  refine ⟨s₃, Evals.bin ex ey ?_, h₂.trans h₃⟩
  have hv' := mono h₃.2 rv
  generalize s₃.heap = h at hv' rw
  revert hv'
  refine Option.casesOn (motive := fun o => ∀ (d : Decidable (o = Option.some b)), optRep k h o v → binary .eq v w = some (.bool (@decide _ d))) a ?_ ?_ _
  · intro d hr
    have hn := nothing_nullish hr
    have hw := Inj.notNull rw
    have hne : v ≠ w := fun he => by subst he; simp [hn] at hw
    have hnn : ∀ x, v ≠ .num x := fun x he => by subst he; simp [nullish] at hn
    rw [binary_eq_of_not_num hnn]
    simp [hne]
  · intro c d hr
    have hr' : rep h c v := hr
    rw [binary_eq_of_not_num (Inj.notNum hr')]
    simp [Inj.inj hr' rw]

/-- `eq_opt`, for whichever way the view decides the equality. -/
theorem SimC.eq_some {p s x y k α} {_ : TyRep α} {a : Opt k α} {b : α} {d : Decidable (a = Option.some b)}
    (hx : SimE p s x a) (hy : SimE p s y b) (hi : Inj α) : @SimC p s (.bin .eq x y) (a = Option.some b) d := by
  have h := SimC.eq_opt hx hy hi
  rwa [show (Classical.propDecidable (a = Option.some b)) = d from Subsingleton.elim _ _] at h
/-- Two optional values of one type: both missing means the same nullish value,
because the type allows only one. -/
theorem SimC.eq_opts {p s x y k α} {_ : TyRep α} {a b : Opt k α} {d : Decidable (a = b)}
    (hx : SimE p s x a) (hy : SimE p s y b) (hi : Inj α) (hk : k ≠ .both) : @SimC p s (.bin .eq x y) (a = b) d := by
  intro s₁ h₁
  obtain ⟨v, s₂, ex, h₂, rv⟩ := hx s₁ h₁
  obtain ⟨w, s₃, ey, h₃, rw⟩ := hy s₂ (h₁.trans h₂)
  refine ⟨s₃, Evals.bin ex ey ?_, h₂.trans h₃⟩
  have hv' := mono h₃.2 rv
  generalize s₃.heap = h at hv' rw
  have nn : ∀ {u}, nothingOk k u → ∀ x, u ≠ .num x := by
    intro u hu x he
    subst he
    cases k <;> simp_all [nothingOk]
  have hnum : ∀ x, v ≠ .num x := by
    revert hv'
    exact Option.casesOn (motive := fun o : Option α => optRep k h o v → ∀ x, v ≠ .num x) a (fun r => nn r) (fun c r => Inj.notNum (show rep h c v from r))
  rw [binary_eq_of_not_num hnum]
  have key : v = w ↔ a = b := by
    revert hv' rw
    refine Option.casesOn (motive := fun o : Option α => optRep k h o v → optRep k h b w → (v = w ↔ o = b)) a ?_ ?_
    · refine Option.casesOn (motive := fun o : Option α => optRep k h Option.none v → optRep k h o w → (v = w ↔ Option.none = o)) b ?_ ?_
      · intro r1 r2
        have : v = w := by cases k <;> simp_all [optRep, nothingOk]
        simp [this]
      · intro c r1 r2
        have hn := nothing_nullish r1
        have hw := Inj.notNull (show rep h c w from r2)
        have : v ≠ w := fun he => by subst he; simp [hn] at hw
        simp [this]
    · intro c
      refine Option.casesOn (motive := fun o : Option α => optRep k h (Option.some c) v → optRep k h o w → (v = w ↔ Option.some c = o)) b ?_ ?_
      · intro r1 r2
        have hn := nothing_nullish r2
        have hw := Inj.notNull (show rep h c v from r1)
        have : v ≠ w := fun he => by subst he; simp [hn] at hw
        simp [this]
      · intro e r1 r2
        simp [Inj.inj (show rep h c v from r1) (show rep h e w from r2)]
  have : decide (v = w) = @decide (a = b) d := by simp [key]
  rw [this]
/-! Tests nothing has stated yet. Written at `Option α`, not `Opt k α`, because `simp` then sees
`some a = some b` and the facts on the path can refute it. -/
theorem SimC.eq_opt' {p s x y k α} {_ : TyRep α} {a : Opt k α} {b : α} (hx : SimE p s x a) (hy : SimE p s y b) (hi : Inj α) :
    @SimC p s (.bin .eq x y) (@Eq (Option α) a (Option.some b)) (Classical.propDecidable _) := SimC.eq_opt hx hy hi
theorem SimC.eq_opts' {p s x y k α} {_ : TyRep α} {a b : Opt k α} (hx : SimE p s x a) (hy : SimE p s y b) (hi : Inj α) (hk : k ≠ .both) :
    @SimC p s (.bin .eq x y) (@Eq (Option α) a b) (Classical.propDecidable _) := SimC.eq_opts hx hy hi hk
/-- `!==` as a test. -/
theorem SimB.ne_opt {p s x y k α} {_ : TyRep α} {a : Opt k α} {b : α}
    (hx : SimE p s x a) (hy : SimE p s y b) (hi : Inj α) : SimB p s (.bin .ne x y) (¬@Eq (Option α) a (Option.some b)) :=
  have : Decidable (@Eq (Option α) a (Option.some b)) := Classical.propDecidable _
  SimB.of_c (@SimC.ne_of_eq _ _ _ _ _ this (SimC.eq_some (d := this) hx hy hi))
theorem SimB.ne_opts {p s x y k α} {_ : TyRep α} {a b : Opt k α}
    (hx : SimE p s x a) (hy : SimE p s y b) (hi : Inj α) (hk : k ≠ .both) : SimB p s (.bin .ne x y) (¬@Eq (Option α) a b) :=
  have : Decidable (@Eq (Option α) a b) := Classical.propDecidable _
  SimB.of_c (@SimC.ne_of_eq _ _ _ _ _ this (SimC.eq_opts (d := this) hx hy hi hk))

theorem opt_cases {k α} {_ : TyRep α} {p s e} {Q : Opt k α → Prop} (a : Opt k α) (h : SimE (α := Opt k α) p s e a)
    (hn : SimE (α := Opt k α) p s e Option.none → Q Option.none) (hs : ∀ x, SimE (α := Opt k α) p s e (Option.some x) → Q (Option.some x)) : Q a := by
  revert h
  exact Option.casesOn (motive := fun o : Option α => SimE (α := Opt k α) p s e o → Q o) a hn hs

/-! Truth of a possibly missing value, and tests for a missing one. -/
@[simp] theorem truthyStr_some {s : List Nat} : Js.truthyStr (some s) = true ↔ s ≠ [] := by cases s <;> simp [Js.truthyStr]
@[simp] theorem truthyNum_some {n : Js.Num} : Js.truthyNum (some n) = true ↔ n.val ≠ 0 := by simp [Js.truthyNum]
@[simp] theorem truthyBool_some {b : Bool} : Js.truthyBool (some b) = true ↔ b = true := by simp [Js.truthyBool]
@[simp] theorem truthyBig_some {n : Int} : Js.truthyBig (some n) = true ↔ n ≠ 0 := by simp [Js.truthyBig]
@[simp] theorem truthyStr_none : Js.truthyStr none = false := rfl
@[simp] theorem truthyNum_none : Js.truthyNum none = false := rfl
@[simp] theorem truthyBool_none : Js.truthyBool none = false := rfl
@[simp] theorem truthyBig_none : Js.truthyBig none = false := rfl
theorem SimB.opt_str {p s e k} {a : Opt k (List Nat)} (h : SimE p s e a) : SimB p s e (Js.truthyStr a = true) :=
  opt_cases (Q := fun o => SimB p s e (Js.truthyStr o = true)) a h
    (fun h => (SimB.none h rfl).iff (by simp [Js.truthyStr]))
    (fun _ h => (SimB.str (SimE.some_inv h)).iff (by simp [Js.truthyStr]))
theorem SimB.opt_num {p s e k} {a : Opt k Js.Num} (h : SimE p s e a) : SimB p s e (Js.truthyNum a = true) :=
  opt_cases (Q := fun o => SimB p s e (Js.truthyNum o = true)) a h
    (fun h => (SimB.none h rfl).iff (by simp [Js.truthyNum]))
    (fun _ h => (SimB.num (SimE.some_inv h)).iff (by simp [Js.truthyNum]))
theorem SimB.opt_bool {p s e k} {a : Opt k Bool} (h : SimE p s e a) : SimB p s e (Js.truthyBool a = true) :=
  opt_cases (Q := fun o => SimB p s e (Js.truthyBool o = true)) a h
    (fun h => (SimB.none h rfl).iff (by simp [Js.truthyBool]))
    (fun _ h => (SimB.bool (SimE.some_inv h)).iff (by simp [Js.truthyBool]))
theorem SimB.opt_big {p s e k} {a : Opt k Int} (h : SimE p s e a) : SimB p s e (Js.truthyBig a = true) :=
  opt_cases (Q := fun o => SimB p s e (Js.truthyBig o = true)) a h
    (fun h => (SimB.none h rfl).iff (by simp [Js.truthyBig]))
    (fun _ h => (SimB.big (SimE.some_inv h)).iff (by simp [Js.truthyBig]))
theorem SimB.opt_some {p s e k α} {_ : TyRep α} {a : Opt k α} (h : SimE p s e a) (ht : AlwaysTruthy α) :
    SimB p s e (Option.isSome (α := α) a = true) :=
  opt_cases (Q := fun o => SimB p s e (Option.isSome (α := α) o = true)) a h
    (fun h => (SimB.none h rfl).iff (by simp))
    (fun _ h => (SimB.always (SimE.some_inv h) ht).iff (by simp))
theorem SimC.isNullish_opt {p s e k α} {_ : TyRep α} {a : Opt k α} (h : SimE p s e a) (hn : NotNull α) :
    SimC p s (.isNullish e) (Option.isNone (α := α) a = true) :=
  opt_cases (Q := fun o => SimC p s (.isNullish e) (Option.isNone (α := α) o = true)) a h
    (fun h => (SimB.isNullish_none h rfl).iff (by simp))
    (fun _ h => (SimB.isNullish_some (SimE.some_inv h) hn).iff (by simp))
theorem SimC.eq_undef {p s e α} {_ : TyRep α} {a : Opt .undef α} (h : SimE p s e a) (hn : NotNull α) :
    SimC p s (.bin .eq e (.lit .undef)) (Option.isNone (α := α) a = true) :=
  opt_cases (Q := fun o => SimC p s (.bin .eq e (.lit .undef)) (Option.isNone (α := α) o = true)) a h
    (fun h => (SimC.eq_undef_none h rfl).iff (by simp))
    (fun _ h => (SimC.eq_nothing_some rfl (SimE.some_inv h) hn).iff (by simp))
theorem SimC.eq_null {p s e α} {_ : TyRep α} {a : Opt .null α} (h : SimE p s e a) (hn : NotNull α) :
    SimC p s (.bin .eq e (.lit .null)) (Option.isNone (α := α) a = true) :=
  opt_cases (Q := fun o => SimC p s (.bin .eq e (.lit .null)) (Option.isNone (α := α) o = true)) a h
    (fun h => (SimC.eq_null_none h rfl).iff (by simp))
    (fun _ h => (SimC.eq_nothing_some rfl (SimE.some_inv h) hn).iff (by simp))
theorem SimC.ne_undef {p s e α} {_ : TyRep α} {a : Opt .undef α} (h : SimE p s e a) (hn : NotNull α) :
    SimC p s (.bin .ne e (.lit .undef)) (¬Option.isNone (α := α) a = true) :=
  opt_cases (Q := fun o => SimC p s (.bin .ne e (.lit .undef)) (¬Option.isNone (α := α) o = true)) a h
    (fun h => (SimC.ne_undef_none h rfl).iff (by simp))
    (fun _ h => (SimC.ne_nothing_some rfl (SimE.some_inv h) hn).iff (by simp))
theorem SimC.ne_null {p s e α} {_ : TyRep α} {a : Opt .null α} (h : SimE p s e a) (hn : NotNull α) :
    SimC p s (.bin .ne e (.lit .null)) (¬Option.isNone (α := α) a = true) :=
  opt_cases (Q := fun o => SimC p s (.bin .ne e (.lit .null)) (¬Option.isNone (α := α) o = true)) a h
    (fun h => (SimC.ne_null_none h rfl).iff (by simp))
    (fun _ h => (SimC.ne_nothing_some rfl (SimE.some_inv h) hn).iff (by simp))

/-- `c` is known, so only one side runs. -/
theorem SimE.cond_t {p s c a b P α} {_ : TyRep α} {x : α} (hc : SimB p s c P) (hp : P) (ha : SimE p s a x) :
    SimE p s (.cond c a b) x := by
  intro s₁ h₁
  obtain ⟨v, s₂, ec, h₂, ht⟩ := hc s₁ h₁
  obtain ⟨w, s₃, ea, h₃, rw⟩ := ha s₂ (h₁.trans h₂)
  exact ⟨w, s₃, Evals.cond_true ec (ht.mpr hp) ea, h₂.trans h₃, rw⟩
theorem SimE.cond_f {p s c a b P α} {_ : TyRep α} {x : α} (hc : SimB p s c P) (hp : ¬P) (hb : SimE p s b x) :
    SimE p s (.cond c a b) x := by
  intro s₁ h₁
  obtain ⟨v, s₂, ec, h₂, ht⟩ := hc s₁ h₁
  obtain ⟨w, s₃, eb, h₃, rw⟩ := hb s₂ (h₁.trans h₂)
  have : truthy v = false := by cases h : truthy v <;> simp_all
  exact ⟨w, s₃, Evals.cond_false ec this eb, h₂.trans h₃, rw⟩
theorem SimE.or_t {p s a b P} {α} {_ : TyRep α} {x : α} (ha : SimE p s a x) (hb : SimB p s a P) (hp : P)
    (hu : ∀ s₁ s₂ s₃ v w, Evals p s₁ a v s₂ → Evals p s₁ a w s₃ → v = w ∧ s₂ = s₃) : SimE p s (.or a b) x := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, rv⟩ := ha s₁ h₁
  obtain ⟨w, s₃, e', h₃, ht⟩ := hb s₁ h₁
  obtain ⟨rfl, rfl⟩ := hu _ _ _ _ _ e e'
  exact ⟨v, s₂, Evals.or_true e (ht.mpr hp), h₂, rv⟩
theorem Evals.unique {p s e v w s₂ s₃} (a : Evals p s e v s₂) (b : Evals p s e w s₃) : v = w ∧ s₂ = s₃ := by
  obtain ⟨F, hF⟩ := a
  obtain ⟨G, hG⟩ := b
  have := (hF (F + G) (by omega)).symm.trans (hG (F + G) (by omega))
  cases this
  exact ⟨rfl, rfl⟩
theorem SimB.and_f {p s a b P} (ha : SimB p s a P) (hp : ¬P) : SimB p s (.and a b) False := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, ht⟩ := ha s₁ h₁
  have : truthy v = false := by cases h : truthy v <;> simp_all
  exact ⟨v, s₂, Evals.and_false e this, h₂, by simp [this]⟩
theorem SimB.and_t {p s a b P Q} (ha : SimB p s a P) (hp : P) (hb : SimB p s b Q) : SimB p s (.and a b) Q := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, ht⟩ := ha s₁ h₁
  obtain ⟨w, s₃, e', h₃, ht'⟩ := hb s₂ (h₁.trans h₂)
  exact ⟨w, s₃, Evals.and_true e (ht.mpr hp) e', h₂.trans h₃, ht'⟩
theorem SimB.or_t {p s a b P} (ha : SimB p s a P) (hp : P) : SimB p s (.or a b) True := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, ht⟩ := ha s₁ h₁
  exact ⟨v, s₂, Evals.or_true e (ht.mpr hp), h₂, by simp [ht.mpr hp]⟩
theorem SimB.or_f {p s a b P Q} (ha : SimB p s a P) (hp : ¬P) (hb : SimB p s b Q) : SimB p s (.or a b) Q := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, ht⟩ := ha s₁ h₁
  obtain ⟨w, s₃, e', h₃, ht'⟩ := hb s₂ (h₁.trans h₂)
  have : truthy v = false := by cases h : truthy v <;> simp_all
  exact ⟨w, s₃, Evals.or_false e this e', h₂.trans h₃, ht'⟩

theorem SimB.and_both {p s a b P Q} (ha : SimB p s a P) (hb : SimB p s b Q) : SimB p s (.and a b) (P ∧ Q) := by
  by_cases hp : P
  · exact (SimB.and_t ha hp hb).iff (by simp [hp])
  · exact (SimB.and_f ha hp).iff (by simp [hp])
theorem SimB.or_both {p s a b P Q} (ha : SimB p s a P) (hb : SimB p s b Q) : SimB p s (.or a b) (P ∨ Q) := by
  by_cases hp : P
  · exact (SimB.or_t ha hp).iff (by simp [hp])
  · exact (SimB.or_f ha hp hb).iff (by simp [hp])
theorem SimC.of_bool {p s e} {a : Bool} (h : SimE p s e a) : SimC p s e (a = true) := by
  intro s₁ hx
  obtain ⟨v, s₂, he, hk, rfl⟩ := h s₁ hx
  exact ⟨s₂, by simpa using he, hk⟩
theorem SimC.and {p s a b P Q} {_ : Decidable P} {_ : Decidable Q} (ha : SimC p s a P) (hb : SimC p s b Q) :
    SimC p s (.and a b) (P ∧ Q) := by
  intro s₁ h₁
  obtain ⟨s₂, e, h₂⟩ := ha s₁ h₁
  by_cases hp : P
  · obtain ⟨s₃, e', h₃⟩ := hb s₂ (h₁.trans h₂)
    refine ⟨s₃, ?_, h₂.trans h₃⟩
    have := Evals.and_true (a := a) e (by simp [truthy, hp]) e'
    simpa [hp] using this
  · refine ⟨s₂, ?_, h₂⟩
    have := Evals.and_false (b := b) e (by simp [truthy, hp])
    simpa [hp] using this
theorem SimC.or {p s a b P Q} {_ : Decidable P} {_ : Decidable Q} (ha : SimC p s a P) (hb : SimC p s b Q) :
    SimC p s (.or a b) (P ∨ Q) := by
  intro s₁ h₁
  obtain ⟨s₂, e, h₂⟩ := ha s₁ h₁
  by_cases hp : P
  · refine ⟨s₂, ?_, h₂⟩
    have := Evals.or_true (b := b) e (by simp [truthy, hp])
    simpa [hp] using this
  · obtain ⟨s₃, e', h₃⟩ := hb s₂ (h₁.trans h₂)
    refine ⟨s₃, ?_, h₂.trans h₃⟩
    have := Evals.or_false (a := a) e (by simp [truthy, hp]) e'
    simpa [hp] using this
theorem SimE.cond_ite {p s c a b P α} {_ : TyRep α} {_ : Decidable P} {x y : α} (hc : SimB p s c P) (ha : SimE p s a x) (hb : SimE p s b y) :
    SimE p s (.cond c a b) (if P then x else y) := by
  by_cases hp : P
  · simpa [hp] using SimE.cond_t hc hp ha
  · simpa [hp] using SimE.cond_f hc hp hb

/-- `a || b` and `a && b` as values, with the left side's truth known. -/
theorem SimE.or_true {p s a b P α} {_ : TyRep α} {x : α} (ha : SimE p s a x) (hb : SimB p s a P) (hp : P) : SimE p s (.or a b) x :=
  SimE.or_t ha hb hp fun _ _ _ _ _ a b => Evals.unique a b
theorem SimE.or_false {p s a b P α} {_ : TyRep α} {x : α} (ha : SimB p s a P) (hp : ¬P) (hb : SimE p s b x) : SimE p s (.or a b) x := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, ht⟩ := ha s₁ h₁
  obtain ⟨w, s₃, e', h₃, rw⟩ := hb s₂ (h₁.trans h₂)
  have : truthy v = false := by cases h : truthy v <;> simp_all
  exact ⟨w, s₃, Evals.or_false e this e', h₂.trans h₃, rw⟩
theorem SimE.and_true {p s a b P α} {_ : TyRep α} {x : α} (ha : SimB p s a P) (hp : P) (hb : SimE p s b x) : SimE p s (.and a b) x := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, ht⟩ := ha s₁ h₁
  obtain ⟨w, s₃, e', h₃, rw⟩ := hb s₂ (h₁.trans h₂)
  exact ⟨w, s₃, Evals.and_true e (ht.mpr hp) e', h₂.trans h₃, rw⟩
theorem SimE.and_false {p s a b P α} {_ : TyRep α} {x : α} (ha : SimE p s a x) (hb : SimB p s a P) (hp : ¬P) : SimE p s (.and a b) x := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, rv⟩ := ha s₁ h₁
  obtain ⟨w, s₃, e', h₃, ht⟩ := hb s₁ h₁
  obtain ⟨rfl, rfl⟩ := Evals.unique e e'
  have : truthy v = false := by cases h : truthy v <;> simp_all
  exact ⟨v, s₂, Evals.and_false e this, h₂, rv⟩

/-! `a && b` and `a || b` once the view has split on the left side. The path's fact comes
first, so the left test is stated before it is checked. -/
theorem SimE.and_false_c {p s a b P} {_ : Decidable P} (hp : ¬P) (h : SimC p s a P) :
    SimE p s (.and a b) (decide (false = true)) := by
  have e : decide (false = true) = decide P := by simp [hp]
  rw [e]
  exact SimE.and_false (SimE.of_c h) (SimB.of_c h) hp
theorem SimE.and_true_c {p s a b P Q} {_ : Decidable P} {_ : Decidable Q} (hp : P) (h : SimC p s a P) (hb : SimC p s b Q) :
    SimE p s (.and a b) (decide (decide Q = true)) := by
  have e : decide (decide Q = true) = decide Q := by simp
  rw [e]
  exact SimE.and_true (SimB.of_c h) hp (SimE.of_c hb)
theorem SimE.or_true_c {p s a b P} {_ : Decidable P} (hp : P) (h : SimC p s a P) :
    SimE p s (.or a b) (decide (true = true)) := by
  have e : decide (true = true) = decide P := by simp [hp]
  rw [e]
  exact SimE.or_true (SimE.of_c h) (SimB.of_c h) hp
theorem SimE.or_false_c {p s a b P Q} {_ : Decidable P} {_ : Decidable Q} (hp : ¬P) (h : SimC p s a P) (hb : SimC p s b Q) :
    SimE p s (.or a b) (decide (decide Q = true)) := by
  have e : decide (decide Q = true) = decide Q := by simp
  rw [e]
  exact SimE.or_false (SimB.of_c h) hp (SimE.of_c hb)
theorem SimE.coalesce_some {p s a b α} {_ : TyRep α} {x : α} (ha : SimE p s a x) (hn : NotNull α) : SimE p s (.coalesce a b) x := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, rv⟩ := ha s₁ h₁
  obtain ⟨F, hF⟩ := e
  refine ⟨v, s₂, ⟨F + 1, fun f hf => ?_⟩, h₂, rv⟩
  obtain ⟨g, rfl, hg⟩ := succ_of_le hf
  simp [eval, hF g hg, NotNull.ok rv]
theorem SimE.coalesce_none {p s a b k α β} {_ : TyRep α} {_ : TyRep β} {o : Opt k α} {y : β} (ha : SimE p s a o) (ho : o = Option.none)
    (hb : SimE p s b y) : SimE p s (.coalesce a b) y := by
  subst ho
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, rv⟩ := ha s₁ h₁
  obtain ⟨w, s₃, e', h₃, rw⟩ := hb s₂ (h₁.trans h₂)
  obtain ⟨F, hF⟩ := e
  obtain ⟨G, hG⟩ := e'
  refine ⟨w, s₃, ⟨F + G + 1, fun f hf => ?_⟩, h₂.trans h₃, rw⟩
  obtain ⟨g, rfl, hg⟩ := succ_of_le hf
  have hn : nullish v = true := nothing_nullish rv
  simp [eval, hF g (by omega), hn, hG g (by omega)]

/-! Fields, arrays and built-ins -/

theorem sim_field {p s o k α β} {_ : TyRep α} {_ : TyRep β} {a : α} {b : β} (hx : SimE p s o a)
    (hf : ∀ h v, rep h a v → ∃ r, readField h v k = some r ∧ rep h b r) : SimE p s (.field o k) b := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, rv⟩ := hx s₁ h₁
  obtain ⟨r, hr, rb⟩ := hf _ v rv
  exact ⟨r, s₂, Evals.field e hr, h₂, rb⟩
theorem sim_optField {p s o k α β} {_ : TyRep α} {_ : TyRep β} [NotNull α] {a : α} {b : β} (hx : SimE p s o a)
    (hf : ∀ h v, rep h a v → ∃ r, readField h v k = some r ∧ rep h b r) : SimE p s (.optField o k) b := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, rv⟩ := hx s₁ h₁
  obtain ⟨r, hr, rb⟩ := hf _ v rv
  obtain ⟨F, hF⟩ := e
  refine ⟨r, s₂, ⟨F + 1, fun f hf => ?_⟩, h₂, rb⟩
  obtain ⟨g, rfl, hg⟩ := succ_of_le hf
  simp [eval, hF g hg, NotNull.ok rv, hr]
theorem SimE.optField_none {p s o f k k' α β} {_ : TyRep α} {_ : TyRep β} {a : Opt k α} (hx : SimE p s o a) (ha : a = Option.none)
    (hk : nothingOk k' .undef) : SimE (α := Opt k' β) p s (.optField o f) Option.none := by
  subst ha
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, rv⟩ := hx s₁ h₁
  obtain ⟨F, hF⟩ := e
  refine ⟨.undef, s₂, ⟨F + 1, fun f hf => ?_⟩, h₂, hk⟩
  obtain ⟨g, rfl, hg⟩ := succ_of_le hf
  have hn : nullish v = true := nothing_nullish rv
  simp [eval, hF g hg, hn]

/-- `x?.f` where `x` is itself an option and `f` is optional: `bind`. A missing `x`
evaluates to `undefined`; a present one reads the field as usual. The `some`-case is a
premise so `apply` never has to guess the field projection. -/
theorem SimE.optField_bind {p s o f k' α β} {_ : TyRep α} {_ : TyRep β} {a : Option α} {b : α → Option β}
    (hx : SimE (α := Option α) p s o a) (hs : ∀ x : α, a = Option.some x → SimE (α := Opt k' β) p s (.optField o f) (b x)) :
    SimE (α := Opt .both β) p s (.optField o f) (Option.bind a b) := by
  cases a with
  | none => exact SimE.optField_none (k := .both) hx rfl (Or.inl rfl)
  | some x => exact SimE.up (fun v hv => by cases k' <;> simp_all [nothingOk]) (hs x rfl)

/-- `x?.f` where `x` is an option and `f` is not: `map`. -/
theorem SimE.optField_map {p s o f α β} {_ : TyRep α} {_ : TyRep β} {a : Option α} {b : α → β}
    (hx : SimE (α := Option α) p s o a) (hs : ∀ x : α, a = Option.some x → SimE (α := β) p s (.optField o f) (b x)) :
    SimE (α := Opt .both β) p s (.optField o f) (Option.map b a) := by
  cases a with
  | none => exact SimE.optField_none (k := .both) hx rfl (Or.inl rfl)
  | some x => exact SimE.some (hs x rfl)

/-- `unwrap` for a bare `Option` receiver: `apply` must not leave the `Nothing`
kind variable unassigned, which happens when the option value is found by
unification rather than given. `Option α` encodes as `Opt .both`. -/
theorem SimE.unwrap' {p s e α} {_ : TyRep α} {x : Option α} {a : α}
    (h : SimE (α := Option α) p s e x) (hx : x = Option.some a) : SimE p s e a :=
  SimE.unwrap h hx

theorem SimE.len_str {p s e} {a : List Nat} {r : Js.Num} (hx : SimE p s e a) (h : Js.len a = ok r) :
    SimE p s (.length e) r := by
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, rfl⟩ := hx s₁ h₁
  obtain ⟨F, hF⟩ := ev
  have hl : (a.length : Int) = r.val := (len_val h).symm
  refine ⟨.num (F64.ofInt a.length), s₂, ⟨F + 1, fun f hf => ?_⟩, h₂, _, rfl, Or.inl (by rw [hl])⟩
  obtain ⟨g, rfl, hg⟩ := succ_of_le hf
  simp [eval, hF g hg]
theorem SimE.len_lit {p s c} (a : Js.Num) (h : a.val = (c : List Nat).length) : SimE p s (.length (.lit (.str c))) a := by
  intro s₁ _
  refine ⟨.num (F64.ofInt c.length), s₁, ⟨1 + 1, fun f hf => ?_⟩, Ext.refl _, _, rfl, Or.inl (by rw [h])⟩
  obtain ⟨g, rfl, hg⟩ := succ_of_le hf
  obtain ⟨g', rfl, -⟩ := succ_of_le hg
  simp [eval]
theorem SimE.len_arr {p s e α} {_ : TyRep α} {a : List α} {r : Js.Num} (hx : SimE p s e a) (h : Js.len a = ok r) :
    SimE p s (.length e) r := by
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, l, vs, rfl, hl, hf⟩ := hx s₁ h₁
  have hlen := hf.length_eq
  refine ⟨_, s₂, Evals.length ev hl, h₂, _, rfl, Or.inl ?_⟩
  rw [len_val h, hlen]

theorem Forall₂_get {α} {R : α → Val → Prop} {xs : List α} {vs : List Val} (hf : List.Forall₂ R xs vs) (i : Nat) (hi : i < xs.length) :
    ∃ a v, xs[i]? = some a ∧ vs[i]? = some v ∧ R a v := by
  induction hf generalizing i with
  | nil => simp at hi
  | cons hab _ ih =>
    cases i with
    | zero => exact ⟨_, _, rfl, rfl, hab⟩
    | succ n => exact ih n (by simpa using hi)

theorem F64.index_isInt {x : F64} {a : Int} (h : Core.F64.IsInt x a) (ha : 0 ≤ a) : x.index = some a.toNat := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact F64.index_ofInt_nonneg ha
  · rfl

theorem F64.index_ofInt_neg {a : Int} (h : a < 0) : (F64.ofInt a).index = Option.none := by
  have hu := F64.unit_pos
  have : a.natAbs * F64.unit ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  simp [F64.ofInt, F64.index, h, this]

theorem SimE.at_ {p s o i α} {_ : TyRep α} {a : List α} {b : Js.Num} (ho : SimE p s o a) (hi : SimE p s i b) :
    SimE (α := Opt .undef α) p s (.index o i) (Js.at_ a b) := by
  intro s₁ h₁
  obtain ⟨v, s₂, eo, h₂, l, vs, rfl, hl, hf⟩ := ho s₁ h₁
  obtain ⟨n, s₃, ei, h₃, x, rfl, hx⟩ := hi s₂ (h₁.trans h₂)
  have hl' := lookup_mono h₃.2 hl
  have hf' := hf.imp fun _ _ hr => mono h₃.2 hr
  refine ⟨_, s₃, Evals.index eo ei rfl hl', h₂.trans h₃, ?_⟩
  by_cases hb : b.val < 0
  · have : x.index = none := by
      rcases hx with rfl | ⟨h0, rfl⟩
      · exact F64.index_ofInt_neg hb
      · omega
    simp only [Js.at_, hb, ite_true, this]
    exact rfl
  · have hn := F64.index_isInt hx (by omega)
    simp only [Js.at_, hb, ite_false, hn, Option.bind_some]
    by_cases hlt : b.val.toNat < a.length
    · obtain ⟨c, w, h1, h2, h3⟩ := Forall₂_get hf' _ hlt
      simp only [h1, h2, Option.getD_some]
      exact h3
    · have h1 : a[b.val.toNat]? = none := by simp; omega
      have h2 : vs[b.val.toNat]? = none := by simp; rw [← hf'.length_eq]; omega
      simp only [h1, h2, Option.getD_none]
      exact rfl

/-- `xs[i]` on an array whose elements may be `null`: past the end it is `undefined`, and the typed
function keeps one missing value for both. -/
theorem SimE.at_join {p s o i α} {_ : TyRep α} {a : List (Option α)} {b : Js.Num}
    (ho : SimE p s o a) (hi : SimE p s i b) : SimE (α := Option α) p s (.index o i) (Js.at_ a b).join := by
  intro s₁ h₁
  obtain ⟨v, s₂, eo, h₂, l, vs, rfl, hl, hf⟩ := ho s₁ h₁
  obtain ⟨n, s₃, ei, h₃, x, rfl, hx⟩ := hi s₂ (h₁.trans h₂)
  have hl' := lookup_mono h₃.2 hl
  have hf' := hf.imp fun _ _ hr => mono h₃.2 hr
  refine ⟨_, s₃, Evals.index eo ei rfl hl', h₂.trans h₃, ?_⟩
  by_cases hb : b.val < 0
  · have : x.index = none := by
      rcases hx with rfl | ⟨h0, rfl⟩
      · exact F64.index_ofInt_neg hb
      · omega
    simp only [Js.at_, hb, ite_true, this, Option.join_none, Option.getD_none]
    exact Or.inl rfl
  · have hn := F64.index_isInt hx (by omega)
    simp only [Js.at_, hb, ite_false, hn, Option.bind_some]
    by_cases hlt : b.val.toNat < a.length
    · obtain ⟨c, w, h1, h2, h3⟩ := Forall₂_get hf' _ hlt
      simp only [h1, h2, Option.getD_some, Option.join_some]
      cases c with
      | none => exact h3
      | some y => exact h3
    · have h1 : a[b.val.toNat]? = none := by simp; omega
      have h2 : vs[b.val.toNat]? = none := by simp; rw [← hf'.length_eq]; omega
      simp only [h1, h2, Option.join_none, Option.getD_none]
      exact Or.inl rfl

theorem asNum_isInt {x : F64} {a : Js.Num} (h : Core.F64.IsInt x a.val) : asNum (.num x) = some a := by
  have key : ∀ (s : Bool) (n : Nat) (i : Int), F64.signed s n = i → (∀ hl hh, (⟨i, hl, hh⟩ : Js.Num) = a) →
      -9007199254740991 ≤ i → i ≤ 9007199254740991 → asNum (.num (.fin s (n * F64.unit))) = some a := by
    intro s n i hi he hl hh
    have hu := F64.unit_pos
    have h1 : n * F64.unit % F64.unit = 0 := Nat.mul_mod_left _ _
    have h2 : n * F64.unit / F64.unit = n := Nat.mul_div_cancel _ hu
    simp only [asNum, h1, h2, ite_true, hi]
    rw [dif_pos ⟨hl, hh⟩, he]
  have hb := a.lo
  have hc := a.hi
  rcases h with rfl | ⟨h0, rfl⟩
  · refine key _ _ a.val ?_ (fun _ _ => rfl) hb hc
    simp only [F64.signed]
    by_cases hn : a.val < 0
    · rw [if_pos (by simpa using hn)]; omega
    · rw [if_neg (by simpa using hn)]; omega
  · have : F64.fin true 0 = F64.fin true (0 * F64.unit) := by simp
    rw [this]
    refine key true 0 0 (by simp [F64.signed]) (fun _ _ => ?_) (by decide) (by decide)
    cases a; simp_all

/-- A built-in on typed arguments. -/
theorem sim_prim {p s op es} {vs' : Heap → List Val → Prop} {α} {_ : TyRep α} {r : α}
    (ha : ∀ s₁, Ext s s₁ → ∃ vs s₂, EvalsL p s₁ es vs s₂ ∧ Ext s₁ s₂ ∧ vs' s₂.heap vs)
    (hf : ∀ h vs, vs' h vs → ∃ v h', primV op h vs = some (v, h') ∧ h <+: h' ∧ rep h' r v) :
    SimE p s (.prim op es) r := by
  intro s₁ h₁
  obtain ⟨vs, s₂, ea, h₂, hv⟩ := ha s₁ h₁
  obtain ⟨v, h', hp, hpre, rv⟩ := hf _ _ hv
  obtain ⟨F, hF⟩ := ea
  refine ⟨v, { s₂ with heap := h' }, ⟨F + 1, fun f hf => ?_⟩, h₂.trans ⟨rfl, hpre⟩, rv⟩
  obtain ⟨g, rfl, hg⟩ := succ_of_le hf
  simp [eval, hF g hg, hp]

def SimF (p : Prog) (s : St) (es : List (String × Expr)) (Q : Heap → List (String × Val) → Prop) : Prop :=
  ∀ s₁, Ext s s₁ → ∃ vs s₂, EvalsF p s₁ es vs s₂ ∧ Ext s₁ s₂ ∧ Q s₂.heap vs
theorem simf_nil {p s} : SimF p s [] (fun _ vs => vs = []) := fun s₁ _ => ⟨[], s₁, EvalsF.nil _ _, Ext.refl _, rfl⟩
theorem simf_cons {p s k e es α} {Q : Heap → List (String × Val) → Prop} {_ : TyRep α} {a : α} (h : SimE p s e a) (t : SimF p s es Q) :
    SimF p s ((k, e) :: es) (fun h vs => ∃ v tail, vs = (k, v) :: tail ∧ rep h a v ∧ Q h tail) := by
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, rv⟩ := h s₁ h₁
  obtain ⟨vs, s₃, ef, h₃, hq⟩ := t s₂ (h₁.trans h₂)
  exact ⟨(k, v) :: vs, s₃, EvalsF.cons ev ef, h₂.trans h₃, v, vs, rfl, mono h₃.2 rv, hq⟩
theorem sim_record {p s es α} {Q : Heap → List (String × Val) → Prop} {_ : TyRep α} {X : α} (hf : SimF p s es Q)
    (hq : ∀ h vs, Q h vs → rep (h ++ [.record vs]) X (.ref h.length)) : SimE p s (.record es) X := by
  intro s₁ h₁
  obtain ⟨vs, s₂, ef, h₂, hv⟩ := hf s₁ h₁
  exact ⟨_, _, Evals.record ef, h₂.trans ⟨rfl, List.prefix_append _ _⟩, hq _ _ hv⟩

def SimL {α} [TyRep α] (p : Prog) (s : St) (es : List Expr) (xs : List α) : Prop :=
  ∀ s₁, Ext s s₁ → ∃ vs s₂, EvalsL p s₁ es vs s₂ ∧ Ext s₁ s₂ ∧ List.Forall₂ (rep s₂.heap) xs vs
theorem siml_nil {p s α} {_ : TyRep α} : SimL p s [] ([] : List α) := fun s₁ _ => ⟨[], s₁, EvalsL.nil _ _, Ext.refl _, .nil⟩
theorem siml_cons {p s e es α} {_ : TyRep α} {a : α} {xs : List α} (h : SimE p s e a) (t : SimL p s es xs) : SimL p s (e :: es) (a :: xs) := by
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, rv⟩ := h s₁ h₁
  obtain ⟨vs, s₃, el, h₃, hl⟩ := t s₂ (h₁.trans h₂)
  exact ⟨v :: vs, s₃, EvalsL.cons ev el, h₂.trans h₃, .cons (mono h₃.2 rv) hl⟩
/-- An array that holds `null` or `undefined` next to values: a present value is a `some`. -/
theorem siml_cons_opt {p s e es k α} {_ : TyRep α} {a : Opt k α} {xs : List (Opt k α)} (h : SimE (α := Opt k α) p s e a)
    (t : SimL (α := Opt k α) p s es xs) : SimL (α := Opt k α) p s (e :: es) (a :: xs) := by
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, rv⟩ := h s₁ h₁
  obtain ⟨vs, s₃, el, h₃, hl⟩ := t s₂ (h₁.trans h₂)
  exact ⟨v :: vs, s₃, EvalsL.cons ev el, h₂.trans h₃, .cons (mono h₃.2 rv) hl⟩
theorem siml_cons_some {p s e es k α} {_ : TyRep α} {a : α} {xs : List (Opt k α)} (h : SimE p s e a) (t : SimL (α := Opt k α) p s es xs) :
    SimL (α := Opt k α) p s (e :: es) (Option.some a :: xs) := siml_cons_opt (SimE.some h) t
theorem siml_cons_null {p s es α} {_ : TyRep α} {xs : List (Opt .null α)} (t : SimL (α := Opt .null α) p s es xs) :
    SimL (α := Opt .null α) p s (.lit .null :: es) (Option.none :: xs) := siml_cons_opt (SimE.lit_null (by simp [nothingOk])) t
theorem siml_cons_undef {p s es α} {_ : TyRep α} {xs : List (Opt .undef α)} (t : SimL (α := Opt .undef α) p s es xs) :
    SimL (α := Opt .undef α) p s (.lit .undef :: es) (Option.none :: xs) := siml_cons_opt (SimE.lit_undef (by simp [nothingOk])) t
theorem SimE.array {p s es α} {_ : TyRep α} {xs : List α} (h : SimL p s es xs) : SimE p s (.array es) xs := by
  intro s₁ h₁
  obtain ⟨vs, s₂, el, h₂, hl⟩ := h s₁ h₁
  refine ⟨_, _, Evals.array el, h₂.trans ⟨rfl, List.prefix_append _ _⟩, _, vs, rfl, by simp, hl.imp fun _ _ r => mono (List.prefix_append _ _) r⟩

theorem SimE.nil_str {p s} : SimE (α := List (List Nat)) p s (.array []) [] := SimE.array siml_nil

def Args1 {α} [TyRep α] (a : α) (h : Heap) (vs : List Val) : Prop := ∃ v, vs = [v] ∧ rep h a v
def Args2 {α β} [TyRep α] [TyRep β] (a : α) (b : β) (h : Heap) (vs : List Val) : Prop := ∃ v w, vs = [v, w] ∧ rep h a v ∧ rep h b w
def Args3 {α β γ} [TyRep α] [TyRep β] [TyRep γ] (a : α) (b : β) (c : γ) (h : Heap) (vs : List Val) : Prop :=
  ∃ v w u, vs = [v, w, u] ∧ rep h a v ∧ rep h b w ∧ rep h c u

theorem args0 {p s} : ∀ s₁, Ext s s₁ → ∃ vs s₂, EvalsL p s₁ [] vs s₂ ∧ Ext s₁ s₂ ∧ (fun (_ : Heap) (vs : List Val) => vs = []) s₂.heap vs :=
  fun s₁ _ => ⟨[], s₁, EvalsL.nil _ _, Ext.refl _, rfl⟩

theorem args1 {p s x α} {_ : TyRep α} {a : α} (hx : SimE p s x a) :
    ∀ s₁, Ext s s₁ → ∃ vs s₂, EvalsL p s₁ [x] vs s₂ ∧ Ext s₁ s₂ ∧ Args1 a s₂.heap vs := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, rv⟩ := hx s₁ h₁
  exact ⟨[v], s₂, EvalsL.cons e (EvalsL.nil _ _), h₂, v, rfl, rv⟩
theorem args2 {p s x y α β} {_ : TyRep α} {_ : TyRep β} {a : α} {b : β} (hx : SimE p s x a) (hy : SimE p s y b) :
    ∀ s₁, Ext s s₁ → ∃ vs s₂, EvalsL p s₁ [x, y] vs s₂ ∧ Ext s₁ s₂ ∧ Args2 a b s₂.heap vs := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, rv⟩ := hx s₁ h₁
  obtain ⟨w, s₃, e', h₃, rw⟩ := hy s₂ (h₁.trans h₂)
  exact ⟨[v, w], s₃, EvalsL.cons e (EvalsL.cons e' (EvalsL.nil _ _)), h₂.trans h₃, v, w, rfl, mono h₃.2 rv, rw⟩
theorem args3 {p s x y z α β γ} {_ : TyRep α} {_ : TyRep β} {_ : TyRep γ} {a : α} {b : β} {c : γ} (hx : SimE p s x a) (hy : SimE p s y b) (hz : SimE p s z c) :
    ∀ s₁, Ext s s₁ → ∃ vs s₂, EvalsL p s₁ [x, y, z] vs s₂ ∧ Ext s₁ s₂ ∧ Args3 a b c s₂.heap vs := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, rv⟩ := hx s₁ h₁
  obtain ⟨w, s₃, e', h₃, rw⟩ := hy s₂ (h₁.trans h₂)
  obtain ⟨u, s₄, e'', h₄, ru⟩ := hz s₃ ((h₁.trans h₂).trans h₃)
  exact ⟨[v, w, u], s₄, EvalsL.cons e (EvalsL.cons e' (EvalsL.cons e'' (EvalsL.nil _ _))), (h₂.trans h₃).trans h₄, v, w, u, rfl, mono (h₃.2.trans h₄.2) rv, mono h₄.2 rw, ru⟩
def Args4 {α β γ δ} [TyRep α] [TyRep β] [TyRep γ] [TyRep δ] (a : α) (b : β) (c : γ) (d : δ) (h : Heap) (vs : List Val) : Prop :=
  ∃ v w u x, vs = [v, w, u, x] ∧ rep h a v ∧ rep h b w ∧ rep h c u ∧ rep h d x
theorem args4 {p s e0 e1 e2 e3 α β γ δ} {_ : TyRep α} {_ : TyRep β} {_ : TyRep γ} {_ : TyRep δ} {a : α} {b : β} {c : γ} {d : δ} (h0 : SimE p s e0 a) (h1 : SimE p s e1 b) (h2 : SimE p s e2 c) (h3 : SimE p s e3 d) :
    ∀ s₁, Ext s s₁ → ∃ vs s₂, EvalsL p s₁ [e0, e1, e2, e3] vs s₂ ∧ Ext s₁ s₂ ∧ Args4 a b c d s₂.heap vs := by
  intro s₁ h₁
  obtain ⟨v, s2, ev0, k0, r0⟩ := h0 s₁ h₁
  obtain ⟨w, s3, ev1, k1, r1⟩ := h1 s2 (h₁.trans k0)
  obtain ⟨u, s4, ev2, k2, r2⟩ := h2 s3 ((h₁.trans k0).trans k1)
  obtain ⟨x, s5, ev3, k3, r3⟩ := h3 s4 (((h₁.trans k0).trans k1).trans k2)
  exact ⟨[v, w, u, x], s5, EvalsL.cons ev0 (EvalsL.cons ev1 (EvalsL.cons ev2 (EvalsL.cons ev3 (EvalsL.nil _ _)))), (((k0).trans k1).trans k2).trans k3, v, w, u, x, rfl, mono (((k1.2).trans k2.2).trans k3.2) r0, mono ((k2.2).trans k3.2) r1, mono (k3.2) r2, r3⟩
def Args5 {α β γ δ ε} [TyRep α] [TyRep β] [TyRep γ] [TyRep δ] [TyRep ε] (a : α) (b : β) (c : γ) (d : δ) (e : ε) (h : Heap) (vs : List Val) : Prop :=
  ∃ v w u x y, vs = [v, w, u, x, y] ∧ rep h a v ∧ rep h b w ∧ rep h c u ∧ rep h d x ∧ rep h e y
theorem args5 {p s e0 e1 e2 e3 e4 α β γ δ ε} {_ : TyRep α} {_ : TyRep β} {_ : TyRep γ} {_ : TyRep δ} {_ : TyRep ε} {a : α} {b : β} {c : γ} {d : δ} {e : ε} (h0 : SimE p s e0 a) (h1 : SimE p s e1 b) (h2 : SimE p s e2 c) (h3 : SimE p s e3 d) (h4 : SimE p s e4 e) :
    ∀ s₁, Ext s s₁ → ∃ vs s₂, EvalsL p s₁ [e0, e1, e2, e3, e4] vs s₂ ∧ Ext s₁ s₂ ∧ Args5 a b c d e s₂.heap vs := by
  intro s₁ h₁
  obtain ⟨v, s2, ev0, k0, r0⟩ := h0 s₁ h₁
  obtain ⟨w, s3, ev1, k1, r1⟩ := h1 s2 (h₁.trans k0)
  obtain ⟨u, s4, ev2, k2, r2⟩ := h2 s3 ((h₁.trans k0).trans k1)
  obtain ⟨x, s5, ev3, k3, r3⟩ := h3 s4 (((h₁.trans k0).trans k1).trans k2)
  obtain ⟨y, s6, ev4, k4, r4⟩ := h4 s5 ((((h₁.trans k0).trans k1).trans k2).trans k3)
  exact ⟨[v, w, u, x, y], s6, EvalsL.cons ev0 (EvalsL.cons ev1 (EvalsL.cons ev2 (EvalsL.cons ev3 (EvalsL.cons ev4 (EvalsL.nil _ _))))), ((((k0).trans k1).trans k2).trans k3).trans k4, v, w, u, x, y, rfl, mono ((((k1.2).trans k2.2).trans k3.2).trans k4.2) r0, mono (((k2.2).trans k3.2).trans k4.2) r1, mono ((k3.2).trans k4.2) r2, mono (k4.2) r3, r4⟩
def Args6 {α β γ δ ε ζ} [TyRep α] [TyRep β] [TyRep γ] [TyRep δ] [TyRep ε] [TyRep ζ] (a : α) (b : β) (c : γ) (d : δ) (e : ε) (f : ζ) (h : Heap) (vs : List Val) : Prop :=
  ∃ v w u x y z, vs = [v, w, u, x, y, z] ∧ rep h a v ∧ rep h b w ∧ rep h c u ∧ rep h d x ∧ rep h e y ∧ rep h f z
theorem args6 {p s e0 e1 e2 e3 e4 e5 α β γ δ ε ζ} {_ : TyRep α} {_ : TyRep β} {_ : TyRep γ} {_ : TyRep δ} {_ : TyRep ε} {_ : TyRep ζ} {a : α} {b : β} {c : γ} {d : δ} {e : ε} {f : ζ} (h0 : SimE p s e0 a) (h1 : SimE p s e1 b) (h2 : SimE p s e2 c) (h3 : SimE p s e3 d) (h4 : SimE p s e4 e) (h5 : SimE p s e5 f) :
    ∀ s₁, Ext s s₁ → ∃ vs s₂, EvalsL p s₁ [e0, e1, e2, e3, e4, e5] vs s₂ ∧ Ext s₁ s₂ ∧ Args6 a b c d e f s₂.heap vs := by
  intro s₁ h₁
  obtain ⟨v, s2, ev0, k0, r0⟩ := h0 s₁ h₁
  obtain ⟨w, s3, ev1, k1, r1⟩ := h1 s2 (h₁.trans k0)
  obtain ⟨u, s4, ev2, k2, r2⟩ := h2 s3 ((h₁.trans k0).trans k1)
  obtain ⟨x, s5, ev3, k3, r3⟩ := h3 s4 (((h₁.trans k0).trans k1).trans k2)
  obtain ⟨y, s6, ev4, k4, r4⟩ := h4 s5 ((((h₁.trans k0).trans k1).trans k2).trans k3)
  obtain ⟨z, s7, ev5, k5, r5⟩ := h5 s6 (((((h₁.trans k0).trans k1).trans k2).trans k3).trans k4)
  exact ⟨[v, w, u, x, y, z], s7, EvalsL.cons ev0 (EvalsL.cons ev1 (EvalsL.cons ev2 (EvalsL.cons ev3 (EvalsL.cons ev4 (EvalsL.cons ev5 (EvalsL.nil _ _)))))), (((((k0).trans k1).trans k2).trans k3).trans k4).trans k5, v, w, u, x, y, z, rfl, mono (((((k1.2).trans k2.2).trans k3.2).trans k4.2).trans k5.2) r0, mono ((((k2.2).trans k3.2).trans k4.2).trans k5.2) r1, mono (((k3.2).trans k4.2).trans k5.2) r2, mono ((k4.2).trans k5.2) r3, mono (k5.2) r4, r5⟩

section prims
variable {p : Prog} {s : St} {x y z : Expr} {a b : List Nat}
theorem SimC.startsWith (hx : SimE p s x a) (hy : SimE p s y b) : SimE p s (.prim .startsWith [x, y]) (Js.startsWith a b) :=
  by refine sim_prim (args2 hx hy) ?_; rintro _ _ ⟨_, _, rfl, rfl, rfl⟩; exact ⟨_, _, rfl, List.prefix_refl _, rfl⟩
theorem SimC.endsWith (hx : SimE p s x a) (hy : SimE p s y b) : SimE p s (.prim .endsWith [x, y]) (Js.endsWith a b) :=
  by refine sim_prim (args2 hx hy) ?_; rintro _ _ ⟨_, _, rfl, rfl, rfl⟩; exact ⟨_, _, rfl, List.prefix_refl _, rfl⟩
theorem SimC.strIncludes (hx : SimE p s x a) (hy : SimE p s y b) : SimE p s (.prim .strIncludes [x, y]) (Js.strIncludes a b) :=
  by refine sim_prim (args2 hx hy) ?_; rintro _ _ ⟨_, _, rfl, rfl, rfl⟩; exact ⟨_, _, rfl, List.prefix_refl _, rfl⟩
theorem SimC.includes_str (hx : SimE p s x a) (hy : SimE p s y b) : SimE p s (.prim .includes [x, y]) (Js.strIncludes a b) :=
  by refine sim_prim (args2 hx hy) ?_; rintro _ _ ⟨_, _, rfl, rfl, rfl⟩; exact ⟨_, _, rfl, List.prefix_refl _, rfl⟩
theorem SimE.trim (hx : SimE p s x a) : SimE p s (.prim .trim [x]) (Js.trim a) :=
  by refine sim_prim (args1 hx) ?_; rintro _ _ ⟨_, rfl, rfl⟩; exact ⟨_, _, rfl, List.prefix_refl _, rfl⟩
theorem SimE.trimStart (hx : SimE p s x a) : SimE p s (.prim .trimStart [x]) (Js.trimStart a) :=
  by refine sim_prim (args1 hx) ?_; rintro _ _ ⟨_, rfl, rfl⟩; exact ⟨_, _, rfl, List.prefix_refl _, rfl⟩
theorem SimE.trimEnd (hx : SimE p s x a) : SimE p s (.prim .trimEnd [x]) (Js.trimEnd a) :=
  by refine sim_prim (args1 hx) ?_; rintro _ _ ⟨_, rfl, rfl⟩; exact ⟨_, _, rfl, List.prefix_refl _, rfl⟩
theorem okStr_ok {r : Result (List Nat)} {c} (h : r = ok c) : okStr r = some (.str c) := by
  subst h; simp [okStr, Result.match.ok]
theorem SimE.toLower {r} (hx : SimE p s x a) (h : Js.toLower a = ok r) : SimE p s (.prim .toLower [x]) r :=
  by refine sim_prim (args1 hx) ?_; rintro _ _ ⟨_, rfl, rfl⟩; exact ⟨_, _, by simp [primV, okStr_ok h], List.prefix_refl _, rfl⟩
theorem SimE.toUpper {r} (hx : SimE p s x a) (h : Js.toUpper a = ok r) : SimE p s (.prim .toUpper [x]) r :=
  by refine sim_prim (args1 hx) ?_; rintro _ _ ⟨_, rfl, rfl⟩; exact ⟨_, _, by simp [primV, okStr_ok h], List.prefix_refl _, rfl⟩
theorem SimE.reTest {r ic} {b : Bool} (hx : SimE p s x a) (h : Js.reTest r ic a = ok b) : SimE p s (.prim (.reTest r ic) [x]) b :=
  by refine sim_prim (args1 hx) ?_; rintro _ _ ⟨_, rfl, rfl⟩; exact ⟨_, _, by simp [primV, h, Result.match.ok], List.prefix_refl _, rfl⟩
theorem SimE.reReplace {r ic all} {c t : List Nat} (hx : SimE p s x a) (hy : SimE p s y c) (h : Js.reReplace r ic all a c = ok t) :
    SimE p s (.prim (.reReplace r ic all) [x, y]) t := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨_, _, rfl, rfl, rfl⟩
  exact ⟨_, _, by simp [primV, okStr_ok h], List.prefix_refl _, rfl⟩
end prims

section moreprims
variable {p : Prog} {s : St} {x y z : Expr}
theorem num_arg {v : Val} {a : Js.Num} {h : Heap} (r : rep h a v) : asNum v = some a := by
  obtain ⟨x, rfl, hi⟩ := r; exact asNum_isInt hi
theorem SimE.slice_str {a : List Nat} {i j : Js.Num} (hx : SimE p s x a) (hy : SimE p s y i) (hz : SimE p s z j) :
    SimE p s (.prim .slice [x, y, z]) (Js.slice a i j) := by
  refine sim_prim (args3 hx hy hz) ?_
  rintro _ _ ⟨_, v, w, rfl, rfl, ri, rj⟩
  exact ⟨_, _, by simp [primV, num_arg ri, num_arg rj], List.prefix_refl _, rfl⟩
theorem SimE.sliceFrom_str {a : List Nat} {i : Js.Num} (hx : SimE p s x a) (hy : SimE p s y i) :
    SimE p s (.prim .sliceFrom [x, y]) (Js.sliceFrom a i) := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨_, v, rfl, rfl, ri⟩
  exact ⟨_, _, by simp [primV, num_arg ri], List.prefix_refl _, rfl⟩
theorem SimE.slice_arr {α} {_ : TyRep α} {a : List α} {i j : Js.Num} (hx : SimE p s x a) (hy : SimE p s y i) (hz : SimE p s z j) :
    SimE p s (.prim .slice [x, y, z]) (Js.slice a i j) := by
  refine sim_prim (args3 hx hy hz) ?_
  rintro h _ ⟨_, v, w, rfl, ⟨l, vs, rfl, hl, hf⟩, ri, rj⟩
  have hlen := hf.length_eq
  refine ⟨.ref h.length, h ++ [.array (Js.slice vs i j)], by simp [primV, hl, num_arg ri, num_arg rj], List.prefix_append _ _, h.length, Js.slice vs i j, rfl, by simp, ?_⟩
  have hd : List.Forall₂ (rep (h ++ [.array (Js.slice vs i j)])) a vs := hf.imp fun _ _ r => mono (List.prefix_append _ _) r
  simp only [Js.slice, hlen]
  exact List.forall₂_drop _ (List.forall₂_take _ hd)
theorem SimE.sliceFrom_arr {α} {_ : TyRep α} {a : List α} {i : Js.Num} (hx : SimE p s x a) (hy : SimE p s y i) :
    SimE p s (.prim .sliceFrom [x, y]) (Js.sliceFrom a i) := by
  refine sim_prim (args2 hx hy) ?_
  rintro h _ ⟨_, v, rfl, ⟨l, vs, rfl, hl, hf⟩, ri⟩
  have hlen := hf.length_eq
  refine ⟨.ref h.length, h ++ [.array (Js.sliceFrom vs i)], by simp [primV, hl, num_arg ri], List.prefix_append _ _, h.length, Js.sliceFrom vs i, rfl, by simp, ?_⟩
  have hd : List.Forall₂ (rep (h ++ [.array (Js.sliceFrom vs i)])) a vs := hf.imp fun _ _ r => mono (List.prefix_append _ _) r
  simp only [Js.sliceFrom, hlen]
  exact List.forall₂_drop _ hd
theorem SimE.strIndexOf {a b : List Nat} {r : Js.Num} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.strIndexOf a b = ok r) :
    SimE p s (.prim .strIndexOf [x, y]) r := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨_, _, rfl, rfl, rfl⟩
  exact ⟨numVal r, _, by simp [primV, h, Result.match.ok], List.prefix_refl _, _, rfl, Or.inl rfl⟩
theorem SimE.strLastIndexOf {a b : List Nat} {r : Js.Num} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.strLastIndexOf a b = ok r) :
    SimE p s (.prim .strLastIndexOf [x, y]) r := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨_, _, rfl, rfl, rfl⟩
  exact ⟨numVal r, _, by simp [primV, h, Result.match.ok], List.prefix_refl _, _, rfl, Or.inl rfl⟩
theorem SimE.charCodeAt {a : List Nat} {i r : Js.Num} (hx : SimE p s x a) (hy : SimE p s y i) (h : Js.charCodeAt a i = ok r) :
    SimE p s (.prim .charCodeAt [x, y]) r := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨_, v, rfl, rfl, ri⟩
  exact ⟨numVal r, _, by simp [primV, num_arg ri, h, Result.match.ok], List.prefix_refl _, _, rfl, Or.inl rfl⟩
theorem SimE.charAt {a : List Nat} {i : Js.Num} (hx : SimE p s x a) (hy : SimE p s y i) :
    SimE p s (.prim .charAt [x, y]) (Js.charAt a i) := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨_, v, rfl, rfl, ri⟩
  exact ⟨_, _, by simp [primV, num_arg ri], List.prefix_refl _, rfl⟩
theorem SimE.numStr {a : Js.Num} (hx : SimE p s x a) : SimE p s (.prim .numStr [x]) (Js.numStr a) := by
  refine sim_prim (args1 hx) ?_
  rintro _ _ ⟨v, rfl, ri⟩
  exact ⟨_, _, by simp [primV, num_arg ri], List.prefix_refl _, rfl⟩
/-- `x?.m() ?? d` when `x` is present: the chain's value. -/
theorem SimE.chain_some {p s x e d k α β} {_ : TyRep α} {_ : TyRep β} {a : Opt k α} {y : α} {v : β}
    (hx : SimE p s x a) (ha : a = Option.some y) (hn : NotNull α) (he : SimE p s e v) (hv : NotNull β) :
    SimE p s (.coalesce (.cond (.isNullish x) (.lit .undef) e) d) v :=
  SimE.coalesce_some (SimE.cond_f (SimB.of_c (SimB.isNullish_some (SimE.unwrap hx ha) hn)) (by simp) he) hv
/-- `x?.m() ?? d` when `x` is missing: the default. -/
theorem SimE.chain_none {p s x e d k α β} {_ : TyRep α} {_ : TyRep β} {a : Opt k α} {w : β}
    (hx : SimE p s x a) (ha : a = Option.none) (hd : SimE p s d w) :
    SimE p s (.coalesce (.cond (.isNullish x) (.lit .undef) e) d) w :=
  SimE.coalesce_none (k := .undef) (α := β) (o := Option.none)
    (SimE.cond_t (SimB.of_c (SimB.isNullish_none hx ha)) trivial (SimE.lit_undef rfl)) rfl hd
/-- `x?.m()` when `x` is missing: `undefined`, without running the rest. -/
theorem SimE.chain_skip {p s x e k k' α β} {_ : TyRep α} {_ : TyRep β} {a : Opt k α}
    (hx : SimE p s x a) (ha : a = Option.none) (hk : nothingOk k' .undef) :
    SimE (α := Opt k' β) p s (.cond (.isNullish x) (.lit .undef) e) Option.none :=
  SimE.cond_t (SimB.of_c (SimB.isNullish_none hx ha)) trivial (SimE.lit_undef hk)
/-- A value the view read through an option, tested with the option's truthiness. -/
theorem SimB.present_str {p s e} {a : List Nat} (h : SimE p s e a) : SimB p s e (Js.truthyStr (Option.some a) = true) :=
  SimB.opt_str (k := .undef) (SimE.some h)
theorem SimB.present_num {p s e} {a : Js.Num} (h : SimE p s e a) : SimB p s e (Js.truthyNum (Option.some a) = true) :=
  SimB.opt_num (k := .undef) (SimE.some h)
theorem SimE.numFinite {a : Js.Num} (hx : SimE p s x a) : SimE p s (.prim .numFinite [x]) (Js.isFinite a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  obtain ⟨y, rfl, hi⟩ := ri
  exact ⟨.bool true, h, by simp [primV, Core.numFinite, F64.isFin_of_isInt hi], List.prefix_refl _, rfl⟩
theorem SimE.numNaN {a : Js.Num} (hx : SimE p s x a) : SimE p s (.prim .numNaN [x]) (Js.isNaN a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  obtain ⟨y, rfl, hi⟩ := ri
  exact ⟨.bool false, h, by simp [primV, Core.numNaN, F64.not_nan_of_isInt hi], List.prefix_refl _, rfl⟩
theorem SimE.numInteger {a : Js.Num} (hx : SimE p s x a) : SimE p s (.prim .numInteger [x]) (Js.isInteger a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  obtain ⟨y, rfl, hi⟩ := ri
  exact ⟨.bool true, h, by simp [primV, Core.numInteger, F64.isInt'_of_isInt hi], List.prefix_refl _, rfl⟩
theorem SimE.numSafe {a : Js.Num} (hx : SimE p s x a) : SimE p s (.prim .numSafe [x]) (Js.isSafeInteger a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  obtain ⟨y, rfl, hi⟩ := ri
  exact ⟨.bool true, h, by simp [primV, Core.numSafe, F64.isSafe_of_isInt hi], List.prefix_refl _, rfl⟩
theorem SimE.numFinite_opt {k} {a : Opt k Js.Num} (hx : SimE p s x a) : SimE p s (.prim .numFinite [x]) (Option.isSome a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  cases a with
  | none =>
    have hn : nothingOk k v := ri
    cases k <;> simp only [nothingOk] at hn
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numFinite], List.prefix_refl _, rfl⟩
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numFinite], List.prefix_refl _, rfl⟩
    · rcases hn with rfl | rfl <;> exact ⟨.bool false, h, by simp [primV, Core.numFinite], List.prefix_refl _, rfl⟩
  | some n =>
    have ri' : rep h n v := ri
    obtain ⟨y, rfl, hi⟩ := ri'
    exact ⟨.bool true, h, by simp [primV, Core.numFinite, F64.isFin_of_isInt hi], List.prefix_refl _, rfl⟩
theorem SimE.numInteger_opt {k} {a : Opt k Js.Num} (hx : SimE p s x a) : SimE p s (.prim .numInteger [x]) (Option.isSome a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  cases a with
  | none =>
    have hn : nothingOk k v := ri
    cases k <;> simp only [nothingOk] at hn
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numInteger], List.prefix_refl _, rfl⟩
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numInteger], List.prefix_refl _, rfl⟩
    · rcases hn with rfl | rfl <;> exact ⟨.bool false, h, by simp [primV, Core.numInteger], List.prefix_refl _, rfl⟩
  | some n =>
    have ri' : rep h n v := ri
    obtain ⟨y, rfl, hi⟩ := ri'
    exact ⟨.bool true, h, by simp [primV, Core.numInteger, F64.isInt'_of_isInt hi], List.prefix_refl _, rfl⟩
theorem SimE.numSafe_opt {k} {a : Opt k Js.Num} (hx : SimE p s x a) : SimE p s (.prim .numSafe [x]) (Option.isSome a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  cases a with
  | none =>
    have hn : nothingOk k v := ri
    cases k <;> simp only [nothingOk] at hn
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numSafe], List.prefix_refl _, rfl⟩
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numSafe], List.prefix_refl _, rfl⟩
    · rcases hn with rfl | rfl <;> exact ⟨.bool false, h, by simp [primV, Core.numSafe], List.prefix_refl _, rfl⟩
  | some n =>
    have ri' : rep h n v := ri
    obtain ⟨y, rfl, hi⟩ := ri'
    exact ⟨.bool true, h, by simp [primV, Core.numSafe, F64.isSafe_of_isInt hi], List.prefix_refl _, rfl⟩
theorem SimE.toFixed {a d : Js.Num} {r : List Nat} (hx : SimE p s x a) (hy : SimE p s y d) (h : Js.toFixed a d = ok r) :
    SimE p s (.prim .toFixed [x, y]) r := by
  refine sim_prim (args2 hx hy) ?_
  rintro h' _ ⟨v, w, rfl, ri, rj⟩
  exact ⟨.str r, h', by simp [primV, num_arg ri, num_arg rj, h, Result.match.ok], List.prefix_refl _, rfl⟩
theorem SimE.parseIntStr {auto} {a : List Nat} {r : Js.Num} (hx : SimE p s x a) (h : Js.parseIntStr auto a = ok r) :
    SimE p s (.prim (.parseInt auto) [x]) r := by
  refine sim_prim (args1 hx) ?_
  rintro _ _ ⟨_, rfl, rfl⟩
  exact ⟨numVal r, _, by simp [primV, h, Result.match.ok], List.prefix_refl _, _, rfl, Or.inl rfl⟩
theorem SimE.numOfStr {a : List Nat} {r : Js.Num} (hx : SimE p s x a) (h : Js.numOfStr a = ok r) :
    SimE p s (.prim .toNum [x]) r := by
  refine sim_prim (args1 hx) ?_
  rintro _ _ ⟨_, rfl, rfl⟩
  exact ⟨numVal r, _, by simp [primV, h, Result.match.ok], List.prefix_refl _, _, rfl, Or.inl rfl⟩
theorem SimE.boolNum {a : Bool} (hx : SimE p s x a) : SimE p s (.prim .toNum [x]) (Js.boolNum a) := by
  refine sim_prim (args1 hx) ?_
  rintro _ _ ⟨_, rfl, rfl⟩
  exact ⟨numVal (Js.boolNum a), _, by simp [primV], List.prefix_refl _, _, rfl, Or.inl rfl⟩
/-- `BigInt(x)` on a safe-integer number. `asNum` is the exactness gate: a
fractional, unsafe, NaN or infinite value leaves the model instead of producing
an integer JavaScript would never produce. -/
theorem SimE.bigOfNum {a : Js.Num} (hx : SimE p s x a) : SimE p s (.prim .bigOf [x]) a.val := by
  refine sim_prim (args1 hx) ?_
  rintro _ _ ⟨v, rfl, ri⟩
  obtain ⟨x, rfl, hi⟩ := ri
  exact ⟨.big a.val, _, by simp [primV, asNum_isInt hi], List.prefix_refl _, rfl⟩
/-- `BigInt(x)` on a bigint is the identity. -/
theorem SimE.bigOfBig {a : Int} (hx : SimE p s x a) : SimE p s (.prim .bigOf [x]) a := by
  refine sim_prim (args1 hx) ?_
  rintro _ _ ⟨v, rfl, rfl⟩
  exact ⟨.big a, _, by simp [primV], List.prefix_refl _, rfl⟩
theorem SimE.isArray {α} {_ : TyRep α} {a : List α} (hx : SimE p s x a) : SimE p s (.prim .isArray [x]) (Js.isArray a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨_, rfl, l, vs, rfl, hl, _⟩
  exact ⟨.bool true, h, by simp [primV, Core.isArrayV, hl], List.prefix_refl _, rfl⟩
theorem SimE.isArray_opt {k α} {_ : TyRep α} {a : Opt k (List α)} (hx : SimE p s x a) :
    SimE p s (.prim .isArray [x]) (Option.isSome a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  cases a with
  | none =>
    have hn : nothingOk k v := ri
    cases k <;> simp only [nothingOk] at hn
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.isArrayV], List.prefix_refl _, rfl⟩
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.isArrayV], List.prefix_refl _, rfl⟩
    · rcases hn with rfl | rfl <;> exact ⟨.bool false, h, by simp [primV, Core.isArrayV], List.prefix_refl _, rfl⟩
  | some xs =>
    obtain ⟨l, vs, rfl, hl, _⟩ : rep h xs v := ri
    exact ⟨.bool true, h, by simp [primV, Core.isArrayV, hl], List.prefix_refl _, rfl⟩
theorem SimE.padStart {a f r : List Nat} {n : Js.Num} (hx : SimE p s x a) (hy : SimE p s y n) (hz : SimE p s z f)
    (h : Js.padStart a n f = ok r) : SimE p s (.prim .padStart [x, y, z]) r := by
  refine sim_prim (args3 hx hy hz) ?_
  rintro _ _ ⟨_, v, _, rfl, rfl, ri, rfl⟩
  exact ⟨_, _, by simp [primV, num_arg ri, okStr_ok h], List.prefix_refl _, rfl⟩
theorem SimE.padEnd {a f r : List Nat} {n : Js.Num} (hx : SimE p s x a) (hy : SimE p s y n) (hz : SimE p s z f)
    (h : Js.padEnd a n f = ok r) : SimE p s (.prim .padEnd [x, y, z]) r := by
  refine sim_prim (args3 hx hy hz) ?_
  rintro _ _ ⟨_, v, _, rfl, rfl, ri, rfl⟩
  exact ⟨_, _, by simp [primV, num_arg ri, okStr_ok h], List.prefix_refl _, rfl⟩
/-- Types whose values print the same in the typed view and in Core. -/
class Shown (α : Type) [TyRep α] where
  text : α → List Nat
  shows {h : Heap} {a : α} {v : Val} : rep h a v → textOf v = some (text a)
instance : Shown Js.Num := ⟨Js.numStr, fun {_ _ v} r => by
  have := num_arg r; obtain ⟨x, rfl, _⟩ := r; show (asNum (.num x)).map Js.numStr = _; rw [this]; rfl⟩
instance : Shown Int := ⟨Js.intStr, by rintro _ _ _ rfl; rfl⟩
instance : Shown Bool := ⟨Js.boolStr, by rintro _ _ _ rfl; rfl⟩
instance : Shown (List Nat) := ⟨id, by rintro _ _ _ rfl; rfl⟩
theorem sim_text {p s x α} {_ : TyRep α} {a : α} {r : List Nat} (hx : SimE p s x a)
    (hf : ∀ h v, rep h a v → textOf v = some r) : SimE p s (.prim .toText [x]) r := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  exact ⟨.str r, h, by simp [primV, hf h v ri], List.prefix_refl _, rfl⟩
theorem SimE.toText {α} {_ : TyRep α} [Shown α] {a : α} (hx : SimE p s x a) :
    SimE p s (.prim .toText [x]) (Shown.text a) :=
  sim_text hx fun _ _ r => Shown.shows r
theorem SimE.toText_str {a : List Nat} (hx : SimE p s x a) : SimE p s (.prim .toText [x]) a := SimE.toText hx
theorem SimE.toText_bool {a : Bool} (hx : SimE p s x a) : SimE p s (.prim .toText [x]) (Js.boolStr a) := SimE.toText hx
theorem SimE.toText_big {a : Int} (hx : SimE p s x a) : SimE p s (.prim .toText [x]) (Js.intStr a) := SimE.toText hx
theorem SimE.toText_num {a : Js.Num} (hx : SimE p s x a) : SimE p s (.prim .toText [x]) (Js.numStr a) := SimE.toText hx
theorem SimE.show_undef {α} {_ : TyRep α} [Shown α] {f : α → List Nat} {a : Opt .undef α} (hx : SimE p s x a)
    (hf : ∀ y, f y = Shown.text y) : SimE p s (.prim .toText [x]) (Js.showUndef f a) := by
  refine sim_text hx fun h v r => ?_
  cases a with
  | none => cases (r : nothingOk .undef v); rfl
  | some y => simpa [Js.showUndef, hf] using Shown.shows (α := α) (a := y) r
theorem SimE.show_null {α} {_ : TyRep α} [Shown α] {f : α → List Nat} {a : Opt .null α} (hx : SimE p s x a)
    (hf : ∀ y, f y = Shown.text y) : SimE p s (.prim .toText [x]) (Js.showNull f a) := by
  refine sim_text hx fun h v r => ?_
  cases a with
  | none => cases (r : nothingOk .null v); rfl
  | some y => simpa [Js.showNull, hf] using Shown.shows (α := α) (a := y) r
theorem SimE.min {a b : Js.Num} (hx : SimE p s x a) (hy : SimE p s y b) : SimE p s (.prim .min [x, y]) (Js.min a b) := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨v, w, rfl, ⟨x, rfl, hx⟩, ⟨y, rfl, hy⟩⟩
  refine ⟨_, _, by simp [primV]; rfl, List.prefix_refl _, _, rfl, ?_⟩
  have := F64.min_isInt hx hy
  unfold Js.min; split <;> simp_all
theorem SimE.max {a b : Js.Num} (hx : SimE p s x a) (hy : SimE p s y b) : SimE p s (.prim .max [x, y]) (Js.max a b) := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨v, w, rfl, ⟨x, rfl, hx⟩, ⟨y, rfl, hy⟩⟩
  refine ⟨_, _, by simp [primV]; rfl, List.prefix_refl _, _, rfl, ?_⟩
  have := F64.max_isInt hx hy
  unfold Js.max; split <;> simp_all
theorem SimE.abs {a : Js.Num} (hx : SimE p s x a) : SimE p s (.prim .abs [x]) (Js.abs a) := by
  refine sim_prim (args1 hx) ?_
  rintro _ _ ⟨v, rfl, ri⟩
  exact ⟨numVal (Js.abs a), _, by simp [primV, num_arg ri], List.prefix_refl _, _, rfl, Or.inl rfl⟩
theorem strs_of {h : Heap} : ∀ {xs : List (List Nat)} {vs : List Val}, List.Forall₂ (rep h) xs vs → strsOf vs = some xs
  | _, _, .nil => rfl
  | _, _, .cons (a := a) (l₁ := l) hab t => by
    have hv : _ = Val.str a := hab
    subst hv
    simp [strsOf, strs_of t]
theorem SimE.join {a : List (List Nat)} {b : List Nat} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimE p s (.prim .join [x, y]) (Js.join a b) := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨_, _, rfl, ⟨l, vs, rfl, hl, hf⟩, rfl⟩
  exact ⟨_, _, by simp [primV, hl, strs_of hf], List.prefix_refl _, rfl⟩
theorem SimE.includes_arr {a : List (List Nat)} {b : List Nat} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimE p s (.prim .includes [x, y]) (Js.includes a b) := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨_, _, rfl, ⟨l, vs, rfl, hl, hf⟩, rfl⟩
  exact ⟨_, _, by simp [primV, hl, strs_of hf], List.prefix_refl _, rfl⟩
/-- Types whose values Core and the typed view compare the same way as set keys. -/
class Key (α : Type) [TyRep α] [DecidableEq α] : Prop where
  same {h : Heap} {a b : α} {v w : Val} : rep h a v → rep h b w → sameKey v w = decide (a = b)
instance {α} [TyRep α] [DecidableEq α] [Inj α] : Key α := ⟨fun {_ a b v w} rv rw => by
  have e := Inj.inj rv rw
  simp only [sameKey, binary_eq_of_not_num (Inj.notNum rv)]
  by_cases h : a = b <;> simp [h, e.not, e]⟩
instance : Key Js.Num := ⟨by
  rintro _ a b _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  by_cases h : a = b
  · simp [sameKey, binary, F64.eq_isInt hx hy, h]
  · have : a.val ≠ b.val := fun e => h (Js.Num.ext e)
    simp [sameKey, binary, F64.eq_isInt hx hy, h, this]⟩
theorem any_key {α} [TyRep α] [DecidableEq α] [Key α] {h : Heap} {a : List α} {vs : List Val} {b : α} {w : Val}
    (hf : List.Forall₂ (rep h) a vs) (rw : rep h b w) : vs.any (sameKey · w) = Js.setHas a b := by
  induction hf with
  | nil => rfl
  | @cons x v _ _ r _ ih =>
    simp only [List.any_cons, Js.setHas, List.contains_cons] at ih ⊢
    rw [Key.same r rw, ih]
    by_cases e : x = b
    · subst e; simp
    · have e' : b ≠ x := fun q => e q.symm
      simp [e, e']
theorem fold_keys {α} [TyRep α] [DecidableEq α] [Key α] {h : Heap} {a acc : List α} {vs acc' : List Val}
    (hf : List.Forall₂ (rep h) a vs) (hc : List.Forall₂ (rep h) acc acc') :
    List.Forall₂ (rep h) (a.foldl Js.setAdd acc) (vs.foldl addKey acc') := by
  induction hf generalizing acc acc' with
  | nil => exact hc
  | @cons x v _ _ r _ ih =>
    refine ih ?_
    have e := any_key hc r
    simp only [Js.setHas] at e
    simp only [addKey, Js.setAdd, e]
    split
    · exact hc
    · exact List.rel_append hc (.cons r .nil)
theorem SimE.setOf {α} {_ : TyRep α} [DecidableEq α] [Key α] {a : List α} (hx : SimE p s x a) :
    SimE p s (.prim .setOf [x]) (Js.setOf a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨_, rfl, l, vs, rfl, hl, hf⟩
  refine ⟨.ref h.length, h ++ [.array (vs.foldl addKey [])], by simp [primV, hl], List.prefix_append _ _, h.length, vs.foldl addKey [], rfl, by simp, ?_⟩
  exact fold_keys (hf.imp fun _ _ r => mono (List.prefix_append _ _) r) .nil
theorem add_key {α} [TyRep α] [DecidableEq α] [Key α] {H : Heap} {a : List α} {vs : List Val} {b : α} {w : Val}
    (hd : List.Forall₂ (rep H) a vs) (uw : rep H b w) : List.Forall₂ (rep H) (Js.setAdd a b) (addKey vs w) := by
  have e := any_key hd uw
  simp only [Js.setHas] at e
  simp only [addKey, Js.setAdd, e]
  split
  · exact hd
  · exact List.rel_append hd (.cons uw .nil)
theorem SimE.setAdd {α} {_ : TyRep α} [DecidableEq α] [Key α] {a : List α} {b : α} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimE p s (.prim .setAdd [x, y]) (Js.setAdd a b) := by
  refine sim_prim (args2 hx hy) ?_
  rintro h _ ⟨_, w, rfl, ⟨l, vs, rfl, hl, hf⟩, rw⟩
  refine ⟨.ref h.length, h ++ [.array (addKey vs w)], by simp [primV, hl], List.prefix_append _ _, h.length, addKey vs w, rfl, by simp, ?_⟩
  have uw : rep (h ++ [.array (addKey vs w)]) b w := mono (List.prefix_append _ _) rw
  have hd : List.Forall₂ (rep (h ++ [.array (addKey vs w)])) a vs := hf.imp fun _ _ r => mono (List.prefix_append _ _) r
  exact add_key hd uw
theorem SimE.setHas {α} {_ : TyRep α} [DecidableEq α] [Key α] {a : List α} {b : α} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimE p s (.prim .setHas [x, y]) (Js.setHas a b) := by
  refine sim_prim (args2 hx hy) ?_
  rintro h _ ⟨_, w, rfl, ⟨l, vs, rfl, hl, hf⟩, rw⟩
  exact ⟨_, _, by simp [primV, hl, any_key hf rw], List.prefix_refl _, rfl⟩
-- For tactics: the element type can be unknown until `hx` is proved, so these leave the
-- instances as goals rather than searching for them too early.
theorem SimE.setOf_ {α} {_ : TyRep α} {d : DecidableEq α} {a : List α} (hx : SimE p s x a) (k : @Key α _ d) :
    SimE p s (.prim .setOf [x]) (@Js.setOf α d a) := @SimE.setOf _ _ _ _ _ d k _ hx
theorem SimE.setAdd_ {α} {_ : TyRep α} {d : DecidableEq α} {a : List α} {b : α} (hx : SimE p s x a) (hy : SimE p s y b) (k : @Key α _ d) :
    SimE p s (.prim .setAdd [x, y]) (@Js.setAdd α d a b) := @SimE.setAdd _ _ _ _ _ _ d k _ _ hx hy
theorem SimE.setHas_ {α} {_ : TyRep α} {d : DecidableEq α} {a : List α} {b : α} (hx : SimE p s x a) (hy : SimE p s y b) (k : @Key α _ d) :
    SimE p s (.prim .setHas [x, y]) (@Js.setHas α d a b) := @SimE.setHas _ _ _ _ _ _ d k _ _ hx hy
theorem forall_strs {h : Heap} (xs : List (List Nat)) : List.Forall₂ (rep h) xs (xs.map .str) := by
  induction xs with
  | nil => exact .nil
  | cons a t ih => exact .cons rfl ih
theorem SimE.split {a b : List Nat} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimE p s (.prim .split [x, y]) (Js.split a b) := by
  refine sim_prim (args2 hx hy) ?_
  rintro h _ ⟨_, _, rfl, rfl, rfl⟩
  exact ⟨.ref h.length, h ++ [.array ((Js.split a b).map .str)], by simp [primV], List.prefix_append _ _, h.length, (Js.split a b).map .str, rfl, by simp, forall_strs _⟩
theorem SimE.reSplit {r ic} {a : List Nat} {xs : List (List Nat)} (hx : SimE p s x a) (h : Js.reSplit r ic a = ok xs) :
    SimE p s (.prim (.reSplit r ic) [x]) xs := by
  refine sim_prim (args1 hx) ?_
  rintro h₀ _ ⟨_, rfl, rfl⟩
  exact ⟨.ref h₀.length, h₀ ++ [.array (xs.map .str)], by simp [primV, h, Result.match.ok], List.prefix_append _ _, h₀.length, xs.map .str, rfl, by simp, forall_strs _⟩
end moreprims

/-! Statements -/

def Wp (p : Prog) (s : St) (c : List Stmt) (Φ : Cmp → St → Prop) : Prop := ∃ r s', ExecsL p s c r s' ∧ Φ r s'
def WpRun (p : Prog) (fn : Fn) (a : List Val) (h : Heap) (Ψ : Val → St → Prop) : Prop :=
  ∃ v s', Runs p fn a h v s' ∧ Ψ v s'

/-- After a branch, run what follows it, unless the branch exited. -/
def Seq (p : Prog) (cs : List Stmt) (Φ : Cmp → St → Prop) (r : Cmp) (s : St) : Prop :=
  if r = .normal then Wp p s cs Φ else Φ r s

def Base (h : Heap) (s : St) : Prop := h <+: s.heap
def Ret {α} [TyRep α] (h : Heap) (a : α) (c : Cmp) (s : St) : Prop :=
  ∃ v, c = .ret v ∧ h <+: s.heap ∧ rep s.heap a v
theorem wprun' {p fn a h α} {_ : TyRep α} {r : α} (hb : Wp p ⟨fn.env0 a, h⟩ fn.body (Ret h r)) :
    WpRun p fn a h fun v s => h <+: s.heap ∧ rep s.heap r v := by
  obtain ⟨c, s', he, v, rfl, hr⟩ := hb; exact ⟨_, _, Runs.of he, hr⟩

/-- `Φ` accepts returning `a`. -/
def Post {α} [TyRep α] (Φ : Cmp → St → Prop) (h : Heap) (a : α) : Prop :=
  ∀ v s, h <+: s.heap → rep s.heap a v → Φ (.ret v) s
theorem post_ret {α} {_ : TyRep α} {h : Heap} {a : α} : Post (Ret h a) h a := fun v _ hb hr => ⟨v, rfl, hb, hr⟩
theorem post_seq {α} {_ : TyRep α} {p cs Φ h} {a : α} (k : Post Φ h a) : Post (Seq p cs Φ) h a := fun v s hb hr => by
  simpa [Seq] using k v s hb hr

theorem step_set {p s x e cs Φ α} {_ : TyRep α} {a : α} (he : SimE p s e a)
    (k : ∀ s', V s' x a → Upd s s' x → Wp p s' cs Φ) : Wp p s (.set x e :: cs) Φ := by
  obtain ⟨v, s₂, ev, h₂, rv⟩ := he s (Ext.refl _)
  obtain ⟨r, s₃, hrest, hΦ⟩ := k { s₂ with env := s₂.env.put x v } ⟨v, by simp [Env.put], rv⟩
    ⟨h₂.2, fun y hy => by simp [Env.put, hy, h₂.1]⟩
  exact ⟨r, s₃, ExecsL.cons_normal (Execs.set ev) hrest, hΦ⟩

/-- `let x;`: the variable holds `undefined`, and the typed function has no value for it until
the first assignment, which sets it again. -/
theorem step_dead {p s x cs Φ} (k : ∀ s', Upd s s' x → Wp p s' cs Φ) : Wp p s (.set x (.lit .undef) :: cs) Φ :=
  step_set (α := Opt .undef Js.Num) (a := Option.none) (SimE.lit_undef (by simp [nothingOk])) (fun s' _ u => k s' u)

theorem step_expr {p s e cs Φ α} {_ : TyRep α} {a : α} (he : SimE p s e a)
    (k : ∀ s', Ext s s' → Wp p s' cs Φ) : Wp p s (.expr e :: cs) Φ := by
  obtain ⟨v, s₂, ev, h₂, rv⟩ := he s (Ext.refl _)
  obtain ⟨r, s₃, hrest, hΦ⟩ := k s₂ h₂
  exact ⟨r, s₃, ExecsL.cons_normal (Execs.expr ev) hrest, hΦ⟩

theorem step_ret {p s e cs Φ h α} {_ : TyRep α} {a : α} (ho : Post Φ h a) (hb : Base h s) (he : SimE p s e a) :
    Wp p s (.ret e :: cs) Φ := by
  obtain ⟨v, s₂, ev, h₂, rv⟩ := he s (Ext.refl _)
  exact ⟨_, s₂, ExecsL.cons_exit (Execs.ret ev) (by simp), ho v s₂ (List.IsPrefix.trans hb h₂.2) rv⟩

theorem step_nil {p s cs Φ} (k : Wp p s cs Φ) : Wp p s [] (Seq p cs Φ) :=
  ⟨.normal, s, ExecsL.nil _ _, by simpa [Seq] using k⟩

theorem step_ite {p s c t e cs Φ P} (hc : SimB p s c P)
    (ht : P → ∀ s', Ext s s' → Wp p s' t (Seq p cs Φ))
    (hf : ¬P → ∀ s', Ext s s' → Wp p s' e (Seq p cs Φ)) : Wp p s (.ite c t e :: cs) Φ := by
  obtain ⟨v, s₂, ev, h₂, hv⟩ := hc s (Ext.refl _)
  cases htv : truthy v
  · have hn : ¬P := fun hp => by simp [hv.mpr hp] at htv
    obtain ⟨r, s₃, ht', hΦ⟩ := hf hn s₂ h₂
    by_cases hr : r = .normal
    · subst hr
      simp only [Seq, ite_true] at hΦ
      obtain ⟨r', s₄, hrest, hΦ'⟩ := hΦ
      exact ⟨r', s₄, ExecsL.cons_normal (Execs.ite_false ev htv ht') hrest, hΦ'⟩
    · simp only [Seq, if_neg hr] at hΦ
      exact ⟨r, s₃, ExecsL.cons_exit (Execs.ite_false ev htv ht') hr, hΦ⟩
  · have hp : P := hv.mp htv
    obtain ⟨r, s₃, ht', hΦ⟩ := ht hp s₂ h₂
    by_cases hr : r = .normal
    · subst hr
      simp only [Seq, ite_true] at hΦ
      obtain ⟨r', s₄, hrest, hΦ'⟩ := hΦ
      exact ⟨r', s₄, ExecsL.cons_normal (Execs.ite_true ev htv ht') hrest, hΦ'⟩
    · simp only [Seq, if_neg hr] at hΦ
      exact ⟨r, s₃, ExecsL.cons_exit (Execs.ite_true ev htv ht') hr, hΦ⟩

theorem wprun {p fn a h Ψ}
    (hb : Wp p ⟨fn.env0 a, h⟩ fn.body fun c s => ∃ v, c = .ret v ∧ Ψ v s) : WpRun p fn a h Ψ := by
  obtain ⟨c, s', he, v, rfl, hr⟩ := hb; exact ⟨_, _, Runs.of he, hr⟩

/-! Callbacks. `Cb` says the callback's body simulates `f` on any argument, in any extension
of the current state, and in the caller's variables. -/

def Cb (p : Prog) (s : St) (fn : Fn) (x : String) {α β} [TyRep α] [TyRep β] (f : α → Result β) : Prop :=
  ∀ s', Ext s s' → ∀ w a r, rep s'.heap a w → f a = ok r → Wp p ⟨s'.env.put x w, s'.heap⟩ fn.body (Ret s'.heap r)

def Hr (p : Prog) (k : Hof) (fn : Fn) (x : String) (env : Env) (l n i : Nat) (out : List Val) (h : Heap) (v : Val) (t : St) : Prop :=
  ∃ F, ∀ f, F ≤ f → hofRun f p k fn x env l n i out h = .ok v t

theorem Evals.hof {p s k a g fn x l vs s₂ v t} (he : Evals p s a (.ref l) s₂) (hg : p g = Option.some fn) (hp : fn.params = [x])
    (hl : s₂.heap[l]? = some (.array vs)) (hr : Hr p k fn x s₂.env l vs.length 0 [] s₂.heap v t) :
    Evals p s (.hof k a g) v { s₂ with heap := t.heap } := by
  obtain ⟨F, hF⟩ := he
  obtain ⟨G, hG⟩ := hr
  refine ⟨F + G + 1, fun f hf => ?_⟩
  obtain ⟨d, rfl, hd⟩ := succ_of_le hf
  simp only [eval, hF d (by omega), hg, hl, hp, hG d (by omega)]

theorem forall2_snoc {α β} {R : α → β → Prop} {a b : List _} {x y} (h : List.Forall₂ R a b) (r : R x y) :
    List.Forall₂ R (a ++ [x]) (b ++ [y]) := by
  induction h with
  | nil => exact .cons r .nil
  | cons hab _ ih => exact .cons hab ih

/-- The step all callback methods share: a turn, then the rest. -/
theorem drop_cons {vs : List Val} {i w tail} (h : vs.drop i = w :: tail) : vs[i]? = some w ∧ vs.drop (i + 1) = tail := by
  constructor
  · have : (vs.drop i)[0]? = some w := by rw [h]; rfl
    simpa using this
  · have := congrArg List.tail h
    simpa [List.tail_drop] using this
theorem drop_nil {vs : List Val} {i} (h : vs.drop i = []) : vs.length ≤ i := List.drop_eq_nil_iff.mp h

section hofs
variable {p : Prog} {s : St} {fn : Fn} {x : String} {env : Env} {l : Nat} {vs : List Val}
variable {α β} [TyRep α] [TyRep β]

theorem bind_eq {γ δ : Type} {m : Result γ} {f : γ → Result δ} {r : δ} (h : Aeneas.Std.bind m f = ok r) : ∃ a, m = ok a ∧ f a = ok r :=
  bind_ok_inv' h

/-- Runs one callback and hands back the results the induction needs. -/
theorem turn {f : α → Result β} {h : Heap} {w a r} (henv : s.env = env) (hpre : s.heap <+: h)
    (hcb : Cb p s fn x f) (hw : rep h a w) (hf : f a = ok r) :
    ∃ v t, ExecsL p ⟨env.put x w, h⟩ fn.body (.ret v) t ∧ h <+: t.heap ∧ rep t.heap r v := by
  obtain ⟨c, t, he, v, rfl, hp, rv⟩ := hcb ⟨env, h⟩ ⟨henv.symm, hpre⟩ w a r hw hf
  exact ⟨v, t, he, hp, rv⟩

theorem hof_map {f : α → Result β} (henv : s.env = env) (hcb : Cb p s fn x f) :
    ∀ (xs : List α) i h (out : List Val) (done ys : List β), s.heap <+: h → h[l]? = some (.array vs) →
      List.Forall₂ (rep h) xs (vs.drop i) → List.Forall₂ (rep h) done out → Js.map f xs = ok ys →
      ∃ v t, Hr p .map fn x env l vs.length i out h v t ∧ h <+: t.heap ∧ rep t.heap (done ++ ys) v := by
  intro xs
  induction xs with
  | nil =>
    intro i h out done ys hpre hl hf hd hm
    have hn := drop_nil (List.forall₂_nil_left_iff.mp hf)
    have : ys = [] := by simpa [Js.map] using hm.symm
    subst this
    refine ⟨.ref h.length, ⟨env, h ++ [.array out]⟩, ⟨1, fun f hf' => ?_⟩, List.prefix_append _ _, h.length, out, rfl, by simp, ?_⟩
    · obtain ⟨g, rfl, -⟩ := succ_of_le hf'
      simp [hofRun, hn]
    · simpa using hd.imp fun _ _ r => mono (List.prefix_append _ _) r
  | cons q rest ih =>
    intro i h out done ys hpre hl hf hd hm
    obtain ⟨w, tail, hq, ht, hdrop⟩ := List.forall₂_cons_left_iff.mp hf
    obtain ⟨hi, hd'⟩ := drop_cons hdrop
    have hlt : ¬ vs.length ≤ i := fun hle => by simp [List.getElem?_eq_none hle] at hi
    obtain ⟨y, hy, hm'⟩ := bind_eq (show Aeneas.Std.bind (f q) _ = ok ys from hm)
    obtain ⟨ys', hys, hm''⟩ := bind_eq hm'
    have hyy : ys = y :: ys' := by simpa using hm''.symm
    subst hyy
    obtain ⟨v, t, he, hpt, rv⟩ := turn henv hpre hcb hq hy
    obtain ⟨v', t', hr, hpt', rv'⟩ := ih (i + 1) t.heap (out ++ [v]) (done ++ [y]) ys' (hpre.trans hpt) (lookup_mono hpt hl)
      (hd' ▸ ht.imp fun _ _ r => mono hpt r) (forall2_snoc (hd.imp fun _ _ r => mono hpt r) rv) hys
    refine ⟨v', t', ?_, hpt.trans hpt', by simpa using rv'⟩
    obtain ⟨F, hF⟩ := he
    obtain ⟨G, hG⟩ := hr
    refine ⟨F + G + 1, fun f hf' => ?_⟩
    obtain ⟨g, rfl, hg⟩ := succ_of_le hf'
    simp only [hofRun, if_neg hlt, hl, hi, hF g (by omega), hG g (by omega)]

theorem hof_filter {f : α → Result Bool} (henv : s.env = env) (hcb : Cb p s fn x f) :
    ∀ (xs : List α) i h (out : List Val) (done ys : List α), s.heap <+: h → h[l]? = some (.array vs) →
      List.Forall₂ (rep h) xs (vs.drop i) → List.Forall₂ (rep h) done out → Js.filter f xs = ok ys →
      ∃ v t, Hr p .filter fn x env l vs.length i out h v t ∧ h <+: t.heap ∧ rep t.heap (done ++ ys) v := by
  intro xs
  induction xs with
  | nil =>
    intro i h out done ys hpre hl hf hd hm
    have hn := drop_nil (List.forall₂_nil_left_iff.mp hf)
    have : ys = [] := by simpa [Js.filter] using hm.symm
    subst this
    refine ⟨.ref h.length, ⟨env, h ++ [.array out]⟩, ⟨1, fun f hf' => ?_⟩, List.prefix_append _ _, h.length, out, rfl, by simp, ?_⟩
    · obtain ⟨g, rfl, -⟩ := succ_of_le hf'
      simp [hofRun, hn]
    · simpa using hd.imp fun _ _ r => mono (List.prefix_append _ _) r
  | cons q rest ih =>
    intro i h out done ys hpre hl hf hd hm
    obtain ⟨w, tail, hq, ht, hdrop⟩ := List.forall₂_cons_left_iff.mp hf
    obtain ⟨hi, hd'⟩ := drop_cons hdrop
    have hlt : ¬ vs.length ≤ i := fun hle => by simp [List.getElem?_eq_none hle] at hi
    obtain ⟨keep, hy, hm'⟩ := bind_eq (show Aeneas.Std.bind (f q) _ = ok ys from hm)
    obtain ⟨ys', hys, hm''⟩ := bind_eq hm'
    have hyy : ys = (if keep then q :: ys' else ys') := by simpa using hm''.symm
    subst hyy
    obtain ⟨v, t, he, hpt, rv⟩ := turn henv hpre hcb hq hy
    have hv : v = .bool keep := rv
    subst hv
    have hq' := mono hpt hq
    have hdt := hd.imp fun _ _ r => mono hpt r
    obtain ⟨v', t', hr, hpt', rv'⟩ := ih (i + 1) t.heap (if keep then out ++ [w] else out) (if keep then done ++ [q] else done) ys' (hpre.trans hpt) (lookup_mono hpt hl)
      (hd' ▸ ht.imp fun _ _ r => mono hpt r) (by cases keep <;> simp [hdt, forall2_snoc hdt hq']) hys
    refine ⟨v', t', ?_, hpt.trans hpt', by cases keep <;> simpa using rv'⟩
    obtain ⟨F, hF⟩ := he
    obtain ⟨G, hG⟩ := hr
    refine ⟨F + G + 1, fun f hf' => ?_⟩
    obtain ⟨g, rfl, hg⟩ := succ_of_le hf'
    have hT : truthy (.bool keep) = keep := rfl
    simp only [hofRun, if_neg hlt, hl, hi, hF g (by omega), hT]
    exact hG g (by omega)

theorem hof_some {f : α → Result Bool} (henv : s.env = env) (hcb : Cb p s fn x f) :
    ∀ (xs : List α) i h (out : List Val) (r : Bool), s.heap <+: h → h[l]? = some (.array vs) →
      List.Forall₂ (rep h) xs (vs.drop i) → Js.some_ f xs = ok r →
      ∃ v t, Hr p .some fn x env l vs.length i out h v t ∧ h <+: t.heap ∧ rep t.heap r v := by
  intro xs
  induction xs with
  | nil =>
    intro i h out r hpre hl hf hm
    have hn := drop_nil (List.forall₂_nil_left_iff.mp hf)
    have : r = false := by simpa [Js.some_] using hm.symm
    subst this
    refine ⟨_, ⟨env, h⟩, ⟨1, fun f hf' => ?_⟩, List.prefix_refl _, rfl⟩
    obtain ⟨g, rfl, -⟩ := succ_of_le hf'
    simp [hofRun, hn]
  | cons q rest ih =>
    intro i h out r hpre hl hf hm
    obtain ⟨w, tail, hq, ht, hdrop⟩ := List.forall₂_cons_left_iff.mp hf
    obtain ⟨hi, hd'⟩ := drop_cons hdrop
    have hlt : ¬ vs.length ≤ i := fun hle => by simp [List.getElem?_eq_none hle] at hi
    obtain ⟨hit, hy, hm'⟩ := bind_eq (show Aeneas.Std.bind (f q) _ = ok r from hm)
    obtain ⟨v, t, he, hpt, rv⟩ := turn henv hpre hcb hq hy
    have hv : v = .bool hit := rv
    subst hv
    obtain ⟨F, hF⟩ := he
    cases hit with
    | true =>
      have : r = true := by simpa using hm'.symm
      subst this
      refine ⟨_, ⟨env, t.heap⟩, ⟨F + 1, fun f hf' => ?_⟩, hpt, rfl⟩
      obtain ⟨g, rfl, hg⟩ := succ_of_le hf'
      simp [hofRun, hlt, hl, hi, hF g hg, truthy]
    | false =>
      obtain ⟨v', t', ⟨G, hG⟩, hpt', rv'⟩ := ih (i + 1) t.heap out r (hpre.trans hpt) (lookup_mono hpt hl)
        (hd' ▸ ht.imp fun _ _ r => mono hpt r) (by simpa using hm')
      refine ⟨v', t', ⟨F + G + 1, fun f hf' => ?_⟩, hpt.trans hpt', rv'⟩
      obtain ⟨g, rfl, hg⟩ := succ_of_le hf'
      simp [hofRun, hlt, hl, hi, hF g (by omega), truthy, hG g (by omega)]

theorem hof_every {f : α → Result Bool} (henv : s.env = env) (hcb : Cb p s fn x f) :
    ∀ (xs : List α) i h (out : List Val) (r : Bool), s.heap <+: h → h[l]? = some (.array vs) →
      List.Forall₂ (rep h) xs (vs.drop i) → Js.every f xs = ok r →
      ∃ v t, Hr p .every fn x env l vs.length i out h v t ∧ h <+: t.heap ∧ rep t.heap r v := by
  intro xs
  induction xs with
  | nil =>
    intro i h out r hpre hl hf hm
    have hn := drop_nil (List.forall₂_nil_left_iff.mp hf)
    have : r = true := by simpa [Js.every] using hm.symm
    subst this
    refine ⟨_, ⟨env, h⟩, ⟨1, fun f hf' => ?_⟩, List.prefix_refl _, rfl⟩
    obtain ⟨g, rfl, -⟩ := succ_of_le hf'
    simp [hofRun, hn]
  | cons q rest ih =>
    intro i h out r hpre hl hf hm
    obtain ⟨w, tail, hq, ht, hdrop⟩ := List.forall₂_cons_left_iff.mp hf
    obtain ⟨hi, hd'⟩ := drop_cons hdrop
    have hlt : ¬ vs.length ≤ i := fun hle => by simp [List.getElem?_eq_none hle] at hi
    obtain ⟨hit, hy, hm'⟩ := bind_eq (show Aeneas.Std.bind (f q) _ = ok r from hm)
    obtain ⟨v, t, he, hpt, rv⟩ := turn henv hpre hcb hq hy
    have hv : v = .bool hit := rv
    subst hv
    obtain ⟨F, hF⟩ := he
    cases hit with
    | false =>
      have : r = false := by simpa using hm'.symm
      subst this
      refine ⟨_, ⟨env, t.heap⟩, ⟨F + 1, fun f hf' => ?_⟩, hpt, rfl⟩
      obtain ⟨g, rfl, hg⟩ := succ_of_le hf'
      simp [hofRun, hlt, hl, hi, hF g hg, truthy]
    | true =>
      obtain ⟨v', t', ⟨G, hG⟩, hpt', rv'⟩ := ih (i + 1) t.heap out r (hpre.trans hpt) (lookup_mono hpt hl)
        (hd' ▸ ht.imp fun _ _ r => mono hpt r) (by simpa using hm')
      refine ⟨v', t', ⟨F + G + 1, fun f hf' => ?_⟩, hpt.trans hpt', rv'⟩
      obtain ⟨g, rfl, hg⟩ := succ_of_le hf'
      simp [hofRun, hlt, hl, hi, hF g (by omega), truthy, hG g (by omega)]

theorem hof_find {f : α → Result Bool} (henv : s.env = env) (hcb : Cb p s fn x f) :
    ∀ (xs : List α) i h (out : List Val) (r : Option α), s.heap <+: h → h[l]? = some (.array vs) →
      List.Forall₂ (rep h) xs (vs.drop i) → Js.find f xs = ok r →
      ∃ v t, Hr p .find fn x env l vs.length i out h v t ∧ h <+: t.heap ∧ rep (α := Opt .undef α) t.heap r v := by
  intro xs
  induction xs with
  | nil =>
    intro i h out r hpre hl hf hm
    have hn := drop_nil (List.forall₂_nil_left_iff.mp hf)
    have : r = none := by simpa [Js.find] using hm.symm
    subst this
    refine ⟨.undef, ⟨env, h⟩, ⟨1, fun f hf' => ?_⟩, List.prefix_refl _, rfl⟩
    obtain ⟨g, rfl, -⟩ := succ_of_le hf'
    simp [hofRun, hn]
  | cons q rest ih =>
    intro i h out r hpre hl hf hm
    obtain ⟨w, tail, hq, ht, hdrop⟩ := List.forall₂_cons_left_iff.mp hf
    obtain ⟨hi, hd'⟩ := drop_cons hdrop
    have hlt : ¬ vs.length ≤ i := fun hle => by simp [List.getElem?_eq_none hle] at hi
    obtain ⟨hit, hy, hm'⟩ := bind_eq (show Aeneas.Std.bind (f q) _ = ok r from hm)
    obtain ⟨v, t, he, hpt, rv⟩ := turn henv hpre hcb hq hy
    have hv : v = .bool hit := rv
    subst hv
    obtain ⟨F, hF⟩ := he
    cases hit with
    | true =>
      have : r = some q := by simpa using hm'.symm
      subst this
      refine ⟨w, ⟨env, t.heap⟩, ⟨F + 1, fun f hf' => ?_⟩, hpt, mono hpt hq⟩
      obtain ⟨g, rfl, hg⟩ := succ_of_le hf'
      simp [hofRun, hlt, hl, hi, hF g hg, truthy]
    | false =>
      obtain ⟨v', t', ⟨G, hG⟩, hpt', rv'⟩ := ih (i + 1) t.heap out r (hpre.trans hpt) (lookup_mono hpt hl)
        (hd' ▸ ht.imp fun _ _ r => mono hpt r) (by simpa using hm')
      refine ⟨v', t', ⟨F + G + 1, fun f hf' => ?_⟩, hpt.trans hpt', rv'⟩
      obtain ⟨g, rfl, hg⟩ := succ_of_le hf'
      simp [hofRun, hlt, hl, hi, hF g (by omega), truthy, hG g (by omega)]
theorem mk_ok_val {v : Int} {r : Js.Num} (h : Js.mk v = ok r) : r.val = v := by
  unfold Js.mk at h
  split at h
  · simp only [ok.injEq] at h; subst h; rfl
  · simp at h
theorem hof_findIndex {f : α → Result Bool} (henv : s.env = env) (hcb : Cb p s fn x f) :
    ∀ (xs : List α) i h (out : List Val) (r : Js.Num), s.heap <+: h → h[l]? = some (.array vs) →
      List.Forall₂ (rep h) xs (vs.drop i) → Js.findIndexFrom f xs i = ok r →
      ∃ v t, Hr p .findIndex fn x env l vs.length i out h v t ∧ h <+: t.heap ∧ rep t.heap r v := by
  intro xs
  induction xs with
  | nil =>
    intro i h out r hpre hl hf hm
    have hn := drop_nil (List.forall₂_nil_left_iff.mp hf)
    have hr : r.val = -1 := mk_ok_val (v := -1) hm
    refine ⟨.num (F64.ofInt (-1)), ⟨env, h⟩, ⟨1, fun f hf' => ?_⟩, List.prefix_refl _, _, rfl, by rw [hr]; exact Or.inl rfl⟩
    obtain ⟨g, rfl, -⟩ := succ_of_le hf'
    simp [hofRun, hn]
  | cons q rest ih =>
    intro i h out r hpre hl hf hm
    obtain ⟨w, tail, hq, ht, hdrop⟩ := List.forall₂_cons_left_iff.mp hf
    obtain ⟨hi, hd'⟩ := drop_cons hdrop
    have hlt : ¬ vs.length ≤ i := fun hle => by simp [List.getElem?_eq_none hle] at hi
    obtain ⟨hit, hy, hm'⟩ := bind_eq (show Aeneas.Std.bind (f q) _ = ok r from hm)
    obtain ⟨v, t, he, hpt, rv⟩ := turn henv hpre hcb hq hy
    have hv : v = .bool hit := rv
    subst hv
    obtain ⟨F, hF⟩ := he
    cases hit with
    | true =>
      have hr : r.val = i := mk_ok_val (by simpa using hm')
      refine ⟨.num (F64.ofInt i), ⟨env, t.heap⟩, ⟨F + 1, fun f hf' => ?_⟩, hpt, _, rfl, by rw [hr]; exact Or.inl rfl⟩
      obtain ⟨g, rfl, hg⟩ := succ_of_le hf'
      simp [hofRun, hlt, hl, hi, hF g hg, truthy]
    | false =>
      obtain ⟨v', t', ⟨G, hG⟩, hpt', rv'⟩ := ih (i + 1) t.heap out r (hpre.trans hpt) (lookup_mono hpt hl)
        (hd' ▸ ht.imp fun _ _ r => mono hpt r) (by simpa using hm')
      refine ⟨v', t', ⟨F + G + 1, fun f hf' => ?_⟩, hpt.trans hpt', rv'⟩
      obtain ⟨g, rfl, hg⟩ := succ_of_le hf'
      simp [hofRun, hlt, hl, hi, hF g (by omega), truthy, hG g (by omega)]
end hofs

/-- Enters a callback method: reads the array, then runs the turns. -/
theorem sim_hof {p s k a g fn x α γ} {_ : TyRep α} {_ : TyRep γ} {xs : List α} {r : γ} (hx : SimE p s a xs)
    (hg : p g = some fn) (hparams : fn.params = [x])
    (hrun : ∀ s₂ l vs, Ext s s₂ → s₂.heap[l]? = some (.array vs) → List.Forall₂ (rep s₂.heap) xs vs →
      ∃ v t, Hr p k fn x s₂.env l vs.length 0 [] s₂.heap v t ∧ s₂.heap <+: t.heap ∧ rep t.heap r v) :
    SimE p s (.hof k a g) r := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, l, vs, rfl, hl, hf⟩ := hx s₁ h₁
  obtain ⟨v', t, hr, hpt, rv⟩ := hrun s₂ l vs (h₁.trans h₂) hl hf
  exact ⟨v', { s₂ with heap := t.heap }, Evals.hof e hg hparams hl hr, h₂.trans ⟨rfl, hpt⟩, rv⟩

section hofrules
variable {p : Prog} {s : St} {a : Expr} {g : String} {fn : Fn} {x : String} {α β} {_ : TyRep α} {_ : TyRep β}
theorem SimE.map {xs : List α} {f : α → Result β} {ys} (hx : SimE p s a xs) (h : Js.map f xs = ok ys) (hg : p g = Option.some fn) (hp : fn.params = [x])
    (hcb : Cb p s fn x f) : SimE p s (.hof .map a g) ys :=
  sim_hof hx hg hp fun s₂ _ _ hx' hl hf => by
    have hc : Cb p ⟨s₂.env, s₂.heap⟩ fn x f := fun s' e => hcb s' (Ext.trans hx' e)
    simpa using hof_map (env := s₂.env) (done := []) (out := []) rfl hc xs 0 s₂.heap _ (List.prefix_refl _) hl (by simpa using hf) .nil h
theorem SimE.filter {xs : List α} {f : α → Result Bool} {ys} (hx : SimE p s a xs) (h : Js.filter f xs = ok ys) (hg : p g = Option.some fn) (hp : fn.params = [x])
    (hcb : Cb p s fn x f) : SimE p s (.hof .filter a g) ys :=
  sim_hof hx hg hp fun s₂ _ _ hx' hl hf => by
    have hc : Cb p ⟨s₂.env, s₂.heap⟩ fn x f := fun s' e => hcb s' (Ext.trans hx' e)
    simpa using hof_filter (env := s₂.env) (done := []) (out := []) rfl hc xs 0 s₂.heap _ (List.prefix_refl _) hl (by simpa using hf) .nil h
theorem SimE.some_ {xs : List α} {f : α → Result Bool} {r} (hx : SimE p s a xs) (h : Js.some_ f xs = ok r) (hg : p g = Option.some fn) (hp : fn.params = [x])
    (hcb : Cb p s fn x f) : SimE p s (.hof .some a g) r :=
  sim_hof hx hg hp fun s₂ _ _ hx' hl hf => by
    have hc : Cb p ⟨s₂.env, s₂.heap⟩ fn x f := fun s' e => hcb s' (Ext.trans hx' e)
    exact hof_some (env := s₂.env) rfl hc xs 0 s₂.heap [] r (List.prefix_refl _) hl (by simpa using hf) h
theorem SimE.every {xs : List α} {f : α → Result Bool} {r} (hx : SimE p s a xs) (h : Js.every f xs = ok r) (hg : p g = Option.some fn) (hp : fn.params = [x])
    (hcb : Cb p s fn x f) : SimE p s (.hof .every a g) r :=
  sim_hof hx hg hp fun s₂ _ _ hx' hl hf => by
    have hc : Cb p ⟨s₂.env, s₂.heap⟩ fn x f := fun s' e => hcb s' (Ext.trans hx' e)
    exact hof_every (env := s₂.env) rfl hc xs 0 s₂.heap [] r (List.prefix_refl _) hl (by simpa using hf) h
theorem SimE.find {xs : List α} {f : α → Result Bool} {r} (hx : SimE p s a xs) (h : Js.find f xs = ok r) (hg : p g = Option.some fn) (hp : fn.params = [x])
    (hcb : Cb p s fn x f) : SimE (α := Opt .undef α) p s (.hof .find a g) r :=
  sim_hof hx hg hp fun s₂ _ _ hx' hl hf => by
    have hc : Cb p ⟨s₂.env, s₂.heap⟩ fn x f := fun s' e => hcb s' (Ext.trans hx' e)
    exact hof_find (env := s₂.env) rfl hc xs 0 s₂.heap [] r (List.prefix_refl _) hl (by simpa using hf) h
theorem SimE.findIndex {xs : List α} {f : α → Result Bool} {r : Js.Num} (hx : SimE p s a xs) (h : Js.findIndex f xs = ok r) (hg : p g = Option.some fn) (hp : fn.params = [x])
    (hcb : Cb p s fn x f) : SimE p s (.hof .findIndex a g) r :=
  sim_hof hx hg hp fun s₂ _ _ hx' hl hf => by
    have hc : Cb p ⟨s₂.env, s₂.heap⟩ fn x f := fun s' e => hcb s' (Ext.trans hx' e)
    exact hof_findIndex (env := s₂.env) rfl hc xs 0 s₂.heap [] r (List.prefix_refl _) hl (by simpa using hf) h
theorem SimE.append {b : Expr} {xs : List α} {y : α} (hx : SimE p s a xs) (hy : SimE p s b y) :
    SimE p s (.prim .append [a, b]) (xs ++ [y]) := by
  refine sim_prim (args2 hx hy) ?_
  rintro h _ ⟨_, w, rfl, ⟨l, vs, rfl, hl, hf⟩, rw⟩
  refine ⟨.ref h.length, h ++ [.array (vs ++ [w])], by simp [primV, hl], List.prefix_append _ _, h.length, vs ++ [w], rfl, by simp, ?_⟩
  exact forall2_snoc (hf.imp fun _ _ r => mono (List.prefix_append _ _) r) (mono (List.prefix_append _ _) rw)
end hofrules

/-! Loops. A loop body may assign the variables in `W`; everything else is framed out. -/

def Fr (s0 s : St) (W : List String) : Prop := s0.heap <+: s.heap ∧ ∀ y, y ∉ W → s.env y = s0.env y
theorem Fr.refl (s W) : Fr s s W := ⟨List.prefix_refl _, fun _ _ => rfl⟩
theorem Fr.upd {s0 s s' W x} (f : Fr s0 s W) (k : Upd s s' x) (hx : x ∈ W) : Fr s0 s' W :=
  ⟨f.1.trans k.1, fun y hy => by rw [k.2 y (fun e => hy (e ▸ hx))]; exact f.2 y hy⟩
theorem Fr.ext {s0 s s' W} (f : Fr s0 s W) (k : Ext s s') : Fr s0 s' W :=
  ⟨f.1.trans k.2, fun y hy => by rw [k.1]; exact f.2 y hy⟩
theorem Fr.trans {a b c W} (f : Fr a b W) (g : Fr b c W) : Fr a c W :=
  ⟨f.1.trans g.1, fun y hy => by rw [g.2 y hy]; exact f.2 y hy⟩
theorem V.fr {s0 s W y α} {_ : TyRep α} {a : α} (k : Fr s0 s W) (hy : y ∉ W) (h : V s0 y a) : V s y a := by
  obtain ⟨v, he, hr⟩ := h
  exact ⟨v, by rw [k.2 y hy]; exact he, mono k.1 hr⟩

/-- What the end of a loop body must establish, given what the typed step returned. -/
def LoopQ {T S σ β : Type} (mk : List T → σ → S) (R : σ → St → Prop) (Zb : β → St → Prop) (Zr : β → Val → St → Prop)
    (rest : List T) (y : ControlFlow S β) (c : Cmp) (s : St) : Prop :=
  match y with
  | .cont st => ∃ a, st = mk rest a ∧ (c = .normal ∨ c = .cont) ∧ R a s
  | .done r => (c = .brk ∧ Zb r s) ∨ ∃ v, c = .ret v ∧ Zr r v s

theorem Iterates.cont {p x l i b s xs item s₁ r s₂} (hl : s.heap[l]? = some (.array xs))
    (hi : xs[i]? = some item) (he : ExecsL p { s with env := s.env.put x item } b .cont s₁)
    (ht : Iterates p x (.ref l) (i + 1) b s₁ r s₂) : Iterates p x (.ref l) i b s r s₂ := by
  obtain ⟨F, hF⟩ := he
  obtain ⟨G, hG⟩ := ht
  exact ⟨F + G + 1, fun f hf => by
    obtain ⟨g, rfl, hg⟩ := succ_of_le hf
    simp only [iterate, hl, hi, hF g (by omega), hG g (by omega)]⟩

theorem sim_for {T S σ β : Type} {_ : TyRep T} {p x l vs body h} {mk : List T → σ → S} {B : S → Result (ControlFlow S β)}
    {R : σ → St → Prop} {Zb : β → St → Prop} {Zr : β → Val → St → Prop}
    (hpre : ∀ a s, R a s → h <+: s.heap) (harr : h[l]? = some (.array vs))
    (hnil : ∀ a s y, R a s → B (mk [] a) = ok y → ∃ r, y = .done r ∧ Zb r s)
    (hcons : ∀ q rest a s w y, R a s → rep s.heap q w → B (mk (q :: rest) a) = ok y →
      Wp p { s with env := s.env.put x w } body (LoopQ mk R Zb Zr rest y)) :
    ∀ (rest : List T) i a s r, List.Forall₂ (rep h) rest (vs.drop i) → R a s → loop B (mk rest a) = ok r →
      ∃ c s', Iterates p x (.ref l) i body s c s' ∧ ((c = .normal ∧ Zb r s') ∨ ∃ v, c = .ret v ∧ Zr r v s') := by
  intro rest
  induction rest with
  | nil =>
    intro i a s r hf hR hl
    have hn := drop_nil (List.forall₂_nil_left_iff.mp hf)
    have harr' := lookup_mono (hpre a s hR) harr
    unfold loop at hl
    obtain ⟨y, hb, hrest⟩ := bind_ok_inv' hl
    obtain ⟨r', rfl, hz⟩ := hnil a s y hR hb
    have : r' = r := by simpa using hrest
    subst this
    exact ⟨_, s, Iterates.done harr' (by simpa using hn), Or.inl ⟨rfl, hz⟩⟩
  | cons q rest ih =>
    intro i a s r hf hR hl
    obtain ⟨w, tail, hq, ht, hdrop⟩ := List.forall₂_cons_left_iff.mp hf
    obtain ⟨hi, hd'⟩ := drop_cons hdrop
    have harr' := lookup_mono (hpre a s hR) harr
    unfold loop at hl
    obtain ⟨y, hb, hrest⟩ := bind_ok_inv' hl
    obtain ⟨c, s', he, hQ⟩ := hcons q rest a s w y hR (mono (hpre a s hR) hq) hb
    cases y with
    | cont st =>
      obtain ⟨a', rfl, hc, hR'⟩ := hQ
      have hrest' : loop B (mk rest a') = ok r := by simpa using hrest
      obtain ⟨c', s₂, hit, hz⟩ := ih (i + 1) a' s' r (hd' ▸ ht) hR' hrest'
      rcases hc with rfl | rfl
      · exact ⟨c', s₂, Iterates.next harr' hi he hit, hz⟩
      · exact ⟨c', s₂, Iterates.cont harr' hi he hit, hz⟩
    | done r' =>
      have : r' = r := by simpa using hrest
      subst this
      rcases hQ with ⟨rfl, hz⟩ | ⟨v, rfl, hz⟩
      · exact ⟨_, s', Iterates.brk harr' hi he, Or.inl ⟨rfl, hz⟩⟩
      · exact ⟨_, s', Iterates.exit harr' hi he, Or.inr ⟨v, rfl, hz⟩⟩

/-- Everything after the loop starts from the state `step_for` leaves. -/
theorem step_for {T S σ β : Type} {_ : TyRep T} {p s x e body cs Φ W} {mk : List T → σ → S} {B : S → Result (ControlFlow S β)}
    {R : σ → St → Prop} {Zb : β → St → Prop} {Zr : β → Val → St → Prop} {xs : List T} {a0 : σ} {res : β}
    (hl : loop B (mk xs a0) = ok res) (he : SimE p s e xs) (hinit : ∀ s₂, Ext s s₂ → R a0 s₂)
    (hnil : ∀ a s' y, Fr s s' W → R a s' → B (mk [] a) = ok y → ∃ r, y = .done r ∧ Zb r s')
    (hcons : ∀ q rest a s' w y, Fr s s' W → R a s' → rep s'.heap q w → B (mk (q :: rest) a) = ok y →
      Wp p { s' with env := s'.env.put x w } body
        (LoopQ mk (fun a t => Fr s' t W ∧ R a t) (fun r t => Fr s' t W ∧ Zb r t) (fun r v t => s'.heap <+: t.heap ∧ Zr r v t) rest y))
    (k : ∀ s', Fr s s' W → Zb res s' → Wp p s' cs Φ) (kr : ∀ v s', s.heap <+: s'.heap → Zr res v s' → Φ (.ret v) s') :
    Wp p s (.forOf x e body :: cs) Φ := by
  obtain ⟨v, s₂, ev, h₂, l, vs, rfl, hl', hf⟩ := he s (Ext.refl _)
  have hs₂ : Fr s s₂ W := ⟨h₂.2, fun y _ => by rw [h₂.1]⟩
  have hit := sim_for (h := s₂.heap) (mk := mk) (B := B) (x := x) (p := p) (body := body) (vs := vs) (l := l)
    (R := fun a t => Fr s₂ t W ∧ Fr s t W ∧ R a t) (Zb := fun r t => Fr s t W ∧ Zb r t) (Zr := fun r v t => s.heap <+: t.heap ∧ Zr r v t)
    (fun a t h => h.1.1) hl'
    (fun a t y h hb => by
      obtain ⟨r, rfl, hz⟩ := hnil a t y h.2.1 h.2.2 hb
      exact ⟨r, rfl, h.2.1, hz⟩)
    (fun q rest a t w y h hw hb => by
      obtain ⟨c, s', he', hQ⟩ := hcons q rest a t w y h.2.1 h.2.2 hw hb
      refine ⟨c, s', he', ?_⟩
      cases y with
      | cont st =>
        obtain ⟨a', rfl, hc, hf', hR'⟩ := hQ
        exact ⟨a', rfl, hc, h.1.trans hf', h.2.1.trans hf', hR'⟩
      | done r =>
        rcases hQ with ⟨hb', hf', hz⟩ | ⟨v', hc', hp', hz⟩
        · exact Or.inl ⟨hb', h.2.1.trans hf', hz⟩
        · exact Or.inr ⟨v', hc', h.2.1.1.trans hp', hz⟩)
    xs 0 a0 s₂ res (by simpa using hf) ⟨Fr.refl _ _, hs₂, hinit s₂ h₂⟩ hl
  obtain ⟨c, s', hi, hz⟩ := hit
  have hex : Execs p s (.forOf x e body) c s' := Execs.forOf ev hi
  rcases hz with ⟨rfl, hf', hb⟩ | ⟨w, rfl, hp', hr⟩
  · obtain ⟨r, s₃, hrest, hΦ⟩ := k s' hf' hb
    exact ⟨r, s₃, ExecsL.cons_normal hex hrest, hΦ⟩
  · exact ⟨_, s', ExecsL.cons_exit hex (by simp), kr w s' hp' hr⟩

theorem seq_exit {p cs Φ r s} (hr : r ≠ .normal) (h : Φ r s) : Seq p cs Φ r s := by simpa [Seq, hr] using h
theorem step_brk {p s cs Φ} (h : Φ .brk s) : Wp p s (.brk :: cs) Φ :=
  ⟨_, s, ExecsL.cons_exit (Execs.brk _ _) (by simp), h⟩
theorem step_cont {p s cs Φ} (h : Φ .cont s) : Wp p s (.cont :: cs) Φ := by
  refine ⟨_, s, ExecsL.cons_exit ⟨1, fun f hf => ?_⟩ (by simp), h⟩
  obtain ⟨g, rfl, -⟩ := succ_of_le hf
  simp only [exec]
theorem wp_nil {p s Φ} (h : Φ .normal s) : Wp p s [] Φ := ⟨_, s, ExecsL.nil _ _, h⟩
theorem post_loop {T S σ β : Type} {α} {_ : TyRep α} {mk : List T → σ → S} {R Zb} {Zr : β → Val → St → Prop} {rest r h} {a : α}
    (hz : ∀ v s, h <+: s.heap → rep s.heap a v → Zr r v s) : Post (LoopQ mk R Zb Zr rest (.done r)) h a :=
  fun v s hb hr => Or.inr ⟨v, rfl, hz v s hb hr⟩

/-- Entering a loop body or a callback: one more variable, nothing else changes. -/
theorem enter {p s x w body Φ} (k : ∀ s', Upd s s' x → s'.env x = some w → s'.heap = s.heap → Wp p s' body Φ) :
    Wp p ⟨s.env.put x w, s.heap⟩ body Φ :=
  k _ ⟨List.prefix_refl _, fun y hy => by simp [Env.put, hy]⟩ (by simp [Env.put]) rfl
theorem enter2 {p s y x u w body Φ} (hne : x ≠ y)
    (k : ∀ s₁ s₂, Upd s s₁ y → Upd s₁ s₂ x → s₂.env y = some u → s₂.env x = some w → s₂.heap = s.heap → Wp p s₂ body Φ) :
    Wp p ⟨(s.env.put y u).put x w, s.heap⟩ body Φ :=
  k ⟨s.env.put y u, s.heap⟩ _ ⟨List.prefix_refl _, fun z hz => by simp [Env.put, hz]⟩ ⟨List.prefix_refl _, fun z hz => by simp [Env.put, hz]⟩
    (by simp [Env.put, hne.symm]) (by simp [Env.put]) rfl
theorem V.mk' {s x w α} {_ : TyRep α} {a : α} {h : Heap} (he : s.env x = some w) (hh : s.heap = h) (r : rep h a w) : V s x a :=
  ⟨w, he, hh ▸ r⟩
theorem Fr.sub {a b c : St} {W W2} (f : Fr a b W) (g : Fr b c W2) (hs : ∀ y ∈ W2, y ∈ W) : Fr a c W :=
  ⟨f.1.trans g.1, fun y hy => by rw [g.2 y (fun h => hy (hs y h))]; exact f.2 y hy⟩
theorem base_of {h : Heap} {s : St} (e : s.heap = h) : Base h s := by subst e; exact List.prefix_refl _
theorem V.nil_cast {s x A B} {_ : TyRep A} {_ : TyRep B} (h : V (α := List A) s x []) : V (α := List B) s x [] := by
  obtain ⟨v, e, l, vs, rfl, hl, hf⟩ := h
  have : vs = [] := List.forall₂_nil_left_iff.mp hf
  subst this
  exact ⟨_, e, l, [], rfl, hl, .nil⟩
theorem post_use {α} {_ : TyRep α} {Φ : Cmp → St → Prop} {h s s'} {a : α} {v} (hz : rep s'.heap a v)
    (hp : s.heap <+: s'.heap) (ho : Post Φ h a) (hb : Base h s) : Φ (.ret v) s' := ho v s' (List.IsPrefix.trans hb hp) hz

/-- A step of the typed function that is still to be walked. -/
def Todo {α : Type} (m : Result α) (r : α) : Prop := m = ok r
theorem todo_ok {α : Type} {G : Prop} {a b : α} (k : a = b → G) : Todo (ok a) b → G := fun h => k (by simpa [Todo] using h)
theorem todo_fail {α : Type} {G : Prop} {e} {r : α} : Todo (Result.fail e : Result α) r → G := by
  intro h; simp [Todo] at h
theorem todo_bind {α β : Type} {G : Prop} {x : Result α} {f : α → Result β} {r : β}
    (k : ∀ a, x = ok a → Todo (f a) r → G) : Todo (Aeneas.Std.bind x f) r → G := by
  intro h
  obtain ⟨a, ha, hf⟩ := bind_ok_inv' h
  exact k a ha hf
theorem todo_ite {α : Type} {c : Prop} [Decidable c] {a b : Result α} {r : α} {G : Prop}
    (t : c → Todo a r → G) (f : ¬c → Todo b r → G) : Todo (if c then a else b) r → G := by
  by_cases h : c
  · simp only [Todo, h, ite_true]; exact t h
  · simp only [Todo, h, ite_false]; exact f h
theorem todo_pos {α : Type} {c : Prop} [Decidable c] {a b : Result α} {r : α} {G : Prop} (h : c)
    (t : Todo a r → G) : Todo (if c then a else b) r → G := by
  simp only [Todo, h, ite_true]; exact t
theorem todo_neg {α : Type} {c : Prop} [Decidable c] {a b : Result α} {r : α} {G : Prop} (h : ¬c)
    (t : Todo b r → G) : Todo (if c then a else b) r → G := by
  simp only [Todo, h, ite_false]; exact t

/-- `if (c) x = e`, with both sides joined into one value, so paths don't multiply. The
typed function's `if` is the fact `hj`. -/
theorem step_join {p s c x e e' cs Φ P α} {_ : TyRep α} {tj : α}
    (hc : SimB p s c P) (ht : P → ∀ s', Ext s s' → SimE p s' e tj) (hf : ¬P → ∀ s', Ext s s' → SimE p s' e' tj)
    (k : ∀ s', V s' x tj → Upd s s' x → Wp p s' cs Φ) :
    Wp p s (.ite c [.set x e] [.set x e'] :: cs) Φ := by
  obtain ⟨v, s₂, ev, h₂, hv⟩ := hc s (Ext.refl _)
  have go : ∀ (b : List Stmt) (e₀ : Expr), b = [.set x e₀] → SimE p s₂ e₀ tj →
      ∃ s₃, ExecsL p s₂ b .normal s₃ ∧ V s₃ x tj ∧ Upd s s₃ x := by
    rintro _ e₀ rfl he
    obtain ⟨w, s₃, ew, h₃, rw⟩ := he s₂ (Ext.refl _)
    refine ⟨{ s₃ with env := s₃.env.put x w }, ExecsL.cons_normal (Execs.set ew) (ExecsL.nil _ _), ⟨w, by simp [Env.put], rw⟩,
      h₂.2.trans h₃.2, fun y hy => ?_⟩
    simp [Env.put, hy, h₃.1, h₂.1]
  cases htv : truthy v
  · have hn : ¬P := fun hp => by simp [hv.mpr hp] at htv
    obtain ⟨s₃, eb, hvv, hu⟩ := go _ e' rfl (hf hn s₂ h₂)
    obtain ⟨r, s₄, hrest, hΦ⟩ := k s₃ hvv hu
    exact ⟨r, s₄, ExecsL.cons_normal (Execs.ite_false ev htv eb) hrest, hΦ⟩
  · have hp : P := hv.mp htv
    obtain ⟨s₃, eb, hvv, hu⟩ := go _ e rfl (ht hp s₂ h₂)
    obtain ⟨r, s₄, hrest, hΦ⟩ := k s₃ hvv hu
    exact ⟨r, s₄, ExecsL.cons_normal (Execs.ite_true ev htv eb) hrest, hΦ⟩

theorem step_join1 {p s c x e cs Φ P α} {_ : TyRep α} {tj : α}
    (hc : SimB p s c P) (ht : P → ∀ s', Ext s s' → SimE p s' e tj) (hf : ¬P → V s x tj)
    (k : ∀ s', V s' x tj → Upd s s' x → Wp p s' cs Φ) :
    Wp p s (.ite c [.set x e] [] :: cs) Φ := by
  obtain ⟨v, s₂, ev, h₂, hv⟩ := hc s (Ext.refl _)
  cases htv : truthy v
  · have hn : ¬P := fun hp => by simp [hv.mpr hp] at htv
    have hu : Upd s s₂ x := ⟨h₂.2, fun y _ => by rw [h₂.1]⟩
    obtain ⟨r, s₄, hrest, hΦ⟩ := k s₂ ((hf hn).ext h₂) hu
    exact ⟨r, s₄, ExecsL.cons_normal (Execs.ite_false ev htv (ExecsL.nil _ _)) hrest, hΦ⟩
  · have hp : P := hv.mp htv
    obtain ⟨w, s₃, ew, h₃, rw⟩ := ht hp s₂ h₂ s₂ (Ext.refl _)
    obtain ⟨r, s₄, hrest, hΦ⟩ := k { s₃ with env := s₃.env.put x w } ⟨w, by simp [Env.put], rw⟩
      ⟨h₂.2.trans h₃.2, fun y hy => by simp [Env.put, hy, h₃.1, h₂.1]⟩
    exact ⟨r, s₄, ExecsL.cons_normal (Execs.ite_true ev htv (ExecsL.cons_normal (Execs.set ew) (ExecsL.nil _ _))) hrest, hΦ⟩

/-! `while`, and `for` with a step. One turn is `if (c) body else break`, then the step. -/

/-- The step's end must be a plain fall-through. -/
def WEnd' (Q : Cmp → St → Prop) (c : Cmp) (t : St) : Prop := c = .normal ∧ Q c t
def SeqS (p : Prog) (st : List Stmt) (Ψ : Cmp → St → Prop) (r : Cmp) (t : St) : Prop :=
  match r with
  | .normal | .cont => Wp p t st (WEnd' Ψ)
  | r => Ψ r t

def Wh (p : Prog) (c : Expr) (b st : List Stmt) (s : St) (r : Cmp) (s' : St) : Prop :=
  ∃ F, ∀ f, F ≤ f → whileRun f p c b st s = .ok r s'

theorem execs_single {p s st r s'} (h : ExecsL p s [st] r s') : Execs p s st r s' := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl, hg⟩ := succ_of_le hf
  have h1 := hF (g + 1 + 1) (by omega)
  simp only [execList] at h1
  cases he : exec (g + 1) p s st with
  | ok r' t =>
    rw [he] at h1
    cases r' with
    | normal =>
      simp only [execList] at h1
      exact h1
    | _ => simpa using h1
  | thrown v t => rw [he] at h1; simp at h1
  | stuck => rw [he] at h1; simp at h1

/-- The next thing `whileRun` does after a turn ended with `r` in state `t`. -/
def afterTurn (f : Nat) (p : Prog) (c : Expr) (b st : List Stmt) (r : Cmp) (t : St) : Out Cmp :=
  match r with
  | .normal | .cont => match execList f p t st with
    | .ok .normal s₃ => whileRun f p c b st s₃
    | .ok r s₃ => .ok r s₃
    | .thrown v s₃ => .thrown v s₃
    | .stuck => .stuck
  | .brk => .ok .normal t
  | r => .ok r t

theorem while_turn {g p s c b st r t} (hg : 2 ≤ g) (h : exec (g + 1) p s (.ite c b [.brk]) = .ok r t) :
    whileRun (g + 1) p c b st s = afterTurn g p c b st r t := by
  simp only [exec] at h
  simp only [whileRun]
  cases hev : eval g p s c with
  | ok v s₁ =>
    rw [hev] at h
    simp only at h ⊢
    cases ht : truthy v with
    | true =>
      rw [ht] at h
      simp only [ite_true] at h ⊢
      cases hb : execList g p s₁ b with
      | ok r' t' =>
        rw [hb] at h
        cases h
        cases r <;> rfl
      | thrown v t' => rw [hb] at h; simp at h
      | stuck => rw [hb] at h; simp at h
    | false =>
      rw [ht] at h
      simp only [Bool.false_eq_true, if_false] at h ⊢
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      obtain ⟨g'', rfl⟩ : ∃ g'', g' = g'' + 1 := ⟨g' - 1, by omega⟩
      simp only [execList, exec] at h
      cases h
      rfl
  | thrown v s₁ => rw [hev] at h; simp at h
  | stuck => rw [hev] at h; simp at h

theorem step_while {S β : Type} {p s c body st cs Φ W} {B : S → Result (ControlFlow S β)}
    {R : S → St → Prop} {Zb : β → St → Prop} {Zr : β → Val → St → Prop} {a0 : S} {res : β}
    (hl : loop B a0 = ok res) (hinit : R a0 s)
    (hturn : ∀ a s' y, Fr s s' W → R a s' → B a = ok y →
      Wp p s' [.ite c body [.brk]]
        (SeqS p st (LoopQ (T := Unit) (fun _ a => a) (fun a t => Fr s' t W ∧ R a t) (fun r t => Fr s' t W ∧ Zb r t)
          (fun r v t => s'.heap <+: t.heap ∧ Zr r v t) [] y)))
    (k : ∀ s', Fr s s' W → Zb res s' → Wp p s' cs Φ) (kr : ∀ v s', s.heap <+: s'.heap → Zr res v s' → Φ (.ret v) s') :
    Wp p s (.whileL c body st :: cs) Φ := by
  let Q : S → β → Prop := fun a r => ∀ s', Fr s s' W → R a s' → ∃ c' s₂, Wh p c body st s' c' s₂ ∧
    ((c' = .normal ∧ Fr s s₂ W ∧ Zb r s₂) ∨ ∃ v, c' = .ret v ∧ s.heap <+: s₂.heap ∧ Zr r v s₂)
  -- Turning one turn's result into `whileRun`'s, for all large fuel.
  have base : ∀ {s' r t}, Execs p s' (.ite c body [.brk]) r t → ∃ F, ∀ f, F ≤ f →
      whileRun (f + 1) p c body st s' = afterTurn f p c body st r t := by
    intro s' r t ⟨F, hF⟩
    exact ⟨F + 2, fun f hf => while_turn (by omega) (hF _ (by omega))⟩
  have key : ∀ a r, loop B a = ok r → Q a r := by
    refine loop_ind Q fun a y hy => ?_
    cases y with
    | done r =>
      intro s' hf hR
      obtain ⟨c', t, he, hΦ⟩ := hturn a s' (.done r) hf hR hy
      obtain ⟨F, hF⟩ := base (execs_single he)
      cases c' with
      | normal =>
        obtain ⟨c2, t2, -, ⟨rfl, hq⟩⟩ : ∃ c2 t2, ExecsL p t st c2 t2 ∧ _ := hΦ
        rcases hq with ⟨h, -⟩ | ⟨v, h, -⟩ <;> cases h
      | cont =>
        obtain ⟨c2, t2, -, ⟨rfl, hq⟩⟩ : ∃ c2 t2, ExecsL p t st c2 t2 ∧ _ := hΦ
        rcases hq with ⟨h, -⟩ | ⟨v, h, -⟩ <;> cases h
      | brk =>
        rcases hΦ with ⟨-, hf', hz⟩ | ⟨v, h, -⟩
        · refine ⟨.normal, t, ⟨F + 1, fun f h' => ?_⟩, Or.inl ⟨rfl, hf.trans hf', hz⟩⟩
          obtain ⟨g, rfl, hg⟩ := succ_of_le h'
          rw [hF g hg]; rfl
        · cases h
      | ret v =>
        rcases hΦ with ⟨h, -⟩ | ⟨w, h, hp, hz⟩
        · cases h
        · cases h
          refine ⟨.ret v, t, ⟨F + 1, fun f h' => ?_⟩, Or.inr ⟨v, rfl, hf.1.trans hp, hz⟩⟩
          obtain ⟨g, rfl, hg⟩ := succ_of_le h'
          rw [hF g hg]; rfl
    | cont a' =>
      intro r ih s' hf hR
      obtain ⟨c', t, he, hΦ⟩ := hturn a s' (.cont a') hf hR hy
      obtain ⟨F, hF⟩ := base (execs_single he)
      have go : ∀ (hc : c' = .normal ∨ c' = .cont), Wp p t st (WEnd' (LoopQ (T := Unit) (fun _ a => a) (fun a t => Fr s' t W ∧ R a t) (fun r t => Fr s' t W ∧ Zb r t)
          (fun r v t => s'.heap <+: t.heap ∧ Zr r v t) [] (.cont a'))) →
          ∃ c₃ s₂, Wh p c body st s' c₃ s₂ ∧ ((c₃ = .normal ∧ Fr s s₂ W ∧ Zb r s₂) ∨ ∃ v, c₃ = .ret v ∧ s.heap <+: s₂.heap ∧ Zr r v s₂) := by
        intro hc hw
        obtain ⟨c2, t2, ⟨G, hG⟩, rfl, a2, ha, -, hf2, hR2⟩ := hw
        have ha' : a' = a2 := ha
        subst ha'
        obtain ⟨c3, s₃, ⟨H, hH⟩, hz⟩ := ih t2 (hf.trans hf2) hR2
        refine ⟨c3, s₃, ⟨F + G + H + 1, fun f h' => ?_⟩, hz⟩
        obtain ⟨g, rfl, hg⟩ := succ_of_le h'
        rw [hF g (by omega)]
        rcases hc with rfl | rfl <;> simp only [afterTurn, hG g (by omega), hH g (by omega)]
      cases c' with
      | normal => exact go (Or.inl rfl) hΦ
      | cont => exact go (Or.inr rfl) hΦ
      | brk => obtain ⟨_, -, h, -⟩ := hΦ; rcases h with h | h <;> cases h
      | ret v => obtain ⟨_, -, h, -⟩ := hΦ; rcases h with h | h <;> cases h
  obtain ⟨c', t, ⟨F, hF⟩, hz⟩ := key a0 res hl s (Fr.refl _ _) hinit
  have hex : Execs p s (.whileL c body st) c' t := ⟨F + 1, fun f h' => by
    obtain ⟨g, rfl, hg⟩ := succ_of_le h'
    simp only [exec, hF g hg]⟩
  rcases hz with ⟨rfl, hf', hb⟩ | ⟨w, rfl, hp, hr⟩
  · obtain ⟨r, s₃, hrest, hΦ'⟩ := k t hf' hb
    exact ⟨r, s₃, ExecsL.cons_normal hex hrest, hΦ'⟩
  · exact ⟨_, t, ExecsL.cons_exit hex (by simp), kr w t hp hr⟩

theorem post_seqs {T S σ β : Type} {α} {_ : TyRep α} {p st} {mk : List T → σ → S} {R Zb} {Zr : β → Val → St → Prop} {rest r h} {a : α}
    (hz : ∀ v s, h <+: s.heap → rep s.heap a v → Zr r v s) : Post (SeqS p st (LoopQ mk R Zb Zr rest (.done r))) h a :=
  fun v s hb hr => Or.inr ⟨v, rfl, hz v s hb hr⟩

section reduce
variable {p : Prog} {s : St} {fn : Fn} {y x : String} {env : Env} {l : Nat} {vs : List Val}
variable {α β} [TyRep α] [TyRep β]

def Cb2 (p : Prog) (s : St) (fn : Fn) (y x : String) (f : β → α → Result β) : Prop :=
  ∀ s', Ext s s' → ∀ u w b a r, rep s'.heap b u → rep s'.heap a w → f b a = ok r →
    Wp p ⟨(s'.env.put y u).put x w, s'.heap⟩ fn.body (Ret s'.heap r)

theorem hof_reduce {f : β → α → Result β} (henv : s.env = env) (hcb : Cb2 p s fn y x f) :
    ∀ (xs : List α) i h (acc : β) (u : Val) (r : β), s.heap <+: h → h[l]? = some (.array vs) →
      List.Forall₂ (rep h) xs (vs.drop i) → rep h acc u → Js.reduce f acc xs = ok r →
      ∃ v t, (∃ F, ∀ g, F ≤ g → reduceRun g p fn y x env l vs.length i u h = .ok v t) ∧ h <+: t.heap ∧ rep t.heap r v := by
  intro xs
  induction xs with
  | nil =>
    intro i h acc u r hpre hl hf hu hm
    have hn := drop_nil (List.forall₂_nil_left_iff.mp hf)
    have : r = acc := by simpa [Js.reduce] using hm.symm
    subst this
    refine ⟨u, ⟨env, h⟩, ⟨1, fun g hg => ?_⟩, List.prefix_refl _, hu⟩
    obtain ⟨g', rfl, -⟩ := succ_of_le hg
    simp [reduceRun, hn]
  | cons q rest ih =>
    intro i h acc u r hpre hl hf hu hm
    obtain ⟨w, tail, hq, ht, hdrop⟩ := List.forall₂_cons_left_iff.mp hf
    obtain ⟨hi, hd'⟩ := drop_cons hdrop
    have hlt : ¬ vs.length ≤ i := fun hle => by simp [List.getElem?_eq_none hle] at hi
    obtain ⟨n, hn, hm'⟩ := bind_eq (show Aeneas.Std.bind (f acc q) _ = ok r from hm)
    obtain ⟨c, t, he, v, rfl, hpt, rv⟩ := hcb ⟨env, h⟩ ⟨henv.symm, hpre⟩ u w acc q n hu hq hn
    obtain ⟨v', t', ⟨G, hG⟩, hpt', rv'⟩ := ih (i + 1) t.heap n v r (hpre.trans hpt) (lookup_mono hpt hl)
      (hd' ▸ ht.imp fun _ _ r => mono hpt r) rv hm'
    obtain ⟨F, hF⟩ := he
    refine ⟨v', t', ⟨F + G + 1, fun g hg => ?_⟩, hpt.trans hpt', rv'⟩
    obtain ⟨g', rfl, hg'⟩ := succ_of_le hg
    simp only [reduceRun, if_neg hlt, hl, hi, hF g' (by omega), hG g' (by omega)]
end reduce

theorem Evals.reduce {p s a i g fn y x l vs u s₂ s₃ v t} (he : Evals p s a (.ref l) s₂) (hi : Evals p s₂ i u s₃)
    (hg : p g = some fn) (hp : fn.params = [y, x]) (hl : s₃.heap[l]? = some (.array vs))
    (hr : ∃ F, ∀ f, F ≤ f → reduceRun f p fn y x s₃.env l vs.length 0 u s₃.heap = .ok v t) :
    Evals p s (.reduce a i g) v { s₃ with heap := t.heap } := by
  obtain ⟨F, hF⟩ := he
  obtain ⟨G, hG⟩ := hi
  obtain ⟨H, hH⟩ := hr
  refine ⟨F + G + H + 1, fun f hf => ?_⟩
  obtain ⟨d, rfl, hd⟩ := succ_of_le hf
  simp only [eval, hF d (by omega), hG d (by omega), hg, hl, hp, hH d (by omega)]

theorem SimE.reduce {p s a i g fn y x α β} {_ : TyRep α} {_ : TyRep β} {xs : List α} {acc r : β} {f : β → α → Result β}
    (hx : SimE p s a xs) (hi : SimE p s i acc) (h : Js.reduce f acc xs = ok r) (hg : p g = Option.some fn) (hp : fn.params = [y, x])
    (hcb : Cb2 p s fn y x f) : SimE p s (.reduce a i g) r := by
  intro s₁ h₁
  obtain ⟨v, s₂, e, h₂, l, vs, rfl, hl, hf⟩ := hx s₁ h₁
  obtain ⟨u, s₃, ei, h₃, ru⟩ := hi s₂ (h₁.trans h₂)
  have hl' := lookup_mono h₃.2 hl
  have hf' := hf.imp fun _ _ r => mono h₃.2 r
  have hc : Cb2 p ⟨s₃.env, s₃.heap⟩ fn y x f := fun s' e => hcb s' (((h₁.trans h₂).trans h₃).trans e)
  obtain ⟨v', t, hr, hpt, rv⟩ := hof_reduce (s := ⟨s₃.env, s₃.heap⟩) (env := s₃.env) rfl hc xs 0 s₃.heap acc u r (List.prefix_refl _) hl' (by simpa using hf') ru h
  exact ⟨v', { s₃ with heap := t.heap }, Evals.reduce e ei hg hp hl' hr, (h₂.trans h₃).trans ⟨rfl, hpt⟩, rv⟩

section moreprims2
variable {p : Prog} {s : St} {x y z : Expr}
theorem SimE.at_str {o i} {a : List Nat} {b : Js.Num} (ho : SimE p s o a) (hi : SimE p s i b) :
    SimE (α := Opt .undef (List Nat)) p s (.index o i) (Js.charAt? a b) := by
  intro s₁ h₁
  obtain ⟨v, s₂, eo, h₂, rfl⟩ := ho s₁ h₁
  obtain ⟨n, s₃, ei, h₃, x, rfl, hx⟩ := hi s₂ (h₁.trans h₂)
  obtain ⟨F, hF⟩ := eo
  obtain ⟨G, hG⟩ := ei
  refine ⟨(x.index.bind (a[·]?)).elim .undef (fun u => .str [u]), s₃, ⟨F + G + 1, fun f hf => ?_⟩, h₂.trans h₃, ?_⟩
  · obtain ⟨g, rfl, hg⟩ := succ_of_le hf
    simp only [eval, hF g (by omega), hG g (by omega)]
  · by_cases hb : b.val < 0
    · have : x.index = Option.none := by
        rcases hx with rfl | ⟨h0, rfl⟩
        · exact F64.index_ofInt_neg hb
        · omega
      simp only [Js.charAt?, Js.at_, hb, ite_true, this]
      exact rfl
    · have hn := F64.index_isInt hx (by omega)
      simp only [Js.charAt?, Js.at_, hb, ite_false, hn, Option.bind_some]
      cases a[b.val.toNat]? with
      | none => exact rfl
      | some u => exact rfl
theorem SimE.replace {a b c r : List Nat} (hx : SimE p s x a) (hy : SimE p s y b) (hz : SimE p s z c) (h : Js.replace a b c = ok r) :
    SimE p s (.prim .replace [x, y, z]) r := by
  refine sim_prim (args3 hx hy hz) ?_
  rintro _ _ ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  exact ⟨_, _, by simp [primV, okStr_ok h], List.prefix_refl _, rfl⟩
theorem SimE.replaceAll {a b c r : List Nat} (hx : SimE p s x a) (hy : SimE p s y b) (hz : SimE p s z c) (h : Js.replaceAll a b c = ok r) :
    SimE p s (.prim .replaceAll [x, y, z]) r := by
  refine sim_prim (args3 hx hy hz) ?_
  rintro _ _ ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  exact ⟨_, _, by simp [primV, okStr_ok h], List.prefix_refl _, rfl⟩
theorem SimE.substring {a : List Nat} {i j : Js.Num} (hx : SimE p s x a) (hy : SimE p s y i) (hz : SimE p s z j) :
    SimE p s (.prim .substring [x, y, z]) (Js.substring a i j) := by
  refine sim_prim (args3 hx hy hz) ?_
  rintro _ _ ⟨_, v, w, rfl, rfl, ri, rj⟩
  exact ⟨_, _, by simp [primV, num_arg ri, num_arg rj], List.prefix_refl _, rfl⟩
theorem SimE.indexOfStr {a : List (List Nat)} {b : List Nat} {r : Js.Num} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.indexOf a b = ok r) :
    SimE p s (.prim .indexOfStr [x, y]) r := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨_, _, rfl, ⟨l, vs, rfl, hl, hf⟩, rfl⟩
  exact ⟨numVal r, _, by simp [primV, hl, strs_of hf, h, Result.match.ok], List.prefix_refl _, _, rfl, Or.inl rfl⟩
theorem SimE.concat_arr {α} {_ : TyRep α} {a b : List α} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimE p s (.prim .concat [x, y]) (a ++ b) := by
  refine sim_prim (args2 hx hy) ?_
  rintro h _ ⟨_, _, rfl, ⟨l, vs, rfl, hl, hf⟩, ⟨m, ws, rfl, hm, hg⟩⟩
  refine ⟨.ref h.length, h ++ [.array (vs ++ ws)], by simp [primV, hl, hm], List.prefix_append _ _, h.length, vs ++ ws, rfl, by simp, ?_⟩
  exact List.rel_append (hf.imp fun _ _ r => mono (List.prefix_append _ _) r) (hg.imp fun _ _ r => mono (List.prefix_append _ _) r)
theorem SimE.lastIndexOfStr {a : List (List Nat)} {b : List Nat} {r : Js.Num} (hx : SimE p s x a) (hy : SimE p s y b) (h : Js.lastIndexOf a b = ok r) :
    SimE p s (.prim .lastIndexOfStr [x, y]) r := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨_, _, rfl, ⟨l, vs, rfl, hl, hf⟩, rfl⟩
  exact ⟨numVal r, _, by simp [primV, hl, strs_of hf, h, Result.match.ok], List.prefix_refl _, _, rfl, Or.inl rfl⟩
theorem SimE.strRepeat {a r : List Nat} {n : Js.Num} (hx : SimE p s x a) (hy : SimE p s y n) (h : Js.strRepeat a n = ok r) :
    SimE p s (.prim .strRepeat [x, y]) r := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨_, v, rfl, rfl, ri⟩
  exact ⟨_, _, by simp [primV, num_arg ri, okStr_ok h], List.prefix_refl _, rfl⟩
theorem atRel_rel {α} {R : α → Val → Prop} {a : List α} {b : List Val} (hf : List.Forall₂ R a b) (n : Js.Num) :
    (Js.atRel a n = none ∧ Js.atRel b n = none) ∨ ∃ c w, Js.atRel a n = some c ∧ Js.atRel b n = some w ∧ R c w := by
  have hlen := hf.length_eq
  unfold Js.atRel
  rw [hlen]
  generalize Js.relIndex b.length n.val = j
  by_cases hj : j < 0
  · simp [hj]
  · simp only [if_neg hj]
    by_cases hlt : j.toNat < a.length
    · obtain ⟨c, w, h1, h2, h3⟩ := Forall₂_get hf _ hlt
      exact Or.inr ⟨c, w, h1, h2, h3⟩
    · exact Or.inl ⟨by simp; omega, by simp; omega⟩
theorem SimE.atRel {α} {_ : TyRep α} {a : List α} {n : Js.Num} (hx : SimE p s x a) (hy : SimE p s y n) :
    SimE (α := Opt .undef α) p s (.prim .atRel [x, y]) (Js.atRel a n) := by
  refine sim_prim (args2 hx hy) ?_
  rintro h _ ⟨_, v, rfl, ⟨l, vs, rfl, hl, hf⟩, ri⟩
  refine ⟨(Js.atRel vs n).getD .undef, h, by simp [primV, hl, num_arg ri], List.prefix_refl _, ?_⟩
  rcases atRel_rel hf n with ⟨h1, h2⟩ | ⟨c, w, h1, h2, h3⟩
  · rw [h1, h2]; exact rfl
  · rw [h1, h2]; exact h3
theorem SimE.atRel_str {a : List Nat} {n : Js.Num} (hx : SimE p s x a) (hy : SimE p s y n) :
    SimE (α := Opt .undef (List Nat)) p s (.prim .atRel [x, y]) (Js.strAt a n) := by
  refine sim_prim (args2 hx hy) ?_
  rintro h _ ⟨_, v, rfl, rfl, ri⟩
  refine ⟨(Js.strAt a n).elim .undef .str, h, by simp [primV, num_arg ri], List.prefix_refl _, ?_⟩
  cases Js.strAt a n <;> rfl
theorem flatV_rel {α} {_ : TyRep α} {h : Heap} {xss : List (List α)} {vs : List Val}
    (hf : List.Forall₂ (rep h) xss vs) : ∃ ws, Core.flatV h vs = some ws ∧ List.Forall₂ (rep h) xss.flatten ws := by
  induction hf with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons hx _ ih =>
    obtain ⟨m, ys, rfl, hm, hy⟩ := hx
    obtain ⟨ws, hw, hr⟩ := ih
    exact ⟨ys ++ ws, by simp [Core.flatV, hm, hw], by rw [List.flatten_cons]; exact List.rel_append hy hr⟩
theorem SimE.flat {α} {_ : TyRep α} {a : List (List α)} (hx : SimE p s x a) :
    SimE p s (.prim .flat [x]) (Js.flat a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨_, rfl, l, vs, rfl, hl, hf⟩
  obtain ⟨ws, hw, hr⟩ := flatV_rel hf
  refine ⟨.ref h.length, h ++ [.array ws], by simp [primV, hl, hw], List.prefix_append _ _, h.length, ws, rfl, by simp, ?_⟩
  exact hr.imp fun _ _ r => mono (List.prefix_append _ _) r
end moreprims2

/-! Records of dynamic keys (`Record<string, V>`): exactly these keys, in this order. -/

theorem toNat_ofNat_small {n : Nat} (h : n < 128) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := Or.inl (by omega)
  simp [Char.ofNat, hv, Char.ofNatAux]
theorem recKey_toNat {a : List Nat} {s : String} (h : recKey a = Option.some s) : s.toList.map Char.toNat = a ∧ Js.keyOk a = true := by
  unfold recKey at h
  split at h
  · rename_i hk
    cases h
    refine ⟨?_, hk⟩
    have hall : a.all (· < 128) = true := by
      simp only [Js.keyOk, Bool.and_eq_true] at hk; exact hk.1.1.2
    simp only [String.toList_ofList, List.map_map]
    conv => rhs; rw [← List.map_id a]
    apply List.map_congr_left
    intro n hn
    have : n < 128 := by simpa using (List.all_eq_true.mp hall) n hn
    simp [toNat_ofNat_small this]
  · cases h

def dictRep {α} [TyRep α] (h : Heap) : List (List Nat × α) → List (String × Val) → Prop
  | [], [] => True
  | (k, x) :: d, (s, w) :: fs => recKey k = Option.some s ∧ TyRep.rep h x w ∧ dictRep h d fs
  | _, _ => False
theorem dictRep_mono {α} {_ : TyRep α} {h h' : Heap} (hp : h <+: h') :
    ∀ {d : List (List Nat × α)} {fs}, dictRep h d fs → dictRep h' d fs
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨hk, hr, hd⟩ => ⟨hk, TyRep.mono hp hr, dictRep_mono hp hd⟩
theorem dictRep_lookup {α} {_ : TyRep α} {h : Heap} {k : List Nat} {s : String} (hk : recKey k = Option.some s) :
    ∀ {d : List (List Nat × α)} {fs}, dictRep h d fs →
      (Js.dictGet d k = none ∧ fs.lookup s = none) ∨ ∃ x w, Js.dictGet d k = Option.some x ∧ fs.lookup s = Option.some w ∧ TyRep.rep h x w
  | [], [], _ => Or.inl ⟨rfl, rfl⟩
  | (k', x) :: d, (s', w) :: fs, ⟨hk', hr, hd⟩ => by
    have e1 := recKey_toNat hk
    have e2 := recKey_toNat hk'
    by_cases he : k = k'
    · subst he
      have : s = s' := by rw [hk] at hk'; exact Option.some.inj hk'
      subst this
      exact Or.inr ⟨x, w, by simp [Js.dictGet, List.lookup], by simp [List.lookup], hr⟩
    · have hs : s ≠ s' := fun c => he (by rw [← e1.1, ← e2.1, c])
      have ih := dictRep_lookup hk hd
      have b1 : (k == k') = false := by simpa using he
      have b2 : (s == s') = false := by simpa using hs
      have b3 : Js.dictGet ((k', x) :: d) k = Js.dictGet d k := by
        unfold Js.dictGet; simp only [List.lookup]; split <;> simp_all
      rw [b3]; simp only [List.lookup, b2]
      exact ih

theorem dictRep_keys {α} {_ : TyRep α} {h : Heap} : ∀ {d : List (List Nat × α)} {fs}, dictRep h d fs →
    (fs.map Prod.fst).all keyOk = true ∧ (fs.map Prod.fst).map (fun k => Val.str (k.toList.map Char.toNat)) = d.map (fun e => Val.str e.1)
  | [], [], _ => ⟨rfl, rfl⟩
  | (k, _) :: _, (s, _) :: _, ⟨hk, _, hd⟩ => by
    obtain ⟨e1, e2⟩ := recKey_toNat hk
    obtain ⟨a1, a2⟩ := dictRep_keys hd
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.all_cons, Bool.and_eq_true]
      exact ⟨by simp [keyOk, e1, e2], a1⟩
    · simp only [List.map_cons, e1, a2]
theorem dictRep_values {α} {_ : TyRep α} {h : Heap} : ∀ {d : List (List Nat × α)} {fs}, dictRep h d fs →
    List.Forall₂ (TyRep.rep h) (d.map Prod.snd) (fs.map Prod.snd)
  | [], [], _ => .nil
  | (_, _) :: _, (_, _) :: _, ⟨_, hr, hd⟩ => .cons hr (dictRep_values hd)
instance (priority := high) dictTyRep {α} [TyRep α] : TyRep (List (List Nat × α)) where
  rep h d v := ∃ l fs, v = .ref l ∧ h[l]? = Option.some (.record fs) ∧ dictRep h d fs ∧ (fs.map Prod.fst).Nodup
  mono hp := by
    rintro ⟨l, fs, rfl, hl, hd, hn⟩
    exact ⟨l, fs, rfl, lookup_mono hp hl, dictRep_mono hp hd, hn⟩
instance (priority := high) {α} [TyRep α] : IsObj (List (List Nat × α)) := ⟨fun ⟨l, _, h, _⟩ => ⟨l, h⟩⟩

theorem recKey_iff {k k' : List Nat} {s s' : String} (hk : recKey k = Option.some s) (hk' : recKey k' = Option.some s') :
    k' = k ↔ s' = s := by
  have e1 := recKey_toNat hk
  have e2 := recKey_toNat hk'
  constructor
  · intro c; subst c; rw [hk] at hk'; exact (Option.some.inj hk').symm
  · intro c; rw [← e1.1, ← e2.1, c]

theorem dictRep_map {α} {_ : TyRep α} {h : Heap} {k : List Nat} {s : String} {x : α} {w : Val}
    (hk : recKey k = Option.some s) (hr : TyRep.rep h x w) :
    ∀ {d : List (List Nat × α)} {fs : List (String × Val)}, dictRep h d fs →
      dictRep h (d.map fun e => if e.1 = k then (k, x) else e) (fs.map fun e => if e.1 == s then (s, w) else e)
  | [], [], _ => trivial
  | (k', x') :: d, (s', w') :: fs, ⟨hk', hr', hd⟩ => by
    by_cases he : k' = k
    · have hs : s' = s := (recKey_iff hk hk').1 he
      simp only [List.map_cons, he, hs, ite_true, beq_self_eq_true]
      exact ⟨hk, hr, dictRep_map hk hr hd⟩
    · have hs : s' ≠ s := fun c => he ((recKey_iff hk hk').2 c)
      have hb : (s' == s) = false := by simpa using hs
      simp only [List.map_cons, he, ite_false, hb]
      exact ⟨hk', hr', dictRep_map hk hr hd⟩

theorem dictRep_append {α} {_ : TyRep α} {h : Heap} {k : List Nat} {s : String} {x : α} {w : Val}
    (hk : recKey k = Option.some s) (hr : TyRep.rep h x w) :
    ∀ {d : List (List Nat × α)} {fs : List (String × Val)}, dictRep h d fs → dictRep h (d ++ [(k, x)]) (fs ++ [(s, w)])
  | [], [], _ => ⟨hk, hr, trivial⟩
  | (_, _) :: _, (_, _) :: _, ⟨a, b, c⟩ => ⟨a, b, dictRep_append hk hr c⟩

theorem dictRep_has {α} {_ : TyRep α} {h : Heap} {k : List Nat} {s : String} (hk : recKey k = Option.some s) :
    ∀ {d : List (List Nat × α)} {fs : List (String × Val)}, dictRep h d fs → Js.dictHas d k = fs.any (·.1 == s)
  | [], [], _ => rfl
  | (k', x') :: d, (s', w') :: fs, ⟨hk', _, hd⟩ => by
    have ih := dictRep_has hk hd
    by_cases he : k' = k
    · have hs : s' = s := (recKey_iff hk hk').1 he
      subst he; subst hs
      have l1 : Js.dictHas ((k', x') :: d) k' = true := by
        simp only [Js.dictHas, List.lookup]; split <;> simp_all
      rw [l1]; exact (List.any_eq_true.mpr ⟨(s', w'), List.mem_cons_self .., beq_self_eq_true s'⟩).symm
    · have hs : s' ≠ s := fun c => he ((recKey_iff hk hk').2 c)
      have hb : (s' == s) = false := by simpa using hs
      have b3 : Js.dictHas ((k', x') :: d) k = Js.dictHas d k := by
        simp only [Js.dictHas, List.lookup]; split <;> simp_all
      rw [b3, ih]; simp [hb]

theorem putField_keys (fs : List (String × Val)) (s : String) (w : Val) (hn : (fs.map Prod.fst).Nodup) :
    ((putField fs s w).map Prod.fst).Nodup := by
  unfold putField
  split
  · have : (fs.map fun e => if e.1 == s then (s, w) else e).map Prod.fst = fs.map Prod.fst := by
      simp only [List.map_map]; apply List.map_congr_left; intro e _
      by_cases h : e.1 = s <;> simp [h]
    rw [this]; exact hn
  · rename_i hany
    simp only [List.map_append, List.map_cons, List.map_nil]
    apply List.nodup_append.mpr
    refine ⟨hn, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb; subst hb
    intro c; subst c
    apply hany
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact List.any_eq_true.mpr ⟨e, he, by simp⟩

theorem dictRep_put {α} {_ : TyRep α} {h : Heap} {k : List Nat} {s : String} {x : α} {w : Val}
    (hk : recKey k = Option.some s) (hr : TyRep.rep h x w) {d : List (List Nat × α)} {fs : List (String × Val)}
    (hd : dictRep h d fs) : dictRep h (Js.dictSet d k x) (putField fs s w) := by
  have hh := dictRep_has hk hd
  unfold Js.dictSet putField
  rw [hh]
  split
  · exact dictRep_map hk hr hd
  · exact dictRep_append hk hr hd

section recs
variable {p : Prog} {s : St} {x y z : Expr}
theorem SimE.recGet {α} {_ : TyRep α} {d : List (List Nat × α)} {k : List Nat} {r : Option α}
    (hx : SimE p s x d) (hy : SimE p s y k) (h : Js.recGet d k = ok r) :
    SimE (α := Opt .undef α) p s (.prim .recGet [x, y]) r := by
  unfold Js.recGet at h
  split at h
  · rename_i hok
    simp only [ok.injEq] at h
    subst h
    have hk : recKey k = Option.some (String.ofList (k.map Char.ofNat)) := by simp [recKey, hok]
    refine sim_prim (args2 hx hy) ?_
    rintro h _ ⟨_, _, rfl, ⟨l, fs, rfl, hl, hd, -⟩, rfl⟩
    rcases dictRep_lookup hk hd with ⟨h1, h2⟩ | ⟨c, w, h1, h2, h3⟩
    · exact ⟨.undef, h, by simp [primV, hl, hk, h2], List.prefix_refl _, by rw [h1]; rfl⟩
    · exact ⟨w, h, by simp [primV, hl, hk, h2], List.prefix_refl _, by rw [h1]; exact h3⟩
  · simp at h
theorem SimE.recGet_some {α} {_ : TyRep α} {d : List (List Nat × α)} {k : List Nat} {v : α}
    (hx : SimE p s x d) (hy : SimE p s y k) (h : Js.recGet d k = ok (Option.some v)) :
    SimE p s (.prim .recGet [x, y]) v := by
  unfold Js.recGet at h
  split at h
  · rename_i hok
    simp only [ok.injEq] at h
    have hk : recKey k = Option.some (String.ofList (k.map Char.ofNat)) := by simp [recKey, hok]
    refine sim_prim (args2 hx hy) ?_
    rintro h' _ ⟨_, _, rfl, ⟨l, fs, rfl, hl, hd, -⟩, rfl⟩
    rcases dictRep_lookup hk hd with ⟨h1, h2⟩ | ⟨c, w, h1, h2, h3⟩
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
      exact ⟨w, h', by simp [primV, hl, hk, h2], List.prefix_refl _, h3⟩
  · simp at h
theorem SimE.recHas {α} {_ : TyRep α} {d : List (List Nat × α)} {k : List Nat} {r : Bool}
    (hx : SimE p s x d) (hy : SimE p s y k) (h : Js.recHas d k = ok r) :
    SimE p s (.prim .recHas [x, y]) r := by
  unfold Js.recHas at h
  split at h
  · rename_i hok
    simp only [ok.injEq] at h
    subst h
    have hk : recKey k = Option.some (String.ofList (k.map Char.ofNat)) := by simp [recKey, hok]
    refine sim_prim (args2 hx hy) ?_
    rintro h _ ⟨_, _, rfl, ⟨l, fs, rfl, hl, hd, -⟩, rfl⟩
    have hg : Js.dictHas d k = (Js.dictGet d k).isSome := rfl
    rcases dictRep_lookup hk hd with ⟨h1, h2⟩ | ⟨c, w, h1, h2, h3⟩
    · exact ⟨.bool false, h, by simp [primV, hl, hk, h2], List.prefix_refl _, by rw [hg, h1]; rfl⟩
    · exact ⟨.bool true, h, by simp [primV, hl, hk, h2], List.prefix_refl _, by rw [hg, h1]; rfl⟩
  · simp at h
theorem forall2_strs {h : Heap} : ∀ (ks : List (List Nat)), List.Forall₂ (TyRep.rep h) ks (ks.map Val.str)
  | [] => .nil
  | _ :: ks => .cons rfl (forall2_strs ks)
theorem SimE.recKeys {α} {_ : TyRep α} {d : List (List Nat × α)} (hx : SimE p s x d) :
    SimE p s (.prim .keys [x]) (d.map Prod.fst) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨_, rfl, l, fs, rfl, hl, hd, hn⟩
  obtain ⟨a1, a2⟩ := dictRep_keys hd
  have hk : keysV fs = Option.some (d.map fun e => Val.str e.1) := by simp [keysV, a1, hn, a2]
  refine ⟨.ref h.length, h ++ [.array (d.map fun e => Val.str e.1)], by simp [primV, hl, hk], List.prefix_append _ _, h.length, d.map fun e => Val.str e.1, rfl, by simp, ?_⟩
  have := forall2_strs (h := h ++ [.array (d.map fun e => Val.str e.1)]) (d.map Prod.fst)
  simpa [List.map_map] using this
theorem SimE.recValues {α} {_ : TyRep α} {d : List (List Nat × α)} (hx : SimE p s x d) :
    SimE p s (.prim .recValues [x]) (d.map Prod.snd) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨_, rfl, l, fs, rfl, hl, hd, hn⟩
  obtain ⟨a1, a2⟩ := dictRep_keys hd
  have hk : keysV fs = Option.some (d.map fun e => Val.str e.1) := by simp [keysV, a1, hn, a2]
  refine ⟨.ref h.length, h ++ [.array (fs.map Prod.snd)], by simp [primV, hl, hk], List.prefix_append _ _, h.length, fs.map Prod.snd, rfl, by simp, ?_⟩
  exact (dictRep_values hd).imp fun _ _ r => TyRep.mono (List.prefix_append _ _) r
theorem SimE.recCopy {α} {_ : TyRep α} {d : List (List Nat × α)} (hx : SimE p s x d) :
    SimE p s (.prim .recCopy [x]) d := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨_, rfl, l, fs, rfl, hl, hd, hn⟩
  obtain ⟨a1, a2⟩ := dictRep_keys hd
  have hk : keysV fs = Option.some (d.map fun e => Val.str e.1) := by simp [keysV, a1, hn, a2]
  exact ⟨.ref h.length, h ++ [.record fs], by simp [primV, hl, hk], List.prefix_append _ _, h.length, fs, rfl, by simp,
    dictRep_mono (List.prefix_append _ _) hd, hn⟩
theorem SimE.recPut {α} {_ : TyRep α} {d d' : List (List Nat × α)} {k : List Nat} {a : α}
    (hx : SimE p s x d) (hy : SimE p s y k) (hz : SimE p s z a) (h : Js.recSet d k a = ok d') :
    SimE p s (.prim .recPut [x, y, z]) d' := by
  unfold Js.recSet at h
  split at h
  · rename_i hok
    simp only [ok.injEq] at h
    subst h
    have hk : recKey k = Option.some (String.ofList (k.map Char.ofNat)) := by simp [recKey, hok]
    refine sim_prim (args3 hx hy hz) ?_
    rintro h _ ⟨_, _, w, rfl, ⟨l, fs, rfl, hl, hd, hn⟩, rfl, rw⟩
    refine ⟨.ref h.length, h ++ [.record (putField fs (String.ofList (k.map Char.ofNat)) w)], by simp [primV, hl, hk], List.prefix_append _ _,
      h.length, putField fs (String.ofList (k.map Char.ofNat)) w, rfl, by simp, ?_, putField_keys fs _ w hn⟩
    exact dictRep_mono (List.prefix_append _ _) (dictRep_put hk rw hd)
  · simp at h
theorem SimE.recEmpty {α} [TyRep α] {d : List (List Nat × α)} (hd : d = []) : SimE p s (.record []) d := by
  subst hd
  exact sim_record simf_nil (by rintro h _ rfl; exact ⟨h.length, [], rfl, by simp, trivial, List.nodup_nil⟩)
end recs

/-! Functions that return nothing. -/
instance : TyRep Unit := ⟨fun _ _ v => v = .undef, fun _ h => h⟩
def RetU (h : Heap) (c : Cmp) (s : St) : Prop := (c = .normal ∨ c = .ret .undef) ∧ h <+: s.heap
theorem wprun_unit {p fn a h} {r : Unit} (hb : Wp p ⟨fn.env0 a, h⟩ fn.body (RetU h)) :
    WpRun p fn a h fun v s => h <+: s.heap ∧ rep s.heap r v := by
  obtain ⟨c, s', ⟨F, hF⟩, hc, hp⟩ := hb
  refine ⟨.undef, s', ⟨F + 1, fun f hf => ?_⟩, hp, rfl⟩
  obtain ⟨g, rfl, hg⟩ := succ_of_le hf
  have := hF g hg
  simp only [Fn.env0] at this
  rcases hc with rfl | rfl <;> simp only [run, this]
theorem post_unit {h} {a : Unit} : Post (RetU h) h a := fun v _ hb hr => by
  have : v = .undef := hr
  subst this
  exact ⟨Or.inr rfl, hb⟩

/-- Calling a function whose bridge is known. -/
theorem sim_call {p s g args} {vs' : Heap → List Val → Prop} {fn α} {_ : TyRep α} {r : α} (hg : p g = some fn)
    (ha : ∀ s₁, Ext s s₁ → ∃ vs s₂, EvalsL p s₁ args vs s₂ ∧ Ext s₁ s₂ ∧ vs' s₂.heap vs)
    (hb : ∀ h vs, vs' h vs → WpRun p fn vs h fun v s => h <+: s.heap ∧ rep s.heap r v) :
    SimE p s (.call g args) r := by
  intro s₁ h₁
  obtain ⟨vs, s₂, ea, h₂, hv⟩ := ha s₁ h₁
  obtain ⟨v, s₃, hrun, hpre, rv⟩ := hb _ _ hv
  exact ⟨v, { s₂ with heap := s₃.heap }, Evals.call ea hg hrun, h₂.trans ⟨rfl, hpre⟩, rv⟩

theorem ite_intro {α : Type} {c : Prop} [Decidable c] {a b : Result α} {r : α} {G : Prop}
    (t : c → a = ok r → G) (f : ¬c → b = ok r → G) : (if c then a else b) = ok r → G := by
  by_cases h : c
  · simp only [h, ite_true]; exact t h
  · simp only [h, ite_false]; exact f h
theorem unwrap_iff {α} {x : Option α} {r : α} : Js.unwrap x = ok r ↔ x = some r := by
  cases x <;> simp [Js.unwrap]
/-- `o || b` where `o` reads as an option that turns out present and truthy: the value is `o`'s. -/
theorem SimE.or_unwrap_num {p s a b k} {o : Opt k Js.Num} {x : Js.Num} (ha : SimE p s a o)
    (hu : Js.unwrap o = ok x) (ht : Js.truthyNum o = true) : SimE p s (.or a b) x := by
  have e : o = Option.some x := unwrap_iff.mp hu
  subst e
  exact SimE.or_true (SimE.some_inv ha) (SimB.opt_num ha) ht
theorem SimE.or_unwrap_str {p s a b k} {o : Opt k (List Nat)} {x : List Nat} (ha : SimE p s a o)
    (hu : Js.unwrap o = ok x) (ht : Js.truthyStr o = true) : SimE p s (.or a b) x := by
  have e : o = Option.some x := unwrap_iff.mp hu
  subst e
  exact SimE.or_true (SimE.some_inv ha) (SimB.opt_str ha) ht
theorem ite_pos_of {α : Type} {c : Prop} [Decidable c] {a b : Result α} {r : α} (h : c) (e : (if c then a else b) = ok r) : a = ok r := by
  simpa [h] using e
theorem ite_neg_of {α : Type} {c : Prop} [Decidable c] {a b : Result α} {r : α} (h : ¬c) (e : (if c then a else b) = ok r) : b = ok r := by
  simpa [h] using e
theorem ite_pos_imp {α : Type} {c : Prop} [Decidable c] {a b : Result α} {r : α} {G : Prop} (h : c) (k : a = ok r → G) : (if c then a else b) = ok r → G :=
  fun e => k (ite_pos_of h e)
theorem ite_neg_imp {α : Type} {c : Prop} [Decidable c] {a b : Result α} {r : α} {G : Prop} (h : ¬c) (k : b = ok r → G) : (if c then a else b) = ok r → G :=
  fun e => k (ite_neg_of h e)
theorem some_inj {α} {a b : α} (h : some a = some b) : a = b := Option.some.inj h
theorem unwrapAll_rep {k α} {_ : TyRep α} {h} : ∀ {xs : List (Opt k α)} {ys : List α} {vs : List Val},
    Js.unwrapAll (α := α) xs = ok ys → List.Forall₂ (rep h) xs vs → List.Forall₂ (rep h) ys vs := by
  intro xs
  induction xs with
  | nil =>
    intro ys vs hu hf
    cases hf
    have : ys = [] := by simpa [Js.unwrapAll] using hu.symm
    subst this; exact .nil
  | cons x rest ih =>
    intro ys vs hu hf
    obtain ⟨w, tail, hq, ht, rfl⟩ := List.forall₂_cons_left_iff.mp hf
    obtain ⟨c, hc, hm⟩ := bind_eq (show Aeneas.Std.bind (Js.unwrap (α := α) x) _ = ok ys from hu)
    obtain ⟨cs, hcs, hm'⟩ := bind_eq hm
    have hyy : ys = c :: cs := by simpa using hm'.symm
    subst hyy
    have hx : (x : Option α) = Option.some c := by
      revert hc
      exact Option.casesOn (motive := fun o : Option α => Js.unwrap o = ok c → o = Option.some c) x
        (fun e => by simp [Js.unwrap] at e) (fun d e => by simpa [Js.unwrap] using e)
    have hr : rep h c w := by
      have hq' : optRep k h (x : Option α) w := hq
      rw [hx] at hq'
      exact hq'
    exact .cons hr (ih hcs ht)
theorem SimE.unwrapAll {p s e k α} {_ : TyRep α} {xs : List (Opt k α)} {ys : List α}
    (hx : SimE p s e xs) (h : Js.unwrapAll (α := α) xs = ok ys) : SimE p s e ys := by
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, l, vs, rfl, hl, hf⟩ := hx s₁ h₁
  exact ⟨_, s₂, ev, h₂, l, vs, rfl, hl, unwrapAll_rep h hf⟩
/-- `unwrapAll` with the fact first, so the rule reads the stated list before the expression. -/
theorem SimE.unwrapAll_ {p s e k α} {xs : List (Opt k α)} {ys : List α} (h : Js.unwrapAll (α := α) xs = ok ys)
    {_ : TyRep α} (hx : SimE p s e xs) : SimE p s e ys := SimE.unwrapAll hx h
/-- `map` and `filter` with the fact first, for a list literal whose type only the view knows. -/
theorem SimE.map_ {p s a g fn x α β} {xs : List α} {f : α → Result β} {ys} (h : Js.map f xs = ok ys) {_ : TyRep α} {_ : TyRep β}
    (hx : SimE p s a xs) (hg : p g = Option.some fn) (hp : fn.params = [x]) (hcb : Cb p s fn x f) : SimE p s (.hof .map a g) ys :=
  SimE.map hx h hg hp hcb
theorem SimE.filter_ {p s a g fn x α} {xs : List α} {f : α → Result Bool} {ys} (h : Js.filter f xs = ok ys) {_ : TyRep α}
    (hx : SimE p s a xs) (hg : p g = Option.some fn) (hp : fn.params = [x]) (hcb : Cb p s fn x f) : SimE p s (.hof .filter a g) ys :=
  SimE.filter hx h hg hp hcb
theorem bind_intro {α β : Type} {G : Prop} {x : Result α} {f : α → Result β} {r : β}
    (k : ∀ a, x = ok a → f a = ok r → G) : Aeneas.Std.bind x f = ok r → G := by
  intro h
  obtain ⟨a, ha, hf⟩ := bind_ok_inv' h
  exact k a ha hf
theorem ok_intro {α : Type} {G : Prop} {a b : α} (k : a = b → G) : (ok a : Result α) = ok b → G :=
  fun h => k (by simpa using h)
theorem ok_inj' {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h
theorem fail_intro {α : Type} {G : Prop} {e} {r : α} : (Result.fail e : Result α) = ok r → G := by
  intro h; simp at h

/-! ## Doubles: `Js.Dbl`

A `Js.Dbl` keeps every bit: its `rep` is exact (`v = .num a.f`), so `NaN`,
infinities, `-0` and every rounding step are visible to a proof. -/

instance : TyRep Js.Dbl := ⟨fun _ a v => v = .num a.f, fun _ h => h⟩
instance : NotNull Js.Dbl := ⟨by rintro _ _ _ rfl; rfl⟩

theorem SimE.dlit {p s} (b : Nat) : SimE p s (.lit (.num (F64.ofBits b))) (Js.Dbl.lit b) :=
  fun _ _ => ⟨_, _, Evals.lit _ _ _, Ext.refl _, rfl⟩

/-- A `Js.Num` literal the heap holds as `ofInt` can be read as a double exactly. -/
theorem SimE.dnumLit {p s} (a : Js.Num) : SimE p s (.lit (.num (F64.ofInt a.val))) (⟨F64.ofInt a.val⟩ : Js.Dbl) :=
  fun _ _ => ⟨_, _, Evals.lit _ _ _, Ext.refl _, rfl⟩

/-- Any `F64` literal evaluates to its double, whatever encoding emitted it. -/
theorem SimE.dnum {p s} (x : F64) : SimE p s (.lit (.num x)) (⟨x⟩ : Js.Dbl) :=
  fun _ _ => ⟨_, _, Evals.lit _ _ _, Ext.refl _, rfl⟩
theorem SimE.dadd {p s x y} {a b r : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b)
    (h : Js.Dbl.add a b = ok r) : SimE p s (.bin .add x y) r := by
  refine sim_bin hx hy ?_
  rintro _ _ _ rfl rfl
  have : r = ⟨a.f.add b.f⟩ := by simpa [Js.Dbl.add] using h.symm
  subst this; exact ⟨_, rfl, rfl⟩
theorem SimE.dsub {p s x y} {a b r : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b)
    (h : Js.Dbl.sub a b = ok r) : SimE p s (.bin .sub x y) r := by
  refine sim_bin hx hy ?_
  rintro _ _ _ rfl rfl
  have : r = ⟨a.f.sub b.f⟩ := by simpa [Js.Dbl.sub] using h.symm
  subst this; exact ⟨_, rfl, rfl⟩
theorem SimE.dmul {p s x y} {a b r : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b)
    (h : Js.Dbl.mul a b = ok r) : SimE p s (.bin .mul x y) r := by
  refine sim_bin hx hy ?_
  rintro _ _ _ rfl rfl
  have : r = ⟨a.f.mul b.f⟩ := by simpa [Js.Dbl.mul] using h.symm
  subst this; exact ⟨_, rfl, rfl⟩
theorem SimE.ddiv {p s x y} {a b r : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b)
    (h : Js.Dbl.div a b = ok r) : SimE p s (.bin .div x y) r := by
  refine sim_bin hx hy ?_
  rintro _ _ _ rfl rfl
  have : r = ⟨a.f.div b.f⟩ := by simpa [Js.Dbl.div] using h.symm
  subst this; exact ⟨_, rfl, rfl⟩
theorem SimE.drem {p s x y} {a b r : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b)
    (h : Js.Dbl.rem a b = ok r) : SimE p s (.bin .rem x y) r := by
  refine sim_bin hx hy ?_
  rintro _ _ _ rfl rfl
  have : r = ⟨a.f.rem b.f⟩ := by simpa [Js.Dbl.rem] using h.symm
  subst this; exact ⟨_, rfl, rfl⟩

theorem SimE.dneg {p s e} {a r : Js.Dbl} (hx : SimE p s e a) (h : Js.Dbl.neg a = ok r) :
    SimE p s (.neg e) r := by
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, rfl⟩ := hx s₁ h₁
  have : r = ⟨a.f.neg⟩ := by simpa [Js.Dbl.neg] using h.symm
  subst this; exact ⟨_, s₂, Evals.neg ev, h₂, rfl⟩

theorem SimE.dmath {p s e} (f : F64 → F64) {a r : Js.Dbl} (hx : SimE p s e a)
    (h : Js.Dbl.math f a = ok r) : SimE p s (.math f e) r := by
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, rfl⟩ := hx s₁ h₁
  have : r = ⟨f a.f⟩ := by simpa [Js.Dbl.math] using h.symm
  subst this; exact ⟨_, s₂, Evals.math ev, h₂, rfl⟩

theorem SimE.dmin {a b : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimE p s (.prim .min [x, y]) (Js.Dbl.min a b) := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨v, w, rfl, rfl, rfl⟩
  exact ⟨_, _, by simp [primV, Js.Dbl.min], List.prefix_refl _, rfl⟩
theorem SimE.dmax {a b : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimE p s (.prim .max [x, y]) (Js.Dbl.max a b) := by
  refine sim_prim (args2 hx hy) ?_
  rintro _ _ ⟨v, w, rfl, rfl, rfl⟩
  exact ⟨_, _, by simp [primV, Js.Dbl.max], List.prefix_refl _, rfl⟩

theorem SimE.dnumFinite {a : Js.Dbl} (hx : SimE p s x a) : SimE p s (.prim .numFinite [x]) (Js.Dbl.isFinite a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, rfl⟩
  exact ⟨.bool a.f.isFin, h, by simp [primV, Core.numFinite, Js.Dbl.isFinite], List.prefix_refl _, rfl⟩
theorem SimE.dnumInteger {a : Js.Dbl} (hx : SimE p s x a) : SimE p s (.prim .numInteger [x]) (Js.Dbl.isInteger a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, rfl⟩
  exact ⟨.bool a.f.isInt', h, by simp [primV, Core.numInteger, Js.Dbl.isInteger], List.prefix_refl _, rfl⟩
theorem SimE.dnumSafe {a : Js.Dbl} (hx : SimE p s x a) : SimE p s (.prim .numSafe [x]) (Js.Dbl.isSafe a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, rfl⟩
  exact ⟨.bool a.f.isSafe, h, by simp [primV, Core.numSafe, Js.Dbl.isSafe], List.prefix_refl _, rfl⟩
theorem SimE.dnumNaN {a : Js.Dbl} (hx : SimE p s x a) : SimE p s (.prim .numNaN [x]) (Js.Dbl.isNaN a) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, rfl⟩
  exact ⟨.bool a.f.isNan, h, by simp [primV, Core.numNaN, Js.Dbl.isNaN], List.prefix_refl _, rfl⟩

/-- `Js.Dbl.numOf` retypes an exact double as a safe integer when it holds one. -/
theorem dnumOf_isInt {x : F64} {r : Js.Num} (h : Js.Dbl.numOf ⟨x⟩ = ok r) : Core.F64.IsInt x r.val := by
  cases x with
  | nan => simp only [Js.Dbl.numOf] at h; exact (fail_not_ok h).elim
  | inf s => simp only [Js.Dbl.numOf] at h; exact (fail_not_ok h).elim
  | fin s n =>
    simp only [Js.Dbl.numOf] at h
    split at h
    · rename_i hn
      simp only [Js.mk] at h
      split at h
      · rename_i _
        simp only [ok.injEq] at h
        subst h
        have hu : 0 < F64.unit := by rw [F64.unit]; exact Nat.pow_pos (by decide)
        have hd : n / F64.unit * F64.unit = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hn)
        by_cases hn0 : n = 0
        · subst hn0
          cases s with
          | false => exact Or.inl (by simp [F64.ofInt, F64.signed])
          | true => exact Or.inr ⟨by simp [F64.signed], rfl⟩
        · have hdv : F64.unit ∣ n := Nat.dvd_of_mod_eq_zero hn
          have hk : 0 < n / F64.unit := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdv) hu
          cases s with
          | false =>
            left
            simp only [F64.ofInt, F64.signed, Bool.false_eq_true, if_false]
            have hneg : ¬ (↑(n / F64.unit) : Int) < 0 := by omega
            rw [decide_eq_false hneg, Int.natAbs_natCast, hd]
          | true =>
            left
            simp only [F64.ofInt, F64.signed, if_true]
            have hneg : (-(↑(n / F64.unit) : Int)) < 0 := by omega
            rw [decide_eq_true hneg, Int.natAbs_neg, Int.natAbs_natCast, hd]
      · exact (fail_not_ok h).elim
    · exact (fail_not_ok h).elim

theorem SimE.dnumFinite_opt {k} {a : Opt k Js.Dbl} (hx : SimE p s x a) :
    SimE p s (.prim .numFinite [x]) (Option.getD (a.map Js.Dbl.isFinite) false) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  cases a with
  | none =>
    have hn : nothingOk k v := ri
    cases k <;> simp only [nothingOk] at hn
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numFinite], List.prefix_refl _, rfl⟩
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numFinite], List.prefix_refl _, rfl⟩
    · rcases hn with rfl | rfl <;> exact ⟨.bool false, h, by simp [primV, Core.numFinite], List.prefix_refl _, rfl⟩
  | some d =>
    obtain rfl : v = .num d.f := ri
    exact ⟨.bool (Js.Dbl.isFinite d), h, by simp [primV, Core.numFinite, Js.Dbl.isFinite], List.prefix_refl _, rfl⟩
theorem SimE.dnumInteger_opt {k} {a : Opt k Js.Dbl} (hx : SimE p s x a) :
    SimE p s (.prim .numInteger [x]) (Option.getD (a.map Js.Dbl.isInteger) false) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  cases a with
  | none =>
    have hn : nothingOk k v := ri
    cases k <;> simp only [nothingOk] at hn
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numInteger], List.prefix_refl _, rfl⟩
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numInteger], List.prefix_refl _, rfl⟩
    · rcases hn with rfl | rfl <;> exact ⟨.bool false, h, by simp [primV, Core.numInteger], List.prefix_refl _, rfl⟩
  | some d =>
    obtain rfl : v = .num d.f := ri
    exact ⟨.bool (Js.Dbl.isInteger d), h, by simp [primV, Core.numInteger, Js.Dbl.isInteger], List.prefix_refl _, rfl⟩
theorem SimE.dnumSafe_opt {k} {a : Opt k Js.Dbl} (hx : SimE p s x a) :
    SimE p s (.prim .numSafe [x]) (Option.getD (a.map Js.Dbl.isSafe) false) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  cases a with
  | none =>
    have hn : nothingOk k v := ri
    cases k <;> simp only [nothingOk] at hn
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numSafe], List.prefix_refl _, rfl⟩
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numSafe], List.prefix_refl _, rfl⟩
    · rcases hn with rfl | rfl <;> exact ⟨.bool false, h, by simp [primV, Core.numSafe], List.prefix_refl _, rfl⟩
  | some d =>
    obtain rfl : v = .num d.f := ri
    exact ⟨.bool (Js.Dbl.isSafe d), h, by simp [primV, Core.numSafe, Js.Dbl.isSafe], List.prefix_refl _, rfl⟩
theorem SimE.dnumNaN_opt {k} {a : Opt k Js.Dbl} (hx : SimE p s x a) :
    SimE p s (.prim .numNaN [x]) (Option.getD (a.map Js.Dbl.isNaN) false) := by
  refine sim_prim (args1 hx) ?_
  rintro h _ ⟨v, rfl, ri⟩
  cases a with
  | none =>
    have hn : nothingOk k v := ri
    cases k <;> simp only [nothingOk] at hn
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numNaN], List.prefix_refl _, rfl⟩
    · cases hn; exact ⟨.bool false, h, by simp [primV, Core.numNaN], List.prefix_refl _, rfl⟩
    · rcases hn with rfl | rfl <;> exact ⟨.bool false, h, by simp [primV, Core.numNaN], List.prefix_refl _, rfl⟩
  | some d =>
    obtain rfl : v = .num d.f := ri
    exact ⟨.bool (Js.Dbl.isNaN d), h, by simp [primV, Core.numNaN, Js.Dbl.isNaN], List.prefix_refl _, rfl⟩
theorem SimE.dnumOf {p s e} {a : Js.Dbl} {r : Js.Num} (hx : SimE p s e a) (h : Js.Dbl.numOf a = ok r) :
    SimE p s e r := by
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, rfl⟩ := hx s₁ h₁
  exact ⟨_, s₂, ev, h₂, _, rfl, dnumOf_isInt h⟩

theorem SimE.dlen_str {p s e} {a : List Nat} {r : Js.Dbl} (hx : SimE p s e a) (h : Js.Dbl.len a = ok r) :
    SimE p s (.length e) r := by
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, rfl⟩ := hx s₁ h₁
  obtain ⟨F, hF⟩ := ev
  have : r = ⟨F64.ofInt a.length⟩ := by simpa [Js.Dbl.len] using h.symm
  subst this
  refine ⟨.num (F64.ofInt a.length), s₂, ⟨F + 1, fun f hf => ?_⟩, h₂, rfl⟩
  obtain ⟨g, rfl, hg⟩ := succ_of_le hf
  simp [eval, hF g hg]
theorem SimE.dlen_arr {p s e α} {_ : TyRep α} {a : List α} {r : Js.Dbl} (hx : SimE p s e a) (h : Js.Dbl.len a = ok r) :
    SimE p s (.length e) r := by
  intro s₁ h₁
  obtain ⟨v, s₂, ev, h₂, l, vs, rfl, hl, hf⟩ := hx s₁ h₁
  have hlen := hf.length_eq
  have : r = ⟨F64.ofInt a.length⟩ := by simpa [Js.Dbl.len] using h.symm
  subst this
  refine ⟨_, s₂, Evals.length ev hl, h₂, ?_⟩
  rw [hlen]
  rfl

theorem SimE.dstrIndexOf {a b : List Nat} {r : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b)
    (h : Js.Dbl.strIndexOf a b = ok r) : SimE p s (.prim .strIndexOf [x, y]) r := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, Js.strIndexOf a b = ok n ∧ r = ⟨F64.ofInt n.val⟩ := by
    simp only [Js.Dbl.strIndexOf] at h
    cases hjs : Js.strIndexOf a b with
    | ret n => rw [hjs] at h; simp at h; exact ⟨n, rfl, h.symm⟩
    | div => rw [hjs] at h; simp at h
    | vis e k => rw [hjs] at h; simp at h
  refine sim_prim (args2 hx hy) ?_
  rintro h' _ ⟨v, w, rfl, rfl, rfl⟩
  exact ⟨numVal n, _, by simp [primV, hn, Result.match.ok], List.prefix_refl _, rfl⟩
theorem SimE.dstrLastIndexOf {a b : List Nat} {r : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b)
    (h : Js.Dbl.strLastIndexOf a b = ok r) : SimE p s (.prim .strLastIndexOf [x, y]) r := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, Js.strLastIndexOf a b = ok n ∧ r = ⟨F64.ofInt n.val⟩ := by
    simp only [Js.Dbl.strLastIndexOf] at h
    cases hjs : Js.strLastIndexOf a b with
    | ret n => rw [hjs] at h; simp at h; exact ⟨n, rfl, h.symm⟩
    | div => rw [hjs] at h; simp at h
    | vis e k => rw [hjs] at h; simp at h
  refine sim_prim (args2 hx hy) ?_
  rintro h' _ ⟨v, w, rfl, rfl, rfl⟩
  exact ⟨numVal n, _, by simp [primV, hn, Result.match.ok], List.prefix_refl _, rfl⟩
theorem SimE.dcharCodeAt {a : List Nat} {i : Js.Num} {r : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y i)
    (h : Js.Dbl.charCodeAt a i = ok r) : SimE p s (.prim .charCodeAt [x, y]) r := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, Js.charCodeAt a i = ok n ∧ r = ⟨F64.ofInt n.val⟩ := by
    simp only [Js.Dbl.charCodeAt] at h
    cases hjs : Js.charCodeAt a i with
    | ret n => rw [hjs] at h; simp at h; exact ⟨n, rfl, h.symm⟩
    | div => rw [hjs] at h; simp at h
    | vis e k => rw [hjs] at h; simp at h
  refine sim_prim (args2 hx hy) ?_
  rintro h' _ ⟨v, w, rfl, rfl, ri⟩
  exact ⟨numVal n, _, by simp [primV, num_arg ri, hn, Result.match.ok], List.prefix_refl _, rfl⟩

theorem SimC.dlt {p s x y} {a b : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimC p s (.bin .lt x y) (a.f.lt b.f = true) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.dgt {p s x y} {a b : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimC p s (.bin .gt x y) (b.f.lt a.f = true) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.dle {p s x y} {a b : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimC p s (.bin .le x y) (a.f.le b.f = true) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.dge {p s x y} {a b : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimC p s (.bin .ge x y) (b.f.le a.f = true) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.deq {p s x y} {a b : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimC p s (.bin .eq x y) (a.f.eq b.f = true) :=
  sim_cmp hx hy (by rintro _ _ _ rfl rfl; simp [binary])
theorem SimC.dne {p s x y} {a b : Js.Dbl} (hx : SimE p s x a) (hy : SimE p s y b) :
    SimC p s (.bin .ne x y) (¬(a.f.eq b.f = true)) :=
  SimC.ne_of_eq (SimC.deq hx hy)

/-- `if (d)` on a double: falsy exactly at `0`, `-0` and `NaN`. -/
theorem SimB.dbl {p s e} {a : Js.Dbl} (h : SimE p s e a) : SimB p s e (Js.Dbl.truthy (some a) = true) := by
  intro s₁ h₁
  obtain ⟨v, s₂, he, hk, rfl⟩ := h s₁ h₁
  refine ⟨_, s₂, he, hk, ?_⟩
  obtain ⟨f⟩ := a
  match f with
  | .nan => exact Iff.rfl
  | .inf _ => exact Iff.rfl
  | .fin _ n => match n with | 0 => exact Iff.rfl | _ + 1 => exact Iff.rfl

theorem SimB.dbl_opt {p s e k} {a : Opt k Js.Dbl} (h : SimE p s e a) : SimB p s e (Js.Dbl.truthy a = true) :=
  opt_cases (Q := fun o => SimB p s e (Js.Dbl.truthy o = true)) a h
    (fun h => (SimB.none h rfl).iff (by simp [Js.Dbl.truthy]))
    (fun _ h => (SimB.dbl (SimE.some_inv h)).iff (by simp [Js.Dbl.truthy]))

end Core

/-- The heap half of a step's fact. -/
def carryHeap (kE : Lean.Expr) : MetaM Lean.Expr := do
  let t ← whnfR (← instantiateMVars (← inferType kE))
  let t' ← whnfCore (← unfoldDefinition t)
  let k' ← mkExpectedTypeHint kE t'
  if t.isAppOf ``Core.Upd || t.isAppOf ``Core.Fr then mkAppM ``And.left #[k'] else mkAppM ``And.right #[k']

/-- Whether a literal list of strings contains a literal string. -/
partial def listHas (l y : Lean.Expr) : Bool :=
  if l.isAppOfArity ``List.cons 3 then l.getArg! 1 == y || listHas (l.getArg! 2) y else false

/-- `∀ y ∈ W2, y ∈ W`, as a proposition. -/
def inferSubset (W W2 : Lean.Expr) : MetaM Lean.Expr := do
  withLocalDeclD `y (mkConst ``String) fun y => do
    let m2 ← mkAppOptM ``Membership.mem #[none, none, none, W2, y]
    let m1 ← mkAppOptM ``Membership.mem #[none, none, none, W, y]
    mkForallFVars #[y] (← mkArrow m2 m1)

/-- Moves every fact about variables across a step. -/
elab "carry " k:term : tactic => withMainContext do
  let kE ← Tactic.elabTerm k none
  let kT ← whnfR (← instantiateMVars (← inferType kE))
  let old := kT.getArg! 0
  let new := kT.getArg! 1
  let isUpd := kT.isAppOf ``Core.Upd
  let isFr := kT.isAppOf ``Core.Fr
  let x := if isUpd then kT.getArg! 2 else mkNatLit 0
  let W := if isFr then kT.getArg! 2 else mkNatLit 0
  let heap ← carryHeap kE
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t0 := d.type.consumeMData
    unless t0.getAppFn.isMVar || t0.isAppOf ``Core.V || t0.isAppOf ``Core.Fr || t0.isAppOf ``Core.Base do continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``Core.V 5 && (ty.getArg! 0) == old then
      let y := ty.getArg! 1
      let g ← getMainGoal
      if isFr then
        if listHas W y then
          replaceMainGoal [← g.tryClear d.fvarId]
          continue
        let ne ← mkDecideProof (mkNot (← mkAppOptM ``Membership.mem #[none, none, none, W, y]))
        let pf ← mkAppM ``Core.V.fr #[kE, ne, d.toExpr]
        let (_, g') ← (← g.assert d.userName (← inferType pf) pf).intro1P
        replaceMainGoal [← g'.tryClear d.fvarId]
      else if isUpd then
        if y == x then
          replaceMainGoal [← g.tryClear d.fvarId]
          continue
        let ne ← mkDecideProof (mkNot (← mkEq y x))
        let pf ← mkAppM ``Core.V.upd #[kE, ne, d.toExpr]
        let (_, g') ← (← g.assert d.userName (← inferType pf) pf).intro1P
        replaceMainGoal [← g'.tryClear d.fvarId]
      else
        let pf ← mkAppM ``Core.V.ext #[kE, d.toExpr]
        let (_, g') ← (← g.assert d.userName (← inferType pf) pf).intro1P
        replaceMainGoal [← g'.tryClear d.fvarId]
    else if ty.isAppOfArity ``Core.Fr 3 && (ty.getArg! 1) == old then
      let g ← getMainGoal
      -- A callback's own variables aren't in the loop's frame, and it doesn't need the frame.
      if isUpd && !listHas (ty.getArg! 2) x then
        replaceMainGoal [← g.tryClear d.fvarId]
        continue
      let pf ← if isFr then do
          let W2 := ty.getArg! 2
          let hs ← mkDecideProof (← inferSubset W W2)
          mkAppM ``Core.Fr.sub #[d.toExpr, kE, hs]
        else if isUpd then do
          let hx ← mkDecideProof (← mkAppOptM ``Membership.mem #[none, none, none, ty.getArg! 2, x])
          mkAppM ``Core.Fr.upd #[d.toExpr, kE, hx]
        else mkAppM ``Core.Fr.ext #[d.toExpr, kE]
      let (_, g') ← (← g.assert d.userName (← inferType pf) pf).intro1P
      replaceMainGoal [← g'.tryClear d.fvarId]
    else if ty.isAppOfArity ``Core.Base 2 && (ty.getArg! 1) == old then
      let g ← getMainGoal
      let pre ← mkAppM ``List.IsPrefix.trans #[d.toExpr, heap]
      let t ← mkAppM ``Core.Base #[ty.getArg! 0, new]
      let pf ← mkExpectedTypeHint pre t
      let (_, g') ← (← g.assert d.userName t pf).intro1P
      replaceMainGoal [← g'.tryClear d.fvarId]

