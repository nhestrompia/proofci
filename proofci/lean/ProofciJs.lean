import Aeneas
import F64

/-!
# JavaScript numbers for translated TypeScript

`Js.Num` is a safe integer. Every operation agrees with JavaScript whenever it
succeeds. It fails whenever the exact result is not a safe integer, so a proof
that a function returns a value also proves it never rounded, overflowed or
produced `NaN` or `Infinity`.

`Js.Dbl` is a full IEEE-754 binary64 (`Core.F64`): fractions, `NaN`, `Infinity`
and `-0` exactly as JavaScript computes them. It is the sibling of `Js.Num` for
functions that work on prices, percentages, averages or ratios. `ok` means the
same thing for both: JavaScript computes that value.

The direction matters: `ok v` means JavaScript computes `v`. A failure says
nothing about JavaScript, so code that uses unmodelled forms is unproved, never
misjudged.

This file declares no axioms.
-/

open Aeneas Aeneas.Std Result

namespace Js

/-- `Number.MAX_SAFE_INTEGER` -/
abbrev MAX : Int := 9007199254740991

structure Num where
  val : Int
  lo : -9007199254740991 ≤ val
  hi : val ≤ 9007199254740991

@[ext] theorem Num.ext {x y : Num} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

instance : DecidableEq Num := fun x y =>
  if h : x.val = y.val then isTrue (Num.ext h) else isFalse (fun e => h (e ▸ rfl))

instance : Repr Num := ⟨fun x _ => repr x.val⟩
instance : Inhabited Num := ⟨⟨0, by decide, by decide⟩⟩

@[scalar_tac x.val]
theorem Num.bounds (x : Num) : -9007199254740991 ≤ x.val ∧ x.val ≤ 9007199254740991 := ⟨x.lo, x.hi⟩

/-- Lets `scalar_tac` see through number literals in translated code. -/
@[simp, scalar_tac_simps] theorem Num.val_mk (v : Int) (a : -9007199254740991 ≤ v) (b : v ≤ 9007199254740991) :
    (Num.mk v a b).val = v := rfl

/-- Fails unless `v` is a safe integer. -/
def mk (v : Int) : Result Num :=
  if h : -9007199254740991 ≤ v ∧ v ≤ 9007199254740991 then ok ⟨v, h.1, h.2⟩
  else fail .integerOverflow

def add (x y : Num) : Result Num := mk (x.val + y.val)
def sub (x y : Num) : Result Num := mk (x.val - y.val)
def mul (x y : Num) : Result Num := mk (x.val * y.val)
def neg (x : Num) : Result Num := mk (-x.val)

/-- `x / y`, when the quotient is an integer. -/
def div (x y : Num) : Result Num :=
  if y.val = 0 then fail .divisionByZero
  else if x.val % y.val = 0 then mk (x.val / y.val) else fail .undef

/-- `x % y`. The result takes the sign of `x`, as in JavaScript. -/
def rem (x y : Num) : Result Num :=
  if y.val = 0 then fail .divisionByZero else mk (Int.tmod x.val y.val)

/-- `Math.floor(x / y)`. For safe integers, rounding the double quotient never
    crosses an integer, so the floor is exact. `tests/test_js_numbers.py`
    compares this with Node. -/
def floorDiv (x y : Num) : Result Num :=
  if y.val = 0 then fail .divisionByZero else mk (Int.fdiv x.val y.val)

/-- `Math.ceil(x / y)` -/
def ceilDiv (x y : Num) : Result Num :=
  if y.val = 0 then fail .divisionByZero else mk (-Int.fdiv (-x.val) y.val)

/-- `Math.trunc(x / y)` -/
def truncDiv (x y : Num) : Result Num :=
  if y.val = 0 then fail .divisionByZero else mk (Int.tdiv x.val y.val)

/-- `Math.abs(x)`. Always safe. -/
def abs (x : Num) : Num :=
  ⟨Int.natAbs x.val, by have := x.lo; have := x.hi; omega, by have := x.lo; have := x.hi; omega⟩

/-- `Math.min(x, y)` -/
def min (x y : Num) : Num := if x.val ≤ y.val then x else y

/-- `Math.max(x, y)` -/
def max (x y : Num) : Num := if x.val ≤ y.val then y else x

/-- `x!`. JavaScript would carry on with the null; the model stops, which is the
    safe direction. -/
def unwrap {α} (x : Option α) : Result α :=
  match x with
  | some v => ok v
  | none => fail .undef

/-- A method call on a `null`/`undefined` receiver throws a TypeError in
    JavaScript — `.panic`, not `.undef`: `x!` and `as` keep going in JS, a
    method call doesn't. `Js.agree` counts `.panic` against a Node throw. -/
def unwrapPanic {α} (x : Option α) : Result α :=
  match x with
  | some v => ok v
  | none => fail .panic

/-- `xs.filter((x): x is T => ...)`: the type says every kept value is present. -/
def unwrapAll {α} : List (Option α) → Result (List α)
  | [] => ok []
  | x :: rest => do
    let v ← unwrap x
    let vs ← unwrapAll rest
    ok (v :: vs)

/-- `if (x)` on a possibly missing value. A present value can still be falsy. -/
def truthyStr : Option (List Nat) → Bool
  | some s => !s.isEmpty
  | none => false
def truthyNum : Option Num → Bool
  | some n => n.val != 0
  | none => false
def truthyBool : Option Bool → Bool
  | some b => b
  | none => false
def truthyBig : Option Int → Bool
  | some n => n != 0
  | none => false


theorem mk_spec (v : Int) (h1 : -9007199254740991 ≤ v) (h2 : v ≤ 9007199254740991) :
    mk v ⦃ r => r.val = v ⦄ := by
  simp [mk, h1, h2, WP.spec_ok]

@[step] theorem add_spec (x y : Num)
    (h1 : -9007199254740991 ≤ x.val + y.val) (h2 : x.val + y.val ≤ 9007199254740991) :
    add x y ⦃ r => r.val = x.val + y.val ⦄ := mk_spec _ h1 h2

@[step] theorem sub_spec (x y : Num)
    (h1 : -9007199254740991 ≤ x.val - y.val) (h2 : x.val - y.val ≤ 9007199254740991) :
    sub x y ⦃ r => r.val = x.val - y.val ⦄ := mk_spec _ h1 h2

@[step] theorem mul_spec (x y : Num)
    (h1 : -9007199254740991 ≤ x.val * y.val) (h2 : x.val * y.val ≤ 9007199254740991) :
    mul x y ⦃ r => r.val = x.val * y.val ⦄ := mk_spec _ h1 h2

@[step] theorem neg_spec (x : Num) : neg x ⦃ r => r.val = -x.val ⦄ :=
  mk_spec _ (by have := x.hi; omega) (by have := x.lo; omega)

/-- `x % y` for a positive divisor: Lean's `Int.tmod`, which truncates toward zero like JavaScript. -/
@[step] theorem rem_spec (x y : Num) (hy : 0 < y.val) :
    rem x y ⦃ r => r.val = Int.tmod x.val y.val ⦄ := by
  have hy' : y.val ≠ 0 := by omega
  have h1 := Int.tmod_lt_of_pos x.val hy
  have h2 := Int.lt_tmod_of_pos x.val hy
  have := y.hi
  simp only [rem, hy', ite_false]
  exact mk_spec _ (by omega) (by omega)

@[step] theorem truncDiv_spec (x y : Num) (hy : y.val ≠ 0) :
    truncDiv x y ⦃ r => r.val = x.val.tdiv y.val ⦄ := by
  simp only [truncDiv, ite_eq_right hy]
  have hb : (x.val.tdiv y.val).natAbs ≤ x.val.natAbs := Int.natAbs_tdiv_le_natAbs _ _
  exact mk_spec _ (by have := x.lo; have := x.hi; omega) (by have := x.lo; have := x.hi; omega)

@[step] theorem floorDiv_spec (x y : Num) (hy : 0 < y.val) :
    floorDiv x y ⦃ r => r.val = x.val / y.val ⦄ := by
  have hy' : y.val ≠ 0 := by omega
  have h : Int.fdiv x.val y.val = x.val / y.val := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ hy.le]
  have hl := x.lo
  have hh := x.hi
  have lower : -9007199254740991 ≤ x.val / y.val :=
    (Int.le_ediv_iff_mul_le hy).mpr (by omega)
  have upper : x.val / y.val < 9007199254740992 :=
    Int.ediv_lt_of_lt_mul hy (by omega)
  simp only [floorDiv, hy', ite_false, h]
  exact mk_spec _ lower (by omega)

@[simp] theorem min_val (x y : Num) : (min x y).val = Min.min x.val y.val := by
  simp only [min]
  split <;> omega

@[simp] theorem max_val (x y : Num) : (max x y).val = Max.max x.val y.val := by
  simp only [max]
  split <;> omega

@[step] theorem unwrap_spec {α} (v : α) : unwrap (some v) ⦃ r => r = v ⦄ := by
  simp [unwrap, WP.spec_ok]

@[step] theorem unwrapPanic_spec {α} (v : α) : unwrapPanic (some v) ⦃ r => r = v ⦄ := by
  simp [unwrapPanic, WP.spec_ok]

/-- `a / b` on `bigint`: truncates, and throws on zero. -/
def bdiv (a b : Int) : Result Int := if b = 0 then fail .panic else ok (Int.tdiv a b)

/-- `a % b` on `bigint`: takes the sign of `a`, and throws on zero. -/
def brem (a b : Int) : Result Int := if b = 0 then fail .panic else ok (Int.tmod a b)

@[step] theorem bdiv_spec (a b : Int) (h : b ≠ 0) : bdiv a b ⦃ r => r = Int.tdiv a b ⦄ := by
  simp [bdiv, h, WP.spec_ok]

@[step] theorem brem_spec (a b : Int) (h : b ≠ 0) : brem a b ⦃ r => r = Int.tmod a b ⦄ := by
  simp [brem, h, WP.spec_ok]

/-- `try { body } catch { handler }`. `.panic` is only produced where JavaScript throws
    (`throw`, a built-in's TypeError/RangeError), so the handler runs for exceptions and never
    for leaving the model (`.undef` and the other codes) or an Effect defect
    (`.assertionFailure`, `Js.Eff.die`). -/
def attempt {α} (body handler : Result α) : Result α :=
  match body.match with
  | .vis (.fail .panic) _ => handler
  | _ => body

@[simp] theorem attempt_ok {α} (v : α) (h : Result α) : attempt (ok v) h = ok v := by
  simp [attempt]

@[simp] theorem attempt_panic {α} (h : Result α) : attempt (fail .panic) h = h := by
  simp [attempt]

/-! ## Step lemmas for emitted code

The view emits `do`-notation that elaborates to `Bind.bind` (the `>>=` class
projection), not `Aeneas.Std.bind`. `step` recognizes both, and `bind_tc_eq`
lets `simp` normalize one into the other; `spec_bind'` is `spec_bind` stated on
the emitted form for manual proofs. -/

theorem spec_bind' {α β : Type _} {k : α → Result β} {Pₖ : WP.Post β} {m : Result α} {Pₘ : WP.Post α} :
    WP.spec m Pₘ → (∀ x, Pₘ x → WP.spec (k x) Pₖ) → WP.spec (Bind.bind m k) Pₖ := WP.spec_bind

/-- `let x ← if c then a else b …`: the step_simps normalizer pushes the bind
    inside the branches, so `step*` leaves one goal per branch. -/
@[step_simps] theorem bind_tc_ite {α β : Type _} {c : Prop} [Decidable c]
    (a b : Result α) (f : α → Result β) :
    Bind.bind (if c then a else b) f = if c then Bind.bind a f else Bind.bind b f := by
  by_cases h : c <;> simp [h]

/-- `Std.bind` version of `bind_tc_ite`: `do`-blocks elaborate to `Bind.bind`
    while library code uses `Aeneas.Std.bind`, so both forms get a pushing lemma. -/
theorem bind_ite {α β : Type _} {c : Prop} [Decidable c]
    (a b : Result α) (f : α → Result β) :
    Std.bind (if c then a else b) f = if c then Std.bind a f else Std.bind b f := by
  by_cases h : c <;> simp [h]

/-- `let x ← if c then a else b …`: split the condition at bind position. Both
    branches keep the same postcondition. Not tagged `@[step]`: tagging it makes
    `step*` create a shared-post metavariable goal that stalls proofs. Push the
    bind under the `if` with `bind_tc_ite`/`bind_ite` and use `split` instead. -/
theorem spec_ite {α : Type _} {c : Prop} [Decidable c] {a b : Result α} {post : WP.Post α}
    (h₁ : c → WP.spec a post) (h₂ : ¬c → WP.spec b post) :
    WP.spec (if c then a else b) post := by
  by_cases h : c
  · simpa [h] using h₁ h
  · simpa [h] using h₂ h

/-- Inverting a `Bind.bind` equation on the emitted form, for manual proofs. -/
theorem bind_tc_inv {α β : Type _} {x : Result α} {f : α → Result β} {r : β}
    (h : Bind.bind x f = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  revert h
  refine Result.cases (motive := fun x => Bind.bind x f = ok r → ∃ a, x = ok a ∧ f a = ok r) x ?_ ?_ ?_
  · intro a h; exact ⟨a, rfl, by simpa using h⟩
  · intro i k h; simp at h
  · intro h; simp at h

/-! ## Arrays

An array is a `List`. Translated code never shares one between two names while
changing it: the translator's ownership check rejects that, so a value is enough. -/

/-- `xs.length` -/
def len {α} (xs : List α) : Result Num := mk xs.length

/-- `xs[i]`. A negative or out-of-range index reads `undefined`. -/
def at_ {α} (xs : List α) (i : Num) : Option α :=
  if i.val < 0 then none else xs[i.val.toNat]?

/-- `xs[i] = v` for an index inside the array. Writing past the end would make
    holes, so the model stops there. -/
def setAt {α} (xs : List α) (i : Num) (v : α) : Result (List α) :=
  if 0 ≤ i.val ∧ i.val < xs.length then ok (xs.set i.val.toNat v) else fail .undef

/-- A `slice` bound: negative counts from the end, and it is clamped to the array. -/
def bound (n : Nat) (i : Num) : Nat :=
  if i.val < 0 then (Max.max (n + i.val) 0).toNat else Min.min i.val.toNat n

/-- `xs.slice(a, b)` -/
def slice {α} (xs : List α) (a b : Num) : List α :=
  let from_ := bound xs.length a
  (xs.take (bound xs.length b)).drop from_

/-- `xs.slice(a)` -/
def sliceFrom {α} (xs : List α) (a : Num) : List α := xs.drop (bound xs.length a)

/-- `xs.includes(v)`, for values compared by value. -/
def includes {α} [DecidableEq α] (xs : List α) (v : α) : Bool := xs.contains v

/-- `xs.indexOf(v)`, for values compared by value. -/
def indexOf {α} [DecidableEq α] (xs : List α) (v : α) : Result Num :=
  match xs.idxOf? v with
  | some i => mk i
  | none => mk (-1)

def map {α β} (f : α → Result β) : List α → Result (List β)
  | [] => ok []
  | x :: rest => do
    let y ← f x
    let ys ← map f rest
    ok (y :: ys)

def filter {α} (f : α → Result Bool) : List α → Result (List α)
  | [] => ok []
  | x :: rest => do
    let keep ← f x
    let ys ← filter f rest
    ok (if keep then x :: ys else ys)

def some_ {α} (f : α → Result Bool) : List α → Result Bool
  | [] => ok false
  | x :: rest => do
    let hit ← f x
    if hit then ok true else some_ f rest

def every {α} (f : α → Result Bool) : List α → Result Bool
  | [] => ok true
  | x :: rest => do
    let hit ← f x
    if hit then every f rest else ok false

def find {α} (f : α → Result Bool) : List α → Result (Option α)
  | [] => ok none
  | x :: rest => do
    let hit ← f x
    if hit then ok (some x) else find f rest

def reduce {α β} (f : β → α → Result β) (acc : β) : List α → Result β
  | [] => ok acc
  | x :: rest => do
    let next ← f acc x
    reduce f next rest

section Monotone
open Lean.Order

-- A recursive function that calls itself inside a callback is still a `partial_fixpoint`.
@[partial_fixpoint_monotone]
theorem monotone_map {γ : Type} [Lean.Order.PartialOrder γ] {α β} (f : γ → α → Result β) (xs : List α)
    (hmono : monotone f) : monotone (fun x => map (f x) xs) := by
  induction xs with
  | nil => simp only [map]; apply Lean.Order.monotone_const
  | cons x rest ih =>
    simp only [map]
    apply Aeneas.Std.bind_mono
    · exact Lean.Order.monotone_apply x f hmono
    · apply Lean.Order.monotone_of_monotone_apply; intro y
      apply Aeneas.Std.bind_mono
      · exact ih
      · apply Lean.Order.monotone_const

@[partial_fixpoint_monotone]
theorem monotone_filter {γ : Type} [Lean.Order.PartialOrder γ] {α} (f : γ → α → Result Bool) (xs : List α)
    (hmono : monotone f) : monotone (fun x => filter (f x) xs) := by
  induction xs with
  | nil => simp only [filter]; apply Lean.Order.monotone_const
  | cons x rest ih =>
    simp only [filter]
    apply Aeneas.Std.bind_mono
    · exact Lean.Order.monotone_apply x f hmono
    · apply Lean.Order.monotone_of_monotone_apply; intro y
      apply Aeneas.Std.bind_mono
      · exact ih
      · apply Lean.Order.monotone_const

@[partial_fixpoint_monotone]
theorem monotone_some_ {γ : Type} [Lean.Order.PartialOrder γ] {α} (f : γ → α → Result Bool) (xs : List α)
    (hmono : monotone f) : monotone (fun x => some_ (f x) xs) := by
  induction xs with
  | nil => simp only [some_]; apply Lean.Order.monotone_const
  | cons x rest ih =>
    simp only [some_]
    apply Aeneas.Std.bind_mono
    · exact Lean.Order.monotone_apply x f hmono
    · apply Lean.Order.monotone_of_monotone_apply; intro y
      apply Lean.Order.monotone_ite
      · apply Lean.Order.monotone_const
      · exact ih

@[partial_fixpoint_monotone]
theorem monotone_every {γ : Type} [Lean.Order.PartialOrder γ] {α} (f : γ → α → Result Bool) (xs : List α)
    (hmono : monotone f) : monotone (fun x => every (f x) xs) := by
  induction xs with
  | nil => simp only [every]; apply Lean.Order.monotone_const
  | cons x rest ih =>
    simp only [every]
    apply Aeneas.Std.bind_mono
    · exact Lean.Order.monotone_apply x f hmono
    · apply Lean.Order.monotone_of_monotone_apply; intro y
      apply Lean.Order.monotone_ite
      · exact ih
      · apply Lean.Order.monotone_const

@[partial_fixpoint_monotone]
theorem monotone_find {γ : Type} [Lean.Order.PartialOrder γ] {α} (f : γ → α → Result Bool) (xs : List α)
    (hmono : monotone f) : monotone (fun x => find (f x) xs) := by
  induction xs with
  | nil => simp only [find]; apply Lean.Order.monotone_const
  | cons x rest ih =>
    simp only [find]
    apply Aeneas.Std.bind_mono
    · exact Lean.Order.monotone_apply x f hmono
    · apply Lean.Order.monotone_of_monotone_apply; intro y
      apply Lean.Order.monotone_ite
      · apply Lean.Order.monotone_const
      · exact ih

@[partial_fixpoint_monotone]
theorem monotone_reduce {γ : Type} [Lean.Order.PartialOrder γ] {α β} (f : γ → β → α → Result β) (acc : β)
    (xs : List α) (hmono : monotone f) : monotone (fun x => reduce (f x) acc xs) := by
  induction xs generalizing acc with
  | nil => simp only [reduce]; apply Lean.Order.monotone_const
  | cons x rest ih =>
    simp only [reduce]
    apply Aeneas.Std.bind_mono
    · exact Lean.Order.monotone_apply x _ (Lean.Order.monotone_apply acc f hmono)
    · apply Lean.Order.monotone_of_monotone_apply; intro y
      exact ih y

end Monotone

@[simp] theorem map_nil {α β} (f : α → Result β) : map f [] = ok [] := rfl
@[simp] theorem filter_nil {α} (f : α → Result Bool) : filter f [] = ok [] := rfl
@[simp] theorem reduce_nil {α β} (f : β → α → Result β) (acc : β) : reduce f acc [] = ok acc := rfl

/-- Every element `filter` keeps when its predicate always succeeds
    was already in the list it read. -/
theorem spec_filter_mem {α} (g : α → Bool) (xs : List α) :
    WP.spec (filter (fun x => ok (g x)) xs) (fun r => ∀ y ∈ r, y ∈ xs) := by
  induction xs with
  | nil =>
    simp only [filter, WP.spec_ok]
    intro y hy
    exact hy
  | cons x rest ih =>
    simp only [filter]
    apply WP.spec_bind
      (Pₘ := fun (keep : Bool) =>
        WP.spec (Aeneas.Std.bind (filter (fun x => ok (g x)) rest)
          (fun ys => ok (if keep then x :: ys else ys)))
          (fun r => ∀ y ∈ r, y ∈ x :: rest))
    · rw [WP.spec_ok]
      apply WP.spec_bind (Pₘ := fun ys => ∀ y ∈ (if g x then x :: ys else ys), y ∈ x :: rest)
      · apply WP.spec_mono ih
        intro ys ihys y hy
        simp only [List.mem_cons]
        cases hgc : g x <;> simp [hgc, List.mem_cons] at hy
        · exact Or.inr (ihys y hy)
        · cases hy with
          | inl e => exact Or.inl e
          | inr hmem => exact Or.inr (ihys y hmem)
      · intro ys ihys
        rw [WP.spec_ok]
        exact ihys
    · intro keep h
      exact h

/-! Equational forms for the higher-order combinators. The premise is
    per-element on the list's members (`∀ x ∈ xs, f x = ok (g x)`): emitted
    callbacks often only succeed for elements of `xs` (bounded `Js.add`
    etc. under the theorem's hypotheses), so `step*` needs the member-bounded
    form — the `∀ x` versions stay as corollaries. Either way a proof
    discharges the premise pointwise (`intro x hx; simp [cb]`) instead of
    proving a function equality with `funext` on the emitted `do`-block
    lambda. -/

theorem map_eq_mem {α β} {f : α → Result β} {g : α → β} {xs : List α}
    (hf : ∀ x ∈ xs, f x = ok (g x)) : map f xs = ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [map, hf x List.mem_cons_self,
      ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)), Std.bind_ok, List.map_cons]

theorem map_eq {α β} {f : α → Result β} {g : α → β}
    (hf : ∀ x, f x = ok (g x)) : ∀ xs : List α, map f xs = ok (xs.map g) :=
  fun _ => map_eq_mem (fun x _ => hf x)

@[step] theorem map_spec {α β} {f : α → Result β} {g : α → β} {xs : List α}
    (hf : ∀ x ∈ xs, f x = ok (g x)) : map f xs ⦃ ys => ys = xs.map g ⦄ := by
  rw [map_eq_mem hf]; simp [WP.spec_ok]

theorem map_spec' {α β} {f : α → Result β} {g : α → β} {xs : List α}
    (hf : ∀ x, f x = ok (g x)) : map f xs ⦃ ys => ys = xs.map g ⦄ :=
  map_spec (fun x _ => hf x)

theorem filter_eq_mem {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x ∈ xs, f x = ok (p x)) : filter f xs = ok (xs.filter p) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases h : p x <;> simp [filter, hf x List.mem_cons_self, Std.bind_ok, h,
      ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))]

theorem filter_eq {α} {f : α → Result Bool} {p : α → Bool}
    (hf : ∀ x, f x = ok (p x)) : ∀ xs : List α, filter f xs = ok (xs.filter p) :=
  fun _ => filter_eq_mem (fun x _ => hf x)

@[step] theorem filter_spec {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x ∈ xs, f x = ok (p x)) : filter f xs ⦃ ys => ys = xs.filter p ⦄ := by
  rw [filter_eq_mem hf]; simp [WP.spec_ok]

theorem filter_spec' {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x, f x = ok (p x)) : filter f xs ⦃ ys => ys = xs.filter p ⦄ :=
  filter_spec (fun x _ => hf x)

theorem some_eq_mem {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x ∈ xs, f x = ok (p x)) : some_ f xs = ok (xs.any p) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases h : p x <;> simp [some_, hf x List.mem_cons_self, Std.bind_ok, h,
      ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))]

theorem some_eq {α} {f : α → Result Bool} {p : α → Bool}
    (hf : ∀ x, f x = ok (p x)) : ∀ xs : List α, some_ f xs = ok (xs.any p) :=
  fun _ => some_eq_mem (fun x _ => hf x)

@[step] theorem some_spec {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x ∈ xs, f x = ok (p x)) : some_ f xs ⦃ r => r = xs.any p ⦄ := by
  rw [some_eq_mem hf]; simp [WP.spec_ok]

theorem some_spec' {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x, f x = ok (p x)) : some_ f xs ⦃ r => r = xs.any p ⦄ :=
  some_spec (fun x _ => hf x)

theorem every_eq_mem {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x ∈ xs, f x = ok (p x)) : every f xs = ok (xs.all p) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases h : p x <;> simp [every, hf x List.mem_cons_self, Std.bind_ok, h,
      ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))]

theorem every_eq {α} {f : α → Result Bool} {p : α → Bool}
    (hf : ∀ x, f x = ok (p x)) : ∀ xs : List α, every f xs = ok (xs.all p) :=
  fun _ => every_eq_mem (fun x _ => hf x)

@[step] theorem every_spec {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x ∈ xs, f x = ok (p x)) : every f xs ⦃ r => r = xs.all p ⦄ := by
  rw [every_eq_mem hf]; simp [WP.spec_ok]

theorem every_spec' {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x, f x = ok (p x)) : every f xs ⦃ r => r = xs.all p ⦄ :=
  every_spec (fun x _ => hf x)

theorem find_eq_mem {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x ∈ xs, f x = ok (p x)) : find f xs = ok (xs.find? p) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases h : p x <;> simp [find, hf x List.mem_cons_self, Std.bind_ok, h,
      ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))]

theorem find_eq {α} {f : α → Result Bool} {p : α → Bool}
    (hf : ∀ x, f x = ok (p x)) : ∀ xs : List α, find f xs = ok (xs.find? p) :=
  fun _ => find_eq_mem (fun x _ => hf x)

@[step] theorem find_spec {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x ∈ xs, f x = ok (p x)) : find f xs ⦃ r => r = xs.find? p ⦄ := by
  rw [find_eq_mem hf]; simp [WP.spec_ok]

theorem find_spec' {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x, f x = ok (p x)) : find f xs ⦃ r => r = xs.find? p ⦄ :=
  find_spec (fun x _ => hf x)

/-- Folding a function that ignores its argument returns the accumulator. -/
@[simp] theorem foldl_const {α β : Type _} (acc : β) (xs : List α) :
    xs.foldl (fun a _ => a) acc = acc := by
  induction xs generalizing acc <;> simp_all [List.foldl]

theorem reduce_eq_mem {α β} {f : β → α → Result β} {g : β → α → β} {xs : List α}
    (hf : ∀ a, ∀ x ∈ xs, f a x = ok (g a x)) :
    ∀ (acc : β), reduce f acc xs = ok (xs.foldl g acc) := by
  intro acc; induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    simp only [reduce, hf acc x List.mem_cons_self, Std.bind_ok, List.foldl_cons]
    rw [ih (fun a y hy => hf a y (List.mem_cons_of_mem _ hy))]

theorem reduce_eq {α β} {f : β → α → Result β} {g : β → α → β}
    (hf : ∀ a x, f a x = ok (g a x)) : ∀ (acc : β) (xs : List α), reduce f acc xs = ok (xs.foldl g acc) :=
  fun acc _ => reduce_eq_mem (fun a x _ => hf a x) acc

@[step] theorem reduce_spec {α β} {f : β → α → Result β} {g : β → α → β} {acc : β} {xs : List α}
    (hf : ∀ a, ∀ x ∈ xs, f a x = ok (g a x)) : reduce f acc xs ⦃ r => r = xs.foldl g acc ⦄ := by
  rw [reduce_eq_mem hf]; simp [WP.spec_ok]

theorem reduce_spec' {α β} {f : β → α → Result β} {g : β → α → β} {acc : β} {xs : List α}
    (hf : ∀ a x, f a x = ok (g a x)) : reduce f acc xs ⦃ r => r = xs.foldl g acc ⦄ :=
  reduce_spec (fun a x _ => hf a x)

/-- The fold-invariant form of `reduce`: when every step preserves `inv`, the
    result satisfies `inv`. This is the loop-invariant pattern for folds.
    Deliberately not `@[step]`: `inv` is a metavariable, so `step*` would pick
    this over `reduce_spec` and leave unsolvable `inv ?m` goals. Use it with
    `apply Js.reduce_spec_inv` (see `Spike/PilotGaps.lean`). -/
theorem reduce_spec_inv {α β} {f : β → α → Result β} {inv : β → Prop}
    {acc : β} {xs : List α}
    (h0 : inv acc) (hf : ∀ a x, inv a → f a x ⦃ r => inv r ⦄) :
    reduce f acc xs ⦃ r => inv r ⦄ := by
  induction xs generalizing acc with
  | nil => simpa [reduce] using h0
  | cons x rest ih =>
    simp only [reduce]
    apply spec_bind' (hf acc x h0)
    intro next hn
    exact ih hn

/-- `xs.includes(v)` is `xs.contains v`: the spec version needs nothing more. -/
theorem includes_eq {α} [DecidableEq α] (xs : List α) (v : α) :
    includes xs v = xs.contains v := rfl

theorem includes_iff {α} [DecidableEq α] (xs : List α) (v : α) :
    includes xs v = true ↔ v ∈ xs := by simp [includes]

/-- `s.indexOf(v)`: `some` position or `-1`. -/
@[step] theorem indexOf_val {α} [DecidableEq α] (xs : List α) (v : α)
    (hl : xs.length ≤ 9007199254740991) :
    indexOf xs v ⦃ r => r.val = match xs.idxOf? v with | some i => (i : Int) | none => -1 ⦄ := by
  simp only [indexOf]
  cases h : xs.idxOf? v with
  | some i =>
    obtain ⟨hlt, -, -⟩ := List.idxOf?_eq_some_iff.mp h
    exact mk_spec _ (by omega) (by omega)
  | none => exact mk_spec _ (by omega) (by omega)

/-- A `slice` bound never exceeds the array length. -/
theorem bound_le (n : Nat) (i : Num) : bound n i ≤ n := by
  simp only [bound]
  split <;> omega

/-- `xs.slice(a, b)` stays within `xs`. -/
theorem slice_length_le {α} (xs : List α) (a b : Num) : (slice xs a b).length ≤ xs.length := by
  simp only [slice, List.length_drop, List.length_take]
  have hb := bound_le xs.length b
  omega

theorem slice_mem {α} (xs : List α) (a b : Num) {y : α} (h : y ∈ slice xs a b) : y ∈ xs :=
  List.mem_of_mem_take (List.mem_of_mem_drop h)

/-- `xs.slice(a)` stays within `xs`. -/
theorem sliceFrom_length_le {α} (xs : List α) (a : Num) : (sliceFrom xs a).length ≤ xs.length := by
  simp only [sliceFrom, List.length_drop]; omega

@[step] theorem len_spec {α} (xs : List α) (h : xs.length ≤ 9007199254740991) :
    len xs ⦃ r => r.val = xs.length ⦄ :=
  mk_spec _ (by omega) (by omega)

/-- The exact total of a list of numbers, for stating what a sum computes. -/
def total (xs : List Num) : Int := (xs.map (·.val)).sum

@[simp] theorem total_nil : total [] = 0 := by simp [total]

@[simp] theorem total_cons (x : Num) (r : List Num) : total (x :: r) = x.val + total r := by
  simp [total]

theorem total_nonneg (xs : List Num) (hn : ∀ x ∈ xs, 0 ≤ x.val) : 0 ≤ total xs := by
  induction xs with
  | nil => simp
  | cons x r ih =>
    have hx := hn x (by simp)
    have hr := ih (fun y hy => hn y (by simp [hy]))
    simp only [total_cons]
    omega

/-! ## Strings

A string is its UTF-16 code units, which is what `length`, `[i]` and `slice` see
in JavaScript. Lean's `String` can't hold a lone surrogate, so it isn't used. -/

abbrev Str := List Nat

/-- The UTF-16 code units of a character. -/
def units (c : Nat) : List Nat :=
  if c < 65536 then [c]
  else [55296 + (c - 65536) / 1024, 56320 + (c - 65536) % 1024]

/-- `js!"text"` is a string literal, written out as code units when it elaborates. -/
syntax "js!" str : term

macro_rules
  | `(js! $s:str) => do
    let codes := (s.getString.toList.map (fun c => units c.toNat)).flatten
    let items : Array (Lean.TSyntax `term) := codes.toArray.map (fun n => ⟨Lean.Syntax.mkNatLit n⟩)
    `(([$items,*] : Js.Str))

/-- `s[i]` -/
def charAt? (s : Str) (i : Num) : Option Str := (at_ s i).map (fun c => [c])

/-- `s.charAt(i)`: the empty string past the end. -/
def charAt (s : Str) (i : Num) : Str := (charAt? s i).getD []

/-- Does `pre` start `s`? -/
def startsWith (s pre : Str) : Bool := pre.isPrefixOf s

def endsWith (s suf : Str) : Bool := suf.reverse.isPrefixOf s.reverse

/-- The first position of `sub` in `s`, as a natural number. -/
def find? (s sub : Str) : Option Nat :=
  match s with
  | [] => if sub.isEmpty then some 0 else none
  | c :: rest =>
    if sub.isPrefixOf (c :: rest) then some 0 else (find? rest sub).map (· + 1)

def strIncludes (s sub : Str) : Bool := (find? s sub).isSome

/-- `s.indexOf(sub)` -/
def strIndexOf (s sub : Str) : Result Num :=
  match find? s sub with
  | some i => mk i
  | none => mk (-1)

/-- The last position of `sub` in `s`: a match in the tail is further along than one here. -/
def rfind? (s sub : Str) : Option Nat :=
  match s with
  | [] => if sub.isEmpty then some 0 else none
  | c :: rest =>
    match rfind? rest sub with
    | some i => some (i + 1)
    | none => if sub.isPrefixOf (c :: rest) then some 0 else none

/-- `s.lastIndexOf(sub)` -/
def strLastIndexOf (s sub : Str) : Result Num :=
  match rfind? s sub with
  | some i => mk i
  | none => mk (-1)

/-- `s.charCodeAt(i)`. Past the end JavaScript gives `NaN`, which isn't a `Num`, so the
    model stops there. -/
def charCodeAt (s : Str) (i : Num) : Result Num :=
  match at_ s i with
  | some c => mk c
  | none => fail .undef

/-- `s.substring(a, b)`: bounds are clamped and swapped if out of order. -/
def substring (s : Str) (a b : Num) : Str :=
  let clamp (i : Num) : Nat := Min.min i.val.toNat s.length
  let x := clamp a
  let y := clamp b
  (s.take (Max.max x y)).drop (Min.min x y)

/-- Characters `trim` removes. -/
def isSpace (c : Nat) : Bool :=
  (9 ≤ c ∧ c ≤ 13) ∨ c = 32 ∨ c = 160 ∨ c = 5760 ∨ (8192 ≤ c ∧ c ≤ 8202) ∨ c = 8232 ∨ c = 8233
    ∨ c = 8239 ∨ c = 8287 ∨ c = 12288 ∨ c = 65279

def trimStart (s : Str) : Str := s.dropWhile isSpace
def trimEnd (s : Str) : Str := (s.reverse.dropWhile isSpace).reverse
def trim (s : Str) : Str := trimEnd (trimStart s)

/-- `trim` never makes a string longer. -/
theorem trim_length_le (s : Str) : (trim s).length ≤ s.length := by
  have e1 : (trimStart s).length ≤ s.length :=
    (List.dropWhile_suffix (l := s) isSpace).sublist.length_le
  have e2 : (trimEnd (trimStart s)).length ≤ (trimStart s).length := by
    simp only [trimEnd, List.length_reverse]
    exact le_trans (List.dropWhile_suffix (l := (trimStart s).reverse) isSpace).sublist.length_le
      (le_of_eq (by simp only [List.length_reverse]))
  exact le_trans e2 e1

/-- `toLowerCase` for ASCII. Other text needs Unicode tables, so the model stops. -/
def toLower (s : Str) : Result Str :=
  if s.all (· < 128) then ok (s.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c) else fail .undef

/-- `toUpperCase` for ASCII. -/
def toUpper (s : Str) : Result Str :=
  if s.all (· < 128) then ok (s.map fun c => if 97 ≤ c ∧ c ≤ 122 then c - 32 else c) else fail .undef

/-- Splits at each `sep`, which must not be empty. `fuel` bounds the steps. -/
def splitGo (sep : Str) : Nat → Str → Str → List Str
  | 0, current, rest => [current ++ rest]
  | _ + 1, current, [] => [current]
  | fuel + 1, current, c :: rest =>
    if sep.isPrefixOf (c :: rest) then current :: splitGo sep fuel [] ((c :: rest).drop sep.length)
    else splitGo sep fuel (current ++ [c]) rest

/-- `s.split(sep)`. An empty separator gives each code unit. -/
def split (s sep : Str) : List Str :=
  if sep.isEmpty then s.map (fun c => [c]) else splitGo sep s.length [] s

/-- `xs.join(sep)` -/
def join (xs : List Str) (sep : Str) : Str := (xs.intersperse sep).flatten

/-- `s.replace(a, b)` and `s.replaceAll(a, b)`. `$` in `b` is a replacement
    pattern and an empty `a` has its own rules, so the model stops for those. -/
def replace (s a b : Str) : Result Str :=
  if b.contains 36 ∨ a.isEmpty then fail .undef else
  match find? s a with
  | some i => ok (s.take i ++ b ++ s.drop (i + a.length))
  | none => ok s

def replaceAll (s a b : Str) : Result Str :=
  if b.contains 36 ∨ a.isEmpty then fail .undef else ok (join (split s a) b)

/-! ### Step lemmas and equations for the string primitives -/

theorem find?_le_length {s sub : Str} {i : Nat} (h : find? s sub = some i) : i ≤ s.length := by
  induction s generalizing i with
  | nil => simp only [find?] at h; split at h <;> simp_all
  | cons c rest ih =>
    simp only [find?] at h
    split at h
    · simp_all
    · rename_i hne
      obtain ⟨j, hj, rfl⟩ : ∃ j, find? rest sub = some j ∧ j + 1 = i := by
        cases hr : find? rest sub with
        | none => simp [hr] at h
        | some j => simp [hr] at h; exact ⟨j, rfl, h⟩
      have := ih hj
      simp only [List.length_cons]; omega

/-- `s.indexOf(sub)`: the `some` position or `-1`. -/
@[step] theorem strIndexOf_spec (s sub : Str) (hl : s.length ≤ 9007199254740991) :
    strIndexOf s sub ⦃ r => r.val = match find? s sub with | some i => (i : Int) | none => -1 ⦄ := by
  simp only [strIndexOf]
  cases h : find? s sub with
  | some i =>
    have hi := find?_le_length h
    exact mk_spec _ (by omega) (by omega)
  | none => exact mk_spec _ (by omega) (by omega)

/-- `s.charCodeAt(i)` at an in-range index. -/
@[step] theorem charCodeAt_spec (s : Str) (i : Num) (c : Nat)
    (h0 : 0 ≤ i.val) (hi : s[i.val.toNat]? = some c) (hc : (c : Int) ≤ 9007199254740991) :
    charCodeAt s i ⦃ r => r.val = (c : Int) ⦄ := by
  rw [charCodeAt, at_, ite_eq_right (show ¬ i.val < 0 by omega), hi]
  exact mk_spec _ (by have := Nat.cast_nonneg (α := Int) c; omega) hc

/-- `s.toLowerCase()` on ASCII text. -/
@[step] theorem toLower_spec (s : Str) (h : s.all (· < 128) = true) :
    toLower s ⦃ r => r = s.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c ⦄ := by
  simp only [toLower, h, ite_eq_left trivial, WP.spec_ok]

/-- `s.toUpperCase()` on ASCII text. -/
@[step] theorem toUpper_spec (s : Str) (h : s.all (· < 128) = true) :
    toUpper s ⦃ r => r = s.map fun c => if 97 ≤ c ∧ c ≤ 122 then c - 32 else c ⦄ := by
  simp only [toUpper, h, ite_eq_left trivial, WP.spec_ok]

/-- `s.startsWith(pre)` is a prefix test. -/
theorem startsWith_eq (s pre : Str) : startsWith s pre = pre.isPrefixOf s := rfl

/-- `split`'s work function makes at most `fuel + 1` pieces. -/
theorem splitGo_length_le (sep : Str) (fuel : Nat) (current rest : Str) :
    (splitGo sep fuel current rest).length ≤ fuel + 1 := by
  induction fuel generalizing current rest with
  | zero => simp [splitGo]
  | succ fuel ih =>
    match rest with
    | [] => simp [splitGo]
    | c :: rest' =>
      simp only [splitGo]
      split
      · exact Nat.succ_le_succ (ih [] _)
      · exact Nat.le_trans (ih _ _) (Nat.le_succ _)

/-- `s.split(sep)` makes at most `s.length + 1` pieces. -/
theorem split_length_le (s sep : Str) : (split s sep).length ≤ s.length + 1 := by
  simp only [split]
  split
  · rw [List.length_map]; exact Nat.le_succ _
  · exact splitGo_length_le _ _ _ _

/-! Content lemmas and arithmetic helpers for agent-written proofs. -/

theorem slice_length_eq {α} (xs : List α) (a b : Num) :
    (slice xs a b).length = bound xs.length b - bound xs.length a := by
  simp only [slice, List.length_drop, List.length_take]
  have hb := bound_le xs.length b
  omega

theorem slice_get {α} (xs : List α) (a b : Num) (i : Nat)
    (h : i < (slice xs a b).length) :
    (slice xs a b)[i] = xs[bound xs.length a + i]'(by
      rw [slice_length_eq] at h; have hb := bound_le xs.length b; omega) := by
  simp only [slice]
  rw [List.getElem_drop, List.getElem_take]

theorem sliceFrom_length_eq {α} (xs : List α) (a : Num) :
    (sliceFrom xs a).length = xs.length - bound xs.length a := by
  simp only [sliceFrom, List.length_drop]

theorem sliceFrom_get {α} (xs : List α) (a : Num) (i : Nat)
    (h : i < (sliceFrom xs a).length) :
    (sliceFrom xs a)[i] = xs[bound xs.length a + i]'(by
      rw [sliceFrom_length_eq] at h; have hb := bound_le xs.length a; omega) := by
  simp only [sliceFrom, List.getElem_drop]

theorem includes_exists {α} [DecidableEq α] (xs : List α) (v : α) :
    includes xs v = true ↔ ∃ i : Nat, xs[i]? = some v :=
  (includes_iff xs v).trans List.mem_iff_getElem?

theorem idxOf?_some_get {α} [DecidableEq α] {xs : List α} {v : α} {i : Nat}
    (h : xs.idxOf? v = some i) : xs[i]? = some v := by
  obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp h
  exact List.getElem?_eq_some_iff.mpr ⟨hlt, heq⟩

theorem dropWhile_idem {α} (p : α → Bool) (l : List α) :
    (l.dropWhile p).dropWhile p = l.dropWhile p := by
  cases h : l.dropWhile p with
  | nil => simp
  | cons x r =>
    have hx : p x = false := by
      have hh := List.head?_dropWhile_not p l
      rw [h] at hh
      simp only [List.head?_cons] at hh
      exact hh
    rw [List.dropWhile_cons_of_neg (by simp [hx])]

@[simp] theorem trimStart_idem (s : Str) : trimStart (trimStart s) = trimStart s := by
  simp only [trimStart, dropWhile_idem]

@[simp] theorem trimEnd_idem (s : Str) : trimEnd (trimEnd s) = trimEnd s := by
  simp only [trimEnd, List.reverse_reverse, dropWhile_idem]

theorem trimEnd_prefix (s : Str) : trimEnd s <+: s := by
  obtain ⟨t, ht⟩ := List.dropWhile_suffix isSpace (l := s.reverse)
  refine ⟨t.reverse, ?_⟩
  calc trimEnd s ++ t.reverse
      = (s.reverse.dropWhile isSpace).reverse ++ t.reverse := rfl
    _ = (t ++ s.reverse.dropWhile isSpace).reverse := by rw [List.reverse_append]
    _ = (s.reverse).reverse := by rw [ht]
    _ = s := List.reverse_reverse s

theorem trimStart_eq_self {s : Str} (h : ∀ c, s.head? = some c → isSpace c = false) :
    trimStart s = s := by
  cases s with
  | nil => rfl
  | cons x r =>
    rw [trimStart, List.dropWhile_cons_of_neg]
    simp [h x rfl]

theorem trimEnd_eq_self {s : Str} (h : ∀ c, s.getLast? = some c → isSpace c = false) :
    trimEnd s = s := by
  unfold trimEnd
  cases sr : s.reverse with
  | nil => cases s with | nil => rfl | cons x r => simp at sr
  | cons x r =>
    have hg : s.getLast? = some x := by
      rw [← List.head?_reverse, sr]; rfl
    rw [List.dropWhile_cons_of_neg (by simp [h x hg])]
    have hs : x :: r = s.reverse := sr.symm
    rw [hs]
    exact List.reverse_reverse s

theorem head?_eq_of_prefix {α} {y x : List α} (hp : y <+: x) (hy : y ≠ []) :
    y.head? = x.head? := by
  obtain ⟨t, ht⟩ := hp
  cases y with
  | nil => contradiction
  | cons c r => subst ht; simp

theorem trim_noLeading (s : Str) {c : Nat} (h : (trim s).head? = some c) : isSpace c = false := by
  have h' : (trimEnd (trimStart s)).head? = some c := h
  have hp := trimEnd_prefix (trimStart s)
  have hne : trimEnd (trimStart s) ≠ [] := by intro he; rw [he] at h'; simp at h'
  have hh := head?_eq_of_prefix hp hne
  rw [h'] at hh
  simp only [trimStart] at hh
  have hd := List.head?_dropWhile_not isSpace s
  rw [← hh] at hd
  exact hd

theorem trim_noTrailing (s : Str) {c : Nat} (h : (trim s).getLast? = some c) : isSpace c = false := by
  have h' : (trimEnd (trimStart s)).getLast? = some c := h
  have hr : (trimEnd (trimStart s)).reverse = (trimStart s).reverse.dropWhile isSpace := by simp [trimEnd]
  have hg : (trimEnd (trimStart s)).getLast? = ((trimStart s).reverse.dropWhile isSpace).head? := by
    conv_lhs => rw [← List.head?_reverse]
    rw [hr]
  rw [hg] at h'
  have hd := List.head?_dropWhile_not isSpace (trimStart s).reverse
  rw [h'] at hd
  exact hd

@[simp] theorem trim_idem (s : Str) : trim (trim s) = trim s := by
  have h1 : trimStart (trimEnd (trimStart s)) = trimEnd (trimStart s) := by
    apply trimStart_eq_self
    intro c hc
    have hp := trimEnd_prefix (trimStart s)
    have hne : trimEnd (trimStart s) ≠ [] := by intro he; rw [he] at hc; simp at hc
    have hh := head?_eq_of_prefix hp hne
    rw [hc] at hh
    simp only [trimStart] at hh
    have hd := List.head?_dropWhile_not isSpace s
    rw [← hh] at hd
    exact hd
  have h2 : trimEnd (trimEnd (trimStart s)) = trimEnd (trimStart s) := trimEnd_idem _
  calc trim (trim s) = trimEnd (trimStart (trimEnd (trimStart s))) := rfl
    _ = trimEnd (trimEnd (trimStart s)) := by rw [h1]
    _ = trimEnd (trimStart s) := h2
    _ = trim s := rfl

theorem prefix_append_drop {α} [BEq α] [LawfulBEq α] {sep l : List α}
    (h : sep.isPrefixOf l = true) : sep ++ l.drop sep.length = l := by
  obtain ⟨t, ht⟩ := (List.isPrefixOf_iff_prefix).mp h
  subst ht
  simp

theorem splitGo_ne_nil (sep : Str) (fuel : Nat) (current rest : Str) :
    splitGo sep fuel current rest ≠ [] := by
  induction fuel generalizing current rest with
  | zero => simp [splitGo]
  | succ fuel ih =>
    match rest with
    | [] => simp [splitGo]
    | c :: rest' =>
      simp only [splitGo]
      split
      · simp
      · exact ih _ _

@[simp] theorem join_singleton (x sep : Str) : join [x] sep = x := by simp [join]

theorem join_cons_of_ne (x sep : Str) {xs : List Str} (h : xs ≠ []) :
    join (x :: xs) sep = x ++ sep ++ join xs sep := by
  cases xs with
  | nil => contradiction
  | cons y rest => simp only [join, List.intersperse_cons_cons, List.flatten_cons, List.append_assoc]

theorem join_cons_empty (x : Str) (xs : List Str) :
    join (x :: xs) [] = x ++ join xs [] := by
  cases xs with
  | nil => simp [join]
  | cons y rest => simp only [join, List.intersperse_cons_cons, List.flatten_cons]; rw [List.nil_append]

theorem join_splitGo (sep : Str) (fuel : Nat) (current rest : Str) :
    join (splitGo sep fuel current rest) sep = current ++ rest := by
  induction fuel generalizing current rest with
  | zero => simp [splitGo, join]
  | succ fuel ih =>
    match rest with
    | [] => simp [splitGo, join]
    | c :: rest' =>
      simp only [splitGo]
      split
      · rename_i hp
        rw [join_cons_of_ne _ _ (splitGo_ne_nil _ _ _ _), ih]
        rw [List.nil_append, List.append_assoc, prefix_append_drop hp]
      · rw [ih, List.append_assoc, List.singleton_append]

@[simp] theorem join_split (s sep : Str) : join (split s sep) sep = s := by
  simp only [split]
  split
  · rename_i he
    have hs : sep = [] := by cases sep with | nil => rfl | cons x r => simp at he
    subst hs
    induction s with
    | nil => simp [join]
    | cons c rest ih => simp only [List.map_cons]; rw [join_cons_empty, ih]; simp
  · exact join_splitGo sep s.length [] s ▸ by simp

theorem find?_prefix_drop {s sub : Str} {i : Nat} (h : find? s sub = some i) :
    sub.isPrefixOf (s.drop i) = true := by
  induction s generalizing i with
  | nil => simp only [find?] at h; split at h <;> simp_all
  | cons c rest ih =>
    simp only [find?] at h
    split at h
    · rename_i hp; simp only [Option.some.injEq] at h; subst h; rw [List.drop_zero]; exact hp
    · cases hr : find? rest sub with
      | none => simp [hr] at h
      | some j => simp [hr] at h; subst h; rw [List.drop_succ_cons]; exact ih hr

theorem find?_some_of_prefix {s sub : Str} {i : Nat} (h : sub.isPrefixOf (s.drop i) = true) :
    ∃ j, find? s sub = some j := by
  induction s generalizing i with
  | nil => cases sub with | nil => exact ⟨0, by simp [find?]⟩ | cons x r => exfalso; cases i <;> simp at h
  | cons c rest ih =>
    cases i with
    | zero => rw [List.drop_zero] at h; exact ⟨0, by simp [find?, h]⟩
    | succ k =>
      have hd : (c :: rest).drop (k + 1) = rest.drop k := rfl
      rw [hd] at h
      by_cases hp : sub.isPrefixOf (c :: rest) = true
      · exact ⟨0, by simp [find?, hp]⟩
      · obtain ⟨j, hj⟩ := ih h
        exact ⟨j + 1, by simp [find?, hp, hj]⟩

theorem strIncludes_iff (s sub : Str) :
    strIncludes s sub = true ↔ ∃ i : Nat, sub.isPrefixOf (s.drop i) = true := by
  unfold strIncludes
  constructor
  · intro h; cases hf : find? s sub with
    | none => simp [hf] at h
    | some i => exact ⟨i, find?_prefix_drop hf⟩
  · intro ⟨i, hi⟩; obtain ⟨j, hj⟩ := find?_some_of_prefix hi; simp [hj]

/-! `js_omega` normalises the wrappers and case-splits `Nat.min`/`Nat.max`. -/
syntax "js_omega" : tactic
macro_rules
  | `(tactic| js_omega) => `(tactic|
    first
      | omega
      | scalar_tac
      | (simp only [Num.val_mk, min_val, max_val, Nat.min_def, Nat.max_def] at *; js_omega)
      | (split at * <;> js_omega))

/-- A specification pinned to one exact value is an equation: the premise form the
    `*_spec_val` lemmas take is no weaker than the equational form. -/
theorem spec_eq {α} {m : Result α} {v : α} (h : WP.spec m (fun r => r = v)) : m = ok v := by
  refine Result.cases (motive := fun m => WP.spec m (fun r => r = v) → m = ok v) m ?_ ?_ ?_ h
  · intro x h
    rw [WP.spec_ok] at h
    subst h
    rfl
  · intro i k h
    rw [WP.spec_vis] at h
    exact h.elim
  · intro h
    rw [WP.spec_div] at h
    exact h.elim

/-! Value-level callback specs let `step*` prove callbacks whose result is a `Js.Num`. -/
theorem map_spec_val {α} {f : α → Result Num} {g : α → Int} {xs : List α}
    (hf : ∀ x ∈ xs, f x ⦃ r => r.val = g x ⦄) :
    map f xs ⦃ ys => ys.map (·.val) = xs.map g ⦄ := by
  induction xs with
  | nil => simp [map, WP.spec_ok]
  | cons x rest ih =>
    simp only [map, List.map_cons]
    apply spec_bind' (hf x List.mem_cons_self)
    intro y hy
    apply spec_bind' (ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)))
    intro ys hys
    simp [WP.spec_ok, hy, hys]

theorem filter_spec_val {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x ∈ xs, f x ⦃ r => r = p x ⦄) :
    filter f xs ⦃ ys => ys = xs.filter p ⦄ := by
  apply filter_spec
  intro x hx
  exact spec_eq (hf x hx)

theorem some_spec_val {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x ∈ xs, f x ⦃ r => r = p x ⦄) :
    some_ f xs ⦃ r => r = xs.any p ⦄ := by
  apply some_spec
  intro x hx
  exact spec_eq (hf x hx)

theorem every_spec_val {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x ∈ xs, f x ⦃ r => r = p x ⦄) :
    every f xs ⦃ r => r = xs.all p ⦄ := by
  apply every_spec
  intro x hx
  exact spec_eq (hf x hx)

theorem find_spec_val {α} {f : α → Result Bool} {p : α → Bool} {xs : List α}
    (hf : ∀ x ∈ xs, f x ⦃ r => r = p x ⦄) :
    find f xs ⦃ r => r = xs.find? p ⦄ := by
  apply find_spec
  intro x hx
  exact spec_eq (hf x hx)

theorem reduce_spec_val {α β} {f : β → α → Result β} {g : β → α → β} {acc : β} {xs : List α}
    (hf : ∀ a x, f a x ⦃ r => r = g a x ⦄) :
    reduce f acc xs ⦃ r => r = xs.foldl g acc ⦄ := by
  apply reduce_spec'
  intro a x
  exact spec_eq (hf a x)

/-! Regular expressions: a literal whose flags are at most `i` and `g`, built from code units,
classes, `.`, `^`, `$`, `*`, `+`, `?` and `|`. The translator refuses the rest. `+` is `a a*`. -/
inductive Re where
  | eps
  | chr (c : Nat)
  | cls (neg : Bool) (ranges : List (Nat × Nat))
  | dot
  | bol
  | eol
  | seq (a b : Re)
  | alt (a b : Re)
  | star (a : Re)
  | opt (a : Re)
  deriving DecidableEq, Repr, Inhabited

def Re.size : Re → Nat
  | .seq a b | .alt a b => a.size + b.size + 1
  | .star a | .opt a => a.size + 1
  | _ => 1

/-- Without `u`, `i` compares the upper case of each code unit. Only ASCII is modelled. -/
def reCanon (ic : Bool) (c : Nat) : Nat := if ic ∧ 97 ≤ c ∧ c ≤ 122 then c - 32 else c

def reInCls (ic : Bool) (rs : List (Nat × Nat)) (c : Nat) : Bool :=
  let hit := fun u => rs.any fun (a, b) => decide (a ≤ u ∧ u ≤ b)
  hit c || (ic && (hit (reCanon true c) || (decide (65 ≤ c ∧ c ≤ 90) && hit (c + 32))))

/-- Matches `r` at `i`, then runs `k` on where it ended. It backtracks in JavaScript's order: the
    left of `|` first, as many repeats as possible first, and a repeat that matches nothing fails.
    `none` is out of fuel. -/
def reStep (ic : Bool) (s : Str) : Nat → Re → Nat → (Nat → Option (Option Nat)) → Option (Option Nat)
  | 0, _, _, _ => none
  | f + 1, r, i, k => match r with
    | .eps => k i
    | .chr c => match s[i]? with
      | some u => if reCanon ic u = reCanon ic c then k (i + 1) else some none
      | none => some none
    | .cls neg rs => match s[i]? with
      | some u => if reInCls ic rs u != neg then k (i + 1) else some none
      | none => some none
    | .dot => match s[i]? with
      | some u => if u = 10 ∨ u = 13 ∨ u = 8232 ∨ u = 8233 then some none else k (i + 1)
      | none => some none
    | .bol => if i = 0 then k i else some none
    | .eol => if i = s.length then k i else some none
    | .seq a b => reStep ic s f a i fun j => reStep ic s f b j k
    | .alt a b => match reStep ic s f a i k with
      | some none => reStep ic s f b i k
      | m => m
    | .star a => match reStep ic s f a i (fun j => if j = i then some none else reStep ic s f (.star a) j k) with
      | some none => k i
      | m => m
    | .opt a => match reStep ic s f a i (fun j => if j = i then some none else k j) with
      | some none => k i
      | m => m

/-- Where a match of `r` starting at `i` ends. -/
def reMatchAt (r : Re) (ic : Bool) (s : Str) (i : Nat) : Option (Option Nat) :=
  reStep ic s ((s.length + 2) * (r.size + 2) * 4) r i fun j => some (some j)

/-- The first match at or after `i`, of the `n` places tried: where it starts and ends. -/
def reSearch (r : Re) (ic : Bool) (s : Str) : Nat → Nat → Option (Option (Nat × Nat))
  | 0, _ => some none
  | n + 1, i => match reMatchAt r ic s i with
    | none => none
    | some (some j) => some (some (i, j))
    | some none => reSearch r ic s n (i + 1)

/-- Each match from `i` on, as `replace` with `g` finds them: after an empty match the search
    moves on one code unit. -/
def reAll (r : Re) (ic : Bool) (s : Str) : Nat → Nat → Option (List (Nat × Nat))
  | 0, _ => none
  | n + 1, i => if s.length < i then some [] else
    match reSearch r ic s (s.length + 1 - i) i with
    | none => none
    | some none => some []
    | some (some (a, b)) => (fun ms => (a, b) :: ms) <$> reAll r ic s n (if b = a then b + 1 else b)

/-- With `i` the model stops on text that isn't ASCII. -/
def reOk (ic : Bool) (s : Str) : Bool := !ic || s.all (· < 128)

/-- `re.test(s)` and `s.match(re) !== null`. -/
def reTest (r : Re) (ic : Bool) (s : Str) : Result Bool :=
  if !reOk ic s then fail .undef else
  match reSearch r ic s (s.length + 1) 0 with
  | some m => ok m.isSome
  | none => fail .undef

/-- `re.test(s)` reduces to the outcome of `reSearch`. To reason about a concrete
    `re.test`, supply the match that `reSearch r ic s (s.length + 1) 0` computes
    (typically `by decide` for a literal pattern and literal text). -/
@[step] theorem reTest_spec (r : Re) (ic : Bool) (s : Str) (m : Option (Nat × Nat))
    (h0 : reOk ic s = true) (hm : reSearch r ic s (s.length + 1) 0 = some m) :
    reTest r ic s ⦃ r' => r' = m.isSome ⦄ := by
  simp [reTest, h0, hm, WP.spec_ok]

def reSplice (s b : Str) : Nat → List (Nat × Nat) → Str
  | p, [] => s.drop p
  | p, (i, j) :: ms => (s.take i).drop p ++ b ++ reSplice s b j ms

/-- `s.replace(re, b)`, every match with `g` (also `replaceAll`). `$` in `b` stops the model. -/
def reReplace (r : Re) (ic all : Bool) (s b : Str) : Result Str :=
  if b.contains 36 ∨ !reOk ic s then fail .undef else
  match (if all then reAll r ic s (s.length + 2) 0 else Option.toList <$> reSearch r ic s (s.length + 1) 0) with
  | some ms => ok (reSplice s b 0 ms)
  | none => fail .undef

/-- `s.split(re)` as `RegExp.prototype[Symbol.split]` does it: a match is tried at each `q`, and
    one that ends where the piece began moves `q` on instead. -/
def reSplitGo (r : Re) (ic : Bool) (s : Str) : Nat → Nat → Nat → Option (List Str)
  | 0, _, _ => none
  | n + 1, p, q => if s.length ≤ q then some [s.drop p] else
    match reMatchAt r ic s q with
    | none => none
    | some none => reSplitGo r ic s n p (q + 1)
    | some (some e) => if e = p then reSplitGo r ic s n p (q + 1)
      else (fun xs => (s.take q).drop p :: xs) <$> reSplitGo r ic s n e e

/-- `s.split(re)`, for a pattern without capturing groups. -/
def reSplit (r : Re) (ic : Bool) (s : Str) : Result (List Str) :=
  if !reOk ic s then fail .undef else
  if s.isEmpty then match reMatchAt r ic s 0 with
    | some (some _) => ok []
    | some none => ok [[]]
    | none => fail .undef
  else match reSplitGo r ic s (2 * s.length + 2) 0 0 with
    | some xs => ok xs
    | none => fail .undef

/-- `a < b` compares code units in order. -/
def strLt : Str → Str → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ strLt xs ys)

/-- A whole number as text. Every safe integer prints without an exponent. -/
def intStr (v : Int) : Str := (toString v).toList.map Char.toNat

def numStr (x : Num) : Str := intStr x.val
def boolStr (b : Bool) : Str := if b then js!"true" else js!"false"

/-- `Number.isFinite(x)` and friends. A `Num` is always a safe integer, so this is true.
    It stays a name so that a test on it isn't simplified away. -/
def isFinite (_ : Num) : Bool := true

/-- `Number.isNaN(x)`, false for the same reason. -/
def isNaN (_ : Num) : Bool := false

/-- `Number.isInteger`: every `Num` is a whole number. -/
def isInteger (_ : Num) : Bool := true

/-- `Number.isSafeInteger`: every `Num` is in the exact range. -/
def isSafeInteger (_ : Num) : Bool := true

/-- `x.toFixed(d)`. A safe integer has no fraction to round, so this only pads. `d` must be
    in the range JavaScript allows, and it throws otherwise (a RangeError, `.panic`). -/
def toFixed (x d : Num) : Result Str :=
  if d.val = 0 then ok (numStr x)
  else if 0 < d.val ∧ d.val ≤ 100 then ok (numStr x ++ [46] ++ List.replicate d.val.toNat 48)
  else fail .panic

/-- `parseInt(s, 10)`, or `parseInt(s)` when `auto` is set. Without a radix, a `0x` prefix
    means hexadecimal, and the model stops there. No digits gives `NaN`, where it stops too. -/
def parseIntStr (auto : Bool) (s : Str) : Result Num :=
  let t := trimStart s
  let (neg, u) := match t with
    | 45 :: r => (true, r)
    | 43 :: r => (false, r)
    | r => (false, r)
  let hex := match u with
    | 48 :: x :: _ => x == 120 || x == 88
    | _ => false
  let digits := u.takeWhile (fun c => 48 ≤ c && c ≤ 57)
  if (auto && hex) || digits.isEmpty then fail .undef
  else
    let n : Int := digits.foldl (fun a c => a * 10 + ((c : Int) - 48)) 0
    -- A minus sign on zero gives `-0`, which isn't a `Num`.
    if neg && n == 0 then fail .undef else mk (if neg then -n else n)

/-- `Number(s)` for whitespace around an optional sign and decimal digits, and for blank
    text, which is `0`. Fractions, exponents, other bases, `Infinity`, `-0` and `NaN` stop the model. -/
def numOfStr (s : Str) : Result Num :=
  let t := trim s
  let (neg, u) := match t with
    | 45 :: r => (true, r)
    | 43 :: r => (false, r)
    | r => (false, r)
  if t.isEmpty then mk 0
  else if u.isEmpty || !u.all (fun c => 48 ≤ c && c ≤ 57) then fail .undef
  else
    let n : Int := u.foldl (fun a c => a * 10 + ((c : Int) - 48)) 0
    if neg && n == 0 then fail .undef else mk (if neg then -n else n)

/-- `Number(b)` -/
def boolNum (b : Bool) : Num := if b then ⟨1, by decide, by decide⟩ else ⟨0, by decide, by decide⟩

/-- `Array.isArray(xs)`. It stays a name so that a test on it isn't simplified away. -/
def isArray {α} (_ : List α) : Bool := true

/-- The first `k` units of `fill` repeated. -/
def padding (fill : Str) (k : Nat) : Str := (List.range k).map fun i => fill.getD (i % fill.length) 0

/-- `s.padStart(n, fill)`. Past `2 ^ 20` units the model stops, far below the longest string
    JavaScript allows. -/
def padStart (s : Str) (n : Num) (fill : Str) : Result Str :=
  if n.val ≤ s.length ∨ fill = [] then ok s
  else if n.val ≤ 2 ^ 20 then ok (padding fill (n.val.toNat - s.length) ++ s)
  else fail .undef

/-- `s.padEnd(n, fill)`, on the same terms. -/
def padEnd (s : Str) (n : Num) (fill : Str) : Result Str :=
  if n.val ≤ s.length ∨ fill = [] then ok s
  else if n.val ≤ 2 ^ 20 then ok (s ++ padding fill (n.val.toNat - s.length))
  else fail .undef

/-- Where `xs.at(i)` reads: a negative index counts from the end. -/
def relIndex (len : Nat) (i : Int) : Int := if i < 0 then len + i else i

/-- `xs.at(i)` -/
def atRel {α} (xs : List α) (i : Num) : Option α :=
  if relIndex xs.length i.val < 0 then none else xs[(relIndex xs.length i.val).toNat]?

/-- `s.at(i)` -/
def strAt (s : Str) (i : Num) : Option Str := (atRel s i).map fun c => [c]

/-- `xs.lastIndexOf(v)`, for values compared by value. -/
def lastIndexOf {α} [DecidableEq α] (xs : List α) (v : α) : Result Num :=
  match xs.reverse.idxOf? v with
  | some i => mk ((xs.length : Int) - 1 - i)
  | none => mk (-1)

/-- `s.repeat(n)`. A negative count throws (a RangeError, `.panic`), and past `2 ^ 20` units
    the model stops (`.undef`). -/
def strRepeat (s : Str) (n : Num) : Result Str :=
  if n.val < 0 then fail .panic
  else if s = [] then ok []
  else if s.length * n.val.toNat ≤ 2 ^ 20 then ok (List.replicate n.val.toNat s).flatten
  else fail .undef

/-- `xs.flat()` on an array of arrays. -/
def flat {α} (xss : List (List α)) : List α := xss.flatten

/-- `xs.findIndex(f)`, counting from `i`. -/
def findIndexFrom {α} (f : α → Result Bool) : List α → Nat → Result Num
  | [], _ => mk (-1)
  | x :: rest, i => do
    let hit ← f x
    if hit then mk i else findIndexFrom f rest (i + 1)

def findIndex {α} (f : α → Result Bool) (xs : List α) : Result Num := findIndexFrom f xs 0

def undefinedStr : Str := js!"undefined"
def nullStr : Str := js!"null"

/-- `${x}` where `x` may be `undefined`. -/
def showUndef {α} (f : α → Str) : Option α → Str
  | some a => f a
  | none => undefinedStr

/-- `${x}` where `x` may be `null`. -/
def showNull {α} (f : α → Str) : Option α → Str
  | some a => f a
  | none => nullStr

/-! ## Maps and sets

Both keep insertion order, like JavaScript's. Keys are compared by value, which
is correct for the keys the translator allows: numbers, strings and booleans. -/

abbrev Dict (K V : Type) := List (K × V)

def dictGet {K V} [DecidableEq K] (m : Dict K V) (k : K) : Option V := m.lookup k

def dictHas {K V} [DecidableEq K] (m : Dict K V) (k : K) : Bool := (m.lookup k).isSome

/-- `m.set(k, v)`. An existing key keeps its position. -/
def dictSet {K V} [DecidableEq K] (m : Dict K V) (k : K) (v : V) : Dict K V :=
  if dictHas m k then m.map (fun e => if e.1 = k then (k, v) else e) else m ++ [(k, v)]

def dictDelete {K V} [DecidableEq K] (m : Dict K V) (k : K) : Dict K V := m.filter (fun e => e.1 ≠ k)

/-- Names `Object.prototype` answers for, so `r[k]` and `k in r` would see them, and the class tag. -/
def protoNames : List Str := [js!"__proto__", js!"__class", js!"constructor", js!"hasOwnProperty", js!"isPrototypeOf",
  js!"propertyIsEnumerable", js!"toLocaleString", js!"toString", js!"valueOf", js!"__defineGetter__",
  js!"__defineSetter__", js!"__lookupGetter__", js!"__lookupSetter__"]

/-- Keys a record of dynamic keys can hold: plain ASCII, not an array index (JavaScript lists those
    first) and not in `protoNames`. Any other key stops the model. -/
def keyOk (s : Str) : Bool := !s.isEmpty && s.all (· < 128) && !s.all (fun c => 48 ≤ c && c ≤ 57) && !protoNames.contains s

/-- `r[k]` on a record of dynamic keys. -/
def recGet {α} (d : Dict Str α) (k : Str) : Result (Option α) := if keyOk k then ok (dictGet d k) else fail .undef

/-- `k in r` -/
def recHas {α} (d : Dict Str α) (k : Str) : Result Bool := if keyOk k then ok (dictHas d k) else fail .undef

/-- `r[k] = v` -/
def recSet {α} (d : Dict Str α) (k : Str) (v : α) : Result (Dict Str α) := if keyOk k then ok (dictSet d k v) else fail .undef

/-- `s.add(v)` -/
def setAdd {K} [DecidableEq K] (s : List K) (v : K) : List K := if s.contains v then s else s ++ [v]

def setDelete {K} [DecidableEq K] (s : List K) (v : K) : List K := s.filter (· ≠ v)

/-- `new Set(xs)`: the first occurrence of each value, in order. -/
def setOf {K} [DecidableEq K] (xs : List K) : List K := xs.foldl setAdd []

/-- `s.has(v)` -/
def setHas {K} [DecidableEq K] (s : List K) (v : K) : Bool := s.contains v

/-- A number literal for the differential test and for emitted views: `Js.lit v`
    expands to `Js.Num.mk` with `by decide` bounds proofs, so `.val` projections
    reduce under `simp` and `decide`/`rfl` work on view numerals — no
    `_proof_N` terms. `v` must be concrete enough for `decide` to prove the
    bounds (as with the old `of_decide_eq_true rfl` emission); symbolic values
    go through `mk`/`mk_ok`. -/
macro "Js.lit" v:term : term => `(Js.Num.mk $v (by decide) (by decide))

/-- `mk v` is `ok ⟨v, h.1, h.2⟩` in range — lets a proof describe the pure
    callback `g` of the `map`-family lemmas. -/
theorem mk_ok (v : Int) (h : -9007199254740991 ≤ v ∧ v ≤ 9007199254740991) :
    mk v = ok ⟨v, h.1, h.2⟩ := by
  simp [mk, h]

/-- Compares the model with what Node computed. `expected` is `none` when Node
    produced something other than a value of the declared type. The model may
    always fail, but when it returns a value, Node must have returned the same. Only
    `.panic` (a throw) can agree with a Node throw; any other failure (`.undef` for a
    model limit or an unmodelled input, `.integerOverflow`, `.divisionByZero`) is the
    model not computing the case and is reported as left-the-model. -/
def agree {α} [DecidableEq α] (label : String) (r : Result α) (expected : Option α) (threw : Bool) : IO Unit :=
  match r.match with
  | .ok v => IO.println (if some v = expected then s!"PROOFCI_DIFF agree {label}" else s!"PROOFCI_DIFF differ {label}")
  | .vis (.fail .panic) _ => IO.println (if threw then s!"PROOFCI_DIFF agree {label}" else s!"PROOFCI_DIFF differ {label}")
  | _ => IO.println s!"PROOFCI_DIFF failed {label}"

/-- A JavaScript `number` in full: IEEE-754 binary64 (`Core.F64`). -/
structure Dbl where
  f : Core.F64
  deriving DecidableEq, Repr

instance : Inhabited Dbl := ⟨⟨.fin false 0⟩⟩

namespace Dbl

def add (x y : Dbl) : Result Dbl := ok ⟨x.f.add y.f⟩
def sub (x y : Dbl) : Result Dbl := ok ⟨x.f.sub y.f⟩
def mul (x y : Dbl) : Result Dbl := ok ⟨x.f.mul y.f⟩
def div (x y : Dbl) : Result Dbl := ok ⟨x.f.div y.f⟩
/-- `x % y`: the sign of the dividend, exactly as JavaScript. -/
def rem (x y : Dbl) : Result Dbl := ok ⟨x.f.rem y.f⟩
def neg (x : Dbl) : Result Dbl := ok ⟨x.f.neg⟩

/-- `Math.floor`, `ceil`, `trunc`, `round`, `sign` and `abs`, named by their `F64` op. -/
def math (f : Core.F64 → Core.F64) (x : Dbl) : Result Dbl := ok ⟨f x.f⟩

/-- `Math.min(x, y)` -/
def min (x y : Dbl) : Dbl := ⟨x.f.fmin y.f⟩
/-- `Math.max(x, y)` -/
def max (x y : Dbl) : Dbl := ⟨x.f.fmax y.f⟩

/-- `Number.isFinite` -/
def isFinite (x : Dbl) : Bool := x.f.isFin
/-- `Number.isNaN` -/
def isNaN (x : Dbl) : Bool := x.f.isNan
/-- `Number.isInteger` -/
def isInteger (x : Dbl) : Bool := x.f.isInt'
/-- `Number.isSafeInteger` -/
def isSafe (x : Dbl) : Bool := x.f.isSafe

/-- `if (x)` on a possibly missing double: `0`, `-0` and `NaN` are falsy. -/
def truthy : Option Dbl → Bool
  | some ⟨.fin _ 0⟩ | some ⟨.nan⟩ | none => false
  | some _ => true

/-- A double read back as a `Num`, when it already holds an integer in the safe
range (`-0` reads as `0`). Anything else fails, like `Core.asNum`. -/
def numOf (x : Dbl) : Result Num :=
  match x.f with
  | .fin s n => if n % Core.F64.unit = 0 then Js.mk (Core.F64.signed s (n / Core.F64.unit)) else fail .undef
  | _ => fail .undef

/-- A safe integer read as a double; safe integers are exactly representable.
Used for constants whose double re-evaluation is refused: exact, but the
bridge does not prove the lifted result. -/
def ofNum (x : Num) : Dbl := ⟨Core.F64.ofInt x.val⟩

/-- Lifts a computed integer into a double. Only for values whose expression
can't produce `-0` (see `ofNumNe` for the case that can). -/
def ofNumR (x : Result Num) : Result Dbl := do
  let v ← x
  ok (ofNum v)

/-- The lift double code uses when re-evaluating a constant is refused. `0`
fails: JavaScript may have computed `-0` there, which `Num` cannot
distinguish, so the lift fails closed rather than erase a sign. -/
def ofNumNe (x : Result Num) : Result Dbl := do
  let v ← x
  if v.val = 0 then fail .undef else ok (ofNum v)

/-- The length as a double, for code working on doubles. -/
def len {α} (xs : List α) : Result Dbl := ok ⟨Core.F64.ofInt xs.length⟩

/-- `s.indexOf(sub)` as a double. -/
def strIndexOf (s sub : Str) : Result Dbl := do
  let r ← Js.strIndexOf s sub
  ok ⟨Core.F64.ofInt r.val⟩

/-- `s.lastIndexOf(sub)` as a double. -/
def strLastIndexOf (s sub : Str) : Result Dbl := do
  let r ← Js.strLastIndexOf s sub
  ok ⟨Core.F64.ofInt r.val⟩

/-- `s.charCodeAt(i)` as a double. -/
def charCodeAt (s : Str) (i : Num) : Result Dbl := do
  let r ← Js.charCodeAt s i
  ok ⟨Core.F64.ofInt r.val⟩

/-- `xs.indexOf(v)` as a double. -/
def indexOf {α} [DecidableEq α] (xs : List α) (v : α) : Result Dbl := do
  let r ← Js.indexOf xs v
  ok ⟨Core.F64.ofInt r.val⟩

/-- `xs.lastIndexOf(v)` as a double. -/
def lastIndexOf {α} [DecidableEq α] (xs : List α) (v : α) : Result Dbl := do
  let r ← Js.lastIndexOf xs v
  ok ⟨Core.F64.ofInt r.val⟩

/-- `xs.findIndex(...)` as a double. -/
def findIndex {α} (f : α → Result Bool) (xs : List α) : Result Dbl := do
  let r ← Js.findIndex f xs
  ok ⟨Core.F64.ofInt r.val⟩

/-- The real number a finite double stands for, as a rational; `0` for `NaN` and
the infinities, which have none. Contracts use it to talk about value, not bits. -/
def toRat (x : Dbl) : Rat :=
  match x.f with
  | .fin s n => (if s then -(n : Rat) else n) / 2 ^ 1074
  | _ => 0


/-- `Js.Dbl.toRat` is the model's `toRatD`, so `Core.F64` order lemmas apply. -/
theorem toRat_eq (x : Dbl) : toRat x = x.f.toRatD := by
  cases x with
  | mk f =>
    cases f with
    | fin s n =>
      rw [Core.F64.toRat_fin, Int.cast_natCast, Core.F64.unit_rat]
      cases s <;> simp [toRat, Core.F64.signed, Int.cast_natCast]
    | nan => rfl
    | inf s => rfl

/-- `ofDecimal m e`: the nearest double to `m * 10^-e`, so `ofDecimal 1299 2` is
`12.99`. Contracts use it to write readable decimal literals; `Core.F64.ofDecimal`
rounds to the nearest binary64, ties to even — the IEEE-correct value as long as
`m` and `10^e` are safe integers (any sane fixed-point literal). -/
def ofDecimal (m : Int) (e : Nat) : Dbl :=
  ⟨Core.F64.ofDecimal m e⟩

/-- A literal, by its binary64 bits: what a test vector or a generated term carries. -/
def lit (b : Nat) : Dbl := ⟨Core.F64.ofBits b⟩

/-- `"12"` or `"12.99"` (optional leading `-`) → `(magnitude, scale)` for `ofDecimal`. -/
private def parseDecimal (s : String) : Option (Int × Nat) := do
  let neg := s.startsWith "-"
  let s := if neg then String.ofList (s.toList.drop 1) else s
  match String.splitOn s "." with
  | [w] =>
    let w ← String.toNat? w
    pure ((if neg then -(w : Int) else (w : Int)), 0)
  | [w, f] =>
    let w ← String.toNat? w
    let fnum ← String.toNat? f
    let e := String.length f
    let mag : Int := (w : Int) * 10 ^ e + fnum
    pure ((if neg then -mag else mag), e)
  | _ => none

/-- `dbl!"12.99"`: a decimal literal compiled to `Js.Dbl.lit <bits>` — the nearest
binary64 is computed at elaboration time, so in contracts it reads as a decimal
while comparing to `lit`/bits stays `decide`-cheap. -/
elab "dbl!" s:str : term => do
  match parseDecimal s.getString with
  | some (m, e) =>
    -- `ofDecimal 0 e` is `+0`; a signed zero literal keeps `-0`'s bits.
    let bits := if m == 0 && s.getString.startsWith "-" then 0x8000000000000000
      else Core.F64.toBits (Core.F64.ofDecimal m e)
    pure (Lean.mkApp (Lean.mkConst ``Js.Dbl.lit) (Lean.Expr.lit (.natVal bits)))
  | none => throwError "dbl!: expected a decimal like \"12\" or \"12.99\", got {s.getString.quote}"


end Dbl

/-! ## `Js.Dec`: exact decimals (`bignumber.js`)

`Js.Dec` is a decimal floating-point value `scaled × 10^-exp` kept in canonical
form: `scaled` carries no factor of 10 while `exp > 0`, so structural equality
is value equality. It models `bignumber.js` under its *default* configuration
(`DECIMAL_PLACES = 20`, `ROUNDING_MODE = ROUND_HALF_UP`, `MODULO_MODE = ROUND_DOWN`);
`BigNumber.config` and `BigNumber.clone` change that global state, so the
translator refuses them rather than model a shifted ground truth.

Ops that cannot fail (`add`, `sub`, `mul`, `dp`, `toFixed`, `toNumber`,
comparisons) still return `Result` so translated code binds them uniformly. -/

/-- `bignumber.js` rounding modes, in `BigNumber.ROUND_*` order (0–8). -/
inductive RMode where
  | up | down | ceil | floor | halfUp | halfDown | halfEven | halfCeil | halfFloor
deriving DecidableEq, Repr

/-- A decimal `scaled × 10^-exp` in canonical form: `scaled` has no trailing
    `0` digit while `exp > 0` (and `exp = 0` when `scaled = 0`). Ops always
    produce canonical values, and the translator only emits canonical
    literals, so `deriving DecidableEq` is value equality. -/
structure Dec where
  scaled : Int
  exp : Nat
deriving DecidableEq, Repr

namespace Dec

/-- Strip the factors of 10 carried by `scaled`, the canonical form's rule. -/
def norm (s : Int) : Nat → Dec
  | 0 => ⟨s, 0⟩
  | e + 1 => if s % 10 = 0 then norm (s / 10) e else ⟨s, e + 1⟩

/-- The rational `scaled × 10^-exp`. Contracts state results through it. -/
def toRat (x : Dec) : Rat := x.scaled / 10 ^ x.exp

/-- `Round (n / d)` to an integer under `rm`, for `d > 0`.
    `trunc` moves toward 0, `away` moves away from 0; half modes round to the
    nearest integer (`q` is the floor, `r ∈ [0, d)` the fraction over it, so
    `2 * r` vs `d` decides) and break ties per the mode. -/
def roundQuot (n : Int) (d : Int) (rm : RMode) : Int :=
  let q := n.ediv d
  let r := n - q * d
  let trunc := if r ≠ 0 ∧ n < 0 then q + 1 else q
  let away := if r ≠ 0 ∧ n > 0 then q + 1 else q
  match rm with
  | .up => away
  | .down => trunc
  | .ceil => if r = 0 then q else q + 1
  | .floor => q
  | .halfUp => if 2 * r < d then q else if 2 * r > d then q + 1 else away
  | .halfDown => if 2 * r < d then q else if 2 * r > d then q + 1 else trunc
  | .halfEven => if 2 * r < d then q else if 2 * r > d then q + 1
                 else if q % 2 = 0 then q else q + 1
  | .halfCeil => if 2 * r < d then q else q + 1
  | .halfFloor => if 2 * r > d then q + 1 else q

/-- `bignumber.js` `DECIMAL_PLACES` (its default; a configured value is refused). -/
def DECIMAL_PLACES : Nat := 20

/-- A safe integer `x` as a decimal — `new BigNumber(x)` for `x` an integer. -/
def ofNum (x : Num) : Result Dec := ok (norm x.val 0)

/-- The digit value of `cs` (each `c ∈ cs` is a `0`–`9` code point). -/
private def digitsVal (cs : List Nat) : Int := cs.foldl (fun a c => a * 10 + (c - 48)) 0

private def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- `new BigNumber("-12.05")`: `[-]digits[.digits]`. Anything else fails, where
    bignumber.js would produce `NaN` — the model never makes a `NaN` decimal. -/
def ofStr (s : Str) : Result Dec :=
  let (neg, s) := match s with
    | 45 :: rest => (true, rest)
    | _ => (false, s)
  let (intD, s) := s.span isDigit
  match s with
  | [] =>
    if intD.isEmpty then fail .undef
    else ok (norm ((if neg then -1 else 1) * digitsVal intD) 0)
  | 46 :: rest =>
    let (fracD, rem) := rest.span isDigit
    if rem.isEmpty && !(intD.isEmpty && fracD.isEmpty) then
      ok (norm ((if neg then -1 else 1) * digitsVal (intD ++ fracD)) fracD.length)
    else fail .undef
  | _ => fail .undef

/-- `x + y`, exact. -/
def add (x y : Dec) : Result Dec :=
  ok (norm (x.scaled * 10 ^ (Nat.max x.exp y.exp - x.exp)
          + y.scaled * 10 ^ (Nat.max x.exp y.exp - y.exp)) (Nat.max x.exp y.exp))

/-- `x - y`, exact. -/
def sub (x y : Dec) : Result Dec :=
  ok (norm (x.scaled * 10 ^ (Nat.max x.exp y.exp - x.exp)
          - y.scaled * 10 ^ (Nat.max x.exp y.exp - y.exp)) (Nat.max x.exp y.exp))

/-- `x * y`, exact. -/
def mul (x y : Dec) : Result Dec :=
  ok (norm (x.scaled * y.scaled) (x.exp + y.exp))

/-- `-x`. -/
def negated (x : Dec) : Result Dec := ok ⟨-x.scaled, x.exp⟩

/-- `|x|`. -/
def abs (x : Dec) : Result Dec := ok ⟨|x.scaled|, x.exp⟩

/-- `x / y`, rounded to `DECIMAL_PLACES` (20) places `ROUND_HALF_UP`, as
    `bignumber.js` `div` computes under its defaults. -/
def div (x y : Dec) : Result Dec :=
  if y.scaled = 0 then fail .divisionByZero
  else
    let n := if y.scaled < 0 then -x.scaled else x.scaled
    ok (norm (roundQuot (n * 10 ^ (y.exp + DECIMAL_PLACES))
                        (y.scaled.natAbs * 10 ^ x.exp) .halfUp) DECIMAL_PLACES)

/-- `x % y` under `bignumber.js`'s default `MODULO_MODE = ROUND_DOWN`:
    the quotient is truncated toward zero, so the remainder takes the
    dividend's sign — `Int.tmod`, `-5 % 3 = -2`. -/
def mod (x y : Dec) : Result Dec :=
  if y.scaled = 0 then fail .divisionByZero
  else
    let m := Nat.max x.exp y.exp
    let xs := x.scaled * 10 ^ (m - x.exp)
    let ys := y.scaled * 10 ^ (m - y.exp)
    ok (norm (xs.tmod ys) m)

/-- The most digits a computed `Dec` may need (10^6). `bignumber.js` builds
    results far past it instantly in exponent form (`new BigNumber(123).dp(-1e9,
    BigNumber.ROUND_UP)` is `1e+1000000000`), where the model would compute the
    full `10^1000000000`: an op whose result could exceed this many digits
    fails as unmodelled (`.undef`) instead — reported uncomputed, never a pass. -/
def MAX_DIGITS : Nat := 1000000

/-- Digits in `x`'s scaled integer plus its fraction digits: a bound on the
    digits `x` writes in fixed notation and on its size as a power base. -/
def size (x : Dec) : Nat := (toString x.scaled.natAbs).length + x.exp

/-- `x^n` for a whole `n`. Negative `n` gives `1 / x^|n|`, rounded as `div` —
    the translator refuses `pow` with a non-integer exponent outright. `x^|n|`
    has at most `|n| * size x` digits; past `MAX_DIGITS` it fails as
    unmodelled. -/
def pow (x : Dec) (n : Int) : Result Dec :=
  if n.natAbs * x.size > MAX_DIGITS then fail .undef
  else if n < 0 then
    if x.scaled = 0 then fail .divisionByZero
    else div ⟨1, 0⟩ (norm (x.scaled ^ n.natAbs) (x.exp * n.natAbs))
  else ok (norm (x.scaled ^ n.natAbs) (x.exp * n.natAbs))

/-- `x.decimalPlaces(p, rm)`: `x` rounded to `p` decimal places under `rm`.
    Negative `p` rounds to `-p` places before the point, as bignumber.js does;
    a `p` below `-MAX_DIGITS` (whose nonzero result has more digits than that)
    fails as unmodelled. So does a zero at `p ≤ -2` under `up`/`ceil`/`floor`:
    bignumber.js rounds it away to `±10^-p` by the zero's sign
    (`new BigNumber(0).dp(-2, BigNumber.ROUND_UP)` is `100`, and `-100` for a
    `-0` such as `new BigNumber(-1).times(0)`), a sign the model doesn't keep. -/
def dp (x : Dec) (p : Int) (rm : RMode) : Result Dec :=
  if p ≥ x.exp then ok x
  else if p ≥ 0 then
    ok (norm (roundQuot x.scaled (10 ^ (x.exp - p.toNat)) rm) p.toNat)
  else if (-p).toNat > MAX_DIGITS then fail .undef
  else if x.scaled = 0 ∧ p ≤ -2 ∧ (rm = .up ∨ rm = .ceil ∨ rm = .floor) then fail .undef
  else
    ok (norm (roundQuot x.scaled (10 ^ (x.exp + (-p).toNat)) rm * 10 ^ (-p).toNat) 0)

/-- `x.integerValue(rm)`. -/
def integerValue (x : Dec) (rm : RMode) : Result Dec := dp x 0 rm

/-- `-1`/`0`/`1` as `x` compares to `y` (`comparedTo`). -/
def cmp (x y : Dec) : Int :=
  if x.scaled * 10 ^ (Nat.max x.exp y.exp - x.exp)
     < y.scaled * 10 ^ (Nat.max x.exp y.exp - y.exp) then -1
  else if x.scaled * 10 ^ (Nat.max x.exp y.exp - x.exp)
     = y.scaled * 10 ^ (Nat.max x.exp y.exp - y.exp) then 0
  else 1

def lt (x y : Dec) : Bool := cmp x y < 0
def le (x y : Dec) : Bool := cmp x y ≤ 0
def gt (x y : Dec) : Bool := cmp x y > 0
def ge (x y : Dec) : Bool := cmp x y ≥ 0

/-- `x.isEqualTo(y)` — value equality, even between non-canonical `x`. -/
def eq (x y : Dec) : Bool := cmp x y = 0

/-- `x.isZero()`. -/
def isZero (x : Dec) : Bool := x.scaled = 0

/-- `x.isNegative()`. -/
def isNegative (x : Dec) : Bool := x.scaled < 0

/-- `x.isPositive()`. `bignumber.js` tests the sign flag, which `+0`
    also passes — `isPositive` is `x ≥ 0`, not `x > 0`. (`Dec` cannot hold
    `-0`, whose sign `bignumber.js` reports as negative.) -/
def isPositive (x : Dec) : Bool := x.scaled ≥ 0

/-- `x.isInteger()`. -/
def isInteger (x : Dec) : Bool := x.exp = 0

/-- `BigNumber.minimum(x, y)`. -/
def min (x y : Dec) : Result Dec := ok (if le x y then x else y)

/-- `BigNumber.maximum(x, y)`. -/
def max (x y : Dec) : Result Dec := ok (if le x y then y else x)

/-- `x.toNumber()`: the nearest binary64 to `scaled × 10^-exp`. -/
def toNumber (x : Dec) : Result Dbl := ok ⟨Core.F64.ofDecimal x.scaled x.exp⟩

/-- `s` rendered with exactly `p` fraction digits; requires `x.exp ≤ p`
    (a `dp x p` result qualifies). -/
private def render (x : Dec) (p : Nat) : Str :=
  let s := x.scaled * 10 ^ (p - x.exp)
  let a := s.natAbs
  let ds (n : Nat) := (toString n).toList.map Char.toNat
  let frac := ds (a % 10 ^ p)
  let pad := List.replicate (p - frac.length) (Char.toNat '0')
  let point : List Nat := if p = 0 then [] else [Char.toNat '.'] ++ pad ++ frac
  (if s < 0 then [Char.toNat '-'] else []) ++ ds (a / 10 ^ p) ++ point

/-- `x.toFixed(p, rm)`: `x` rounded as `dp x p rm`, in fixed notation with
    `max p 0` fraction digits — a negative `p` rounds before the point
    (`new BigNumber(-15).toFixed(-1)` is `"-20"`). The sign comes from the
    unrounded `x`: a negative `x` that rounds to zero keeps its `-`
    (`new BigNumber(-0.001).toFixed(2)` is `"-0.00"`), unlike `dp`, whose zero
    result is unsigned. bignumber.js accepts `|p|` up to `10^9`; past
    `MAX_DIGITS` the string would be that long, so the model fails it as
    unmodelled. -/
def toFixed (x : Dec) (p : Int) (rm : RMode) : Result Str :=
  if p < -(MAX_DIGITS : Int) || p > MAX_DIGITS then fail .undef
  else do
    let r ← dp x p rm
    ok ((if x.scaled < 0 && r.scaled = 0 then [Char.toNat '-'] else []) ++ render r p.toNat)

/-- `x.toString()` — the canonical minimal decimal. `bignumber.js` switches
    to exponential notation when the adjusted decimal exponent is outside
    `EXPONENTIAL_AT` (`[-7, 20]`): `1e-7` prints `"1e-7"`, `1e21` `"1e+21"`.
    The model only writes fixed notation, so those magnitudes fail rather than
    disagree (`toFixed` is unaffected — it never uses exponential notation). -/
def toStringDec (x : Dec) : Result Str :=
  if x.scaled == 0 then ok (render x x.exp) else
    let adj : Int := (toString x.scaled.natAbs).length - 1 - x.exp
    if adj ≤ -7 || adj > 20 then fail .undef else ok (render x x.exp)

/-- `x.toFixed()` with no argument keeps every digit in fixed notation —
    `bignumber.js` never applies `EXPONENTIAL_AT` here. -/
def toFixedAll (x : Dec) : Result Str := ok (render x x.exp)

/-! Spot checks against bignumber.js 11.1.5 (default config). -/
section
private def str? (r : Result Str) (s : String) : Bool :=
  match r.match with | .ok v => v == s.toList.map Char.toNat | _ => false
private def dec? (r : Result Dec) (v : Dec) : Bool :=
  match r.match with | .ok a => a == v | _ => false
private def undef? {α} (r : Result α) : Bool :=
  match r.match with | .vis (.fail .undef) _ => true | _ => false

-- `new BigNumber('-0.001').toFixed(2)` / `new BigNumber('-0.4').toFixed(0)`
#guard str? (toFixed ⟨-1, 3⟩ 2 .halfUp) "-0.00"
#guard str? (toFixed ⟨-4, 1⟩ 0 .halfUp) "-0"
#guard str? (toFixed ⟨-1, 3⟩ 2 .up) "-0.01"
#guard str? (toFixed ⟨-5, 1⟩ 0 .down) "-0"
#guard str? (toFixed ⟨0, 0⟩ 2 .halfUp) "0.00"
#guard str? (toFixed ⟨1, 3⟩ 2 .halfUp) "0.00"
-- `dp` drops the sign of a zero result: `new BigNumber('-0.001').dp(2).toFixed(2)`
#guard str? (do let r ← dp ⟨-1, 3⟩ 2 .halfUp; toFixed r 2 .halfUp) "0.00"
-- negative places round before the point
#guard str? (toFixed ⟨-15, 0⟩ (-1) .halfUp) "-20"
#guard str? (toFixed ⟨12345, 1⟩ (-2) .halfUp) "1200"
#guard str? (toFixed ⟨-1, 3⟩ (-1) .halfUp) "-0"
#guard str? (toFixed ⟨-5, 0⟩ (-1) .down) "-0"
#guard str? (toFixed ⟨1, 0⟩ 3 .halfUp) "1.000"
-- past `MAX_DIGITS`: unmodelled, never computed
#guard undef? (toFixed ⟨1, 0⟩ 2000000 .halfUp)
#guard undef? (toFixed ⟨1, 0⟩ (-2000000) .halfUp)
#guard undef? (dp ⟨123, 0⟩ (-1000000000) .up)
#guard undef? (pow ⟨2, 0⟩ 1000000000)
#guard undef? (pow ⟨1, 0⟩ (-1000000000))
#guard undef? (pow ⟨1, 1⟩ 1000000)
#guard dec? (dp ⟨123, 0⟩ (-3) .up) ⟨1000, 0⟩
#guard dec? (dp ⟨123, 0⟩ (-3) .down) ⟨0, 0⟩
-- a zero at `p ≤ -2` rounds by its sign under `up`/`ceil`/`floor`: unmodelled
#guard undef? (toFixed ⟨0, 0⟩ (-2) .up)
#guard undef? (dp ⟨0, 0⟩ (-2) .ceil)
#guard undef? (dp ⟨0, 0⟩ (-3) .floor)
#guard dec? (dp ⟨0, 0⟩ (-1) .up) ⟨0, 0⟩
#guard dec? (dp ⟨0, 0⟩ (-2) .halfUp) ⟨0, 0⟩
#guard dec? (dp ⟨5, 0⟩ (-2) .up) ⟨100, 0⟩
#guard dec? (pow ⟨10, 0⟩ 5) ⟨100000, 0⟩
#guard dec? (pow ⟨2, 0⟩ (-2)) ⟨25, 2⟩
end

/-! ### Value lemmas for contracts

`toRat` is the bridge from computed decimals to the reals contracts quantify
over. `norm_toRat` makes canonicalization invisible; each op then has a clean
`toRat` postcondition. -/

theorem norm_succ (s : Int) (e : Nat) :
    norm s (e + 1) = if s % 10 = 0 then norm (s / 10) e else ⟨s, e + 1⟩ := rfl

theorem norm_toRat (s : Int) (e : Nat) : (norm s e).toRat = s / 10 ^ e := by
  induction e generalizing s with
  | zero => rfl
  | succ e ih =>
    rw [norm_succ]
    by_cases h : s % 10 = 0
    · rw [if_pos h, ih (s / 10)]
      have e1 : (s : Rat) = (s / 10 : Int) * 10 := by
        have hs : s = s / 10 * 10 := by omega
        exact_mod_cast hs
      rw [e1, show (10 : Rat) ^ (e + 1) = 10 ^ e * 10 from by rw [pow_succ', mul_comm]]
      exact (mul_div_mul_right _ _ (by positivity)).symm
    · rw [if_neg h]; rfl

theorem norm_exp_le (s : Int) (e : Nat) : (norm s e).exp ≤ e := by
  induction e generalizing s with
  | zero => exact Nat.le_refl 0
  | succ e ih =>
    rw [norm_succ]
    by_cases h : s % 10 = 0
    · rw [if_pos h]; exact Nat.le_succ_of_le (ih (s / 10))
    · rw [if_neg h]

/-- Rescaling the scaled field to a bigger denominator is value-preserving. -/
theorem rescaled (s : Int) (e m : Nat) (h : e ≤ m) :
    (s : Rat) * 10 ^ (m - e) / 10 ^ m = s / 10 ^ e := by
  have : (10 : Rat) ^ m = 10 ^ (m - e) * 10 ^ e := by rw [← pow_add]; congr 1; omega
  rw [this, mul_comm ((10 : Rat) ^ (m - e)) (10 ^ e)]
  exact mul_div_mul_right _ _ (by positivity)

/-- `add`/`sub`/`mul` are exact: the result's rational value is the real sum,
    difference or product. -/
theorem add_toRat (x y : Dec) : add x y ⦃ z => z.toRat = x.toRat + y.toRat ⦄ := by
  unfold add
  simp only [WP.spec_ok]
  rw [norm_toRat]
  push_cast
  unfold toRat
  rw [← rescaled x.scaled x.exp _ (Nat.le_max_left _ _),
      ← rescaled y.scaled y.exp _ (Nat.le_max_right _ _)]
  rw [add_div]

theorem sub_toRat (x y : Dec) : sub x y ⦃ z => z.toRat = x.toRat - y.toRat ⦄ := by
  unfold sub
  simp only [WP.spec_ok]
  rw [norm_toRat]
  push_cast
  unfold toRat
  rw [← rescaled x.scaled x.exp _ (Nat.le_max_left _ _),
      ← rescaled y.scaled y.exp _ (Nat.le_max_right _ _)]
  rw [sub_div]

theorem mul_toRat (x y : Dec) : mul x y ⦃ z => z.toRat = x.toRat * y.toRat ⦄ := by
  unfold mul
  simp only [WP.spec_ok]
  rw [norm_toRat, toRat, toRat]
  push_cast
  rw [div_mul_div_comm, ← pow_add]

/-- `dp`'s contract at nonnegative `p`: at or above the input's own scale the
    decimal is unchanged; below it the value is `roundQuot` of the scaled
    integer at place `p`. -/
theorem dp_spec (x : Dec) (p : Int) (hp : 0 ≤ p) (rm : RMode) :
    dp x p rm ⦃ z =>
      (x.exp ≤ p.toNat → z = x) ∧
      (p.toNat < x.exp → z.toRat =
        (roundQuot x.scaled (10 ^ (x.exp - p.toNat)) rm : Int) / 10 ^ p.toNat) ⦄ := by
  unfold dp
  by_cases h : ↑x.exp ≤ p
  · rw [if_pos h]
    simp only [WP.spec_ok]
    refine ⟨fun _ => trivial, fun hlt => ?_⟩
    exfalso
    have e : (p.toNat : Int) = p := Int.toNat_of_nonneg hp
    omega
  · rw [if_neg h, if_pos hp]
    simp only [WP.spec_ok]
    refine ⟨fun hle => ?_, fun _ => by rw [norm_toRat]⟩
    exfalso
    have e : (p.toNat : Int) = p := Int.toNat_of_nonneg hp
    omega

/-- A `dp` result at nonnegative `p` has at most `p` fraction digits. -/
theorem dp_exp_le (x : Dec) (p : Int) (hp : 0 ≤ p) (rm : RMode) :
    dp x p rm ⦃ z => z.exp ≤ p.toNat ⦄ := by
  unfold dp
  by_cases h : ↑x.exp ≤ p
  · rw [if_pos h]
    simp only [WP.spec_ok]
    have e : (p.toNat : Int) = p := Int.toNat_of_nonneg hp
    omega
  · rw [if_neg h, if_pos hp]
    simp only [WP.spec_ok]
    exact norm_exp_le _ _

/-- `cmp` at `0` is value equality — the bridge `isEqualTo`/`eq` states
    contracts through. -/
theorem cmp_eq_zero_toRat {x y : Dec} (h : cmp x y = 0) : x.toRat = y.toRat := by
  unfold cmp at h
  by_cases hlt : x.scaled * 10 ^ (Nat.max x.exp y.exp - x.exp)
    < y.scaled * 10 ^ (Nat.max x.exp y.exp - y.exp)
  · rw [if_pos hlt] at h; omega
  · by_cases heq : x.scaled * 10 ^ (Nat.max x.exp y.exp - x.exp)
      = y.scaled * 10 ^ (Nat.max x.exp y.exp - y.exp)
    · unfold toRat
      rw [← rescaled x.scaled x.exp _ (Nat.le_max_left _ _),
          ← rescaled y.scaled y.exp _ (Nat.le_max_right _ _),
          show (x.scaled : Rat) * 10 ^ (Nat.max x.exp y.exp - x.exp)
             = y.scaled * 10 ^ (Nat.max x.exp y.exp - y.exp) from by exact_mod_cast heq]
    · rw [if_neg hlt, if_neg heq] at h; omega

/-- `isEqualTo`/`eq` is exactly rational equality — the comparison contracts
    state through `toRat`. -/
theorem eq_iff_toRat (x y : Dec) : (eq x y = true) ↔ x.toRat = y.toRat := by
  constructor
  · intro h
    have hc : cmp x y = 0 := by
      have : decide (cmp x y = 0) = true := h
      exact of_decide_eq_true this
    exact cmp_eq_zero_toRat hc
  · intro h
    suffices heq : cmp x y = 0 by
      unfold eq
      rw [heq]
      decide
    have heq : x.scaled * 10 ^ (Nat.max x.exp y.exp - x.exp)
             = y.scaled * 10 ^ (Nat.max x.exp y.exp - y.exp) := by
      have e : (x.scaled : Rat) * 10 ^ (Nat.max x.exp y.exp - x.exp)
                 / 10 ^ Nat.max x.exp y.exp
             = y.scaled * 10 ^ (Nat.max x.exp y.exp - y.exp)
                 / 10 ^ Nat.max x.exp y.exp := by
        rw [rescaled x.scaled x.exp _ (Nat.le_max_left _ _),
            rescaled y.scaled y.exp _ (Nat.le_max_right _ _)]
        exact h
      have e2 := congrArg (· * (10 : Rat) ^ Nat.max x.exp y.exp) e
      rw [div_mul_cancel₀ _ (by positivity : (10 : Rat) ^ Nat.max x.exp y.exp ≠ 0),
          div_mul_cancel₀ _ (by positivity)] at e2
      exact_mod_cast e2
    unfold cmp
    rw [if_neg (show ¬ x.scaled * 10 ^ (Nat.max x.exp y.exp - x.exp)
        < y.scaled * 10 ^ (Nat.max x.exp y.exp - y.exp) by omega),
        if_pos heq]

/-- `roundQuot` under `halfUp`, unfolded for reasoning. -/
theorem roundQuot_halfUp_eq (n d : Int) :
    roundQuot n d .halfUp =
      (let q := n.ediv d
       let r := n - q * d
       if 2 * r < d then q else if 2 * r > d then q + 1
       else if r ≠ 0 ∧ n > 0 then q + 1 else q) := rfl

/-- Nearest-integer rounding stays within half a unit: `q*` is `n / d` rounded
    half-up, so `|q* - n/d| ≤ 1/2`, written `|2 * (q* * d - n)| ≤ d`. -/
theorem roundQuot_halfUp_error (n d : Int) (hd : 0 < d) :
    |2 * (roundQuot n d .halfUp * d - n)| ≤ d := by
  have hm : n % d = n.emod d := rfl
  have hc : n.ediv d * d = d * (n / d) := mul_comm _ _
  have hdiv : d * (n / d) + n % d = n := Int.mul_ediv_add_emod n d
  have hp1 : (n.ediv d + 1) * d = n.ediv d * d + d := by ring
  have hr0 : 0 ≤ n.emod d := Int.emod_nonneg n (by omega)
  have hrlt : n.emod d < d := Int.emod_lt_of_pos n hd
  have hr : n - n.ediv d * d = n.emod d := by omega
  have hqd : n.ediv d * d = n - n.emod d := by omega
  rw [roundQuot_halfUp_eq]
  dsimp only
  rw [hr]
  split_ifs with h1 h2 h3 <;>
    (try rw [hp1]) <;>
    (try rw [hqd]) <;>
    rw [abs_le] <;>
    omega

/-- The same bound as a rational: `roundQuot` half-up lands within `1/2` of
    `n / d`. -/
theorem roundQuot_halfUp_error_rat (n d : Int) (hd : 0 < d) :
    |(roundQuot n d .halfUp : Rat) - (n : Rat) / d| ≤ 1 / 2 := by
  have hd0 : (0 : Rat) < d := by exact_mod_cast hd
  have e : (roundQuot n d .halfUp : Rat) - (n : Rat) / d
      = (((roundQuot n d .halfUp : Int) : Rat) * (d : Rat) - (n : Rat)) / (d : Rat) := by
    rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hd0)]
  rw [e, abs_le]
  have hb := roundQuot_halfUp_error n d hd
  rw [abs_le] at hb
  have hbr : (-(d : Rat)) ≤ 2 * (((roundQuot n d .halfUp : Int) : Rat) * (d : Rat) - (n : Rat)) ∧
      2 * (((roundQuot n d .halfUp : Int) : Rat) * (d : Rat) - (n : Rat)) ≤ (d : Rat) := by
    exact_mod_cast hb
  have two : (0 : Rat) < 2 := by norm_num
  constructor
  · rw [le_div_iff₀ hd0, show -(1 / 2) * (d : Rat) = -d / 2 from by ring,
        div_le_iff₀ two, mul_comm]
    exact hbr.1
  · rw [div_le_iff₀ hd0, show (1 / 2) * (d : Rat) = d / 2 from by ring,
        le_div_iff₀ two, mul_comm]
    exact hbr.2

/-- A `dp x p rm` result, in one spec: at most `p` fraction digits, the value
    unchanged when `x` already fits, and `roundQuot`-rounded otherwise.
    `@[step]` lets `step*` discharge the emitted `Js.Dec.dp` binds. -/
@[step] theorem dp_step (x : Dec) (p : Int) (hp : 0 ≤ p) (rm : RMode) :
    dp x p rm ⦃ z => z.exp ≤ p.toNat ∧
      (x.exp ≤ p.toNat → z = x) ∧
      (p.toNat < x.exp → z.toRat =
        (roundQuot x.scaled (10 ^ (x.exp - p.toNat)) rm : Int) / 10 ^ p.toNat) ⦄ := by
  unfold dp
  by_cases h : ↑x.exp ≤ p
  · rw [if_pos h]
    simp only [WP.spec_ok]
    refine ⟨?_, fun _ => trivial, fun hlt => ?_⟩
    · have e : (p.toNat : Int) = p := Int.toNat_of_nonneg hp
      omega
    · exfalso
      have e : (p.toNat : Int) = p := Int.toNat_of_nonneg hp
      omega
  · rw [if_neg h, if_pos hp]
    simp only [WP.spec_ok]
    refine ⟨norm_exp_le _ _, fun hle => ?_, fun _ => by rw [norm_toRat]⟩
    exfalso
    have e : (p.toNat : Int) = p := Int.toNat_of_nonneg hp
    omega

/-- `div` on a nonzero divisor stays inside `DECIMAL_PLACES` and its value is
    the half-up `roundQuot` of the scaled quotient. `@[step]` for `step*`. -/
@[step] theorem div_step (x y : Dec) (hy : y.scaled ≠ 0) :
    div x y ⦃ z => z.exp ≤ DECIMAL_PLACES ∧ z.toRat =
      (roundQuot ((if y.scaled < 0 then -x.scaled else x.scaled)
          * 10 ^ (y.exp + DECIMAL_PLACES))
        (y.scaled.natAbs * 10 ^ x.exp) .halfUp : Int) / 10 ^ DECIMAL_PLACES ⦄ := by
  unfold div
  rw [if_neg hy]
  simp only [WP.spec_ok]
  exact ⟨norm_exp_le _ _, norm_toRat _ _⟩

/-- `ofNum`: an integer `x` is the decimal `x × 10⁰`. `@[step]` for `step*`. -/
@[step] theorem ofNum_step (x : Num) :
    ofNum x ⦃ z => z.toRat = x.val ∧ z.exp = 0 ⦄ := by
  unfold ofNum
  simp only [WP.spec_ok]
  refine ⟨?_, rfl⟩
  show (⟨x.val, 0⟩ : Dec).toRat = ↑x.val
  simp [toRat]

/-- Rounding to 2 places half-up moves the value by at most half a cent:
    the contract shape "rounded half-up to cents" states through. -/
theorem dp2_halfUp_close (x : Dec) :
    dp x 2 .halfUp ⦃ z => z.exp ≤ 2 ∧ |z.toRat - x.toRat| ≤ 1 / 200 ⦄ := by
  by_cases h : ↑x.exp ≤ (2 : Int)
  · have he : x.exp ≤ 2 := by
      have e : ((2 : Int).toNat : Int) = 2 := Int.toNat_of_nonneg (by omega)
      omega
    unfold dp
    rw [if_pos h]
    simp only [WP.spec_ok]
    refine ⟨he, ?_⟩
    rw [sub_self, abs_zero]
    norm_num
  · unfold dp
    rw [if_neg h, if_pos (by omega : (0 : Int) ≤ 2)]
    simp only [WP.spec_ok]
    have hgt : 2 < x.exp := by omega
    refine ⟨by exact norm_exp_le _ _, ?_⟩
    rw [norm_toRat]
    have e2 : ((2 : Int).toNat) = 2 := rfl
    rw [e2]
    rw [show ((10 : Rat) ^ 2) = 100 from by norm_num]
    have key := roundQuot_halfUp_error_rat x.scaled (10 ^ (x.exp - 2)) (by positivity)
    push_cast at key
    have e : x.toRat = ((x.scaled : Rat) / (10 : Rat) ^ (x.exp - 2)) / 100 := by
      rw [toRat, div_div]
      congr 1
      rw [show (100 : Rat) = 10 ^ 2 from by norm_num, ← pow_add]
      congr 1
      omega
    rw [e, ← sub_div, abs_le]
    rw [abs_le] at key
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : Rat) < 100),
          show -(1 / 200) * (100 : Rat) = -(1 / 2) from by norm_num]
      exact key.1
    · rw [div_le_iff₀ (by norm_num : (0 : Rat) < 100),
          show (1 / 200) * (100 : Rat) = 1 / 2 from by norm_num]
      exact key.2

/-- `mul` is exact on `toRat`. `@[step]` for `step*`. -/
@[step] theorem mul_toRat_step (x y : Dec) :
    mul x y ⦃ z => z.toRat = x.toRat * y.toRat ⦄ := mul_toRat x y

/-- `sub` is exact on `toRat`. `@[step]` for `step*`. -/
@[step] theorem sub_toRat_step (x y : Dec) :
    sub x y ⦃ z => z.toRat = x.toRat - y.toRat ⦄ := sub_toRat x y

/-- `add` is exact on `toRat`. `@[step]` for `step*`. -/
@[step] theorem add_toRat_step (x y : Dec) :
    add x y ⦃ z => z.toRat = x.toRat + y.toRat ⦄ := add_toRat x y

end Dec

/-! ## `unknown`

A parameter typed `unknown` holds any JavaScript value. The translator reads one only
through `typeof v === "…"`, `v instanceof C` for a built-in class `C`, and comparisons
with `null` or `undefined`. The model keeps exactly what those tests can see and
nothing else: two different strings are the same `Unknown.str`. That is why the
translator never compares two `unknown` values, never returns one, and never reads
one after a test narrows it: each of those would need the payload this model drops. -/
inductive Unknown where
  | undef
  | null
  | bool
  | num
  | big
  | str
  | sym
  /-- A function; `classes` names the built-in classes it is an `instanceof`. -/
  | fn (classes : List String)
  /-- Any other object; `classes` as for `fn`. -/
  | obj (classes : List String)
  deriving Repr, Inhabited

namespace Unknown

/-- `typeof v`. -/
def typeOf : Unknown → Str
  | undef => js!"undefined"
  | null => js!"object"
  | bool => js!"boolean"
  | num => js!"number"
  | big => js!"bigint"
  | str => js!"string"
  | sym => js!"symbol"
  | fn _ => js!"function"
  | obj _ => js!"object"

/-- The built-in classes `v` is an `instanceof`; none for a primitive. -/
def classes : Unknown → List String
  | fn cs => cs
  | obj cs => cs
  | _ => []

/-- `v instanceof C` for the built-in class named `c`. -/
def instOf (v : Unknown) (c : String) : Bool := v.classes.contains c

/-- `v === null`. -/
def isNull : Unknown → Bool
  | null => true
  | _ => false

/-- `v === undefined`. -/
def isUndef : Unknown → Bool
  | undef => true
  | _ => false

/-- `v == null`, which is also true for `undefined`. -/
def isNullish (v : Unknown) : Bool := v.isNull || v.isUndef

end Unknown

end Js
