import TsOpt
open Aeneas Aeneas.Std Result src.opt

theorem deep2_empty : deep2 { a := none } = ok (Js.lit 0) := by
  simp [deep2]

theorem deep2_full (x : Js.Num) :
    deep2 { a := some { b := some { c := x } } } = ok x := by
  simp [deep2]

theorem deep3_empty : deep3 { a := none } = ok (Js.lit 0) := by
  simp [deep3]

theorem deep3_full (x : Js.Num) :
    deep3 { a := some { b := some { c := some { d := x } } } } = ok x := by
  simp [deep3]

theorem deep4_empty : deep4 { a := none } = ok (Js.lit 0) := by
  simp [deep4]

theorem deep4_full (x : Js.Num) :
    deep4 { a := some { b := some { c := some { d := some { e := x } } } } } = ok x := by
  simp [deep4]

theorem fallback_arg (d : Js.Num) : fallback { a := none } d = ok d := by
  simp [fallback]

theorem inLoop_empty : inLoop [] = ok (Js.lit 0) := by
  unfold inLoop loop
  simp
