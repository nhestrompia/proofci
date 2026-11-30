import TsOpt
open Aeneas Aeneas.Std Result src.opt

/-- `o.a?.b?.c` with nothing present returns the `?? 0` fallback. -/
theorem deep2_empty : deep2 { a := none } = ok (Js.lit 0) := by sorry

/-- `o.a?.b?.c` with every link present hands back `c`. -/
theorem deep2_full (x : Js.Num) :
    deep2 { a := some { b := some { c := x } } } = ok x := by sorry

/-- `o.a?.b?.c?.d` with nothing present returns the `?? 0` fallback. -/
theorem deep3_empty : deep3 { a := none } = ok (Js.lit 0) := by sorry

/-- `o.a?.b?.c?.d` with every link present hands back `d`. -/
theorem deep3_full (x : Js.Num) :
    deep3 { a := some { b := some { c := some { d := x } } } } = ok x := by sorry

/-- `o.a?.b?.c?.d?.e` with nothing present returns the `?? 0` fallback. -/
theorem deep4_empty : deep4 { a := none } = ok (Js.lit 0) := by sorry

/-- `o.a?.b?.c?.d?.e` with every link present hands back `e`. -/
theorem deep4_full (x : Js.Num) :
    deep4 { a := some { b := some { c := some { d := some { e := x } } } } } = ok x := by sorry

/-- `v ?? d` hands back `d` when the optional chain is absent. -/
theorem fallback_arg (d : Js.Num) : fallback { a := none } d = ok d := by sorry

/-- An empty list accumulates nothing. -/
theorem inLoop_empty : inLoop [] = ok (Js.lit 0) := by sorry
