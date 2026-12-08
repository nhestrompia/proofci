import PilotNumber

open Core Dyn

/-- Dynamic-only proof: the dynamic reading of `toFloat` on a numeric input returns
    that input exactly when it is finite, and `undefined` otherwise. This is a proof
    about `Dyn.M`; it is not a typed-to-dynamic bridge. -/
theorem toFloat_number_dynamic (x : F64) (h : Heap) :
    Spec (PilotNumber.toFloat (.num x)) h fun r h' =>
      h' = h ∧ match x with
        | .fin _ _ => r = .num x
        | _ => r = .undef := by
  unfold PilotNumber.toFloat
  cases x <;> simp [bin, binary, typeOf, typeName, str, utf16, truthy, isFinite]
