import Aeneas
import ProofciJs

/-!
# `async` functions for translated TypeScript

An `async` function is a sequential computation over an *oracle* and a *history*. The oracle
answers every call to code ProofCI does not read (a database, the network, a package) and may
look at everything that happened before it, so `find` after `update` can differ from `find`
before it. `await` of such a call is one step: the call and its answer are appended to the
history. A guarantee proved for every oracle holds for every real run, because a real run
answers its n-th outside call with some value or some rejection, and some oracle does the same.
It also holds when other tasks change the world in between: their effect is only a different
answer. A proof leans on how the world behaves only through a hypothesis about the oracle, and
the contract states it.

What this does not model: other tasks changing *in-process* state (module variables, mutable
captured variables) between two steps. The translator refuses a function that reads such
state after an `await`, so the sequential reading is the only reading.

`Result` still means what it does elsewhere: `ok` is what JavaScript computes, and `fail` is
leaving the model. A rejected promise or a `throw` is not a failure: it is an outcome the
guarantee can talk about.

This file declares no axioms.
-/

open Aeneas Aeneas.Std Result

namespace Js

/-- A thrown `Error` object. Only errors are modelled as thrown values: the translator refuses
`throw` of anything else, and the policy's effect entries state that an outside call rejects
only with `Error` objects. -/
structure Exn where
  «name» : Str
  message : Str
  deriving DecidableEq, Repr

/-- `String(e)` of an error, as `Error.prototype.toString` builds it: `name: message`, or one of the
two when the other is empty. -/
def Exn.show (e : Exn) : Str :=
  if e.«name» = [] then e.message
  else if e.message = [] then e.«name»
  else e.«name» ++ [58, 32] ++ e.message

/-- An object of a class or library type, as far as the program is concerned: something it can pass
around, compare with `===` and use as the receiver of a listed call, and nothing else. The number only tells
two objects apart; it says nothing about what the object is or does. -/
structure Handle where
  id : Nat
  deriving DecidableEq, Repr

/-- How an effect settled. `failed` is a typed failure (`Effect.fail`, a yielded `TaggedError`):
a value the program's `catchTag`/`catchAll` can handle. `rejected` is a defect-ish rejection:
a `throw`, a rejected promise, an outside call's failure — the channel Effect cannot catch. -/
inductive Settled (α : Type) (ε : Type) where
  | fulfilled (a : α)
  | failed (e : ε)
  | rejected (e : Exn)
  deriving DecidableEq

/-- The outside operations of a program: one per `effects:` entry. The argument is the
receiver (when the call has one, an opaque handle) together with the arguments. -/
structure World where
  Op : Type
  Arg : Op → Type
  Res : Op → Type

/-- How the outside world answered one call. -/
inductive Answer (α : Type) where
  | value (v : α)
  | reject (e : Exn)
  deriving DecidableEq

namespace World
variable (W : World)

/-- One call and its answer. -/
structure Event where
  op : W.Op
  arg : W.Arg op
  ans : Answer (W.Res op)

/-- Everything that has happened so far, oldest first. -/
abbrev Hist := List W.Event

/-- The world: an answer to each call, given everything that happened before it. -/
abbrev Oracle := (op : W.Op) → W.Arg op → W.Hist → Answer (W.Res op)

end World

/-- A computation that may call the outside world, wait, fail with a typed error, and reject. -/
def Eff (W : World) (ε : Type) (α : Type) : Type := W.Oracle → W.Hist → Result (Settled α ε × W.Hist)

namespace Eff
variable {W : World} {ε α β γ : Type}

protected def pure (a : α) : Eff W ε α := fun _ h => ok (.fulfilled a, h)

protected def bind (m : Eff W ε α) (f : α → Eff W ε β) : Eff W ε β := fun o h => do
  let (r, h') ← m o h
  match r with
  | .fulfilled a => f a o h'
  | .failed e => ok (.failed e, h')
  | .rejected e => ok (.rejected e, h')

instance : Monad (Eff W ε) where
  pure := Eff.pure
  bind := Eff.bind

/-- Code that never waits: its `Result` is the whole story. -/
instance : MonadLift Result (Eff W ε) := ⟨fun m _ h => do let a ← m; ok (.fulfilled a, h)⟩

/-- `await f(args)`, for an outside operation `op`: one step, recorded in the history. -/
def call (op : W.Op) (arg : W.Arg op) : Eff W ε (W.Res op) := fun o h =>
  match o op arg h with
  | .value v => ok (.fulfilled v, h ++ [⟨op, arg, .value v⟩])
  | .reject e => ok (.rejected e, h ++ [⟨op, arg, .reject e⟩])

/-- `throw e`, or an `await` of a rejected promise. -/
def throw (e : Exn) : Eff W ε α := fun _ h => ok (.rejected e, h)

/-- A service-method call: like `call`, but the method's answer is an `Effect`, so a
`reject` answer is that Effect's defect (`Effect.die`) — the model stops with the defect code
(`.assertionFailure`, see `die`), exactly as `runPromiseExit` reports it to the comparison. -/
def callSettled (op : W.Op) (arg : W.Arg op) : Eff W ε (W.Res op) := fun o h =>
  match o op arg h with
  | .value v => ok (.fulfilled v, h ++ [⟨op, arg, .value v⟩])
  | .reject _ => Result.fail .assertionFailure

/-- `Effect.fail e`: a typed failure — a value, not an exception. Only Effect's own catchers
(`catchFail`, `catchTag`) see it; a JS `try/catch` does not. -/
def fail (e : ε) : Eff W ε α := fun _ h => ok (.failed e, h)

/-- A defect (`Effect.die`, `orDie` on a failure, a `try` without `catch`): not an outcome.
The model stops — a defect must never be read as a proved result. It stops with
`.assertionFailure`, a code only Effect defects produce. Not `.undef`: that is the model refusing
to compute (a model limit such as `Js.Dec.MAX_DIGITS`, an unmodelled input). Not `.panic`
either: that is a synchronous throw (`throw`, a built-in's RangeError), which an `Effect.try`
thunk or a `try` statement catches in Node but the model doesn't, so it may never have become a
defect. `agreeDefectAsync` agrees on this code only. -/
def die : Eff W ε α := fun _ _ => Result.fail .assertionFailure

/-- The answer of a service method returning `Effect<A, E>`, settled onto the program's own
channels: `fulfilled` is the value, `failed` is a typed failure `catchTag`/`catchFail` see,
`rejected` is the Effect's defect (`Effect.die`) — the model stops. -/
def settle : Settled α ε → Eff W ε α
  | .fulfilled a => pure a
  | .failed e => fail e
  | .rejected _ => die


/-- `Effect.catchAll`/`catchAll`-family: the typed channel's `tryCatch`. A `.rejected`
(a defect-ish rejection) and a `Result.fail` pass through untouched. -/
def catchFail (body : Eff W ε α) (handler : ε → Eff W ε₂ α) : Eff W ε₂ α := fun o h => do
  let (r, h') ← body o h
  match r with
  | .failed e => handler e o h'
  | .fulfilled a => ok (.fulfilled a, h')
  | .rejected e => ok (.rejected e, h')

/-- `catchTag`/`catchTags`/`catchIf`: only failures the matcher accepts are handled — the
translator emits the `_tag` match as an `Option`-returning function. -/
def catchTag (body : Eff W ε α) (handler : ε → Option (Eff W ε α)) : Eff W ε α := fun o h => do
  let (r, h') ← body o h
  match r with
  | .failed e =>
    match handler e with
    | some m => m o h'
    | none => ok (r, h')
  | _ => ok (r, h')

/-- `Effect.mapError`: the mapped error takes over the channel. -/
def mapError (body : Eff W ε α) (f : ε → Result ε₂) : Eff W ε₂ α :=
  catchFail body (fun e => (liftM (f e) : Eff W ε₂ ε₂) >>= fail)

/-- `Effect.try { try, catch }`: a `.rejected` is mapped to a typed failure. -/
def tryFail (body : Eff W ε α) (onThrow : Exn → ε) : Eff W ε α := fun o h => do
  let (r, h') ← body o h
  match r with
  | .rejected e => fail (onThrow e) o h'
  | _ => ok (r, h')

/-- `Effect.orDie`: a typed failure becomes a defect. -/
def orDie (body : Eff W ε α) : Eff W ε₂ α := fun o h => do
  let (r, h') ← body o h
  match r with
  | .failed _ => Result.fail .assertionFailure
  | .fulfilled a => ok (.fulfilled a, h')
  | .rejected e => ok (.rejected e, h')

/-- `Effect.map` with a plain callback. -/
def map (m : Eff W ε α) (f : α → Result β) : Eff W ε β := m >>= fun a => liftM (f a)

/-- `Effect.tap`: run `f` for its effects, keep the value. -/
def tap (m : Eff W ε α) (f : α → Eff W ε β) : Eff W ε α := m >>= fun a => f a >>= fun _ => pure a

/-- `Effect.zipRight`: run both, keep the second. -/
def zipRight (m : Eff W ε α) (n : Eff W ε β) : Eff W ε β := m >>= fun _ => n

/-- `Effect.zipLeft`: run both, keep the first. -/
def zipLeft (m : Eff W ε α) (n : Eff W ε β) : Eff W ε α := m >>= fun a => n >>= fun _ => pure a

/-- `Effect.zipWith`: run both, combine with a plain callback. -/
def zipWith (m : Eff W ε α) (n : Eff W ε β) (f : α → β → Result γ) : Eff W ε γ :=
  m >>= fun a => n >>= fun b => liftM (f a b)

/-- `Effect.all`/`forEach`, sequential: the effects run oldest first, and the first failure
or rejection ends the run, as Effect's sequential combinators do. -/
def forEach : List α → (α → Eff W ε β) → Eff W ε (List β)
  | [], _ => pure []
  | x :: xs, f => do let b ← f x; let rest ← forEach xs f; pure (b :: rest)

/-- `Effect.all` on an array. -/
def all (ms : List (Eff W ε α)) : Eff W ε (List α) := forEach ms id

/-- `try { body } catch (e) { handler }`. A `Result.fail` inside `body` is leaving the model,
not an exception, and stays a failure. -/
def tryCatch (body : Eff W ε α) (handler : Exn → Eff W ε α) : Eff W ε α := fun o h => do
  let (r, h') ← body o h
  match r with
  | .failed e => ok (.failed e, h')
  | .fulfilled a => ok (.fulfilled a, h')
  | .rejected e => handler e o h'

/-- `try { body } finally { cleanup }`: the cleanup runs on either outcome, and if it
rejects, that rejection replaces the body's. A typed failure (`.failed`) also runs the
cleanup and then keeps the failure. -/
def tryFinally (body : Eff W ε α) (cleanup : Eff W ε₂ Unit) : Eff W ε α := fun o h => do
  let (r, h') ← body o h
  let (c, h'') ← cleanup o h'
  match c with
  | .rejected e => ok (.rejected e, h'')
  | .failed _ => Result.fail .undef
  | _ => ok (r, h'')

/-- The loop of `Aeneas.Std.loop`, with the history carried along. -/
def loop {γ δ : Type} (body : γ → Eff W ε (ControlFlow γ δ)) (x : γ) : Eff W ε δ := fun o h =>
  Aeneas.Std.loop (fun (st : γ × W.Hist) => do
    let (r, h') ← body st.1 o st.2
    match r with
    | .fulfilled (.cont x') => ok (.cont (x', h'))
    | .fulfilled (.done b) => ok (.done (.fulfilled b, h'))
    | .failed e => ok (.done (.failed e, h'))
    | .rejected e => ok (.done (.rejected e, h'))) (x, h)

/-! ### Reading a run -/

/-- `m` fulfils with `a` on this oracle and history, and leaves history `h'`. -/
def Fulfils (m : Eff W ε α) (o : W.Oracle) (h : W.Hist) (a : α) (h' : W.Hist) : Prop :=
  m o h = ok (.fulfilled a, h')

/-- `m` rejects with `e` on this oracle and history, and leaves history `h'`. -/
def Rejects (m : Eff W ε α) (o : W.Oracle) (h : W.Hist) (e : Exn) (h' : W.Hist) : Prop :=
  m o h = ok (.rejected e, h')

/-- `m` fails with the typed error `e` on this oracle and history, and leaves history `h'`. -/
def Fails (m : Eff W ε α) (o : W.Oracle) (h : W.Hist) (e : ε) (h' : W.Hist) : Prop :=
  m o h = ok (.failed e, h')

/-- The statement a guarantee about an `async` function is written in: on this oracle and from
this history, every run that completes ends in an outcome and a history satisfying `Q`. Like
`f x ⦃ r => Q r ⦄` for other functions, it says nothing about runs that leave the model, so
"completes" is part of what is proved only when the contract says `= ok ...` instead. -/
def Spec (m : Eff W ε α) (o : W.Oracle) (h : W.Hist) (Q : Settled α ε → W.Hist → Prop) : Prop :=
  ∀ r h', m o h = ok (r, h') → Q r h'

@[simp] theorem pure_run (a : α) (o : W.Oracle) (h : W.Hist) :
    (Eff.pure a : Eff W ε α) o h = ok (.fulfilled a, h) := rfl

@[simp] theorem throw_run (e : Exn) (o : W.Oracle) (h : W.Hist) :
    (throw e : Eff W ε α) o h = ok (.rejected e, h) := rfl

@[simp] theorem fail_run (e : ε) (o : W.Oracle) (h : W.Hist) :
    (fail e : Eff W ε α) o h = ok (.failed e, h) := rfl

@[simp] theorem lift_run (m : Result α) (o : W.Oracle) (h : W.Hist) :
    (liftM m : Eff W ε α) o h = (do let a ← m; ok (.fulfilled a, h)) := rfl

theorem bind_run (m : Eff W ε α) (f : α → Eff W ε β) (o : W.Oracle) (h : W.Hist) :
    (m >>= f) o h = (do
      let (r, h') ← m o h
      match r with
      | .fulfilled a => f a o h'
      | .failed e => ok (.failed e, h')
      | .rejected e => ok (.rejected e, h')) := rfl

theorem call_run (op : W.Op) (arg : W.Arg op) (o : W.Oracle) (h : W.Hist) :
    (call op arg : Eff W ε (W.Res op)) o h = match o op arg h with
      | .value v => ok (.fulfilled v, h ++ [⟨op, arg, .value v⟩])
      | .reject e => ok (.rejected e, h ++ [⟨op, arg, .reject e⟩]) := rfl

theorem callSettled_run (op : W.Op) (arg : W.Arg op) (o : W.Oracle) (h : W.Hist) :
    (callSettled op arg : Eff W ε (W.Res op)) o h = match o op arg h with
      | .value v => ok (.fulfilled v, h ++ [⟨op, arg, .value v⟩])
      | .reject _ => Result.fail .assertionFailure := rfl

/-- Code that never waits, bound to what follows: the continuation just runs on its value. -/
@[simp] theorem liftM_ok_bind (a : α) (f : α → Eff W ε β) :
    ((liftM (ok a : Result α) : Eff W ε α) >>= f) = f a := by
  apply funext; intro o; apply funext; intro h
  rw [bind_run]; simp

@[simp] theorem pure_bind_eff (a : α) (f : α → Eff W ε β) : ((Eff.pure a : Eff W ε α) >>= f) = f a := by
  apply funext; intro o; apply funext; intro h
  rw [bind_run, pure_run]; simp

@[simp] theorem throw_bind (e : Exn) (f : α → Eff W ε β) :
    ((throw e : Eff W ε α) >>= f) = (throw e : Eff W ε β) := by
  apply funext; intro o; apply funext; intro h
  rw [bind_run]; simp

@[simp] theorem fail_bind (e : ε) (f : α → Eff W ε β) :
    ((fail e : Eff W ε α) >>= f) = (fail e : Eff W ε β) := by
  apply funext; intro o; apply funext; intro h
  rw [bind_run]; simp

theorem tryCatch_run (b : Eff W ε α) (k : Exn → Eff W ε α) (o : W.Oracle) (h : W.Hist) :
    (tryCatch b k) o h = (do
      let (r, h') ← b o h
      match r with
      | .failed e => ok (.failed e, h')
      | .fulfilled a => ok (.fulfilled a, h')
      | .rejected e => k e o h') := by unfold tryCatch; rfl

theorem catchTag_run (b : Eff W ε α) (k : ε → Option (Eff W ε α)) (o : W.Oracle) (h : W.Hist) :
    (catchTag b k) o h = (do
      let (r, h') ← b o h
      match r with
      | .failed e =>
        match k e with
        | some m => m o h'
        | none => ok (r, h')
      | x => ok (r, h')) := by unfold catchTag; rfl

theorem catchFail_run (b : Eff W ε α) (k : ε → Eff W ε₂ α) (o : W.Oracle) (h : W.Hist) :
    (catchFail b k) o h = (do
      let (r, h') ← b o h
      match r with
      | .failed e => k e o h'
      | .fulfilled a => ok (.fulfilled a, h')
      | .rejected e => ok (.rejected e, h')) := by unfold catchFail; rfl

/-- A call that settles leaves exactly one more event, and leaves its answer there. -/
theorem call_hist {op : W.Op} {arg : W.Arg op} {o : W.Oracle} {h h' : W.Hist} {r : Settled (W.Res op) ε}
    (e : (call op arg : Eff W ε (W.Res op)) o h = ok (r, h')) :
    h' = h ++ [⟨op, arg, o op arg h⟩] := by
  rw [call_run] at e
  cases ha : o op arg h <;> simp [ha] at e <;> exact e.2.symm

/-! `partial_fixpoint` needs `bind` to be monotone, so that a recursive `async` function has a
meaning: `Eff` is ordered pointwise, as functions into `Result`. -/
instance : Lean.Order.PartialOrder (Eff W ε α) :=
  inferInstanceAs (Lean.Order.PartialOrder (W.Oracle → W.Hist → Result (Settled α ε × W.Hist)))
instance : Lean.Order.CCPO (Eff W ε α) :=
  inferInstanceAs (Lean.Order.CCPO (W.Oracle → W.Hist → Result (Settled α ε × W.Hist)))

theorem std_bind_mono {γ δ : Type} {a : Result γ} {f g : γ → Result δ}
    (h : ∀ x, Lean.Order.PartialOrder.rel (f x) (g x)) :
    Lean.Order.PartialOrder.rel (Std.bind a f) (Std.bind a g) := Lean.Order.MonoBind.bind_mono_right (m := Result) h

instance : Lean.Order.MonoBind (Eff W ε) where
  bind_mono_left {_ _ m₁ m₂ f} h := by
    intro o hist
    show Lean.Order.PartialOrder.rel (Eff.bind m₁ f o hist) (Eff.bind m₂ f o hist)
    unfold Eff.bind
    exact Lean.Order.MonoBind.bind_mono_left (h o hist)
  bind_mono_right {_ _ m f₁ f₂} h := by
    intro o hist
    show @Lean.Order.PartialOrder.rel (Result _) _ (Eff.bind m f₁ o hist) (Eff.bind m f₂ o hist)
    unfold Eff.bind
    apply std_bind_mono
    rintro ⟨r, h'⟩
    cases r with
    | fulfilled a => exact h a o h'
    | failed e => exact Lean.Order.PartialOrder.rel_refl
    | rejected e => exact Lean.Order.PartialOrder.rel_refl

end Eff

/-- What the differential test (see `typescript/differential.mjs`) asks of a run: the model, with an
oracle that replays the answers Node's stand-ins gave, must end as Node did, and its history
must be the calls Node's stand-ins saw. `expected` is `none` when Node did something the model
can't express. As for `Js.agree`, the model may always leave the model (`failed`), but when
it completes, it must agree. -/
def agreeAsync {W : World} {α ε : Type} [DecidableEq α] [DecidableEq ε] (label : String)
    (r : Result (Settled α ε × W.Hist)) (expected : Option (Settled α ε)) (trace : W.Hist → Bool) : IO Unit :=
  match r.match with
  | .ok (v, h) =>
    let same : Bool := match v, expected with
      | .fulfilled a, some (.fulfilled b) => decide (a = b)
      | .failed e, some (.failed e') => decide (e = e')
      | .rejected e, some (.rejected e') => decide (e = e')
      | _, _ => false
    IO.println (if same && trace h then s!"PROOFCI_DIFF agree {label}" else s!"PROOFCI_DIFF differ {label}")
  | _ => IO.println s!"PROOFCI_DIFF failed {label}"

/-- What `agreeDefectAsync` reports for a Node defect (`Effect.die`, `orDie`, a thrown
exception inside `sync`/`gen`): only a model that stopped with a defect itself
(`.assertionFailure`: `die`, `orDie`, a defect answer, a `throw` in Effect code) agrees. A named
`Settled` outcome differs. Any other failure — `.undef` (a model limit like `Js.Dec.MAX_DIGITS`,
an unmodelled input), `.integerOverflow`, `.divisionByZero`, and `.panic` (a synchronous throw
the model doesn't route through Effect's catchers) — is the model not computing the case: it is
reported as left-the-model, never as agreement. -/
def defectVerdict {σ : Type} (r : Result σ) : String :=
  match r.match with
  | .ok _ => "differ"
  | .vis (.fail .assertionFailure) _ => "agree"
  | _ => "failed"

/-- `agreeAsync` for a Node defect: see `defectVerdict`. -/
def agreeDefectAsync {W : World} {α ε : Type} (label : String)
    (r : Result (Settled α ε × W.Hist)) : IO Unit :=
  IO.println s!"PROOFCI_DIFF {defectVerdict r} {label}"

section
private def unitWorld : World := ⟨Unit, fun _ => Unit, fun _ => Unit⟩
private def noOracle : unitWorld.Oracle := fun _ _ _ => .value ()
private def run (m : Eff unitWorld Unit Unit) : Result (Settled Unit Unit × unitWorld.Hist) := m noOracle []
-- a defect agrees with a Node defect
#guard defectVerdict (run Eff.die) = "agree"
#guard defectVerdict (run (Eff.orDie (Eff.fail () : Eff unitWorld Unit Unit))) = "agree"
-- a model that stops at a limit before the defect is uncomputed, never agreement
#guard defectVerdict (run (liftM (Js.Dec.pow ⟨1, 0⟩ 2000000) >>= fun _ => Eff.die)) = "failed"
#guard defectVerdict (run (liftM (Js.Dec.toFixed ⟨1, 0⟩ 2000000 .halfUp) >>= fun _ => Eff.die)) = "failed"
#guard defectVerdict (run (liftM (Js.Dec.dp ⟨123, 0⟩ (-1000000000) .up) >>= fun _ => Eff.die)) = "failed"
#guard defectVerdict (run (liftM (Result.fail .undef : Result Unit))) = "failed"
#guard defectVerdict (run (liftM (Result.fail .integerOverflow : Result Unit))) = "failed"
-- a synchronous throw that Node may catch before dying is not a defect of the model
#guard defectVerdict (run (liftM (Js.bdiv 1 0))) = "failed"
#guard defectVerdict (run (Eff.tryCatch (liftM (Js.bdiv 1 0)) (fun _ => Eff.die))) = "failed"
-- a completed run is a disagreement
#guard defectVerdict (run (Eff.pure ())) = "differ"
end

end Js
