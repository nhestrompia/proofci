import TsEffect
open Aeneas Aeneas.Std Result

/-- A passed `projectId` wins; otherwise the caller's thread supplies it; with no thread
the program fails with an `OrchestratorMcpFailure` whose `code` is `target_required`.
The outside world is never asked. -/
theorem resolveProjectId_result (context : src.threadAccess.Caller) (projectId : Option Js.Str) :
    ∀ (o : Proofci.Effects.world.Oracle) (hist : Proofci.Effects.world.Hist),
      src.threadAccess.resolveProjectId context projectId o hist = ok (
        (match projectId with
        | some p => Js.Settled.fulfilled p
        | none => match context.caller with
          | some c => Js.Settled.fulfilled c.projectId
          | none => Js.Settled.failed (Proofci.Effects.Failure.OrchestratorMcpFailure
              ⟨js!"OrchestratorMcpFailure", js!"target_required",
               js!"Pass projectId: this MCP client is not running inside a T3 thread."⟩)), hist) := by
  intro o hist
  unfold src.threadAccess.resolveProjectId
  cases projectId <;> cases h : context.caller <;> simp [Js.Eff.pure]

/-- A passed `threadId` wins; otherwise the caller's thread id is used; with no thread the
program fails with an `OrchestratorMcpFailure` whose `code` is `target_required`.
The outside world is never asked. -/
theorem resolveThreadId_result (context : src.threadAccess.Caller) (threadId : Option Js.Str) :
    ∀ (o : Proofci.Effects.world.Oracle) (hist : Proofci.Effects.world.Hist),
      src.threadAccess.resolveThreadId context threadId o hist = ok (
        (match threadId with
        | some t => Js.Settled.fulfilled t
        | none => match context.caller with
          | some c => Js.Settled.fulfilled c.id
          | none => Js.Settled.failed (Proofci.Effects.Failure.OrchestratorMcpFailure
              ⟨js!"OrchestratorMcpFailure", js!"target_required",
               js!"Pass threadId: this MCP client is not running inside a T3 thread."⟩)), hist) := by
  intro o hist
  unfold src.threadAccess.resolveThreadId
  cases threadId <;> cases h : context.caller <;> simp [Js.Eff.pure]

/-- An absent or inherited `requested` resolves to the parent's mode; a requested mode
broader than the parent fails with `interaction_mode_escalation_denied`; otherwise the
requested mode is returned. The outside world is never asked. -/
theorem resolveInteractionMode_result (parentMode : src.contracts.ProviderInteractionMode)
    (requested : Option src.contracts.OrchestratorMcpInteractionMode) :
    ∀ (o : Proofci.Effects.world.Oracle) (hist : Proofci.Effects.world.Hist),
      src.delegatedTaskModes.resolveInteractionMode parentMode requested o hist = ok (
        (match requested with
        | none => Js.Settled.fulfilled parentMode
        | some r => match r with
          | .inherit => Js.Settled.fulfilled parentMode
          | .default => match parentMode with
            | .plan => Js.Settled.failed (Proofci.Effects.Failure.OrchestratorMcpFailure
                ⟨js!"OrchestratorMcpFailure", js!"interaction_mode_escalation_denied",
                 js!"Child interaction mode default is broader than parent mode plan."⟩)
            | .default => Js.Settled.fulfilled .default
          | .plan => Js.Settled.fulfilled .plan), hist) := by
  intro o hist
  unfold src.delegatedTaskModes.resolveInteractionMode
  cases requested with
  | none => cases parentMode <;> simp [src.delegatedTaskModes.interactionModeRank, Js.Eff.pure]
  | some r =>
    cases r <;> cases parentMode <;>
      simp [src.delegatedTaskModes.interactionModeRank, Js.Eff.pure, Js.Eff.fail]; decide

/-- `record` is called exactly once, and only after `seen` answered `false`: when the
program succeeds with `recorded`, the new events are exactly `seen` then `record`,
each carrying the jti. -/
theorem consumeProofJti_result (jti : Js.Str) :
    ∀ (o : Proofci.Effects.world.Oracle) (hist : Proofci.Effects.world.Hist),
      Js.Eff.Spec (src.replayStore.consumeProofJti jti) o hist fun r hist' =>
      r = Js.Settled.fulfilled (js!"recorded") →
      hist' = hist ++
        [⟨Proofci.Effects.Op.replayStoreSeen, ((⟨250299153614944⟩ : Js.Handle), jti),
            Js.Answer.value (Js.Settled.fulfilled false)⟩,
         ⟨Proofci.Effects.Op.replayStoreRecord, ((⟨250299153614944⟩ : Js.Handle), jti),
            Js.Answer.value (Js.Settled.fulfilled ())⟩] := by
  intro o hist r hist' h hr
  subst hr
  unfold src.replayStore.consumeProofJti at h
  simp only [Proofci.Effects.callSettled, Js.Eff.bind_run, Js.Eff.callSettled_run] at h
  rcases ha : o Proofci.Effects.Op.replayStoreSeen ((⟨250299153614944⟩ : Js.Handle), jti) hist
      with v | e <;> simp [ha, Js.Eff.settle, Js.Eff.pure] at h
  cases v with
  | failed e => simp at h
  | rejected x => simp [Js.Eff.die] at h
  | fulfilled b =>
    cases b
    · rcases hb : o Proofci.Effects.Op.replayStoreRecord ((⟨250299153614944⟩ : Js.Handle), jti)
          (hist ++ [⟨Proofci.Effects.Op.replayStoreSeen, ((⟨250299153614944⟩ : Js.Handle), jti),
            Js.Answer.value (Js.Settled.fulfilled false)⟩])
          with w | e <;> simp [hb, Js.Eff.settle, Js.Eff.callSettled_run, Js.Eff.bind_run] at h
      cases w with
      | failed e => simp at h
      | rejected x => simp [Js.Eff.die] at h
      | fulfilled u =>
        cases u
        simp at h
        subst h
        simp
    · simp at h
