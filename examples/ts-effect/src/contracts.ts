// Declarations copied from t3code (github.com/pingdotgg/t3code @700a4644)
// packages/contracts/src — the unions below are `typeof <Schema>.Type` in the
// real file, i.e. exactly these literal unions; OrchestratorMcpFailure is
// verbatim from orchestratorMcp.ts.
import * as Schema from "effect/Schema";

export type RuntimeMode = "approval-required" | "auto-accept-edits" | "auto" | "full-access";

export type ProviderInteractionMode = "default" | "plan";

export type OrchestratorMcpRuntimeMode = "inherit" | RuntimeMode;

export type OrchestratorMcpInteractionMode = "inherit" | ProviderInteractionMode;

export interface ModelSelection {
  readonly instanceId: string;
}

export class OrchestratorMcpFailure extends Schema.TaggedError<OrchestratorMcpFailure>()(
  "OrchestratorMcpFailure",
  {
    code: Schema.Literals([
      "capability_denied",
      "parent_not_active",
      "provider_unavailable",
      "model_unavailable",
      "runtime_mode_escalation_denied",
      "interaction_mode_escalation_denied",
      "task_not_found",
      "task_not_cancellable",
      "thread_not_found",
      "run_not_found",
      "thread_not_sendable",
      "thread_not_interruptible",
      "invalid_request",
      "orchestration_error",
      "thread_credential_required",
      "target_required",
      "replay",
    ]),
    message: Schema.String,
  },
) {}
