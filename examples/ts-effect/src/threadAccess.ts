// apps/server/src/mcp/threadAccess.ts @t3code 700a4644 — `assertTargetWithinLimits`
// verbatim; its `Caller`/`OrchestrationV2ThreadShell` deps are narrowed to the
// Pick fields the function actually reads (the Pick is verbatim).
import {
  OrchestratorMcpFailure,
  type ProviderInteractionMode,
  type RuntimeMode,
} from "./contracts.ts";
import * as Effect from "effect/Effect";

import { resolveInteractionMode, resolveRuntimeMode } from "./delegatedTaskModes.ts";

export interface CallerLimits {
  readonly runtimeMode: RuntimeMode;
  readonly interactionMode: ProviderInteractionMode;
}

// The fields `TargetLimits`
// selects in the real file.
export interface TargetLimits {
  readonly id: string;
  readonly runtimeMode: RuntimeMode;
  readonly interactionMode: ProviderInteractionMode;
}

export const assertTargetWithinLimits = (
  limits: CallerLimits,
  target: TargetLimits,
) =>
  resolveRuntimeMode(limits.runtimeMode, target.runtimeMode).pipe(
    Effect.andThen(resolveInteractionMode(limits.interactionMode, target.interactionMode)),
    Effect.asVoid,
    Effect.mapError(
      (error) =>
        new OrchestratorMcpFailure({
          code: error.code,
          message: `Thread "${target.id}" runs in ${target.runtimeMode}/${target.interactionMode}, above this caller's ${limits.runtimeMode}/${limits.interactionMode} limit. For linked calls, this limit is also capped by the link's approved access. This call does not create an approval request. Have the user act directly in the target thread through an authorized client.`,
        }),
    ),
  );

export type ProjectId = string;
export type ThreadId = string;

export interface CallerShell {
  readonly projectId: ProjectId;
  readonly id: ThreadId;
}

export interface Caller {
  readonly caller: CallerShell | undefined;
}

export const resolveProjectId = (
  context: Caller,
  projectId: ProjectId | undefined,
): Effect.Effect<ProjectId, OrchestratorMcpFailure> =>
  projectId !== undefined
    ? Effect.succeed(projectId)
    : context.caller !== undefined
      ? Effect.succeed(context.caller.projectId)
      : Effect.fail(
          new OrchestratorMcpFailure({
            code: "target_required",
            message: "Pass projectId: this MCP client is not running inside a T3 thread.",
          }),
        );

export const resolveThreadId = (
  context: Caller,
  threadId: ThreadId | undefined,
): Effect.Effect<ThreadId, OrchestratorMcpFailure> =>
  threadId !== undefined
    ? Effect.succeed(threadId)
    : context.caller !== undefined
      ? Effect.succeed(context.caller.id)
      : Effect.fail(
          new OrchestratorMcpFailure({
            code: "target_required",
            message: "Pass threadId: this MCP client is not running inside a T3 thread.",
          }),
        );

