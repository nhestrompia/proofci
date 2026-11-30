// apps/server/src/auth/dpop.ts @t3code 700a4644 — `checkRequestDpopProof` adapted to
// the subset: the real function verifies a proof, then records its `jti` in
// `ServerSecretStore` so it cannot be replayed (the secret store and digest yield
// `Uint8Array`, outside the model). Here the same check-then-record is one
// `ReplayStore` service, narrowed to the two methods the function calls, failing with
// the same `OrchestratorMcpFailure` the other files use.
import * as Context from "effect/Context";
import * as Effect from "effect/Effect";
import { OrchestratorMcpFailure } from "./contracts.ts";

export class ReplayStore extends Context.Service<
  ReplayStore,
  {
    /** True when this jti was already recorded. */
    readonly seen: (jti: string) => Effect.Effect<boolean, OrchestratorMcpFailure>;
    /** Records a fresh jti. */
    readonly record: (jti: string) => Effect.Effect<void, OrchestratorMcpFailure>;
  }
>()("t3/auth/ReplayStore") {}

/**
 * A replayed proof's `jti` fails with `replay`; a fresh one is recorded exactly once,
 * after `seen` answered — never before, never twice.
 */
export const consumeProofJti = Effect.fn("replay.consumeProofJti")(function* (jti: string) {
  const store = yield* ReplayStore;
  const replayed = yield* store.seen(jti);
  if (replayed) {
    return yield* Effect.fail(
      new OrchestratorMcpFailure({
        code: "replay",
        message: "This DPoP proof was already used.",
      }),
    );
  }
  yield* store.record(jti);
  return "recorded";
});
