import { Effect, Schema } from "effect";

export class LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}

// Larger numeric-parameter scale case. The local Docker VM has less than the
// requested 12 GiB available, so this is retained as a manually reproducible
// stress input rather than a required image regression.
export function conditional(flag: number): Effect.Effect<number, LoadError> {
  return Effect.succeed(flag).pipe(
    Effect.flatMap((n): Effect.Effect<number, LoadError> => n > 0
      ? Effect.fail(new LoadError({ message: "conditional" }))
      : Effect.succeed(5)),
    Effect.catchTag("LoadError", (_e) => Effect.succeed(9)),
    Effect.map((n) => n + 1),
  );
}
