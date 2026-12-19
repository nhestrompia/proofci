import { Effect, Schema } from "effect";

export class LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}

// A branch on a computed condition around a typed failure. Its bridge proof runs
// past the time limit, so the generator refuses it and the function stays tested.
export function conditional(flag: number): Effect.Effect<number, LoadError> {
  return Effect.succeed(flag).pipe(
    Effect.flatMap((n): Effect.Effect<number, LoadError> => n > 0
      ? Effect.fail(new LoadError({ message: "conditional" }))
      : Effect.succeed(5)),
    Effect.catchTag("LoadError", (_e) => Effect.succeed(9)),
    Effect.map((n) => n + 1),
  );
}
