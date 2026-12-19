import { Effect, Schema } from "effect";

export class LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}
export class OtherError extends Schema.TaggedError<OtherError>()("OtherError", { message: Schema.String }) {}

export function uncaught(flag: boolean): Effect.Effect<number, LoadError | OtherError> {
  return Effect.succeed(1).pipe(
    Effect.flatMap((n): Effect.Effect<number, LoadError | OtherError> => flag
      ? Effect.fail<LoadError | OtherError>(new LoadError({ message: "load" }))
      : Effect.fail<LoadError | OtherError>(new OtherError({ message: "other" }))),
    Effect.catchTag("LoadError", (_e) => Effect.succeed(9)),
    Effect.map((n) => n + 1),
  );
}
