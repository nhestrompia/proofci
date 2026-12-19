import { Effect, Schema } from "effect";

export class LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}

export function simple(): Effect.Effect<number, never> {
  return Effect.succeed(1).pipe(Effect.map((n) => n + 1));
}

export function flat(): Effect.Effect<number, never> {
  return Effect.succeed(1).pipe(
    Effect.flatMap((n) => Effect.succeed(n + 1)),
    Effect.map((n) => n + 1),
  );
}

export function caught(): Effect.Effect<number, LoadError> {
  return Effect.succeed(1).pipe(
    Effect.flatMap((n): Effect.Effect<number, LoadError> => Effect.fail(new LoadError({ message: "load" }))),
    Effect.catchTag("LoadError", (_e) => Effect.succeed(9)),
    Effect.map((n) => n + 1),
  );
}

export function uncaught(flag: boolean): Effect.Effect<number, LoadError | OtherError> {
  return Effect.succeed(1).pipe(
    Effect.flatMap((n): Effect.Effect<number, LoadError | OtherError> => flag
      ? Effect.fail<LoadError | OtherError>(new LoadError({ message: "load" }))
      : Effect.fail<LoadError | OtherError>(new OtherError({ message: "other" }))),
    Effect.catchTag("LoadError", (_e) => Effect.succeed(9)),
    Effect.map((n) => n + 1),
  );
}
