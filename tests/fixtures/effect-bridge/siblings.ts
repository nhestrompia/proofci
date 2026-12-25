import { Effect, Schema } from "effect";

export class LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}
export class StoreError extends Schema.TaggedError<StoreError>()("StoreError", { code: Schema.String }) {}

// The bridged function: it fails only with `LoadError`.
export function found(id: string | undefined): Effect.Effect<string, LoadError> {
  if (id === undefined) {
    return Effect.fail(new LoadError({ message: "missing" }));
  }
  return Effect.succeed(id);
}

// Translated beside it, never bridged: its failure types add `StoreError` and the package's
// own `NoSuchElementError` to the module's `Failure`, constructors `found` never produces.
export function required(id: string | undefined): Effect.Effect<string, StoreError> {
  return Effect.fromNullishOr(id).pipe(
    Effect.mapError((error) => new StoreError({ code: error._tag })),
  );
}
