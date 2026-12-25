import { Effect, Schema } from "effect";

export class LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}

export type Mode = "default" | "plan";
export type Requested = Mode | "inherit";

// A value narrowed from one union to another by a conditional expression, then a branch on
// a computed condition around a typed failure (the shape of t3code's resolveInteractionMode,
// without its call to a ranking helper).
export function narrowed(parent: Mode, requested: Requested | undefined): Effect.Effect<Mode, LoadError> {
  const resolved = requested === undefined || requested === "inherit" ? parent : requested;
  if (resolved === "default" && parent === "plan") {
    return Effect.fail(new LoadError({ message: "escalation" }));
  }
  return Effect.succeed(resolved);
}
