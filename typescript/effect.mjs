// `effect` (effect-ts) support, phases 1-3 — the surface in docs/research/effect.md §2, §4.
//
// An `Effect<A, E, R>` becomes a `Proofci.Effects.Eff` (the async monad) whose typed-failure
// channel is the generated `Proofci.Effects.Failure` inductive, one constructor per
// `Schema.TaggedError`/`Data.TaggedError` class the translation meets. `R` may name
// `Context.Service`/`Context.Tag` services declared under `effects:` as `service:` entries:
// `yield* Tag` hands the function an opaque handle and `svc.method(...)` is an oracle call with
// a recorded signature, like a `method:` entry on an injected object. Concurrency, `Stream`,
// `Cause`, `Layer` composition, running effects inside translated code, and promise
// constructors beyond one declared operation are refused here with the hint the design note gives each.
//
// Detection is structural, not syntactic: `Effect` must resolve to the `effect` package
// (a `* as Effect` namespace import, or `import { Effect } from "effect"`), and an effect type
// must be the package's `Effect` interface.

import { createHash } from "node:crypto";
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";

const EFFECT_PACKAGE = /^effect($|\/)/;

// Every file of the official effect@4.1.5 release, hashed: the installed package is
// the oracle the Node comparison settles Effect programs with — until a bridge proves
// the translation faithful, a lookalike that merely reports version 4.1.5 must not
// stand in for it.
const EFFECT_MANIFEST = JSON.parse(readFileSync(new URL("./effect-4.1.5.manifest.json", import.meta.url), "utf8"));

// Hashed once per directory — every Effect target asks the same installation.
const effectIntegritySeen = new Map();

// The path that makes `dir` not the official effect 4.1.5 (a changed, added or
// missing file), or null when the installed package matches it byte for byte.
export function effectIntegrity(dir) {
  if (effectIntegritySeen.has(dir)) return effectIntegritySeen.get(dir);
  const bad = integrityMiss(dir);
  effectIntegritySeen.set(dir, bad);
  return bad;
}

function integrityMiss(dir) {
  const seen = new Set(), queue = [""];
  while (queue.length) {
    const rel = queue.pop();
    for (const entry of readdirSync(join(dir, rel), { withFileTypes: true })) {
      const r = rel ? `${rel}/${entry.name}` : entry.name;
      if (entry.isDirectory()) { queue.push(r); continue; }
      if (!entry.isFile()) continue;
      seen.add(r);
      if (!EFFECT_MANIFEST[r]
          || createHash("sha256").update(readFileSync(join(dir, r))).digest("hex") !== EFFECT_MANIFEST[r])
        return r;
    }
  }
  for (const r in EFFECT_MANIFEST) if (!seen.has(r)) return r;
  return null;
}

// Members that produce an `Effect` value or run one (handled in `Scope.eff`/`effectApply`).
export const PRODUCERS = new Set([
  "succeed", "fail", "failSync", "sync", "try", "die", "orDie", "zip",
  "gen", "suspend", "all", "forEach", "promise", "tryPromise",
  // phase 5, the boundary: an absent value or a `Result` onto the typed failure channel
  "fromNullishOr", "fromOption",
  "log", "logTrace", "logDebug", "logInfo", "logWarning", "logError", "logFatal",
  "annotateCurrentSpan",
]);

// Members usable as a `pipe` stage or a `fn` combinator (`Eff → Eff`, handled in `Scope.combText`).
export const COMBINATORS = new Set([
  "map", "flatMap", "andThen", "tap", "as", "asVoid", "asSome",
  "zip", "zipLeft", "zipRight", "zipWith",
  "catch", "catchAll", "catchTag", "catchTags", "orElse", "orElseSucceed", "orElseFail", "mapError",
  "orDie", "filterOrDie",
  "withSpan", "annotateLogs", "annotateSpans", "withLogSpan", "annotateCurrentSpan",
]);

// The `Effect` namespace members phase 1 refuses, with the hint kind each takes. These are
// looked up before any generic "unlisted package call" hint, so the refusal is named.
export const REFUSED = {
  // services: `Effect.service` itself is supported (phase 2); the rest are not
  serviceOption: "services", serviceConstants: "services", serviceFunctions: "services",
  serviceFunction: "services", serviceFunctionTest: "services", provide: "services", provideService: "services",
  provideServiceEffect: "services", withService: "services", context: "services", services: "services",
  mapInputContext: "services", locally: "services", locallyScoped: "services", locallyScopedWith: "services",
  serviceFunctionEffect: "services",
  // resources/scope
  acquireRelease: "resources", acquireUseRelease: "resources", acquireReleaseInterruptible: "resources",
  ensuring: "resources", scoped: "resources", addFinalizer: "resources", scope: "resources",
  withScope: "resources", onExit: "resources", ensuringWith: "resources", onError: "resources",
  onInterrupt: "resources",
  // concurrency and time
  fork: "concurrency", forkDaemon: "concurrency", forkIn: "concurrency", forkScoped: "concurrency",
  race: "concurrency", raceAll: "concurrency", raceFirst: "concurrency", raceWith: "concurrency",
  timeout: "concurrency", timeoutFail: "concurrency", timeoutFailCause: "concurrency", timeoutOption: "concurrency",
  timeoutTo: "concurrency", sleep: "concurrency", retry: "concurrency", retryOrElse: "concurrency",
  repeat: "concurrency", repeatOrElse: "concurrency", schedule: "concurrency", scheduled: "concurrency",
  delay: "concurrency", deadline: "concurrency", clockWith: "concurrency", cached: "concurrency",
  cachedWithTTL: "concurrency", request: "concurrency", cachedFunction: "concurrency",
  uninterruptible: "concurrency", uninterruptibleMask: "concurrency", interruptible: "concurrency",
  interrupt: "concurrency", interruptWith: "concurrency", async: "concurrency", asyncEffect: "concurrency",
  asyncInterrupt: "concurrency", asyncScoped: "concurrency", parallel: "concurrency", never: "concurrency",
  forever: "concurrency", forkAll: "concurrency", validateAll: "concurrency", validateFirst: "concurrency",
  forEachParUnbounded: "concurrency", allSuccesses: "concurrency",
  // Cause / defects
  exit: "cause", catchCause: "cause", catchCauseIf: "cause", catchCauseFilter: "cause",
  catchAllCause: "cause", catchDefect: "cause", catchDefects: "cause", catchNoSuchElement: "cause",
  catchSome: "cause", catchSomeCause: "cause", catchSomeDefect: "cause",
  sandbox: "cause", unsandbox: "cause", cause: "cause", causePretty: "cause",
  failCause: "cause", failCauseSync: "cause", defects: "cause", parallelErrors: "cause",
  absorb: "cause", absorbWith: "cause", tapCause: "cause", tapCauseIf: "cause",
  tapCauseFilter: "cause", tapDefect: "cause", tapError: "cause", tapErrorTag: "cause",
  tapErrorCause: "cause", tapBoth: "cause", ignoreCause: "cause",
  // Reason errors (v4's non-tagged error channel) — only `_tag`-discriminated errors are supported
  catchReason: "reason", catchReasons: "reason",
  // Predicate catching — phase 1 supports catching all failures or by `_tag` only
  catchIf: "catchIf", catchFilter: "catchIf",
  // running inside translated code: phase 3
  runSync: "run", runSyncExit: "run", runSyncWith: "run", runSyncExitWith: "run",
  runFork: "run", runForkWith: "run", runPromise: "run", runPromiseExit: "run",
  runPromiseWith: "run", runPromiseExitWith: "run", runCallback: "run", runCallbackWith: "run",
  runAll: "run", runRequestBlock: "run",
  tryMapPromise: "promise", callback: "promise",
  suspendSucceed: "promise", abortSignal: "promise", effectify: "promise",
  // other namespaces of the package reached through `Effect`
  either: "either", option: "either", optionOrElse: "either", allOption: "either",
  transposeOption: "either", transposeMapOption: "either", firstSuccessOf: "either",
  fromResult: "result", result: "either",
  succeedNone: "either", succeedSome: "either",
  flip: "flip", flipWith: "flip", negate: "flip", mapBoth: "flip", mapBothEager: "flip",
  match: "match", matchEffect: "match", matchCause: "match", matchCauseEffect: "match",
  matchEager: "match", matchCauseEager: "match", matchCauseEffectEager: "match",
  mapEager: "match", mapErrorEager: "match", flatMapEager: "match",
  asLeft: "either", asRight: "either", intoOption: "either", let_: "either",
  // collection helpers beyond `all`/`forEach`
  filter: "collection", filterMap: "collection", filterMapEffect: "collection",
  filterMapOrElse: "collection", filterMapOrFail: "collection", filterOrElse: "collection",
  filterOrFail: "collection", findFirst: "collection", findFirstFilter: "collection",
  head: "collection", ignore: "collection", partition: "collection", reduce: "collection",
  replicate: "collection", replicateEffect: "collection", each: "collection",
  // binding helpers — `gen`/`yield*`/`map`/`flatMap` cover the same ground
  bind: "bind", bindTo: "bind", let: "bind", Do: "bind", flatten: "bind", structural: "bind",
  // observability beyond the no-op logging members — including customising the
  // logger or tracer, which a no-op model can only name when it stays default
  tracer: "logging", track: "logging", withLogger: "logging", withTracer: "logging",
  withTracerEnabled: "logging", withTracerTiming: "logging", withParentSpan: "logging",
  withSpanScoped: "logging", useSpan: "logging", trackDefects: "logging", trackDuration: "logging",
  trackErrors: "logging", trackSuccesses: "logging", spanAnnotations: "logging",
  spanLinks: "logging", linkSpans: "logging", makeSpan: "logging", makeSpanScoped: "logging",
  currentSpan: "logging", currentParentSpan: "logging", annotateLogsScoped: "logging",
  timed: "logging",
  // runtime type guards and type-level helpers — not executable in the model
  isEffect: "inspect", isFailure: "inspect", isSuccess: "inspect",
  satisfiesErrorType: "inspect", satisfiesServicesType: "inspect", satisfiesSuccessType: "inspect",
  yieldable: "inspect",
};

// `yield* <something>` that isn't an Effect or a tagged failure.
export const REFUSED_YIELD = {
  tag: "services",      // `yield* SomeTag` / `yield* Some.Tag`
};

// A `Schema.X` term used as a `TaggedError` field → its Lean type text. Anything else is refused.
export const SCHEMA_FIELDS = {
  String: "Js.Str", NonEmptyString: "Js.Str", Int: "Js.Num", Number: "Js.Num", Finite: "Js.Num",
  Boolean: "Bool", UUID: "Js.Str", DateFromString: "Js.Str", ULID: "Js.Str",
};

// The reason string for a refused `Effect.<member>` and the hint family it maps to
// (typescript/hints.mjs patterns on the first line).
export function refuseEffect(member, kind) {
  const reason = {
    services: `\`Effect.${member}\` asks for a service — services (\`R ≠ never\`) are not supported yet`,
    resources: `\`Effect.${member}\` is a scoped resource or stream — not supported yet`,
    concurrency: `\`Effect.${member}\` runs effects concurrently or on a clock — not supported`,
    cause: `\`Effect.${member}\` inspects defects (\`Cause\`) — not supported`,
    run: `\`Effect.${member}\` runs an effect — return the \`Effect\`; run it at the edge`,
    promise: `\`Effect.${member}\` is an asynchronous effect — only \`promise\` and \`tryPromise\` around one declared \`effects\` call are supported`,
    either: `\`Effect.${member}\` converts to \`Either\`/\`Option\` — not supported yet`,
    result: `\`Effect.${member}\` lifts a \`Result\` value — \`Result\` values are not modelled yet; return the \`Effect\` that fails instead`,
    flip: `\`Effect.${member}\` swaps the success and failure channels — not supported`,
    match: `\`Effect.${member}\` folds an \`Effect\` into a value — not supported; return the \`Effect\``,
    reason: `\`Effect.${member}\` handles \`Reason\` errors — only \`_tag\`-discriminated \`TaggedError\`s are supported`,
    catchIf: `\`Effect.${member}\` catches by a predicate — catch all failures or catch by \`_tag\` instead`,
    collection: `\`Effect.${member}\` is a collection helper — \`all\` and \`forEach\` cover the sequential cases for now`,
    bind: `\`Effect.${member}\` binds a name — use \`yield*\`, \`map\` or \`flatMap\` instead`,
    logging: `\`Effect.${member}\` is observability — no-ops like \`Effect.log\` already translate`,
    inspect: `\`Effect.${member}\` inspects an \`Effect\`'s shape — not supported`,
  }[kind];
  return reason ?? `\`Effect.${member}\` is not supported yet`;
}

export function isEffectPackage(specifier) {
  return EFFECT_PACKAGE.test(specifier);
}

// The `Effect` namespace an identifier refers to: `import * as Effect from "effect"` or
// `import { Effect } from "effect"`. Returns true/false.
// Other `effect` package namespaces (`Layer`, `Stream`, `Fiber`, `Ref`, `Schema`, `Cause`, …)
// — a member call on one is refused by name so the hint says which part of the package it is.
const PACKAGE_NAMESPACES = {
  Layer: "services", Context: "services", ServiceMap: "services", ServiceRegistry: "services",
  Stream: "resources", Channel: "resources", Pull: "resources", Sink: "resources",
  Fiber: "concurrency", FiberRef: "concurrency", FiberSet: "concurrency", Deferred: "concurrency",
  Queue: "concurrency", PubSub: "concurrency", Semaphore: "concurrency", Latch: "concurrency",
  Schedule: "concurrency", Ref: "concurrency", SynchronizedRef: "concurrency", RcRef: "concurrency",
  Cause: "cause", Exit: "cause",
  Logger: "logging", Tracer: "logging", LoggerUtils: "logging", Metric: "logging",
  Option: "either", Either: "either",
  Schema: "schema", Data: "schema",
};

// `X.y(...)` where `X` is imported from the `effect` package and isn't the `Effect` namespace:
// `{ ns, member, kind }`, or `undefined`.
export function effectPackageMember(ts, checker, callee) {
  if (!ts.isPropertyAccessExpression(callee)) return undefined;
  const owner = callee.expression;
  if (!ts.isIdentifier(owner)) return undefined;
  const site = checker.getSymbolAtLocation(owner)?.declarations?.[0];
  let imported;
  if (ts.isNamespaceImport(site)) {
    const specifier = site.parent.parent.moduleSpecifier.text;
    if (!isEffectPackage(specifier)) return undefined;
    imported = specifier.split("/").pop();
  } else if (ts.isImportSpecifier(site)) {
    if (!isEffectPackage(site.parent.parent.parent.moduleSpecifier.text)) return undefined;
    imported = (site.propertyName ?? site.name).text;
  } else return undefined;
  if (imported === "Effect") return undefined;
  return { ns: imported, member: callee.name.text, kind: PACKAGE_NAMESPACES[imported] };
}

export function refusePackageMember({ ns, member, kind }) {
  const reason = {
    services: `\`${ns}.${member}\` is a service or layer — services (\`R ≠ never\`) are not supported yet`,
    resources: `\`${ns}.${member}\` is a stream — \`Stream\` and \`Channel\` are not supported yet`,
    concurrency: `\`${ns}.${member}\` is concurrent or mutable state — not supported`,
    cause: `\`${ns}.${member}\` inspects a \`Cause\` — not supported`,
    either: `\`${ns}.${member}\` builds an \`Option\`/\`Either\` — not supported yet`,
    schema: `\`${ns}.${member}\` is a schema call — only \`Schema.TaggedError\`/\`Data.TaggedError\` declarations are supported`,
    logging: `\`${ns}.${member}\` is observability — \`log\`/\`withSpan\` no-ops are the only observability supported`,
  }[kind];
  return reason ?? `\`${ns}.${member}\` of the \`effect\` package is not supported yet`;
}

export function isEffectNamespace(ts, checker, node) {
  if (!ts.isIdentifier(node)) return false;
  const site = checker.getSymbolAtLocation(node)?.declarations?.[0];
  if (ts.isNamespaceImport(site)) return isEffectPackage(site.parent.parent.moduleSpecifier.text);
  if (ts.isImportSpecifier(site)) {
    const imported = (site.propertyName ?? site.name).text;
    return imported === "Effect" && isEffectPackage(site.parent.parent.parent.moduleSpecifier.text);
  }
  return false;
}

// `Effect.<member>` of a call's callee, or `undefined`. Also sees `pipe`/`gen`-style
// calls through an alias (`import { succeed } from "effect"` is NOT a member — those are
// outside calls by name and are refused unless listed).
export function effectMember(ts, checker, callee) {
  if (!ts.isPropertyAccessExpression(callee)) return undefined;
  return isEffectNamespace(ts, checker, callee.expression) ? callee.name.text : undefined;
}

// The `effect` package's `Effect<A, E, R>` interface, or `undefined`. Checks the declaration
// file so a local `Effect` type of the same name is not mistaken for it.
export function effectTypeOf(type) {
  const symbol = type?.symbol ?? type?.aliasSymbol;
  if (symbol?.name !== "Effect") return undefined;
  const declaration = (type.symbol ?? symbol).declarations?.[0];
  const file = declaration?.getSourceFile()?.fileName ?? "";
  if (!/[/\\]effect[/\\]|node_modules[\\/]+effect/.test(file)) return undefined;
  return declaration;
}

// The tag a `TaggedError` class declares, from its heritage clause, with the field source:
//   class E extends Schema.TaggedError<E>()("Tag", { f: Schema.X })     → { tag, schema: <object literal> }
//   class E extends Schema.TaggedError<E>("Tag", { f: Schema.X })      → same
//   class E extends Data.TaggedError("Tag")<{ f: string }>            → { tag, literal: <type literal> }
//   class E extends Data.TaggedError("Tag")                          → { tag, literal: {} }
export function taggedErrorOf(ts, declaration) {
  const builtin = builtinErrorOf(ts, declaration);
  if (builtin) return builtin;
  if (!ts.isClassDeclaration(declaration)) return undefined;
  for (const clause of declaration.heritageClauses ?? []) {
    for (const heritage of clause.types) {
      let call = heritage.expression;
      // `Schema.TaggedError<E>()("Tag", {..})`: an extra `()` call wraps the TaggedError call.
      let expression = call;
      while (ts.isCallExpression(expression)) expression = expression.expression;
      const member = ts.isPropertyAccessExpression(expression) ? expression.name.text
        : ts.isIdentifier(expression) ? expression.text : undefined;
      if (member !== "TaggedError") continue;
      const owner = ts.isPropertyAccessExpression(expression) ? expression.expression.getText() : "";
      if (!/^(Schema|Data|Effect\.Schema)$/.test(owner)) continue;
      // The outermost call carries the ("Tag", schema) arguments; for `Data.TaggedError("Tag")`
      // the fields come from the heritage's type argument.
      const outermost = ts.isCallExpression(call) ? call : undefined;
      const args = outermost?.arguments ?? [];
      const tag = args[0] && ts.isStringLiteral(args[0]) ? args[0].text : declaration.name?.text;
      if (!tag) continue;
      const schema = args[1] && ts.isObjectLiteralExpression(args[1]) ? args[1] : undefined;
      const literal = heritage.typeArguments?.find(a => ts.isTypeLiteralNode(a));
      return { tag, schema, literal, kind: owner.replace("Effect.", "") };
    }
  }
  return undefined;
}

// `Effect.fn`/`Effect.fnUntraced` curried calls: `Effect.fn("n")(gen, combo1, combo2)` or
// `Effect.fn(gen, ...combos)`. Returns { lists: NodeArray[], member } or undefined —
// `lists` is the argument list of each application, innermost first.
export function effectFnOf(ts, checker, initializer) {
  let node = initializer && unwrapExpr(ts, initializer);
  if (!node || !ts.isCallExpression(node)) return undefined;
  const lists = [];
  let callee = node;
  while (ts.isCallExpression(callee)) {
    lists.unshift(callee.arguments);
    callee = unwrapExpr(ts, callee.expression);
  }
  const member = effectMember(ts, checker, callee);
  return member && (member === "fn" || member === "fnUntraced") ? { lists, member } : undefined;
}

function unwrapExpr(ts, node) {
  while (ts.isParenthesizedExpression(node) || ts.isAsExpression(node) || ts.isSatisfiesExpression?.(node) || ts.isNonNullExpression(node)) node = node.expression;
  return node;
}

// ---------------------------------------------------------- phase 2: services

// The `Js.Handle` id a service's stand-in and its model agree on: derived from the `service:`
// entry's id, so the translator and the differential's stub name the same handle without
// talking to each other. `yield* Tag` produces `Js.Handle.mk (serviceHandle id)`.
export function serviceHandle(id) {
  return Number(BigInt(`0x${createHash("sha256").update(`service:${id}`).digest("hex").slice(0, 12)}`) % (2n ** 53n));
}

// The class declaration that makes a type a service tag: `class X extends Context.Service<…>`
// or `Context.Tag<…>` (the v4 `Context.Service` idiom, and the rarer `Context.Tag`). Returns
// { declaration } or undefined.
export function serviceTagDecl(ts, declaration) {
  if (!declaration || !ts.isClassDeclaration(declaration) || !declaration.name) return undefined;
  for (const clause of declaration.heritageClauses ?? []) {
    for (const heritage of clause.types) {
      let expression = heritage.expression;
      while (ts.isCallExpression(expression)) expression = expression.expression;
      const member = ts.isPropertyAccessExpression(expression) ? expression.name.text
        : ts.isIdentifier(expression) ? expression.text : undefined;
      const owner = ts.isPropertyAccessExpression(expression) ? expression.expression.getText() : "";
      if ((member === "Service" || member === "Tag") && /^(Context|ServiceMap|Effect\.Context|Effect\.ServiceMap)$/.test(owner)) {
        return declaration;
      }
    }
  }
  return undefined;
}

// A service tag named in code — `Tag` or `Ns.Tag`: the class declaration it resolves to, or
// undefined when it isn't a `Context.Service`/`Context.Tag` class.
export function serviceTagOf(ts, checker, node) {
  node = unwrapExpr(ts, node);
  if (!ts.isIdentifier(node) && !(ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.name))) return undefined;
  let symbol = checker.getSymbolAtLocation(node);
  if (!symbol) return undefined;
  if (symbol.flags & ts.SymbolFlags.Alias) symbol = checker.getAliasedSymbol(symbol);
  const declaration = serviceTagDecl(ts, symbol.valueDeclaration ?? symbol.declarations?.[0]);
  return declaration ? { declaration, name: declaration.name.text } : undefined;
}

// The type a service tag stands for in `R`: its declaration is a `Context.Service`/`Context.Tag`
// class, or it is a union of them.
export function serviceTagOfType(ts, type) {
  const members = type?.isUnion?.() ? type.types : [type];
  if (!members?.length) return undefined;
  const names = [];
  for (const member of members) {
    const declaration = member.symbol?.valueDeclaration ?? member.symbol?.declarations?.[0];
    if (!serviceTagDecl(ts, declaration)) return undefined;
    names.push(declaration.name.text);
  }
  return names;
}

// The service interface a tag yields (`Context.Service<Id, S>` / `Context.Tag<Id, S>` — `S` is
// the last heritage type argument), or undefined.
export function serviceTypeOf(ts, checker, declaration) {
  for (const clause of declaration.heritageClauses ?? []) {
    for (const heritage of clause.types) {
      // `Context.Service<Self, Shape>()("Key")`: the type arguments are on the inner call.
      let cur = heritage.expression;
      let typeArgs;
      while (ts.isCallExpression(cur)) {
        if (cur.typeArguments?.length) typeArgs ??= cur.typeArguments;
        cur = cur.expression;
      }
      const member = ts.isPropertyAccessExpression(cur) ? cur.name.text : ts.isIdentifier(cur) ? cur.text : undefined;
      if ((member === "Service" || member === "Tag") && typeArgs?.length) {
        return checker.getTypeFromTypeNode(typeArgs.at(-1));
      }
    }
  }
  return undefined;
}

// ---------------------------------------------------------- phase 5: the boundary

// The `effect` package's own error classes a supported boundary member fails with. The
// model carries their `_tag` and nothing else: `message`/`issue` render library state
// (a parse-issue tree, a fixed text) it does not model, so reading a field of one is
// refused rather than guessed. Recognised by declaration file, so a project class of
// the same name is still an ordinary `TaggedError` (or nothing).
const BUILTIN_ERRORS = {
  NoSuchElementError: /[/\\]effect[/\\]dist[/\\]Cause\.d\.ts$/,
  SchemaError: /[/\\]effect[/\\]dist[/\\]Schema\.d\.ts$/,
};

export function builtinErrorOf(ts, declaration) {
  if (!declaration || !(ts.isClassDeclaration(declaration) || ts.isInterfaceDeclaration(declaration))) return undefined;
  const tag = declaration.name?.text;
  const file = tag && Object.hasOwn(BUILTIN_ERRORS, tag) ? BUILTIN_ERRORS[tag] : undefined;
  if (!file || !file.test(declaration.getSourceFile().fileName)) return undefined;
  return { tag, builtin: true, kind: "builtin" };
}

// `Schema.<member>(S)(input)` forms a `decode:`/`encode:` effects entry stands for: the
// curried `Effect` variants only. The model does not run the schema — the entry makes the
// decode an outside operation the world answers (a value of the schema's type, or a
// `SchemaError`), so a guarantee holds for every answer the real schema could give.
export const SCHEMA_OPS = {
  decodeUnknownEffect: "decode", decodeEffect: "decode",
  encodeUnknownEffect: "encode", encodeEffect: "encode",
};

// The other `Schema` decode/encode members, each refused with the reason it gets.
export const SCHEMA_REFUSED = {
  decodeUnknownSync: "sync", decodeSync: "sync", encodeUnknownSync: "sync", encodeSync: "sync",
  decodeUnknownExit: "exit", decodeExit: "exit", encodeUnknownExit: "exit", encodeExit: "exit",
  decodeUnknownOption: "option", decodeOption: "option", encodeUnknownOption: "option", encodeOption: "option",
  decodeUnknownResult: "result", decodeResult: "result", encodeUnknownResult: "result", encodeResult: "result",
  decodeUnknownPromise: "promise", decodePromise: "promise", encodeUnknownPromise: "promise", encodePromise: "promise",
  decode: "legacy", encode: "legacy", decodeUnknown: "legacy", encodeUnknown: "legacy",
};

export function refuseSchemaMember(member) {
  const kind = SCHEMA_REFUSED[member];
  const direction = member.startsWith("decode") ? "decode" : "encode";
  const effectForm = `Schema.${direction}${/Unknown/.test(member) ? "Unknown" : ""}Effect`;
  return {
    sync: `\`Schema.${member}\` throws on a bad input — use \`${effectForm}\`, whose \`SchemaError\` is a typed failure`,
    exit: `\`Schema.${member}\` returns an \`Exit\` — use \`${effectForm}\` and handle \`SchemaError\` with \`catchTag\``,
    option: `\`Schema.${member}\` returns an \`Option\` — use \`${effectForm}\` and handle \`SchemaError\` with \`catchTag\``,
    result: `\`Schema.${member}\` returns a \`Result\` — use \`${effectForm}\` and handle \`SchemaError\` with \`catchTag\``,
    promise: `\`Schema.${member}\` returns a \`Promise\` — use \`${effectForm}\` inside the \`Effect\``,
    legacy: `\`Schema.${member}\` is not the effect 4 decoding API — use \`${effectForm}\``,
  }[kind] ?? `\`Schema.${member}\` is not supported yet`;
}

// `Option` (the `effect` package's) members a value-level `Option` supports. The model's
// `Option T` is the same Lean type a `T | undefined` becomes.
export const OPTION_MEMBERS = new Set(["some", "none", "fromNullishOr", "fromUndefinedOr", "isSome", "isNone", "getOrUndefined"]);

// The `effect` package's `Option<A>` type, and its `A`, or undefined.
export function effectOptionOf(ts, checker, type) {
  if (!type) return undefined;
  const inOption = symbol => {
    const declaration = symbol?.declarations?.[0];
    return Boolean(declaration) && /[/\\]effect[/\\]dist[/\\]Option\.d\.ts$/.test(declaration.getSourceFile().fileName);
  };
  const alias = type.aliasSymbol;
  if (alias?.name === "Option" && type.aliasTypeArguments?.length === 1 && inOption(alias)) return type.aliasTypeArguments[0];
  // A narrowed `Option` (`Option.isSome(o) ? o : …`) is its `Some<A>`/`None<A>` member.
  if ((type.symbol?.name === "Some" || type.symbol?.name === "None") && inOption(type.symbol)) {
    const args = checker.getTypeArguments?.(type) ?? [];
    if (args.length === 1) return args[0];
  }
  // `c ? Option.some(v) : Option.none()` infers `None<A> | Some<A>`: one `Option<A>` when every
  // member is the effect package's `Some`/`None` of the same `A`.
  if (type.isUnion?.() && type.types.length > 1) {
    const inners = type.types.map(member => (member.symbol?.name === "Some" || member.symbol?.name === "None") && inOption(member.symbol)
      ? checker.getTypeArguments?.(member)?.[0] : undefined);
    if (inners.every(inner => inner && inner === inners[0])) return inners[0];
  }
  return undefined;
}
