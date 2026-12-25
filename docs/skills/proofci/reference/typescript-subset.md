# The supported TypeScript subset

Verified against the translator; `constructs.json` has one tested snippet per
row. Roughly 8% of real-world pure functions translate unchanged — plan on
extracting and rewriting, not pointing at existing code.

**"Supported" means the code translates to the Lean view — not that its proof
or bridge succeeds.** Rows marked ⚠ bridge below translated in the pilots but
their generated faithfulness proof often ended STUCK (→ `tested, not proved`).
Design around them when a guarantee must reach `verified`.

## Supported (tested)

- `number` (safe integers; fractions/`NaN`/`Infinity` flip the function to
  `Js.Dbl` binary64 mode or refuse), `bigint`, `boolean`, `string`,
  `T | null`, `T | undefined`; interfaces with plain fields; string-literal
  unions; unions tagged by `kind`; arrays; `Map`/`Set` (limited method sets);
  `Record<string, V>` as a dynamic-key record (`r[k]`, `k in r`, `Object.keys`).
  ⚠ bridge: record parameters often STUCK — pass the plain fields instead.
- Numeric `enum` members (`E.A` reads the number the compiler gives it; an
  `enum`-typed parameter is a `number`). String members and the enum object
  itself are refused.
- A parameter typed `unknown` that only type tests read: `typeof v === "…"`,
  `v instanceof C` for a built-in class (`Date`, `Map`, `Uint8Array`, … or
  `globalThis.C`), `v === null` / `undefined`, `v == null`, and passing it on
  to another `unknown` parameter. Lean sees a `Js.Unknown`: its `typeof` and
  built-in classes, nothing more. So using the narrowed value, truthiness,
  `===` against another value, and `unknown` anywhere else (a return, a field, `unknown[]`)
  are refused. ⚠ bridge: not bridged (Core has no `instanceof`), so these stay `tested`.
- `if`/early return, `switch`, `for` (including `for (; test; update)` over a
  `let` declared before the loop), `for...of`, `while`, `break`, `continue`,
  `throw`, `try`/`catch`. For a built-in error, `throw new Error(...)` accepts a
  message built from templates, arithmetic and built-in pure calls (`String`,
  `Math`, `JSON.stringify`, string/number methods) — since the thrown value
  isn't modelled. Calls the model can't see (project or outside functions,
  object arguments that can run `toString`/`toJSON`) stay refused.
  `AggregateError`'s first argument must be an array literal or an array.
  The thrown class can also be a subclass whose whole source-visible `extends`
  chain only initializes fresh error instances. Every expression on that
  construction path — the arguments at the `new` site, constructor parameter
  defaults, `super(...)` arguments, field initializers and the right sides of
  constructor writes — must pass one positive primitive grammar: literals,
  simply bound primitive parameters or `const` values initialized by the same
  grammar, template substitutions, primitive arithmetic/comparison/boolean or
  conditional composition, assertions whose operands pass independently, and
  unshadowed primitive conversions such as `String` and safe-integer `BigInt`.
  `this.x = primitive` and `Object.setPrototypeOf(this, C.prototype)` are
  accepted when no accessor can answer the write; constructor parameter
  properties follow the same rule. Property or element reads, object and array
  values, spreads, arbitrary calls, writes, computed members, decorators,
  destructured constructor parameters, nested constructor objects, class
  expressions, tagged templates, `in` and `instanceof` stay refused. Inherited
  constructors and initializers are checked the same way.
- `??`, `?.`, `||`, `&&`; `===`/`!==`/`==`/`!=` null/undefined narrowing,
  including a check and its narrowed use in one `&&`/`||`/ternary condition
  (`min !== undefined && v < min`, `a != null && b != null ? a + b : 0`,
  `!(min === undefined || v >= min)`). `typeof x === "undefined"` and
  `typeof x !== "undefined"` narrow a statically typed parameter or local.
  Field checks narrow the field (`obj.x !== undefined && obj.x > 0`), and
  `obj?.x !== undefined` establishes both the object and the field.
  Truthiness follows JavaScript: for `number | undefined` or
  `string | undefined`, `if (x)`/`x ? … : …` still treats `0` and `""` as
  falsy, not just as present.
  ⚠ bridge: `?.` chains and optional fields often STUCK — prefer `=== null`
  narrowing with named reads.
- Optional parameters and fields: `x?: T`, `x: T | undefined`, and a default
  parameter `x: T = value`. A default is selected exactly when the argument is
  `undefined` or omitted, never when it is `null`, `0` or `false`; a nullable
  default such as `x: number | null = 5` keeps the outer argument presence and
  the inner `null` as separate options. An optional field in a translated
  interface uses exact-optional input generation: cases cover the key's
  presence and absence, while a present `undefined` key is outside that input
  domain. An optional field whose own value type is already nullish is refused
  rather than collapsing two missing meanings.
- Explicit `undefined` results (`return undefined`, a `undefined` return type)
  and `T | undefined` results are supported. A union containing both `null`
  and `undefined` is refused: one Lean `Option` cannot preserve that three-way
  distinction. A `?` parameter such as `b?: number | null` is accepted only in
  the restricted collapsed form already used for optional parameters — loose
  nullish behaviour (`??`, truthiness, loose `== null`) is supported, while a
  strict `=== null`/`=== undefined` comparison is refused rather than guessed.
- Arrays: `length`, `[i]`, `push` (on a fresh copy), `map`, `filter`, `reduce`,
  `find`, `some`, `every`, `slice`, `includes`, `indexOf`, `join` (strings only).
  ⚠ bridge: `filter(...).includes().map()`-style chains often STUCK — rewrite
  as `switch` on the inductive (proved in ~5 s vs the 120 s cap).
- Fixed-length tuples: `readonly [A, B]` and `[A, B]`, tuple literals and
  `as const` literals typed at the fixed tuple, static reads `pair[0]`,
  destructuring `const [a, b] = pair` (holes and nested fixed-tuple patterns
  included), `.length`, tuple parameters/results and tuple fields in records.
  Lean represents them as products; empty tuples erase to `Unit` and 1-tuples
  erase to their element. Tuple methods, writes, dynamic indexes, optional
  elements and rest/variadic elements stay refused. Tuples cannot be `Map`/`Set`
  keys or `===` operands: JavaScript compares array objects by identity, while
  the Lean product is a value.
- Strings: `length`, `[i]`, `slice`, `startsWith`, `includes`, `split`, `trim`,
  `replace` (string arg), templates, `toUpperCase`/`toLowerCase` (ASCII).
- Numbers: `+ - * / %` (`/` only where the quotient is whole, else Dbl mode),
  comparisons, `%`, `Math.floor/ceil/trunc(a / b)`, `Math.abs/min/max`.
  `BigInt(a)` converts a non-null `number` in safe-integer mode. Double mode
  refuses it because a fractional argument throws in JavaScript.
- Reassignment, `+=`, `++`, `let x;` assigned before read; in-place changes to a
  value only one name can see (a fresh `[...xs]` or `{ ...o }` copy).
- Module-level function calls, self-recursion, inline callbacks that call named
  functions (`xs.map(x => g(x))`).
- Overload declarations: a function may declare one data-first overload
  (`f(data, arg): R`) and at most one data-last overload
  (`f(arg): (data) => R`) plus the implementation signature. The declared
  shapes are what callers and guarantees see; the implementation body is what
  translates. A remeda-style dispatcher is modelled when its body is a single
  `return purry(impl, args)` or `return purryN(impl, arguments.length, …)` over
  the dispatcher's own parameters: `impl` is emitted under the exported name
  `f`, plus a `f.last` wrapper `= data => impl(data, ...args)` for the
  data-last overload, and guarantees can be written on either form.
  `return purryWithLazyN(impl, lazyImpl, arguments.length, …)` is modelled the
  same way: its `lazy` factory (a name, never translated) only reaches `pipe`,
  which has no model, and both call forms run `impl` as `purryN`'s do. Other
  `lazy`-family helpers (`withLazyImplementation`, `lazy`, `makeStoppable`,
  `purryOn`) are refused (`lazy-dispatch`).
  Only the pinned remeda 2.62.4 helper is trusted: the declaration (and every
  helper file it reaches through relative imports) must hash to the official
  source, as a vendored copy does; an installed `node_modules/remeda` or a
  look-alike `purry` is refused (`purry-dispatch`).
- `e as T` / `e satisfies T` exactly where an implicit conversion to `T` works:
  a literal union (`x as 0 | 1 | 2`), a compatible widening (`'x' | 'y'` →
  `string`), or a nullable value asserted present (`x as number` on
  `number | undefined`, checked like `x!`). A cast that unwraps `| undefined`/
  `| null` emits `Js.unwrap`: an `undefined`/`null` input leaves the model
  rather than producing a result, so the guarantee doesn't cover it.
- `async`/`await` in a narrow form (listed `effects`, sequential awaits only —
  no `Promise.all`, loops/`finally` downgrade the bridge to `tested`).
- `effect` (`R = never`, or `Context.Tag`/`Context.Service` requirements listed as
  `service:`): `Effect.gen(function* () { yield* … })`,
  `Effect.fn("f")(gen, …combinators)`/`Effect.fnUntraced`, `pipe`/`x.pipe`
  chains, `succeed`/`fail`/`sync`/`try`, `map`/`flatMap`/`andThen`/`tap`/`as`/
  `zip*`, `Effect.promise(() => operation(args))` and
  `Effect.tryPromise({ try: () => operation(args), catch: … })` when `operation` is
  one declared promise-returning `effects` call and its receiver/arguments are pure
  values, `Schema.TaggedError`/`Data.TaggedError`
  typed failures discriminated on `_tag` (`Schema.Defect` only when it carries the
  caught `Error` unchanged), `catch`/`catchAll`/`catchTag`/`catchTags`/`orElse`/`orElseSucceed`/
  `orElseFail`/`mapError`, sequential `all`/`forEach`, `orDie`/`die` as defects.
  The failure comparison runs the real program through `Effect.runPromiseExit`
  and compares `Exit.fail` on `_tag` + fields. The model is pinned to
  `effect@4.1.x` — a project resolving a different major.minor refuses Effect
  targets (`effect-version`), since checking one version's semantics against
  another's is meaningless. The installed package must also be the official
  effect 4.1.5 release: it is the comparison's oracle until a bridge proves the
  translation, so an unrecognised `effect` package (a tarball that only reports
  the version) refuses the same way. `Effect.log*`, `withSpan`/`withLogSpan` and the
  `annotate*` members are modelled as no-ops — which holds only because Layers
  are refused inside translated code, so the default logger and tracer always
  apply; `Logger`/`Tracer` customisation is refused (`effect-observability`).
  Promise rejection is modelled as a JavaScript `Error` (`name` + `message`); a
  non-`Error` rejection is outside the model. The receiver and arguments must translate
  to pure expressions. For a string `id`, `id + "x"` and `id.slice(1)` qualify.
  The translator refuses expressions that need a separate evaluation step,
  such as a throwing helper call or a checked index read. Moving those steps
  outside the thunk could change when they run and how `tryPromise` catches errors.
  Captured variables have the same laziness constraint: the thunk reads them when
  the promise runs, while the model passes values when the effect is constructed.
  A `tryPromise` rejection mapper is deferred the same way. A capture is accepted
  only when it is stable — an unrewritten primitive parameter or `const` snapshot,
  a primitive module constant, an explicitly oracle-owned opaque handle itself, or
  a stable helper/`TaggedError` constructor reference. Ordinary object data is
  refused even when it is `readonly` or never written in the file: copy primitive
  fields into `const`s before constructing the effect. A wrapper that merely
  contains a handle is object data too; pass the handle as the operation receiver
  itself (`handle.stat(...)`, not `file.handle.stat(...)`). Helper references are
  checked transitively, so a helper whose closure can reach mutable module state
  is refused, as are mutable aliases and reference cycles, and constructors or
  static state the model does not own. Names declared inside the mapper are execution-local, and
  shadowed names resolve lexically.

  The pinned-image bridge proves simple `succeed`/`map`, `flatMap` chains, and
  a `flatMap` → `catchTag` recovery → `map` chain, including propagation of a
  different tagged failure chosen by a plain boolean. It also proves branches on
  a computed condition around `Effect.fail`/`Effect.succeed`: a comparison
  (`n > 0 ? Effect.fail(…) : Effect.succeed(5)` inside `flatMap`, then
  `catchTag`), nested `x !== undefined` tests (on a parameter or a field such as
  `context.caller`) whose arms return `Effect.succeed`/`Effect.fail` with no
  `catchTag` around them, and `&&`/`===` tests on a value a ternary narrowed from
  one string union to another (`requested === undefined || requested === "inherit"
  ? parent : requested`). An Effect function whose Core calls another function of
  the package (`interactionModeRank(resolved) > …`) is refused up front ("an
  Effect pipeline that calls a function of the package has no bridge yet"): the
  async bridge has no theorem for a plain call yet. Other
  accepted Effect combinations still report
  `tested` until their generated bridge theorem checks with only permitted
  axioms; translation support alone does not mean `proved`.

  Services (`R ≠ never`): a `yield* Tag` or `yield* Effect.service(Tag)` gives an
  opaque handle; `Tag.method(args)` calls are outside calls — each is an
  `effects` entry `method: <Tag>#<name>` with the compiler's signature, and the
  tag itself a `service: <file>::<Tag>` entry, so a guarantee can count and order
  them (`calls X.charge at most once, after Auth.check`). Method results are
  `Effect`s and settle on the program's channels. `Layer` composition,
  `provide*`/`Layer.succeed` inside translated code, `Stream`, `Fiber`,
  `Ref`/`FiberRef`/`Deferred`, `Schedule`/`retry` and `Cause` inspection stay
  refused — the Node comparison provides the services itself
  (`Effect.provideService` stubs replaying the recorded answers).

  Boundary: effect 4's `Option`/`Result` are not yieldable (`yield* Option.some(1)`
  is a type error and a run-time defect, so it's refused). Use `Effect.fromNullishOr(x)`
  or `Effect.fromOption(o)`, which fail with the package's `NoSuchElementError`
  (`_tag` only). `Option<T>` is Lean `Option T`, with `Option.some`/`none`/
  `fromNullishOr`/`fromUndefinedOr`/`isSome`/`isNone`/`getOrUndefined`.
  `Schema.decode[Unknown]Effect(S)(x)`/`encode[Unknown]Effect(S)(x)` on a
  module-level `const S` need a `decode: file.ts::S` / `encode: file.ts::S` entry
  (kind `read`, no signature). Each call is one oracle step answered with the
  value, a `SchemaError` or a defect. The schema is trusted and not modelled, so no
  guarantee can depend on what it accepts. These constructs report `tested`.

## Refusals: construct → smallest rewrite that worked in the pilots

The `code` column is the stable refusal code from `scan --json` — use it as
the `code` field in `proofci/gaps.jsonl`. `type-named` covers every adopter-
named class/interface; `other` means the reason text carries the detail.

| Code | Refused | Rewrite |
|---|---|---|
| `typeof-expression` | `typeof x === "string"` guard | Only `typeof x === "undefined"` / `!== "undefined"` on a typed parameter or local is supported. Test other nullish cases directly (`x == null`); primitive type guards stay refused. |
| `nullish-conflation` | A `null` or `undefined` literal written into a type that allows both (`return null` from `(): T | null | undefined`) | Give the result one nullish value (`T | null` or `T | undefined`). Reading both-nullish inputs with `?.`, `??` or `== null` is supported; only strict tests and nullish literals are refused. |
| `default-null-argument` | `null` passed where the parameter has a default | Omit the argument or pass `undefined` for the default; pass `null` only to a parameter without a default. |
| `null-check` | A null check the narrowing can't place (e.g. remembered in a variable `const ok = x !== undefined && …`) | Test `x` where it's used — `if (a === null) return …; if (b === null) return …` |
| `assignment-in-array-callback` | Assignment to an outer variable inside `every`/`some`/`map` callbacks | `const bad = !xs.every(x => …)`, a `for...of` loop, `forEach`, or `reduce` to carry the running value. |
| `throw-argument-call`, `throw-argument-write`, `throw-argument-coercion` | Call, write or object coercion inside `throw new ...` arguments | Compute the message first (`const m = f(xs)`), then `throw new Error(m)`. |
| `throw-error-class` | `throw new MyErr(...)` where the constructor runs unmodelled code | Built-in error (`new Error(m)`, `new RangeError(m)`), or primitive initialization of the fresh error instance. |
| `type-any`, `type-unknown` | `any`; `unknown` other than as a required parameter (a return, a field, `unknown[]`, an optional parameter) | Write the real type (or `narrowed` on an `effects` entry). |
| `unknown-read`, `unknown-test` | An `unknown` parameter read by anything but `typeof` / `instanceof` a built-in class / a `null`/`undefined` test (`v.length` after `typeof v === "string"`, `v === w`, `v instanceof MyClass`) | Give the parameter a concrete type when the function uses the value. Keep `unknown` for pure type guards. |
| `type-date` | `Date` param/field | Split at the boundary: pass the `string`/`number` the pure core needs; `.toISOString()` in a thin wrapper. |
| `module-level-mutable` | A module-level `let`/`var` | Declare it `const`, or pass the value as a parameter. |
| `enum-string-member`, `enum-object` | String `enum` member / Prisma enum import (`Type as ActivityType`); an `enum` object used as a value (`Object.values(E)`, `E[n]`) | String-literal union `type T = "a" \| "b"`, compare strings; numeric `enum` members (`E.A`) are supported. |
| `compile-error`, `missing-types` | Missing parameter/return type (implicit `any`) | Annotate everything a guarantee reaches — the manifest requires written types. |
| `index-non-array` | `?.[key]` optional indexing | `v !== undefined ? v[key] : fallback`. |
| `in` | `'k' in obj` on an interface | `obj.k !== undefined` (only when the field is set when defined). |
| `in-place-mutation` | `xs.push(…)` into a parameter / shared value | `const ys = [...xs]; ys.push(…); return ys`. |
| `no-lean-spelling` | A name that has no Lean identifier spelling | Rename to a Lean-safe ASCII name (letters, digits, `_`). |
| `record-literal` | `Record`/`Map` lookup into a module const map | Inline the literal, or `switch` returning per-case literals. |
| `type-named` | `NoInfer<T>`, `z.infer`, schema-derived types | Write the resolved type out by hand. |
| `type-named` | Class/library object param, method calls | Pass the plain fields in an interface; no methods outside `async` handles. |
| `rest-parameters`, `not-plain-field` | Rest params `...xs`, method members in interfaces | Array param; plain fields only. |
| `tuple-variadic`, `tuple-optional-element` | `[number, ...string[]]`, `[number, string?]` | Fixed required tuple elements only (`readonly [A, B]`); move a variable tail to a separate array or use an interface. |
| `tuple-dynamic-index`, `tuple-index-out-of-range` | `pair[i]`, `pair[5]` outside the arity | Literal in-range reads (`pair[0]`) or destructuring. |
| `tuple-mutation` | `pair[0] = x`, `pair.push(x)` | Build and return a new tuple; mutation is not modelled. |
| `tuple-identity`, `tuple-key` | `a === b` on tuples; tuple `Map`/`Set` keys | Compare fixed elements or key by a primitive; JavaScript uses object identity. |
| `tuple-method`, `tuple-optional-index` | `pair.map(...)`, `pair?.[0]` | Read fixed elements or destructure after narrowing the tuple itself. |
| `tuple-destructuring-rest`, `tuple-destructuring-default` | `const [...rest] = pair`, `const [a = x] = pair` | Destructure the fixed slots plainly; apply fallbacks afterwards. |
| `unknown-callee` | `JSON.*`, `Object`/`Reflect` reflection, `console.*`, `crypto`, `Math.random`, `Date.now` | No rewrite — keep them out of guaranteed functions; `console.log` can be an `assumes` entry in practice. |
| `math-member` | `Math.pow` and unmodelled `Math.*` | Inline literal arithmetic (`a * a * a`; `quota * 8 / 10` for `Math.ceil(q*0.8)`). |
| *(translates)* | `filter(...).includes().map()` over literal lists | The generated bridge proof goes STUCK — rewrite as `switch` on the inductive returning literals (proved in ~5 s vs timeout). |
| `type-named`, `outside-package` | Package calls (`prisma.*`, `zod.*`, `date-fns`, imported fns) | `assumes` for pure named imports (exact signature), `effects` for awaited calls; else unreachable. |
| `type-promise`, `type-named`, `unsupported-*` | `Promise.all`, `.then`, timers, generators, `for await` | Out of scope — keep orchestration outside guaranteed functions. |
| `effect-services` | `Layer`, `Context`/`provide*` wiring inside translated code, a service `effects` doesn't list | List the tag as `service:` and its methods as `method: <Tag>#<name>` under `effects`; keep `Layer`/`provide*` at the edge. |
| `effect-run` | `Effect.runSync`/`runPromise` inside translated code | Return the `Effect`; run it at the edge. |
| `effect-stream` | `Stream`/`Channel`/`acquireRelease`/`Scope` | Run the stream to a value at the edge and pass the value in. |
| `effect-concurrency`, `effect-state` | `retry`/`Schedule`/clock/`Fiber`, `Ref`/`FiberRef`/`Deferred` | Sequential `all`/`forEach` only; thread values through `map`/`flatMap`. |
| `effect-async` | `Effect.promise`/`tryPromise` around undeclared calls, compound callbacks, abort-signal thunks, concurrency, computed operation receiver/arguments, unstable deferred captures, or `tryPromise` without `catch` | List the operation under `effects` and use exactly `() => operation(args)` with pure arguments; use `tryPromise({ try, catch })` with a supported `TaggedError` mapping whose outer captures stay unchanged. Other promise constructors and interruption stay out of scope. |
| `effect-cause` | `Cause` inspection (`catchAllCause`, `sandbox`) | Handle typed failures with `catchTag`/`orElseSucceed`; defects stay defects. |
| `effect-observability` | `Logger`/`Tracer` customisation (`Effect.withLogger`, `Logger.make`, `tracer`, `track*`) | Keep the default logger — `log*`/`withSpan`/`annotate*` are no-ops. |
| `effect-version` | a project resolving `effect` outside 4.1.x, or an `effect` package that isn't the official 4.1.5 release | Pin `effect@4.1.5` in package.json — the model is written against that release, and the installed package is the comparison's oracle. |
| `effect-yield-option` | `yield* Option.some(x)` / `yield* result` | effect 4 removed it: `yield* Effect.fromOption(o)` or `Effect.fromNullishOr(x)`. |
| `effect-from-option`, `effect-option-type`, `effect-option-nullable`, `effect-option-member` | `fromOption` with `onNone`, `Option<never>`, `Option<T \| null>`, other `Option.*` | Write `Option.none<T>()`; keep nullable values out of `Option`; handle `NoSuchElementError` with `catchTag`/`mapError`. |
| `effect-result` | `Effect.fromResult`, `Result` values | Return the failing `Effect` instead. |
| `schema-decode-undeclared`, `schema-decode-schema`, `schema-decode-form` | A `Schema.decode*Effect` call `effects` doesn't list, on a non-`const` schema, or not applied where it's written | Add `decode: file.ts::S` (or `encode:`) for a module-level `const S`; write `Schema.decodeUnknownEffect(S)(input)`. |
| `schema-decode-sync`, `schema-decode-variant`, `schema-decode-legacy` | `decodeUnknownSync`, `*Exit`/`*Option`/`*Result`/`*Promise`, effect 3 `decode`/`parse` names | Use `Schema.decodeUnknownEffect`/`encodeEffect`. |
| `schema-decode-input-type` | One `decode:` entry decoded from two input types | Use one input type per entry, or a second entry. |
| `effect-member` | any other `Effect.*` member | Outside phase 1 — restructure around the supported members above. |
| `ambiguous-overload` | a call the compiler resolves to an overloaded function's implementation signature | Call one of the declared overloads; the implementation signature isn't callable. |
| `purry-dispatch` | a `purry`/`purryN` dispatcher that isn't a single `return purry(impl, args)` or `return purryN(impl, arguments.length, …)`, or declared overloads that aren't one data-first + at most one data-last | Keep the dispatcher a thin `return purryN(impl, arguments.length, …)` over its own parameters and declare the two overload shapes. |
| `lazy-dispatch` | a `lazy`-family helper call (`withLazyImplementation`, `lazy`, `makeStoppable`, `purryOn`) | Dispatch with `purryN` or `purryWithLazyN` instead — other lazy `pipe` fusion has no model. |

## Picking worthwhile functions

- Look for a decision a wrong answer breaks: authorization/permission
  predicates, quota/percent arithmetic, parsing/validation, comparators and
  ordering, response mapping (`favorited`, `following`).
- Extract the pure core of async/Prisma handlers: a function taking plain
  values (`string`, `number`, interfaces, unions) and returning a decision;
  leave I/O in a thin wrapper. `mapArticle` over string fields + a mapper that
  calls `.toISOString()` at the edge is the pattern.
- Prefer functions whose doc comment already promises something — the promise
  is the theorem.
- `scan --json` reports every exported function with its refusal `reason`,
  `hint` and stable `code` (`summary.by_code` ranks the blockers). Copy `code`
  into `proofci/gaps.jsonl` entries.

- Exact decimals (`bignumber.js`, medusa `MathBN` wrappers): `new BigNumber`,
  `plus`/`minus`/`times`/`div`, comparisons and `isZero`/`isNegative`,
  `decimalPlaces`/`toFixed`/`toNumber` with any `BigNumber.ROUND_*` constant —
  `Js.Dec`, arbitrary-precision decimals. `div` is bignumber.js's
  `DECIMAL_PLACES` 20 / `ROUND_HALF_UP` quotient. `BigNumber.config`/
  `clone` with config, non-default precision/rounding, `pow` on non-integers,
  `sqrt`, `toFormat` and the rest are refused (`bignumber-config`,
  `bignumber-pow`, `bignumber-method`); only `bignumber.js@11.1.5` is bridged
  (`bignumber-version`).
