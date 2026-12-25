# Supporting `effect` (the Effect library) in the TypeScript check

The owner: "yes i think we should support effect since its popular now with agents".

This note sizes an Effect subset ProofCI could accept, measured against a real
consumer, and maps each construct of the subset onto the model `async` code
already uses (`ProofciAsync.lean` / `CoreAsync.lean` / `typescript/translate.mjs`).
It changes no code; it is the design an implementation PR would follow.

Measured tree: `pingdotgg/t3code` @ `700a4644` (Effect **4.1.5**, pinned via the
pnpm catalog). Scope: `apps/server`, all of `packages/*`, `apps/web` — 3,486
non-test `.ts/.tsx` files outside `.repos/` (the vendored Effect copies),
measured by `docs/research/effect-survey.mjs` on the TypeScript compiler AST,
not grep. Everything the survey reports is syntactic; "Effect-returning" below
means a return type mentioning `Effect`, or a body that builds an Effect value.

## 1. What t3code uses

1,619 of 3,486 files import from `effect`/`effect/*`. 14,968 exported
functions/consts were classified:

| | count |
|---|---|
| exported functions returning an Effect | 1,285 |
| exported functions not returning an Effect | 13,683 |
| Effect-returning exports using **only** the core subset below | **508 (40%)** |

(The 1,285 counts free functions and `export const f = Effect.fn(...)(...)`;
methods of exported `Context.Service` classes are not counted, so the true
number of Effect entry points is larger.)

Breaking the 508 down by which phase of the plan below covers it (a function
"needs services" when it yields a service tag or calls `Effect.service`/
`provide*`; "needs promises" when it calls `tryPromise`/`promise`):

| covered after… | exports | share of 1,285 |
|---|---|---|
| phase 1 (`R = never`, no `tryPromise`) | 289 | 22% |
| + phase 2 (services) | 484 | 38% |
| + phase 3 (`tryPromise`/`promise`) | 508 | 40% |

("Needs services" counts `yield* ServiceTag` — bare like `ServerConfig` and
qualified like `Mac.Mac`/`FileSystem.FileSystem` — plus `Effect.service`/
`provide*` calls. Services are the common case: the phase-1-only share drops
from 35% to 22% once qualified tag yields are counted.)

`Effect.fn("n")(gen, combinator…)` — the v4 idiom where combinators ride as
extra arguments to the curried call — appears **458** times (mostly a trailing
`Effect.provide(layer)`); it is the same parse as `.pipe` applied after `fn`,
so it is in phase 1's surface.

Construct frequency (call sites):

| construct | uses | notes |
|---|---|---|
| `yield*` inside `Effect.gen` | 19,675 | in 2,106 `Effect.gen` bodies; `.pipe(...)` chains add 10,969 |
| `Effect.fn` / `Effect.fnUntraced` | 3,906 / 841 | the dominant way functions are declared |
| `Schema.*` (Struct/Union/optional/Literal/…) | ~35,000 total | `Schema.Struct` alone 7,393; Schema is the data layer |
| `Effect.mapError` / `map` / `flatMap` / `andThen` | 2,126 / 1,634 / 1,466 / 764 | `pipe` composition |
| `Effect.succeed` / `fail` / `sync` | 1,438 / 821 / 653 | |
| `Schema.TaggedError` (class extends) | 1,057 | the typed-error convention |
| `Effect.orElseSucceed` / `orElse*` | ~922 | |
| `Ref.*` (`make`/`get`/`set`/`update`/`modify`) | ~2,146 | in-service state — out |
| `Effect.provideService` / `service` / `provide*` | ~960 | service access (the `R` channel) |
| `Context.Service` | 322 | v4 idiom; `Context.Tag` essentially unused (0), `Effect.Service` 0 |
| `Effect.catch*` (`catch`/`catchTag(s)`/`catchIf`/`catchCause*`) | ~1,202 | `catchCause` alone 252 — needs `Cause` |
| `Effect.all` / `forEach` | 332 / 545 | mostly sequential aggregation |
| `Effect.try` / `tryPromise` / `promise` | 104 / 182 / 111 | |
| `Stream.*` | ~1,085 | out |
| `Scope`/`acquireRelease`/`ensuring`/`scoped`/`addFinalizer` | ~420 | out |
| `Schedule`/`retry`/`repeat` | ~140 | out |
| fibers (`fork*`/`race`/`Fiber.*`/`uninterruptible`/`timeout`) | ~700 | out |
| `Deferred`/`Queue`/`Semaphore`/`PubSub`/`SubscriptionRef` | ~1,450 | out |
| `Layer.*` | ~1,440 | wiring — stays outside the verified function |
| `Option.*` (`isSome`/`none`/`some`/`getOr*`) | ~1,900 | yieldable adapter + pure ops |
| `Result`/`Either`/`Match`/`Data.*` | ~350 / 0 / 2 / 9 | v4 renamed Either→Result; Match and Data.TaggedError are rare |
| `Effect.orDie`/`die`/`dieMessage` | ~80 | defects — trivial to model |
| `Effect.log*`/`annotate*`/`withSpan` | ~1,100 | tracing/logging — can be unmodelled |
| `Schema.decode*`/`encode*` | ~900 | boundary validation |
| `Effect.runPromise`/`runFork`/`runSync`/`exit`/`scoped` | ~120 | at the app edge, not inside translated code |

**Parameter and return types.** `typeof X.Type`/`X.Encoded` shows up ~2,650
times in the corpus, mostly in Schema-class and type-alias declarations.
Resolving the parameter/return annotations of every exported function
(including `Effect.fn`/`fnUntraced` generator bodies) through the TypeScript
checker (`docs/research/schema-types-survey.mjs`, effect 4.1.5's own `dist`
types symlinked as `node_modules/effect`): of 17,415 annotation sites, 399
resolve to a Schema-derived type (a class extending `Schema.*`, an alias of
`typeof X.Type`/`Schema.*`, or a `Schema.brand` alias). Of those: **~90% land
on structural shapes** — 226 readonly records with optional fields, 102 unions
of records/tagged classes (the `ServerAuthError = A | B` style), 31 literal
unions; **~10% don't** — 12 `Schema.Class`/`TaggedError` instances (model as
record + tag), 10 `Schema.Schema<A,I,R>`/callable types, 8 primitive aliases,
5 brand intersections, 5 unresolved generics. So Schema-derived data lands on
shapes the translator already handles — records, literal unions, optional
fields — and translating Schema-*typed values* needs none of phase 5; only
`decode`/`encode`/`is` *calls* depend on it. Brands (`Schema.brand`) are the
notable non-structural case: a branded `string` is an intersection (or a bare
primitive once resolved), either a newtype in the Lean view or refused.

## 2. The smallest subset that fits the existing model

`Effect.Effect<A, E, R>` is already the shape `Eff W α` has: a sequential
computation that can end in a value `A`, a typed failure `E`, or a defect, and
that asks the outside world (`R`, services) questions. The async model's
**oracle + history** covers `R` exactly: a `Context.Service` method is a
`method:` effect entry, the service tag is the handle's owner type.

### Syntax surface

| Effect | Lean view | guarantee reads as |
|---|---|---|
| `Effect.gen(function*(){…})` body | the body is `do` notation over `Eff W`; `yield* e` is `← e` (`Std.bind`) | `f args o hist = ok (.succeeded a, hist')` or `Js.Eff.Spec` |
| `Effect.fn("n")(function* …)` / `fnUntraced` | a plain function returning `Eff W`; the name/span is erased | same |
| `yield* serviceTag` (`yield* ServerConfig`) | `call .services .serverConfig` — one world op returning the service handle/record | the service asked is an event in `hist'` |
| `x.pipe(f, g)`, `pipe(x, f, g)` | parsed sugar: `g(f(x))`; `.pipe` on a value is the same | no semantic content |
| `Effect.succeed(v)` | `pure v` | |
| `Effect.fail(e)` / `yield* new TaggedError(…)` | a *typed failure* outcome (see below) | `failed` with tag + fields |
| `Effect.sync` / `try{…,catch}` | lift of a `Result`; `try`'s `catch` maps the thrown value | |
| `Effect.tryPromise` / `promise` | an `effects` entry: one oracle call; rejection → `catch` maps to a typed failure | identical to an `await`ed outside call today |
| `map`/`flatMap`/`andThen`/`tap`/`tapError`/`as`/`zip*` | `bind`/`map` compositions | |
| `catch`/`catchTag`/`catchTags`/`catchIf`/`orElse`/`orElseSucceed`/`orElseFail`/`mapError` | `tryCatch` on the typed channel with a `_tag`/predicate match | recovery is in the proof |
| `all` (tuple/array) / `forEach` | sequential `bind` chain / `Eff.loop` | `hist'` has every call in order |
| `suspend` | thunk — forced at `bind` time | |
| `orDie`/`die`/`dieMessage`/`filterOrDie` | defect ⇒ `Result.fail` (leaves the model) | defects stay "not covered" |
| `log*`/`annotate*`/`withSpan` | erased | trusted: tracing never changes the result |
| `service`/`provideService` inside a translated function | a lookup on the environment argument; `provide*` at module edge is refused | |
| `Option` values; `Effect.fromNullishOr`/`fromOption` | Lean `Option T`; `fromNullishOr`/`fromOption` fail with the package's `NoSuchElementError` (a typed failure, `_tag` only). In effect 4.1.5 `yield* option` is a **type error** and a defect at run time (`Fiber.runLoop: Not a valid effect`), not a `NoSuchElementError`, so it is refused | the failure is matched by `_tag` |

### The typed error channel

`Js.Settled α` is `fulfilled a | rejected e` where `rejected` is an `Error`-like
exception. Effect splits outcomes differently: `Exit<A,E>` is `succeed | fail e
| die defect`. The honest mapping adds one case rather than reusing `rejected`:

```lean
inductive Settled (α : Type) (ε : Type) where
  | fulfilled (a : α)
  | failed    (e : ε)      -- Effect.fail / a yielded TaggedError
  | rejected  (d : Exn)    -- defect: die, a thrown JS error, interruption
```

`failed` is an outcome a guarantee can name (`r = .failed ⟨"MediaFileStatError", …⟩`);
`rejected`/defect stays rare and mostly unprovable-by-design, matching today's
"leaving the model". `tryCatch` on `failed` becomes the body of
`catch*`/`orElse*`. `Schema.TaggedError` classes become one inductive per error
hierarchy, discriminated on `_tag` (verified: `Schema.TaggedError` in
effect@4.1.5 builds a class whose instances are yieldable and carry `_tag` +
schema fields — `packages/effect` `Schema.d.ts`; t3code uses it 1,057×).

### Services = the `effects:` policy

A `Context.Service` class (`ServerConfig.ServerConfig`, `Digest.Digest`,
`ServerSecretStore.ServerSecretStore` — 322 in the tree) is declared to ProofCI
the way an outside call is today:

```yaml
effects:
  - id: serverConfig
    service: src/config.ts::ServerConfig      # a Context.Service tag
  - id: secretsCreate
    method: ServerSecretStore#create
    signature: "(name: string, value: Uint8Array): Effect<void, SecretStoreError>"
    kind: write
```

`yield* ServerConfig` asks the oracle for the service record;
`service.method(args)` inside `gen` is a `method` op whose `Res` is the
Effect's success type and whose rejection is the declared `E`. `Layer.*`,
`ManagedRuntime`, `run*` stay at the application edge: they are *provided*, not
translated — the world an `Eff` proof quantifies over is exactly "every way the
layers could be built". That is the same story `effects:` already tells, and the
policy stays protected: a PR can't add a service or weaken a signature itself.

### Guarantees about service calls

The owner's reason for wanting Effect is here: properties of *what a handler
does through its services*, proved without modelling the services. `Eff`'s
`hist : W.Hist` already records every oracle call with its arguments, so a
service guarantee is a predicate on `hist'` — on *which* ops appear, in which
order, with which arguments:

- **Ordering** — "`secretsCreate` is only called after the proof verified":
  in `checkRequestDpopProof`'s `consume`, `digest.digest` precedes
  `secretStore.create`, and `consume` itself is only reachable when
  `verifyDpopProof` returned `ok`:
  `∀ i j, hist'[i] = call digest.digest … ∧ hist'[j] = call secretStore.create … → i < j`,
  and `hist'` contains a `create` only on paths where verification succeeded
  (a `failed` outcome ⇒ no `create` in `hist'`).
- **Argument binding / tenant isolation** — "every store call is made with the
  caller's `userId`": `∀ e ∈ hist', e.op = call store.* … → e.args.userId =
  req.userId`. Applies to any handler threading `userId` through its service
  calls (t3code's auth/session handlers, e.g. `CliTokenManager.persist`).
- **Absent calls** — "an unauthenticated request makes no write calls":
  `¬authenticated req → ∀ e ∈ hist', policy.kind(e.op) ≠ .write`. This one
  needs the policy to declare a `kind:` per `method:` entry (`read`/`write`),
  as today's `effects:` entries optionally do — without it, "no writes" is
  unstateable.

Two things keep these honest. First, `hist'` only records *declared* ops: a
service method the policy doesn't list is invisible to the guarantee, so the
completeness check lives in the policy review (a PR adding a `method:` entry
is itself a policy change). Second, "called only after X" composes with the
sequencing assumption (3 above): other fibers' calls are not in this `hist'`,
so the predicate is about *this function's* calls — which is what a reviewer
of the function wants.

### Running it under Node (the comparison)

Today: scripted stand-ins answer the oracle, the model must end as Node did and
the history must be the calls the stand-ins saw. For Effect the harness is one
adapter: run the program with `Effect.runPromiseExit` (or `runSyncExit` when no
`tryPromise` is involved — both exist in 4.1.5), providing each declared service
by `Layer.succeed(Tag, stub)` where the stub records the op and returns the
scripted answer. Node's `Exit.succeed value` ↔ the model's `.fulfilled`;
`Exit.fail err` ↔ `.failed` compared on `_tag` + fields; `Exit.die` is "left the
model". The trace check is unchanged.

### The bridge theorem

`Effect.gen` desugars to a `bind` chain; `CoreAsync.AStmt` already has
`await`/`tryCatch`/`throw`. Adding `failTagged` (a `throw` carrying a data
value) and `catchTag` (a `tryCatch` whose handler runs only on a matching
`_tag`) is a small, additive `AStmt` change, and the `ASim.lean` proof rules
transfer almost verbatim (`bind_call`, `try_bind_call`, `call_hist` already
split on the oracle's answer). Loops inside `gen` bodies inherit the same
limits loops have in `async` today (no bridge yet ⇒ "tested, not proved").

**What becomes trusted** (the honest list a reviewer signs off on):

1. `yield*`/`gen`/`fn` semantics = the `bind` chain Effect's adapter performs
   (verified in `effect@4.1.5` `internal/core`/`tracer` — `gen` is an adapter
   over `flatMap`; `fn` adds a span we erase).
2. Yieldables: an `Effect`, an `Option`/`Result`/`Either`, or a `TaggedError`
   instance may be yielded; the last fails. Anything else is refused.
3. Interleaving: other fibers *can* run between two `yield*`s of one fiber —
   that is fine for this model, not because nothing runs between them, but
   because translated code cannot observe it. The refusals (`Ref`, module
   state, `Deferred`/`Queue`) make every shared-mutable read go through a
   service — an oracle call. So between two `yield*`s the world may change,
   which is exactly what the oracle models: the next service call may be
   answered differently, and the proof quantifies over *every* oracle.
   Sequentiality assumed is only that the fiber's own `gen` steps run in
   program order (as `async`'s `await` does today).
4. `catchTag`/`catchIf` dispatch on `_tag`/predicate as declared; `_tag` strings
   are stable identifiers (they're the second argument to `Schema.TaggedError`).
5. Erased `log*`/`annotate*`/`withSpan` don't change the result (they can't —
   they're `tap` on the trace context).
6. Services: the declared `signature`/`narrowed` is what the real layer answers;
   the tag's identity is nominal (the `Context.Tag` key).
7. Interruption: a guarantee holds only for runs that complete uninterrupted —
   `runPromiseExit` can return a `die`/`interrupt` `Exit` our model can't
   produce, which is safe: it just means that run isn't covered.

### Refused, and the hint an agent gets

| refused construct | reason → `How to fix:` hint |
|---|---|
| `Stream.*`, `Effect.acquireRelease`, `ensuring`, `scoped`, `addFinalizer` | "Effect streams and scoped resources aren't supported" → run the stream to a value (`Stream.runCollect`) in an `effects` entry, or keep the resource inside one service call |
| `Ref`/`Deferred`/`Queue`/`Semaphore`/`PubSub`/`SubscriptionRef`/`Atom` | "Effect concurrency/state primitives aren't supported" → keep the state inside a service behind a listed `method` effect, so the oracle owns it |
| `fork`/`race`/`timeout`/`sleep`/`retry`/`repeat`/`Schedule`/`uninterruptible` | "concurrent and timed effects aren't supported" → move the retry/timeout into the service implementation |
| `Cause`, `catchCause`, `catchDefect`, `Effect.exit` | "defect inspection isn't modelled" → recover by tag (`catchTag`) and treat defects as fatal |
| `Layer.*` inside a translated function | "layers are wiring, not program logic" → declare the service in `effects:` and `yield*` the tag |
| `Effect.runPromise`/`runFork`/`runSync`/`runMain` inside one | "running an effect inside a translated function isn't supported" → return the `Effect`; run it at the edge |
| module-mutable state read after a `yield*` (e.g. t3code's `lastPendingSweepByDirectory` in `issueAttachmentUploadUrl`) | the existing hazard rule — same refusal as after `await`, hint: move the bookkeeping into a service |
| `Match.*`, `Data.*`, `Context.Tag`, `Effect.Service` | rare in the corpus; `Context.Tag`/`Effect.Service` can be added as aliases later |

## 3. Real functions the subset covers

All from t3code @ `700a4644`; the guarantees are the draft contract a reviewer
would care about, in the `Js.Eff.Spec`/`ok (.failed …)` vocabulary.

1. **`statMediaFile`** (`apps/server/src/assets/MediaFile.ts`) —
   `Effect.fn` wrapping one `Effect.tryPromise` whose `catch` builds a
   `MediaFileStatError`. The unmodified upstream wrapper is refused: its
   `file.handle` chain is not a stable capture. The example here is therefore
   adapted to take the `FileHandle` itself as a parameter, peeling the handle
   off before the effect is constructed.
   The success case matters too: the value is the stat the file handle answered.

   ```lean
   theorem statMediaFile_result :
     ∀ (o : Proofci.Effects.world.Oracle) (hist : Proofci.Effects.world.Hist),
       Js.Eff.Spec (statMediaFile filePath handle o hist) o hist
         (fun r _ => match r with
           | .fulfilled st => st = fileStatOf handle      -- the stat the handle answered
           | .failed e     => e._tag = "MediaFileStatError" ∧ e.path = filePath
           | _             => True)                       -- defect: not covered
   ```

   *"A failure is always the tagged stat error for this path — never a bare
   exception leaking to the caller — and success is the handle's own stat."*
   The spec quantifies over every oracle, so an oracle may answer the `stat`
   call with success: the `.fulfilled` clause then *must* hold, which is what
   rules out vacuity. Degenerate check: an always-fail function fails the
   fulfilled case (the oracle can answer a stat), a constant stat fails
   `st = fileStatOf handle`, an identity/passthrough fails the failure clause —
   only the real tryPromise passes.

2. **`checkRequestDpopProof`** (`apps/server/src/auth/dpop.ts`) — `Effect.fn`
   gen: yields `DateTime.now`, `ServerSecretStore`, `Digest` services; every
   early `return yield*` is a `ServerAuthInvalidCredentialError`; on success it
   returns `{thumbprint, consume}` where `consume` is itself an `Effect.gen`.

   ```lean
   theorem checkDpop_never_authenticates_without_proof :
     ∀ (o hist), Js.Eff.Spec (checkRequestDpopProof ⟨req, none, _, _⟩ o hist) o hist
       (fun r _ => match r with
         | .fulfilled v => proofHeaderPresent req
         | .failed e => e._tag = "ServerAuthInvalidCredentialError"
         | _ => True)
   ```

   *"With no DPoP proof the function can never return success; and its only
   failure mode is the credential error."* A second guarantee: on success, the
   `consume` effect's history records `digest.digest` before
   `secretStore.create` — "the replay key is computed, then the jti is
   recorded exactly once" (see *Guarantees about service calls*). Degenerate
   check: identity/constant-fail fails the fulfilled clause when the oracle
   supplies a service record and `proofHeaderPresent req` is fixable by input;
   always-succeed fails whenever no proof header exists.

3. **`PayloadSigner`** (`apps/server/src/auth/PayloadSigner.ts`) — `fromSecret`
   yields `Mac.Mac` and `Mac.key` and returns a `PayloadSigner` record; its
   `verify` answers `succeed false` when the signature doesn't decode, so a
   malformed signature is data, not an error.

   ```lean
   theorem verify_malformed_signature_is_false_not_error :
     ∀ (o : Proofci.Effects.world.Oracle) (hist : Proofci.Effects.world.Hist)
       (hbad : Base64Url.decode signature = .failure),
       (verify payload signature) o hist = ok (.fulfilled false, hist)
   ```

   *"An unparseable signature is `false`, never a rejection the caller has to
   catch — and it makes no service calls at all."* (No oracle call is needed
   on that path, so `hist` comes back unchanged.) Degenerate check:
   `verify := λ _ _ => succeed true` fails the result; `always fail` fails
   `.fulfilled`; the identity/passthrough fails `false`. The record-of-functions
   return from `fromSecret` needs service handles — phase 2; the subset covers
   the `verify` path itself.

4. **`managedPolicyPath` + `decodeDocument`** (`packages/shared/src/managedPolicyFile.ts`)
   — pure path selection + `Schema.decodeUnknownExit` with `onExcessProperty:
   "error"`. The decode is the boundary the proof talks about, and it needs
   two directions to say anything:

   ```lean
   theorem decodePolicy_rejects_excess_keys :
     ∀ raw, (∃ k, k ∈ rawKeys raw ∧ k ∉ schemaKeys PolicyDocument) →
       decodeDocumentJsonExit raw = ok (.failed _, hist)

   theorem decodePolicy_accepts_only_schema_keys :
     ∀ raw d, decodeDocumentJsonExit raw = ok (.fulfilled d, hist) →
       ∀ k ∈ d.keys, k ∈ schemaKeys PolicyDocument
   ```

   *"A document carrying a key outside the schema always fails to decode, and
   every accepted document has only schema keys."* The first fails for an
   always-succeed decoder; the second for an identity decoder that passes
   unknown keys through; together they fail for `λ _ => fail` and
   `λ _ => succeed default` too. (Schema decode enters as a `try`-like op or a
   trusted builtin — see phase plan.)

5. **`issueAttachmentUploadUrl`** (`apps/server/src/assets/AttachmentUpload.ts`)
   — **refused, deliberately**: it reads and writes the module-level
   `lastPendingSweepByDirectory` map after `yield*`s. Same hazard rule as
   `await`; the fix-it hint tells the agent to move the sweep bookkeeping into
   the `ServerConfig`/`AttachmentStore` service so the oracle owns it. Worth
   keeping in the doc because it's exactly the kind of function an agent
   writes: mostly clean Effect code with one shared-state escape hatch.
   Degenerate check (why the refusal is a feature): a rewrite that dropped the
   map entirely would pass syntax coverage but change behaviour — the hazard
   refusal is what makes an agent move the state into a service instead of
   deleting it.

## 4. Phases

| phase | scope | rough effort |
|---|---|---|
| 1. Syntax surface | `gen`/`yield*`/`fn`/`fnUntraced`/`pipe` (incl. `fn`'s curried combinator args, unused in t3code but one parse rule), `succeed`/`fail`/`sync`/`try`, `map`/`flatMap`/`andThen`/`tap`/`as`/`zip*`, `TaggedError` declarations, `catch*`/`orElse*`/`mapError`, `all`/`forEach` (sequential), `orDie`/`die`; `R = never` (no services). New `Settled.failed` case in `ProofciAsync.lean`. | ~1.5 wk |
| 2. Services | `Context.Service`/`Context.Tag` policy entries (`service:`/`method:`), `yield* Tag`, `service`/`provideService`; service records as handles. | ~1 wk |
| 3. Async inside Effect | `tryPromise`/`promise`/`try` mapped onto the existing oracle+`narrowed`; Node comparison via `runPromiseExit` + `Layer.succeed` stubs; `asynccheck`-style trace tests + mutants. | ~1 wk |
| 4. Bridge | `AStmt` `failTagged`/`catchTag`, `ASim` rules for the gen-desugared bind chain; loops keep the `async` status quo. | Complete for the covered chain shapes; see current evidence below. |
| 5. Boundary | `Effect.fromNullishOr`/`fromOption`, `Option` values, and `Schema.decode[Unknown]Effect`/`encode[Unknown]Effect` as declared `decode:`/`encode:` effects entries. `Result` values and `yield*` on `Option`/`Result` stay refused. | Done (Batch 6B), `tested`; see below. |

**Out of scope** (and refused with hints): `Stream`, `Scope`/`acquireRelease`/
finalizers, `Ref`/`Deferred`/`Queue`/`Semaphore`/`PubSub`/`SubscriptionRef`/`Atom`,
`Fiber`/`fork`/`race`/`timeout`/`sleep`, `Schedule`/`retry`/`repeat`, `Cause`/
`catchCause`/`Exit` inspection, `Layer` internals, `run*` inside translated
code, interruption semantics.

### Formal bridge progress (Batch 5A)

The pinned Lean image now proves the generated bridges for `succeed`/`map`,
`flatMap`/`map`, and `flatMap` → `catchTag` recovery → `map`. It also proves
the parameterised boolean case where `LoadError` is recovered and
`OtherError` propagates. Each successful theorem reports only
`[propext, Classical.choice, Quot.sound]`. Deterministic generated-view
mutations that return the wrong recovery value or match the wrong error tag
are rejected by the bridge proof.

A branch on a computed condition (a comparison or a call) around a typed
failure did not fit at first. The `conditional` fixture was killed for memory
in a container capped at 7.75 GiB. The example's `resolveProjectId` and
`resolveThreadId` ran past the 120-second bridge limit in CI. The generator
refused them ("a branch in an Effect pipeline has no bridge yet").

### Formal bridge progress (Batch 6A)

Branching Effect pipelines now prove. Each case takes seconds of CPU in the
pinned image, measured with `lake env lean` on the generated file, on a VM
shared with other runs. Each reports only `[propext, Classical.choice, Quot.sound]`:

| case | before | now (CPU) |
| --- | --- | --- |
| fixture `conditional` (`n > 0 ? fail : succeed`, `catchTag`, `map`) | > 240 s / OOM | 4.1 s |
| fixture `narrowed` (ternary narrowing across unions, `&&` test) | — | 8.9 s |
| `threadAccess.ts::resolveProjectId` | > 200 s / OOM | 3.2 s |
| `threadAccess.ts::resolveThreadId` | > 200 s / OOM | 1.9 s |
| fixtures `simple`, `flat`, `caught`, `uncaught` (regression check) | proved | 1.2–2.9 s |

The causes were in `Spike/ASim.lean`'s `astep`, and the last one in `abridge.mjs`, not in the size of the terms:

- **The `.ite` step stated the view's condition up front** (`n.val > 0`). The
  comparison rules state it as `n.val > (lit 0).val`, so every `simc` rule tried
  to unify `?b.val =?= 0` and failed slowly: about 10 s per rule, and four goals
  re-tried the step. The step now reads Core's test with its proposition left
  open and closes it from the view's branch hypothesis (`exact`, `simp [hcnd]`,
  then `simpa using hcnd`, which matters for a negated test: `¬¬(n > 0)`). When
  none of these closes it, the older rules, which state the condition up front,
  are still tried. A mutated view that reached them ran out of memory instead
  of failing.
- **`split` can't find the discriminant of a `match` on a field** that is
  applied to the oracle and history (`match context.caller with …`).
  `a_match_cases` cases on the discriminant instead.
- **A `return` whose outcome was still open ran `sim` on an unknown type.** The
  bare `AW.ret_top` alternative was tried before anything fixed `r` for an
  `Effect.succeed` branch. Its `sim` then searched for a value of a type it
  didn't know until memory ran out, which was the OOM. The `Effect.succeed`
  rule (`Js.Eff.pure_run`) now comes first, and a branch that ends in
  `Effect.succeed` fixes the outcome as soon as it is entered (`a_pure`).
- **A failure with no enclosing `catchTag`** had no step at all. It now ends
  the function through `AW.effFail_top`.
- **Core sets a variable from a ternary the view only reaches by branching**
  (`inherited ? parentMode : requested`). `sim` had to find the value of an
  `if` it couldn't decide. The view is now split first (only when Core's
  statement is `set _ (.cond …)`), and a test the view already split on is closed
  from its case hypothesis up to `simp` (`a_case`). Each pair of enums that share
  a string gets a cast rule (`E1_as_E2`), so `requested`, narrowed to the
  result's union, reads at the result type.
- **A module whose world holds a service method** (the example's
  `consumeProofJti` calls `ReplayStore#seen`) stopped every async bridge in it.
  The method's arguments include the service handle, which has no encoding, so
  `ArgOK`'s `rep` of it didn't elaborate. An operation the function doesn't
  call, whose arguments hold a handle, now relates to nothing, as its answers
  already did (`resRep`).

Mutated typed views fail the bridge while Core, lowered again from the
unchanged source, stays the same. The mutations are: `conditional` with `5`
changed to `6` in one branch, or its test negated (branches swapped);
`resolveProjectId` returning `caller.id` for `caller.projectId`, or with its
inner arms swapped. The guarantee mutator's `catchTag-wrong-tag` and
`drop-flatMap` mutants still fail. All of it is in `tests/test_effect_bridges.py`.

`delegatedTaskModes.ts::resolveInteractionMode` is still refused, now for a
narrower reason: "an Effect pipeline that calls a function of the package has no
bridge yet". Its test `interactionModeRank(resolved) > interactionModeRank(parentMode)`
is a plain `.call` in Core. The sync bridge writes a `_sim` theorem for each
function it proves, but the async bridge doesn't include one for callees.
Without it the proof stops at the test with goals open (about 34 s CPU, measured
before the guard). The narrowing ternary before it proves (the `narrowed`
fixture). Bringing the callee's sync theorem into the async file is the next step.

In the end-to-end scenarios (`ts-effect*`, run in the image with `--jobs 1`),
`resolveProjectId` and `resolveThreadId` now report `proved` (4.9–8.3 s each,
including the run's overhead). The bridge stage takes 13–16 s per scenario.
No expectation changed, since the scenarios check only guarantee statuses.

The async example's `canViewLink` still doesn't prove, as before. Under main's
tactics and under these, the same generated file is killed for memory at about
4.45 GB RSS: after 51 s CPU on main, after 79 s here, since the added
alternatives are tried before it gives up. Whether a scenario reports "ran out
of memory" or "did not finish in 120 seconds" depends on which limit it hits
first on a loaded VM. Its status, `tested`, is the same either way.

### Boundary progress (Batch 6B)

**What effect 4.1.5 actually does** (measured against the pinned package, not the
v3 docs):

- `yield* option`/`yield* result` inside `Effect.gen` is a TypeScript error
  (`Type 'Option<number>' is not assignable to type 'Effect<any, any, any>'`). Run
  anyway, the fiber dies with `Fiber.runLoop: Not a valid effect`. There is nothing
  to model, so it is refused with a hint (`effect-yield-option`).
- The explicit lifts are `Effect.fromOption(o)` (fails with `NoSuchElementError`,
  message `Effect.fromOption: Option.none`), `Effect.fromNullishOr(x)` (same error,
  no message) and `Effect.fromResult(r)`.
- Schema's effectful decoders are `decodeUnknownEffect`/`decodeEffect`/
  `encodeEffect`/`encodeUnknownEffect`, which fail with `SchemaError`. `decode`/
  `decodeUnknown` are the effect 3 names. `*Sync`/`*Exit`/`*Option`/`*Result`/
  `*Promise` variants also exist.

**Unlock count.** examples/ts-effect has no `Option`, `Result` or Schema decode
calls (4 files, 8 exports, 6 of them Effect). The local corpus has two `effect`
users, both on effect 3 (`^3.21.2`/`^3`): one `Schema.decodeUnknown` (v3 API, in a
private class method), one `Option.isSome` and one `Either.isLeft`. Neither can be
checked against the pinned 4.1.5 runtime (`effect-version`), so **0 functions are
unlocked locally, before and after**. In t3code (§1) these are call-site counts,
not functions: `Option.*` ~1,900 (mostly pure combinators), `Result` ~350,
`Schema.decode*`/`encode*` ~900. In effect 4 the literal "`yield*` an `Option`"
item unlocks nothing, so the batch put `fromOption`/`fromNullishOr` + `Option`
values and declared Schema decoding first, and left `Result` for later.

**Decision: Schema calls are declared `effects` entries, not trusted builtins.** A
`decode: src/body.ts::Body` entry (kind `read`, no signature) makes every
`Schema.decode[Unknown]Effect(Body)(input)` one oracle step,
`callSettled .decodeBody input >>= Js.Eff.settle`. The world answers it with the
decoded value, a `SchemaError` or a defect. Trust implications:

- *Sound by over-approximation.* The schema's validation logic is not modelled, so
  a guarantee quantifies over every answer the decoder might give. It can never
  depend on what the schema accepts. The cost is precision: "this decode can't fail
  for a well-formed body" is not provable.
- *A builtin would be the opposite trade.* Modelling the schema as a builtin would
  make decode results precise, but it would add an unchecked Lean model of Schema's
  interpreter to the trusted base for every struct/union/refinement/transform. That
  is a large trusted model with no bridge. An entry adds nothing to the trusted
  base beyond "the decoder returns a value of the schema's `Type`, a `SchemaError`,
  or a defect".
- *The Node comparison stubs the decoder from the same world.* The transpiled
  module's `Schema.<op>(S)` calls are routed through a hook, and the real schema
  never runs. So the comparison checks the translation of everything around the
  decode, not the schema.
- *Policy.* Which schema constant an entry names is part of the policy a pull
  request can't change for itself. One entry has one input type. Schemas with
  services (`R`) and decode options are not modelled. The options argument is
  ignored by the stub.

The builtin failures `NoSuchElementError` and `SchemaError` are Lean structures
`Proofci.Package.effect.<Tag>` with only `_tag`. Their `message`/`issue` fields are
not modelled.

**Evidence.** The image test `tests/test_effect_boundary.py` runs 15 Node cases
against the generated Lean. The cases cover decode fulfilled/`SchemaError`/defect,
encode, `fromNullishOr` and `fromOption` on present and absent values, a
`NoSuchElementError` that propagates, and `Option` results. All 15 agree, and a
planted literal change is reported as a difference. The scenarios
`ts-effect-require-thread-id` and its seeded-defect twin run
`Effect.fromNullishOr` end to end on the example. `_eff_mutants` adds
`present-fails`, `decode-failure-dies` and `option-test-inverted`. The bridge
generator refuses all of these constructs fast ("has no bridge yet"), so they
report `tested`, not `proved`.

**Risks**

- **`catchCause`/defect inspection is common (252 `catchCause` + Cause ops):**
  guarantees on code that inspects defects stay out; the `failed`/`rejected`
  split keeps the model honest but means some recovery code is refused.
- **Services are the real work:** the 40% headline assumes services are
  declarable as effect entries; 195 of the 508 need them (484 vs 289 after
  phase 1), and service *methods* that return `Effect`s of `Effect`s, or
  generics, will push some out — measure again after phase 2 with the
  checker resolving `R`.
- **`R` inference:** the survey is syntactic; a real implementation needs the
  type checker to know when `R ≠ never` — service usage must be found via
  `yield* Tag`/`Effect.service`, not just the annotation.
- **`Effect.gen` internals differ from `await` desugaring:** the generator
  adapter must be trusted, or the lowering must be checked the way `lower.mjs`
  checks async lowering today.
- **Schema is a second library:** t3code's data layer is Schema; treating all
  of it as opaque effects may weaken guarantees (a decode that "can't fail" is
  only believable via the schema). Phase 5 keeps the schema opaque on purpose
  (see Boundary progress), so such guarantees stay out of reach.
