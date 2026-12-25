# TypeScript support

## Status: experimental

TypeScript support ships in `v0.3.0` and is still experimental: the translator covers
a fail-closed subset, so start with the few functions where a bug costs the most.

**What works.** The pull request flow: a manifest names the functions, a pull request
that breaks a proved one is blocked, and one that weakens the policy waits for a
maintainer. A project's packages are installed from its lockfile so that their types
resolve. A call into a package can be listed in the policy with `assumes`, and what an
`async` function awaits can be listed with `effects`. Functions a guarantee reaches must
write out their types.

**How much it covers.** On eight repositories the rules were never tuned on (tldraw,
Rocket.Chat, plane, AFFiNE, medusa, umami, trigger.dev, cal.com), the translator accepted
227 of 2,785 pure functions (8.2%). That is a lower bound,
because those clones had no packages installed, so imported types were unknown. For
186 of the accepted functions (81.9%) a bridge theorem was proved
within 120 seconds. Most functions that aren't accepted use regular expressions, `Date`,
classes or `any`.

**What "proved" means here.** Two different things are proved. The first is yours: a
guarantee about the function, stated in `Contract.lean` and proved in `Proofs.lean`, about the
Lean *view* the translator wrote. The second is a theorem the action generates for each
function, the **bridge**, that ties that view to a formal model of JavaScript (Core). If Lean
accepts it, the view means what the code means under that model. The action generates and
checks it on every run, in the same sandbox as everything else, and reports each function
with one of three statuses:

| Status | What was checked | What it means for your guarantee |
|---|---|---|
| **proved** | The bridge theorem for the function (and what it calls) checked, with only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). | The guarantee holds of the function's JavaScript semantics, up to what is trusted below. The comparison with Node ran as well, and found no difference wherever it could run (it can't call a function that isn't exported, so there a checked bridge stands alone; the report's notes say which). |
| **tested, not proved** | The bridge could not be generated, did not finish in time, or did not check, and the comparison with Node ran on this function (at least one agreeing case) and found no difference. | The guarantee still holds **of the Lean view**. That the view matches JavaScript is tested on generated inputs for this function, not proved. This does not block the pull request unless `require_bridge` is set. |
| **not proved; not compared with Node: *reason*** | The bridge did not check, *and* no Node comparison ran on this function: it relies on an assumed outside call (there is no body to run), it is not exported, every generated input left the model, its module could not be loaded, and so on. | The guarantee holds **of the Lean view only**; nothing checked that the view matches JavaScript. The reason is part of the status line, not only a note. In `report.json` it is `status: "tested"` with `node_cases: 0` and `not_compared` set. This does not block unless `require_bridge` is set. |
| **failed** | The comparison with Node found a difference between the view and the code. | Blocked, as before: a proof about a view that disagrees with Node would mean nothing. |

The report lists every function with its status, the reason, the number of Node comparisons
that ran for it (agreeing cases), and what it relies on (assumed outside calls, declared effects
and services), and a summary count (`2 proved, 1 tested but not proved, 0 failed`, with
`N neither proved nor compared with Node` added when there are any). The same data is in
`report.json` as `functions` (`node_cases`, `node`, `not_compared`, `assumptions`) and
`bridge_summary`, and each guarantee carries its function's `bridge` status, `node_cases` and
`not_compared`.
The full report schema and the local commands that produce it (`scan`, `dev --json`,
`local`) are in [agents](agents.md), along with a block to paste into a repository's
own `AGENTS.md`.

Reasons for "tested, not proved" you will see: `a loop in async code has no bridge yet` (or
`finally`, or an `await` of a recursive `async` function or one in another file); the function
relies on an assumed outside call (there is no code to bridge); the generator doesn't cover a
form the function uses (a handle, a form of loop the tactics don't handle
yet); `the bridge proof did not finish in 120 seconds`; or
`the bridge theorem did not check` with Lean's first error.

**A bridge that doesn't check is never called "failed".** The tactics stop with the same message
(`STUCK`) when a function uses a form they don't cover yet and when the view is wrong, for
example a `<` where the code has `<=`, so the output can't say which it was. Calling it failed
would block pull requests on the tactics' limits; calling it proved would be false. So it is
"tested, not proved", and a repository that wants a wrong-or-unproven view to block uses the
setting below. Only the comparison with Node can produce "failed".

**Requiring the bridge.** In `proofci.yaml`:

```yaml
require_bridge: true                       # every function a guarantee names
# or
require_bridge:
  - src/ledger.ts::transfer                # only these (they must be targets' functions)
```

With it, a function that is "tested, not proved" blocks the guarantees that depend on it, and the
report says why. It is policy, like `assumes` and `effects`: the pull request's own value is
ignored, and any change to it is reported as a policy change that waits for approval. The default
is `false`, so an existing manifest keeps its behaviour; `proofci init` scaffolds
`require_bridge: true` (with a comment explaining it) in every new adoption, so a new repository
only accepts proved views unless a maintainer removes the line.

**Weak guarantees.** The planted-defect check proves a guarantee actually
constrains the function: small defects are planted in the translated code, and
a guarantee that still verifies with one of them is flagged with a
**strength:** line and named in the verdict, because it would also verify the
wrong code. To make such an escape block the pull request, set in
`proofci.yaml`:

```yaml
require_strength: true
```

It is policy, like `require_bridge`: the pull request's own value is ignored,
and any change to it is reported as a policy change that waits for approval.
The default is `false`. A guarantee whose function got no generated inputs, or
into which no defect could be planted, is flagged too — the report says which
happened, per guarantee.

**Committed mutants.** The planted defects are small rewrites of the
generated Lean, and on a lot of real code none of them match. So the agent
that writes a proof also commits plausible buggy versions of the function, and
CI checks that the verified guarantees reject each one. A mutant is a file

```
proofci/mutants/<module path>/<function>/<name>.ts
```

(under the manifest's `lean` directory) holding the **whole module** as it
would read with the bug — copy the module, change only the body of the named
function. For `src/text.ts::take`, `proofci/mutants/src/text.ts/take/off-by-one.ts`
is `src/text.ts` with `return s.slice(0, n);` changed to
`return s.slice(0, n + 1);`. Comments and layout outside the function don't
matter; any other change does. A mutant already on the protected base was
checked when it was added, so later edits elsewhere in the module don't
invalidate it: only its function is spliced in.

For each mutant CI splices its version of the function into the pull request's
module, translates the result with the normal translator, and checks in Node
that it returns something different from the code on at least one generated
input. Then it swaps the mutant's Lean view into a scratch copy of the
workspace and builds the proofs against it:

| Result | Meaning |
|---|---|
| killed | a verified guarantee of that function rejects it: its theorem fails, or the comparator no longer accepts it (it rests on a failed lemma, `sorry` or a forbidden axiom). Other declarations failing — a canary or helper lemma no guarantee uses — do not count |
| survived | every verified guarantee of the function still holds: an `escapes[]` entry and a **strength:** line, like a planted defect; it blocks under `require_strength: true` |
| equivalent, ignored | behaves like the code on every generated input; proves nothing, counted neither way |
| mutant-invalid | refused by the translator, does not compile against the contract, changes anything besides the named function (its signature included), or names no target; never counted as killed |
| skipped | the `PROOFCI_MUTATION_BUDGET` ran out first, or the function has no verified guarantee — listed, not dropped. A protected base mutant skipped for budget blocks: raise the budget |
| infrastructure | the check itself crashed or timed out; blocks, never a pass |

Committed mutants run before the planted defects and share their budget.
Mutants are read from both the protected base and the pull request: one on
the base must still be there and still be killed — it blocks if it survives,
is equivalent, is invalid, or is not tried for budget against the pull request's code. Removing or
editing a base mutant is a policy change that waits for maintainer approval;
under the protected policy the base version still runs. Mutants the pull
request adds only add evidence. The report lists each mutant with its
TypeScript file and line (`mutants[]`, `mutant_counts` in `report.json`).

**Example-only guarantees.** A guarantee whose statement applies the target
only to literal arguments (no bound variable reaches the target's arguments)
is labelled `scope: example` in the report — "checks one fixed input only".
It is a warning, not a failure: it verifies only the listed input. To make
such guarantees block the pull request, set in `proofci.yaml`:

```yaml
require_general: true
```

It is policy, like `require_bridge`: the pull request's own value is ignored,
and any change to it is reported as a policy change that waits for approval.
The default is `false`. A function whose guarantees are all examples is
called out under its name in the report.

**Behaviour against the base.** Every pull request runs the base version and
the PR version of each target — and of every export of a module the pull
request affected, changed itself or through a transitive import — in Node on
the same generated inputs. The broad layer needs no proofs written: inputs are
generated from the TypeScript parameter types, so an export the translator
refuses is covered too, and it is what catches a refactor that silently
changed behaviour (a `limit = 0` where `0` used to mean "no limit"). Inputs
are read from the export's public callable signature, not an implementation
signature that may be wider; overloaded call signatures stay unsupported
rather than guessing values outside every public overload. TypeScript's
`this` pseudo-parameter is never an ordinary input: a `this: void` receiver
is ignored and a nonvoid receiver is unsupported. Scalar annotations, finite
unions, resolved type aliases and bounded plain object types generate inputs
inside the declared runtime domain. Intersections are supported only when
every constituent, including nested ones, is itself a supported plain object;
a class, array, mapped type or other unsupported constituent is never reduced
to the merged property bag. Records have bounded
field counts and type nesting depth; recursive fields are accepted only when the
recursive type has a finite inhabitant, and generated values have runtime depth
and total-node bounds so generation cannot diverge. Mapped types, class
instances, index signatures, function-valued objects, type parameters and
unresolved or `any` types stay unsupported rather than being widened; the report
names the parameter or record field that blocked generation. Broad-only random
inputs keep ordinary numeric and string diversity, with only scalar magnitudes
bounded so an advisory export cannot turn one type-correct but pathological input
into the whole comparison budget. Required target comparisons keep the full
generated input domain. A
difference on a target — or on a pre-existing caller of a new target —
blocks; a difference on any other export is reported as `tested on N generated
inputs, not proved` and warns without blocking, and an export whose inputs
can't be generated or whose return can't be compared is listed as `not
compared` with the reason. The affected-module sweep also compares literal
relative `require` resolution on the base and pull-request sides, so a nested
package `main` redirect or a deleted entry point that falls back to `index.js`
can affect an unchanged importer. Project-local JSON data reached through
those literal requires is byte-compared as well; ProofCI does not scan every
JSON file in the repository. The sweep still does not scan dotfiles or
dot-directories as source modules, follow dynamic, indirect, or bare-package
`require` use, or detect resolution-metadata changes that leave the same
resolved file (for example conditional exports or module-type changes).
ES-module runtime files use Node's own URL resolution instead: a relative
specifier names the exact file written (with percent-encoding honoured), and
ProofCI never invents CommonJS extension, directory-index, or package-`main`
lookup there. File URLs and absolute paths count only when their real file
stays inside the compared project; query strings, fragments, non-file
specifiers, non-empty import attributes, dynamic imports, unsupported file
types, and package code fail closed rather than becoming fabricated evidence.
Package code is never executed for this discovery. To make those differences
block too, set in `proofci.yaml`:

```yaml
behavior: block
```

With it, a broad export's difference blocks like a target's and is accepted
the same way: name the function under `accept_changes`, a policy change that
waits for maintainer approval. It is policy, like `require_bridge`: the pull
request's own value is ignored, and any change to it is reported as a policy
change that waits for approval. The default is `report`.

**Proved on the base stays proved.** Independently of `require_bridge`, the check re-derives each
function's bridge status on the base branch with the same toolchain: a function that was `proved`
there and is anything less in the pull request (`tested`, `failed`, `unsupported`, or gone) is a
**downgrade**, and it blocks. So a change can't quietly rewrite a proved function into a form the
bridge doesn't cover, whatever `require_bridge` says. The report's "Proved on the base branch"
section lists each downgrade with its old and new status and the reason. A downgrade is accepted
only through the policy: name the function under `accept_downgrades` in `proofci.yaml`, which is a
policy change and waits for maintainer approval like the rest — the pull request's own entry does
nothing on its own. The base side is a verdict only when the check there actually finished: a base
re-check that times out or runs out of budget is "unknown", not "not proved", and so is any
non-`proved` result when the pull request touched the dependency files (package.json or a lockfile),
because those could be why the base didn't check. An "unknown" base blocks like a downgrade
(fail closed), again liftable only through `accept_downgrades`. When the file the bridge would
check on the base is byte-identical to the one it already checked in the pull request, the result
is reused and no second bridge run is spent.

For Rust there is no equivalent: a required guarantee that was verified and no longer is already
fails the check.

**Limits.** One function's bridge may take 120 seconds (the `bridge-timeout` input, or
`--bridge-timeout`), all of them together 900 seconds (`bridge-budget`, `--bridge-budget`), and
at most four Lean processes run at once. A function that runs out of either is "tested, not
proved". On the examples a bridge takes 1 to 15 seconds.

**What the bridge trusts, and where it comes from.** The generator, the lowering from TypeScript
to Core (`spike/core/lower.mjs`), Core and its number model (`Core.lean`, `F64.lean`) and the
tactics (`Spike/Tac.lean`, `Spike/Sim.lean`) are built into the toolchain image from this
repository. A pull request supplies only the source text that is lowered and the Lean view the
translator wrote from it, and files with those names in a pull request are never read. The theorem
is proved about the very text of the view that your proofs are written against.

**What is trusted.** The lowering from TypeScript to Core and the semantics of Core are trusted.
They are tested against Node and against a small pinned Test262 operand-value probe of the
operations Core models (`typescript/test262/`): binary64 boundaries, strict equality, nullish result
selection, truthiness and explicit numeric coercion. Unsupported rows must keep their pinned Core
outcome; a thrown TypeError is an exact observed outcome there, not a blanket safe refusal. The
wrappers receive evaluated primitive operands and do not re-run upstream reference resolution,
assignments, object coercions or externally visible side effects. That probe is not a run of the
full conformance suite. The package install is the only step with network access, and nothing
restricts it at the network level: it relies on the package manager's settings and the lockfile's
hashes.

**What is trusted for `async` code.** The Lean library `ProofciAsync.lean` (the oracle, the
history, `Eff`), the hazard rule (`typescript/hazard.mjs`), which the translator and the
lowering both use, and the policy's `effects`. An `async` function is bridged to `CoreAsync.lean`
(`spike/core/abridge.mjs`, tactics in `Spike/ASim.lean`): its Core run on any oracle that answers like
the view's ends in the same value or the same rejection, with the same history of calls. The bridge
covers `await` of listed calls and of `async` functions of the same file (each gets its own theorem,
which the caller's uses), `if`, `try`/`catch` around awaits, `return` and `throw`. Loops and `finally`
in `async` code are "tested, not proved": the view is compared with Node on scripted outside calls,
and the lowering to `CoreAsync.lean` is compared with Node the same way. See
[`spike/core/ASYNC.md`](../spike/core/ASYNC.md). The same holds for functions with handles
or empty records, which have no synchronous bridge.

**Library models.** Built-ins are modelled in `ProofciJs.lean` and `Core.lean`, bridged like
the rest of Core, and compared with Node on generated inputs (`tests/test_js_numbers.py`):
string methods (`trim`, `toLowerCase`, `startsWith`, `includes`, `slice`, `padStart`, `padEnd`
and others, also after `?.`), `Number.isFinite` and the other `Number` tests, `Number(x)` of a
number, a boolean or a string, and `Array.isArray` of a value typed as an array, possibly
`null` or `undefined`. `Number(s)` covers blank text and decimal integers with an optional
sign; other text (fractions, exponents, `0x`, `Infinity`, `-0`) makes the view stop.
`number` also has a second, IEEE-754 binary64 mode — see *What `number` means* below.
`padStart` and `padEnd` stop past 2^20 units. Arrays also have `at` (a negative index counts
from the end), `lastIndexOf`, `findIndex`, `flat()` of an array of arrays and `flatMap` with a
callback that returns an array; strings have `at` and `repeat`, which stops past 2^20 units.

`Object.keys` is modelled in Core: a record keeps its keys in insertion order (a write to a key
already there keeps its place), and keys JavaScript lists first (array indices), non-ASCII keys
and repeated keys make Core stop. `spike/core/keyscheck.mjs` compares it with Node.

`Record<string, V>`, and an object type whose only member is `[k: string]: V`, is a record of
dynamic keys: the view holds it as `Js.Dict Js.Str V`, its entries in Core's insertion order.
`r[k]` and `r.name` read `V | undefined`, `k in r` tests a key, `r[k] = v` writes to an owned copy
(`{}` or `{ ...r }`; the in-place rules below apply), and `Object.keys` and `Object.values` list
it. The bridge checks the record holds exactly those keys. A key that is empty, all digits
(JavaScript lists those first), non-ASCII, or a name `Object.prototype` answers for (`__proto__`,
`toString`, ...) makes the view stop. Records keyed by numbers, records whose values may be `null` or
`undefined` (`r[k]` couldn't tell a stored `undefined` from a missing key), records that hold
themselves, `Object.entries` (tuples) and an interface's `Object.keys` (it can have keys its type doesn't list) are refused. A write to
an owned record updates it in Core as JavaScript does (a key already there keeps its place, a new
key goes last), so such a function can be proved. `JSON.stringify` has no model yet.

Regular expressions are modelled for a subset: a literal, or a `const` set to one, with the flags
`i` and `g` at most, built from code units, classes (`[a-z]`, `[^,]`, `\d`, `\w`, `\s`), `.`,
`^`, `$`, `*`, `+`, `?`, `|` and groups. `re.test(s)`, `s.replace(re, t)`, `s.replaceAll(re, t)`,
`s.split(re)` and `s.match(re)` compared with `null` translate; `Js.Re` in ProofciJs.lean matches
code units with JavaScript's backtracking order, and Core runs the same functions, so the model is
trusted and compared with Node on generated strings (ASCII and surrogate halves). With `i`, text
that isn't ASCII makes the view stop, as does `$` in a replacement. Backreferences, lookaround,
`\b`, counted (`{n,m}`) and lazy repeats, other flags, `exec`, a replacement function, a `split`
limit or capturing groups in `split`, and `test` on a named regular expression with `g` (it
depends on `lastIndex`) are refused.

**What it can't do yet.** Most regular expressions, `Date`, concurrency (`Promise.all`, races,
timers), classes and methods, `any`, and `unknown` except as a parameter that only type tests read. `number` is a safe integer, so fractions are
out. Reading a member only an index signature allows, and a variable that might be read
before it is assigned, are also `unsupported`. The check's proofs about your guarantees can
use `%` (`Js.rem` has a step lemma). `%` and `Math.floor/ceil/trunc(a / b)` also bridge to
Core for any divisor, negative operands and non-multiples included. A zero divisor makes the
view stop (JavaScript gives `NaN`), so a bridge says nothing about that input. `-0` results
read as 0, as everywhere else in the model.

## What works today

The manifest names the language and the package, and functions by file:

```yaml
version: 1
language: typescript
package: .
lean: proofci
targets:
  - id: transfer
    function: src/ledger.ts::transfer
    guarantees:
      - id: conservation
        theorem: transfer_conserves
```

Lean sees `src/ledger.ts::transfer` as `src.ledger.transfer`, in a module named after
the package, so `ts-bank` is `import TsBank`. See [`examples/ts-bank`](../examples/ts-bank).
Proofs work the same way as for Rust, including `step*`. Start with
[proving TypeScript](proving-typescript.md), and see
[`examples/ts-real`](../examples/ts-real) and [`examples/ts-dates`](../examples/ts-dates)
for proofs about functions from real projects.

A function can be exported or not. A function that isn't exported is translated and
proved the same way, but it isn't compared with Node, because nothing can import it,
and the report says so.

| Supported | Details |
|---|---|
| Values | `number`, `bigint`, `boolean`, `string`, `T \| null`, `T \| undefined`, numeric `enum` members (`E.A` is the number the compiler gives it), an `unknown` parameter read only by `typeof`, `instanceof` a built-in class and `null`/`undefined` tests (Lean's `Js.Unknown` keeps just those; not bridged) |
| Types | Interfaces, string-literal unions, unions tagged by `kind`, arrays (with `null` or `undefined` in them when their elements allow it), `Map`, `Set` |
| Functions | Module-level functions and arrow functions across files, self-recursion, inline callbacks |
| Control flow | `if`, `switch`, `for` (also `for (; test; update)` over a `let` declared before it), `while`, `for...of`, `break`, `continue`, `throw`, `try`/`catch` |
| Local changes | Reassignment, `+=`, `++`, `let x;` assigned on every path before it is read, and in-place changes to a value only one name can see |
| Arrays | `length`, `[i]`, `push`, `map`, `filter`, `reduce`, `find`, `some`, `every`, `slice`, `includes`, `join` and more |
| Strings | `length`, `[i]`, `slice`, `startsWith`, `includes`, `split`, `trim`, `replace` with a string, the regular expressions above, templates, ASCII case changes |
| Numbers | `+ - * / %` (`/` only where the quotient is whole), comparisons, `Math.floor/ceil/trunc(a / b)`, `Math.abs/min/max` |

A thrown error subclass with source in the package can initialize its fresh instance after `super(...)`.
The whole construction path is checked positively: arguments at the `new` site, constructor parameter
defaults, `super(...)` arguments, field initializers and constructor-write values must be primitive
expressions built from literals, simply bound primitive parameters or `const` values initialized by the
same rule, template substitutions, primitive arithmetic/comparison/boolean or conditional composition,
assertions whose operands pass independently, and unshadowed primitive conversions such as `String` and
safe-integer `BigInt`. `this.x = ...` writes and `Object.setPrototypeOf(this, C.prototype)` are accepted
when no accessor can answer the write. Constructor parameter properties follow the same rule. Property or
element reads, object and array values, spreads, arbitrary calls, writes, computed members, decorators,
destructured constructor parameters, nested constructor objects, class expressions, tagged templates,
`in` and `instanceof` stay refused. Inherited constructors and initializers are checked the same way.
In `async` code a thrown subclass stays refused because the rejection value is visible there.

`??` and `?.` work on values that may be `null` or `undefined`. `||` and `&&` work on any operand, such as `daysInMonth[month] || 28`. An interface with an
index signature (`[key: string]: T`) next to named fields keeps its named fields; the members the
signature allows are left out, so reading one by name, indexing the value with a key or
spreading it is `unsupported`. With no named fields it is a record of dynamic keys, as
`Record<string, T>` is (see above).

Everything else is `unsupported`, with the source line. That includes fractions,
regular expressions outside the subset above, classes, `Promise.all` and other concurrency, and calls into packages
that aren't listed under `assumes` or `effects`. `async` functions work in a narrow form,
described under [`async` code](#async-code).

Each `unsupported` reason ends with a "How to fix" line: the smallest rewrite the
translator accepts, or that there is none yet. The hints are a table of reason patterns
in `typescript/hints.mjs`. The report shows the hint under the reason, and `report.json`
has it as `hint`.

### Generic types

A generic function keeps its type parameters (`def f {T : Type} [DecidableEq T] ...`), and a
generic `interface` or type alias is one structure with parameters (`structure Page (T : Type)`)
that every use shares, so `Page<T>` and `Page<number>` are the same Lean type. A call to a
generic function names the type arguments it reads off the call (`g (T := Js.Num) x`). A
parameter with a bound (`T extends { id: string }`) is read at its bound, as before.

`T | undefined` and `T | null` need `T extends {}`: an unconstrained `T` could itself be
`undefined`, and `Option T` would then give it two values. For the same reason a declaration that lets a parameter be
missing (`v?: T`, `v: T | null`) takes a nullable argument (`Slot<number | undefined>`) as its own copy,
whose field has the flat type, and refuses one over a type parameter without `extends {}`. A type
argument keeps its own encoding in the bridge, so `Box<number | null>` tells `null` from `undefined`. Inline object types over a type
parameter, generic unions with parameters and generic types whose own parameters have a bound
are refused with the reason; a generic type that can't be written over a free parameter (its
`T` sits next to `null`) is copied per use instead.

The differential test runs a generic function at `number` for each type parameter, and skips
one whose bound `number` doesn't meet.

### Overloads and data-first/data-last dispatch

A function may declare overload signatures on top of its implementation: one
data-first form `f(data, arg): R` and at most one data-last form
`f(arg): (data) => R`. The declared overloads are the callable shapes — the
parameter and result types a guarantee or a call site sees — and the
implementation declaration is the body that translates. A call the compiler
resolves to the implementation signature instead of a declared overload is
refused (`ambiguous-overload`).

Libraries that implement dual calling styles with a dispatch helper are
modelled for the remeda shape: when the implementation body is a single
`return purry(impl, args)` or `return purryN(impl, arguments.length, …)` whose
arguments are the dispatcher's own parameters, the worker `impl` is emitted
under the exported name `f`, and the data-last overload gets a `f.last`
wrapper (`f.last n data = f data n`). Guarantees and the Node comparison cover
both call forms — `f(data, arg)` and `f(arg)(data)`. A
`return purryWithLazyN(impl, lazyImpl, arguments.length, …)` dispatcher is
modelled the same way: the `lazy` factory, which must be a name, is only
written onto the data-last function for `pipe`, and called directly both forms
run `impl` exactly as `purryN`'s do. `pipe` itself has no model, so nothing the
model reaches can see the factory. Other helpers that attach lazy
`pipe`-fusion metadata (`withLazyImplementation`, `lazy`, `makeStoppable`,
`purryOn`) are refused (`lazy-dispatch`).

The dispatch is trusted only for the pinned remeda release (2.62.4): the
callee's declaration must be the release's helper file byte for byte, and so
must every helper file it reaches through relative imports — a vendored copy
whose content hash matches the official source, as in
`examples/ts-remeda/src/internal/`. An installed `node_modules/remeda` ships
compiled declarations, never the hashed `.ts` source, so it is refused like
any other look-alike `purry` (`purry-dispatch`), and the translator and the
bridge's lowering share that check. See
[`examples/ts-remeda`](../examples/ts-remeda).

### In-place changes

A value in Lean only behaves like a JavaScript object if nothing else can see the
object change. So a changed array, map or object must start as a new value in that
function, and can only be read, returned or copied. Changing a parameter, storing a
changed array in another object or passing it to a function is `unsupported`.

### Proving loops

A loop translates to Aeneas's `loop`, so `loop.spec_decr_nat` applies. Give it what
shrinks and what stays true. See `sum_exact` in
[`examples/ts-bank`](../examples/ts-bank/proofci/Proofs.lean). `throw` is `fail .panic`,
so "this input throws" is stated as `f x = fail .panic`.

### What `number` means

`number` is translated per function in one of two modes. The default is the safe
integer: if any step would produce a fraction, `NaN`, `Infinity` or a value past
`Number.MAX_SAFE_INTEGER`, the model fails, so a proof that a function returns a
value also proves it never lost precision. A function that needs real `number`
behaviour — a fractional literal, a `-0` literal, `NaN` or `Infinity` (or the
`Number.*` constants), `x / y` outside `Math.floor`/`Math.ceil`/`Math.trunc`,
`Math.round`/`Math.sign`, `Number.isFinite`/`isNaN`/`isInteger`/`isSafeInteger`
or the bare `isNaN`/`isFinite` — is
translated on IEEE-754 binary64 instead (`Js.Dbl` over `Core.F64`), with
JavaScript's exact semantics: round-to-nearest-even, NaN never equal, `+0 === -0`,
and `%` taking the dividend's sign. The two views never mix: an integer helper or
constant read by double code is lifted through `Js.Dbl.ofNumNe`, which refuses `0`
(where JS may have `-0`), and a callee shared across modes is refused with a hint.
In safe-integer mode, `BigInt(a)` converts a non-null `number` exactly. Double mode
refuses it because a fractional argument throws in JavaScript.

Double contracts write exact decimals as `dbl!"12.99"` (or `Js.Dbl.ofDecimal 1299 2`),
which elaborates to the nearest binary64 bits and proves by `decide`. Reasoning
about values without bit patterns uses `x.f.toRatD` (the exact rational a finite
double holds, `-0` as `0`), with lemmas in `spike/core/F64.lean` for bounds and
monotonicity (`lt_iff`, `le_iff`, `eq_iff`, the `*_toRat_nonneg` family,
`jsround_err_half` for `Math.round`'s ½-ulp error). `decide` and `simp` on doubles
need `set_option exponentiation.threshold 4096` (and `maxRecDepth 100000`) in the
proof file, because denominators run to `2^1074`.

`toFixed` is refused with a hint — decimal text isn't modelled exactly. Anything
else unmodelled fails closed as before.

## Exact decimals (`bignumber.js` / medusa's `MathBN`)

`new BigNumber`, `plus`/`minus`/`times`/`div`, comparisons (`eq`/`gt`/`gte`/
`lt`/`lte`/`comparedTo`), `isZero`/`isNegative`, `decimalPlaces(n, rm)`,
`toFixed`, `toNumber` and medusa's `MathBN` static wrappers (where the class
source is visible) translate to `Js.Dec` — an exact decimal `scaled × 10^exp`,
i.e. an arbitrary-precision decimal (a rational with a finite decimal
expansion). `Js.Dec` is over `Int`/`Nat`, so a decimal never loses precision:
`mul` and `sub` are exact on `toRat`, and `div` computes bignumber.js's
default `DECIMAL_PLACES = 20`, `ROUNDING_MODE = ROUND_HALF_UP` quotient via
`Js.Dec.roundQuot`. Every `BigNumber.ROUND_*` constant 0–8 maps to a
`Js.RMode`; a literal the translator can't see is refused.

Rounding is pinned by lemma, not by convention: `Js.Dec.roundQuot` under
`halfUp` is proved to be the nearest integer to the exact quotient (ties away
from zero), so a `decimalPlaces(2, ROUND_HALF_UP)` contract can state the
result is the half-up rescale (`r.toRat = roundQuot v.scaled (10 ^ (v.exp - 2))
.halfUp / 100` when `v.exp > 2`), not merely "within half a cent" — a
`ROUND_DOWN` translation cannot satisfy it.

Trusted surface and refusals. `BigNumber.config` / `BigNumber.clone` with
config (`bignumber-config`), a non-default `DECIMAL_PLACES`/`ROUNDING_MODE`
reached by translated code (`bignumber-config`), `pow` with non-integer
exponents (`bignumber-pow`), and everything else unmodelled — `sqrt`,
`toFormat`, `exponential`, `===` on `BigNumber`s (`bignumber-method`) — is
refused with a stable code. `bignumber.js` is pinned to 11.1.5 by an integrity
manifest (`typescript/bignumber-11.1.5.manifest.json`, whose `package.json`
entry `sha512-6WmzCNt…` is the npm registry's `dist.integrity` for
`bignumber.js@11.1.5`); every `bignumber.js` directory a declaration resolves
to is verified — nested `node_modules` copies included — and any other version
is refused `bignumber-version` the way the `effect` check pins its library, so
the Node comparison always runs against the library the model was proved
against. A `MathBN` name is never trusted on its own: each called method's
body must reduce to the operation it names (a look-alike `MathBN` whose `mult`
does something else is refused `bignumber-method`), and `MathBN.convert` is
pinned to medusa's own normalized source.
See `examples/ts-money` for worked contracts and proofs.

Non-decimals. `Js.Dec` holds only finite decimals, and the edges where
`bignumber.js` produces something else line up instead of disagreeing:
division by zero (`NaN`/`±Infinity` in `bignumber.js`) fails
`.divisionByZero` in the model, a string `new BigNumber` can't parse throws in
Node and fails `.undef` in `ofStr`, and a `BigNumber` holding `NaN`/`Infinity`
writes no decimal term, so the comparison leaves it rather than pass or
disagree. `toString`/`valueOf`/`toJSON` print exponential notation outside
`EXPONENTIAL_AT` (`[-7, 20]`, e.g. `1e-7`, `1e21`); `Js.Dec.toStringDec` only
writes fixed notation and fails `.undef` past that range, while `toFixed` —
which `bignumber.js` never renders exponentially — renders every digit. `mod`
follows `bignumber.js`'s default `MODULO_MODE = ROUND_DOWN` (truncated
quotient, dividend's sign: `-5 % 3 = -2`), and `pow` with a negative integer
exponent computes `1 / x^|n|` at `DECIMAL_PLACES` like `bignumber.js` does.
The generator emits zero, negatives, `.5`-ending fractions, wide magnitudes
(`1e-8`-scale to `1e21`-scale) and `-0` is never generated (`bignumber.js`
keeps its sign where `Js.Dec` cannot).

Each check also runs the translated functions in Node on generated inputs. See the
[security model](../SECURITY.md#typescript).

## Running it on pull requests

The workflow is the one in [getting started](getting-started.md#6-add-the-workflow-and-make-it-required).
Set `path` to the directory that holds `proofci.yaml` (the repository root, even when
`package` points at a workspace member). The base commit's `proofci.yaml` and
`Contract.lean` are the policy: a pull request that removes or weakens a guarantee, or
edits the contract, is blocked until a maintainer approves that exact commit. Code
that breaks a proved function fails as `unproven`, and a proof file edited to make
that pass is checked against the protected statement, not its own.

Write a `/-- ... -/` doc comment above each contract theorem: it is the claim the
report shows, next to the status and everything the guarantee rests on. A new
guarantee must have one, and an approved contract change may not drop one — either
is reported `contract-stale`. When the contract changes, the report shows the old
and the new claim side by side.

## Packages

The type checker reads the declarations of every package a file imports, so a project
that imports packages needs them installed. ProofCI installs them for you, from the
lockfile that is already in the repository, before the check:

| Lockfile | Installed with |
|---|---|
| `package-lock.json`, `npm-shrinkwrap.json` | `npm ci` |
| `pnpm-lock.yaml` | `pnpm install --frozen-lockfile` |
| `yarn.lock` (Yarn 1) | `yarn install --frozen-lockfile` |

The nearest lockfile at or above the `package` directory is used, so a workspace
member works. A project without dependencies or without a lockfile is checked as it
is, and the report says that its packages are unknown when that is why a type isn't
supported. Yarn 2 and later isn't supported, because it runs project code while
installing.

The install is the only step with network access, and it runs nothing from the
project:

- Install scripts are off (`--ignore-scripts`), so no package runs code. The package
  manager itself is the version pinned in the toolchain image, not the project's
  `packageManager` choice.
- The install happens in a copy of the repository without `.npmrc`, `.yarnrc*`,
  `.yarn/`, `.pnpmfile.cjs` and `.pnp.*`, because a pull request controls those files
  and some of them run code.
- Packages may only come from `registry.npmjs.org` (and `registry.yarnpkg.com` for
  `yarn.lock`), and the lockfile's integrity hashes decide what they contain. For
  npm, a package from anywhere else (a git repository, a URL, a private registry) is
  left out of the install and named in the report, so that one such package doesn't
  stop everything else. pnpm and Yarn lockfiles with such a package are refused.
- The check itself stays offline. It reads the installed packages through a read-only
  mount inside a copy of the code.

Running a function in Node for the comparison can load installed packages. That is
the project's code running in the same sandbox as before, without network.

Locally, run the install once and pass the result to `dev` and `check`:

```sh
docker run --rm $OPTS -v "$PWD:/base:ro" -v "$PWD:/head:ro" -v "$PWD/.proofci-vendor:/vendor" \
  $IMAGE fetch --base /base --head /head --out /vendor
docker run --rm --network none $OPTS -v "$PWD:/repo:ro" -v "$PWD/.proofci-vendor:/vendor:ro" \
  -v proofci-dev:/tmp/proofci-dev $IMAGE dev --repo /repo --vendor /vendor
```

The vendor directory has to be writable by the image's user (`chmod 777`). The
action does all of this for you. See [`examples/ts-packages`](../examples/ts-packages).

## Written types

Every function a guarantee reaches must write out its parameter and return types.
Inference can change a function's contract without showing up in a diff. The check
rejects a function that leaves them out and says what to add. Callbacks written in
place are exempt, because they take their types from the call.

## Outside calls

A proof can rely on a call to code it can't see, if the policy lists it:

```yaml
assumes:
  - call: slug-maker::slug
    signature: "(title: string): string"
```

The call must be a named import, and it must have exactly this signature. A generic
function is listed with its type parameters (`"<T>(items: T[]): T"`); one with a bound,
rest parameters and functions without arguments can't be listed. If the
package isn't installed, the signature in the manifest declares it. If it is
installed, its published types must match, so an upgrade that changes the type stops
the check.

An assumption makes two claims: the function has this type, and it gives the same
result for the same arguments. So don't list a function that reads the clock, the
network or random numbers. The translated model is opaque, so a proof holds for any
function of that type. To rely on what it does, state that as a hypothesis in the
contract:

```lean
theorem label_tagged (title : Js.Str)
    (slug_nonempty : ∃ s, Proofci.Assumed.slug_maker.slug title = ok s ∧ s ≠ []) :
    label title ⦃ r => r.head? = some 35 ∧ 2 ≤ r.length ⦄ := by sorry
```

The manifest and the contract are both protected, so a pull request can't add or
change an assumption for itself. The report lists every assumption a verified
guarantee rests on. See [`examples/ts-assumes`](../examples/ts-assumes).

Functions that rely on an assumed call aren't compared with Node, because the model
has no body to run.

## `async` code

An `async` function is read as a sequential computation that talks to an outside world.
Every `await` of a call to code ProofCI doesn't read (a database, the network, a package) is
one step: the world answers with a value or a rejection, and the question and the answer are
added to a history. A guarantee is proved for **every** world, that is, for every function
from the question and the history so far to an answer. So it holds when another request
changes the database between two of your calls, because that is only a different answer.

The Lean view of such a function has the type `Proofci.Effects.Eff T`. A guarantee about it
is stated against an arbitrary oracle `o` (the world) and a starting history `hist`:

```lean
theorem canViewLink_anonymous ... :
    ∀ (o : Proofci.Effects.world.Oracle) (hist : Proofci.Effects.world.Hist),
      src.permissions.link.canViewLink auth linkId o hist = ok (Js.Settled.fulfilled false, hist)
```

`ok (Js.Settled.fulfilled v, hist')` is a run that returned `v` and left history `hist'`;
`Js.Settled.rejected e` is a run whose promise rejected with the `Error` `e`. The history
says which outside calls were made, in order, and what they answered. `hist' = hist` means
that nothing was asked. `Js.Eff.Spec m o hist Q` says that every run of `m` that completes
satisfies `Q`, and is the form to use for "if the result is X then Y". The library is
[`ProofciAsync.lean`](../proofci/lean/ProofciAsync.lean), which declares no axioms.

### Listing the outside world

Awaited calls to code that isn't in the package need an `effects` entry in `proofci.yaml`.
The list is part of the protected policy, like `assumes`: a pull request can't add, remove
or change an entry for itself, and a change waits for a maintainer.

```yaml
effects:
  - id: getLink
    call: src/queries/prisma/link.ts::getLink
    signature: "(linkId: string): Promise<Link | null>"
    kind: read
```

`id` is the name of the operation in the history (`Proofci.Effects.Op.getLink`). `call` is
`module::function` for a package function, or `path/to/file.ts::function` for a function of
the project. The project function is **not translated**: its body is never read, and nothing
is proved about it. A function of the package that isn't listed is translated, and what it
does is part of the proof. `signature` must be exactly what the compiler reports for the
call, with the return type written out as `Promise<T>`; a mismatch stops the check, so a
change to the callee's type can't pass unseen. `kind: read` claims that the call doesn't
change what later calls answer. It is reported, and it will matter for `Promise.all`,
which isn't supported yet. An entry of the form `param: deps.fetch` (a function-typed
parameter) is accepted in the policy, and a call that would use one stops with a message:
it needs function types.

`Effect.promise(() => operation(args))` and
`Effect.tryPromise({ try: () => operation(args), catch: … })` use the same declared
operation when the callback is exactly that one call. JavaScript evaluates the thunk —
and a `tryPromise` rejection mapper — only when the effect runs, while the model passes
values when the effect is constructed. Captures are therefore limited to values that
cannot change in between: unrewritten primitive parameters or `const` snapshots and an
opaque handle that is itself the operation receiver. Ordinary object data is refused,
even when `readonly` or never written in the file; copy the primitive fields needed into
`const`s first. A helper or `TaggedError` constructor reference is accepted only when its
transitive closure cannot reach mutable state or a reference cycle. A wrapper object that
merely contains a handle is not oracle-owned: write `handle.stat(...)` rather than
`file.handle.stat(...)`.

### Objects: class and library types

A value of a class, or of an interface with methods (a database client, a logger, a mailer,
a `Response`), is an **opaque handle**: the function may pass it around (as an argument, in a
record, as a result), compare it with `null`, and call a method on it that the policy lists.
It can't read a field or a method from it, destructure it, test its truthiness as data or
compare two of them. The call is an effect like any other, with the object as its first
argument:

```yaml
effects:
  - id: dbFind
    method: Db#find
    signature: "(id: string): Promise<Row | null>"
    kind: read
```

`method` is `Class#method`, where `Class` is the name of the object's type (class or
interface) and the call is `x.method(...)` for any `x` of that type, whether `x` is a
parameter, a field of a record or an answer. The signature is what the compiler reports for
the call, and a call that isn't listed stops with the entry to write. Handles work in `async`
code only; a synchronous function that holds one is `unsupported`. Handles are not module-level
state either: a module-level `const db = new Db()` read after an `await` is still refused.

### Effect services

An `Effect` function may require `Context.Tag`/`Context.Service` services (`R ≠ never`).
`yield* Tag` (or `yield* Effect.service(Tag)`) gives an opaque service handle; each
`Tag.method(...)` call is an outside call recorded in the history like any other `effects`
entry, with the service object as first argument. List the tag itself as `service:` and
each method it calls as `method: <Tag>#<name>`:

```yaml
effects:
  - id: replayStore
    service: src/replayStore.ts::ReplayStore
    kind: read
  - id: replayStoreSeen
    method: ReplayStore#seen
    signature: "(jti: string): Effect<boolean, OrchestratorMcpFailure>"
    kind: read
```

`signature` is what the compiler reports for the method (an `Effect<A, E, R>` may drop a
trailing `, never`). The answer a `method` returns settles onto the program's own channels:
a `fulfilled` value continues, a `failed` is a typed failure the function's `catchTag`/
`catchAll` sees, a rejection is a defect. A guarantee can therefore order and count service
calls — "calls `Billing.charge` at most once, only after `Auth.check`" — through the events
`hist'` holds. Acquiring the tag itself records nothing.

`Layer` composition, `provide*`/`Layer.succeed` inside translated code stay refused:
services are wiring, provided at the edge. For the comparison the Node oracle provides the
services itself — `Effect.provideService` stubs that replay the recorded answers, the same
way the async oracle replays promises.

### Effect's `Option` and `Schema` boundary

effect 4 no longer makes `Option` or `Result` yieldable: `yield* Option.some(1)` is a
TypeScript error, and at run time it is a defect, so ProofCI refuses it. Lift the value
explicitly:

- `Effect.fromNullishOr(x)` and `Effect.fromOption(o)` succeed with the value. On
  `null`/`undefined`/`Option.none()` they fail with the effect package's own
  `NoSuchElementError`, which `catchTag("NoSuchElementError", …)` or `mapError` handles. In
  Lean that failure is `Proofci.Package.effect.NoSuchElementError`, which carries only its
  `_tag`. Its `message` is not modelled, so reading it is refused.
- An `Option<T>` value, parameter or result is Lean's `Option T`. The translator supports
  `Option.some`/`none`/`fromNullishOr`/`fromUndefinedOr`/`isSome`/`isNone`/`getOrUndefined`.
  `Option<never>` (write `Option.none<T>()`) and `Option`s of nullable values are refused.
- `Effect.fromResult` and other `Result` values are refused for now.

`Schema.decodeUnknownEffect(S)(input)`, `decodeEffect`, `encodeEffect` and
`encodeUnknownEffect` are outside operations. List the schema constant as a `decode:` or
`encode:` entry:

```yaml
effects:
  - id: decodeBody
    decode: src/body.ts::Body   # a module-level `const Body = Schema.Struct(…)`
```

Each call is one event in the history. The world answers it with the decoded value, a
`SchemaError` failure or a defect, so a guarantee covers every answer the decoder could
give. **The schema itself is not modelled.** A proof can't rely on what the schema
accepts or rejects, for example "this decode can't fail for a well-formed body". The
cost is precision only: a guarantee that holds still holds for the real schema. The Node
comparison answers the decoder from the same world instead of running the real schema,
because the schema is trusted and not checked. One entry has one input type.
The synchronous, `Exit`, `Option`, `Result` and `Promise` decoders
(`decodeUnknownSync`, `decodeUnknownExit`, …) and the effect 3 names (`decode`,
`decodeUnknown`, `parse`) are refused with the `Effect` form to use. These constructs are
`tested`: compared against the pinned effect runtime, but not yet bridged to the core
semantics.

### Effects whose published types say `any`

A function of the project that returns `Promise<any>`, or takes an `any` parameter, can't be
translated as it is: the type of its answer is unknown. Write the type in the entry's
`narrowed` field:

```yaml
effects:
  - id: fetchAccount
    call: src/billing/client.ts::fetchAccount
    signature: "(userId: string): Promise<any>"            # exactly what the compiler reports
    narrowed: "(userId: string): Promise<Account | null>"  # what the proof assumes it answers
    kind: read
```

`signature` must still be what the compiler reports for the function as written, so a change
to the callee's type is seen. `narrowed` may differ from it only where a parameter's or the
return's written type contains `any` (same parameters, same names, same optionality), and the
program the translator reads sees the callee as `narrowed` says, so a variable that holds an
answer has the narrowed type with no cast. The narrowing is a claim about code ProofCI doesn't
read: where the real function answers something else, the proof says nothing about that run.
The report lists it with the guarantee (`the policy narrows them, and the proof assumes each
answers with the narrowed type`). Like the rest of the entry, it is protected policy. It
works for functions of the project, and for a package that isn't installed (where the entry
is the declaration anyway); a function of an installed package keeps its published types.

### Recursive types

A type that contains itself (a list `interface Item { value: number; next: Item | null }`, a tree
`interface Tree { label: string; children: Tree[] }`, a JSON-like union whose variants hold `Json` or
`Json[]`) is an inductive type in the view: `next : Option Item`, `children : List Tree`,
`| pair (left : Json) (right : Json)`. Lean can't derive equality through `List` or `Option` of the type
itself, so the view writes it out (`Tree.decEq_0`). A function that walks it is a recursive function, as
any other (`partial_fixpoint`), including when it calls itself inside `map`, `filter`, `some`, `every`,
`find` or `reduce`. The differential test builds values a few levels deep. See
[`examples/ts-tree`](../examples/ts-tree).

The view is finite, so a JavaScript value with a cycle has none; writes that could make one are already
refused (`changed in place`). Refused with the reason: a type with no finite value
(`interface R { next: R }`), one that recurs through an anonymous object (`kids: { node: T }[]`), and
one that holds itself inside a `Map`, `Set` or tuple. Declared types that hold each other (`A` holds
`B[]`, `B` holds `A | null`) are one `mutual` block of inductive types, with their equality written out
together. A record that holds itself through `T | null`, `T?` or `T[]` has a bridge: its encoding in the heap is
defined by structural recursion, and a function that calls itself (with one to six parameters) is
bridged by induction over its `partial_fixpoint`, so each call it makes to itself is covered by the
induction hypothesis. Functions that call each other in a cycle are one `mutual` block of
`partial_fixpoint`s, bridged by the block's joint induction: every member's step is proved, and a call
to any member is covered by that member's hypothesis. The parameters every call passes on unchanged
are fixed in that induction, as Lean fixes them, so a generic cycle is bridged too. Types that hold each
other are encoded in one `mutual` block, a field that holds a member by that member's encoding. A union tagged by `kind` is encoded the same way, one case per variant: an object
whose `kind` is the variant's tag, with that variant's fields. A variant may also hold the union
directly (`left: Json`), since another variant ends it. `switch (x.kind)` reads the tag and compares it
with each case, and the view's `match` picks the same variant, including a nullable field the case then
tests for `null`. A generic union (`Result<T>`) is one inductive with parameters and one encoding for
every use, as a generic record is; one whose parameter has a bound is still refused.

In `async` code a recursive type, or a group of declared types that hold each other, is the same
inductive type as elsewhere, so its shape doesn't depend on which function declares it first. One that
recurs through an anonymous object is cut there: the inner value is an opaque handle (`e : Js.Handle`),
and the same type outside `async` code is refused. A recursive `async` function, or a cycle of them, is
a `partial_fixpoint` too: `Eff` is ordered pointwise as functions into `Result`, and its `bind` is
monotone. A recursive `async` function has no bridge, so such a function ends at `tested, not proved`. A function that reads the first level is translated exactly, and a function
that looks deeper is refused where it looks: the inner value can only be tested for presence
(`e.parent !== null`, `!e.parent`, `if (e.parent)`) or have its length read (`e.children.length`). It can't be
read into, mapped over, assigned to a variable or built (a literal can write `null`, `undefined` or `[]`
there).

### What is supported

`async` and `await` of a listed call or of another `async` function of the package, in any
position that is evaluated in order (a condition, an argument, the right side of `&&`, which
runs only when the left side lets it); `throw new Error(message)` and the other built-in
error classes; `try`, `catch` and `finally` around awaits; a `catch (e)` (written with no type,
`: unknown` or `: any`) that reads `e.message` or `e.name`, prints the error (`String(e)`,
`` `${e}` ``, as `Error.prototype.toString` does), asserts `e as Error`, tests `e instanceof Error` or
`instanceof TypeError` (and the other built-in classes, told apart by the `name` the model gives
their errors), or throws `e` again; `return await`;
`for`, `for...of` and `while` loops that contain an `await`.

Everything else fails closed with the reason: `Promise.all`, `allSettled`, `race`, `.then`
and `.catch`, timers and `new Promise`, generators and `for await`, an `async` function
called without `await`, and a recursive call inside a loop or `try` (Lean can't show it monotone,
in `async` code as elsewhere).

### Four things to know before relying on a proof

1. **"Proved" is relative to the listed world.** A guarantee about `async` code holds for
   every answer the listed calls could give, but it says nothing unless the contract
   restricts the answers. To lean on what a call does, state it as a hypothesis in the
   contract (`o ⟨.getLink, id⟩ hist = .value none`). ProofCI doesn't read the code behind
   an effect, and an effect's rejection is modelled as an `Error` object with a `name` and
   a `message`, which is also why `e instanceof Error` is always true there. The report lists
   every effect a verified guarantee ranges over.
2. **Shared state in the same process is refused.** The sequential reading is wrong if
   another task changes something the function reads after an `await`. So a function that,
   after its first `await` (or anywhere in a loop that awaits), reads a module-level `let`,
   a module-level object, array, map or set that isn't `readonly`, or `this`, is
   `unsupported`. Immutable constants, functions and imports are fine. A module-level `const`
   table is also fine when nothing in the program can change it: it is built from literals
   (object and array literals of numbers, strings, booleans, `null`, `as const`,
   `Object.freeze`, `new Set([...])` or `new Map([...])`), and every use of it anywhere in the
   program is a read (a property or element read, `map`, `find`, `includes`, `for...of`,
   `Object.keys` and the like). A write, `delete`, `push`, `sort`, passing it to a function,
   returning it or storing it anywhere makes it "touched", and then it is refused. This is
   the whole check; it is a rule about the program, not about the type, so a `const` that
   nothing changes needs no `readonly`. A table built by a call (`createStore()`), a class
   instance and a cache that is filled in are not tables, and stay refused. For a table that
   is `export`ed, files of the package outside the translated program that import the
   module (or re-export from it) could change it, so they make it "touched" too (test
   files don't count), and the report lists every exported table a guarantee read after an
   `await` as an assumption: no code outside the program changes it. There is no way to
   declare that other state is protected: the function has to be rewritten.
3. **One standing assumption: arguments aren't changed by other code while a call is
   pending.** An object a caller passes in could be changed by the caller during an `await`,
   and nothing can check that. Only a function that reads a non-primitive, non-`readonly`
   argument after an `await` relies on it; primitives and `readonly` types never do. The
   report says, for every guarantee, whether it relied on this and which arguments.
4. **Only sequential code.** Concurrency fails closed, and the comparison with Node, which
   checks the translation for other code, is not run for `async` functions in the action
   yet; in the spike it runs with scripted answers for the outside calls and compares the
   result and the trace of calls, never real I/O.

See [`examples/ts-async`](../examples/ts-async): umami's `canViewLink`, with a proof that an
anonymous visitor is refused without any database call, and that `true` is returned only for
a reason that is visible in the history.

## Survey

### How it works

[`typescript/survey`](../typescript/survey) reads a repository with the TypeScript
compiler and classifies every exported function that makes at least one decision.
A function counts as covered only if everything it reaches is covered. It never
runs code from the repositories it reads.

The numbers below come from 21 public repositories and 22,652 functions.
"Pure" functions (5,701) compute a result from their inputs, without I/O, async,
object state or third-party calls. Those are the natural proof targets.

| Reached | All functions | Pure functions |
|---|---:|---:|
| Milestone 2: core language | 7% | 27% |
| Milestone 3: ownership, `this`, `async`, callbacks | 11% | 35% |
| Also with library models | 22% | not measured |

What blocks pure functions, as a share of the 5,701:

| Blocker | Reaches it | Only blocker |
|---|---:|---:|
| Library calls with no model yet, such as `toLowerCase` | 24% | 8% |
| `Object.keys`, `JSON` and other reflection | 23% | 7% |
| Unchecked casts and `any` | 23% | 6% |
| Regular expressions | 15% | 5% |
| Keys that aren't known types | 9% | 3% |
| Aliased mutation | 7% | 1% |
| Fractional numbers | 5% | 2% |

### What this changed

- **The plan's stop condition didn't trigger.** Fractions and aliasing are not what
  holds pure functions back, so binary64 numbers and a heap model stay later.
- **Library models move earlier.** They matter more than classes or `async` for pure
  code, so a models milestone goes between milestones 2 and 3.
- **Pure logic is the honest target.** ProofCI covers most of a code base's kernels
  long before it covers the code around them, and that's where proofs pay off.
- **Casts can become listed assumptions.** A downcast can't be checked, but a report
  can say that a result depends on it. That is worth trying before rejecting them.

### What the translator accepts today

The table above is what a finished subset would reach. `survey/try.mjs` runs the real
translator on the pure functions of nine of those repositories instead. Today it
accepts 82 of 1,457, about 6%. Acceptance only means the translator produced Lean: of
36 accepted functions that were also compiled, 35 built. The failures are now a long tail, and most of it is
about mapping TypeScript's types onto Lean's: recursive types, generic types,
untagged unions, `any` and `unknown`.
`try.mjs` also prints the commonest hint for each reason, which is how the hints for
the frequent reasons are checked.

### Limits of these numbers

- The classifier is heuristic. It under-counts aliasing, because it doesn't follow
  values stored in collections and mutated later.
- Dependencies weren't installed, so some types are unresolved. That inflates casts
  from `any` and third-party calls. The check installs them now; the survey doesn't.
- `Pure` still includes plumbing that nobody would prove.
- The repositories were hand-picked, and each is sampled to 1,500 files.
- Library internals skew low: `immer` and `zod` are metaprogramming by nature.

Reproduce it with:

```sh
cd typescript && npm ci --ignore-scripts
node --max-old-space-size=8192 survey/run.mjs <repository> <output.json>
python3 survey/report.py <directory of outputs>
```

## Getting to full TypeScript

"Full" can't mean every program. `eval`, `Proxy` and reflection on unknown objects
have no useful proofs. The realistic goal is that every function gets a sound verdict,
pure logic can usually be proved, and everything else becomes a listed assumption.

The current design maps each TypeScript type to a Lean type, which is why each new
type shape is a new feature. The plan is to add a second path that doesn't need that:

1. **Finish the cheap wins.** Records and tagged unions, generic or recursive, already have a bridge. Packages are already installed for their types, and `unsupported`
   says how to fix the code.
2. **Try a dynamic path.** Translate to a single Lean type of JavaScript values plus an
   explicit heap, so TypeScript types become preconditions. That one change covers
   unions, `unknown`, aliasing, classes and closures. The typed path stays as the fast
   path. The [spike](../spike/dynamic/README.md) says go: real functions the typed path
   rejects translate, match Node and can be proved, and one tactic steps through generated
   code, so straight-line proofs are as short as typed ones. The opt-in
   [advisory dynamic-union pilot](dynamic-union-pilot.md) exercises that path in CI without
   changing the required verdict. Loops need invariants, as on
   the typed path.
3. **Fill in the runtime.** Library models, promises as an event queue, and binary64
   numbers with safe integers as lemmas on top.
4. **Prove the translation.** Generate a proof, per function, that the typed output
   matches the dynamic semantics, so the translator leaves the trusted base. The [spike](../spike/dynamic/README.md#step-4-the-typed-view-equals-the-dynamic-one)
   generates such proofs, stepping both sides together with one lemma per typed operation,
   and they reject wrong typed views. It proves 71 of 75 generated bridges (127 functions
   tried), including `/`, the array callbacks, optional fields, nullable tests and all
   loop forms. The rest is product work: running it in the action and comparing `dyn.mjs`
   with Node on every function it proves.
