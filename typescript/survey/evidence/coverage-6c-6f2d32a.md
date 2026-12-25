# TypeScript coverage from scorecard blockers (6f2d32a)

Before is main 46d4508 (`typescript-scorecard-baseline-46d4508.*`). After is
6f2d32a (`typescript-scorecard-after-6f2d32a.*`). Both were measured on the same
frozen lock inputs, and only the ProofCI revision and image differ
(`scorecard-*-46d4508.lock.json`, `scorecard-after-6f2d32a.lock.json`). Each image
is that revision built over the pinned release toolchain
(`ghcr.io/nhestrompia/proofci-toolchain@sha256:63ade29e…`). Every measurement
container ran with `PROOFCI_SCORECARD_LIMITS=memory=3g,cpus=2`. The one exception
is the protection stage's `proofci local` run, which keeps its own 8 GiB cap in
both runs. No run was killed for memory.

## Frozen samples

| Workload | Translated | Compiled | Bridge proved | Node compared | Node inputs agree / differ |
|---|---|---|---|---|---|
| upstream-uniswap-liquidity-launcher | 2 → 2 /32 | 2 → 2 | 1 → 1 | 2 → 2 | 400 → 400 / 0 |
| upstream-remeda | 0 → 1 /32 | 0 → 1 | 0 → 0 | 0 → 1 | 0 → 200 / 0 |
| upstream-typebox-validation | 0 → 4 /32 | 0 → 4 | 0 → 0 | 0 → 4 | 0 → 800 / 0 |
| upstream-elysia-backend | 0 → 2 /32 | 0 → 2 | 0 → 0 | 0 → 2 | 0 → 400 / 0 |
| overlay-uniswap-sdk | 3 → 3 /3 | 3 → 3 | 2 → 2 | 3 → 3 | 544 → 544 / 0 |
| overlay-remeda-purry | 3 → 3 /3 | 3 → 3 | 0 → 0 | 3 → 3 | 979 → 979 / 0 |
| synthetic-ledger-control | 3 → 3 /3 | 3 → 3 | 3 → 3 | 3 → 3 | 522 → 522 / 0 |

`compare --fail-on-regression` passes: 0 stage regressions and 0 newly differing
inputs (`typescript-scorecard-compare-46d4508-to-6f2d32a.*`).

None of the new rows are bridge-proved. Their bridges can't be generated yet:

- remeda `isDate` and typebox `IsInt32Array`/`IsUint16Array`: Core has no
  `instanceof`.
- typebox `IsObject`/`IsString`: Core has no `unknown` encoding.
- elysia `bracketPairRange`/`bracketPairRangeReverse`: they return a tuple,
  which Core has no encoding for.

The three gaps-corpus functions that use the new loop and enum forms
(`roundingStep`, `drainSteps`, `firstAbove`) do bridge-prove.

Latency, counting every attempt that recorded seconds: compile median 2.6 s →
0.8 s, p95 6.1 s → 1.1 s. Bridge median 9.5 s → 5.9 s, p95 142.6 s → 12.1 s. The
bridge change is not from this work. The unchanged synthetic-ledger bridges took
118–167 s in the baseline and 8–11 s here, so the baseline ran under heavier
contention from other Lean jobs on the shared VM.

## Held out: colord

`upstream-colord` is colord v2.14.1 (`6f98b808…`): 106 functions, 32 sampled,
pinned after the ranking and never used for it. The result is 0 → 0 of 32 at
every stage, with no regressions (`*-heldout-colord-*`). Its first blockers are
untouched by this work. 20 of the 32 stop at record intersections
(`WithAlpha<O> = O & { a: number }`). The rest stop at destructuring patterns,
in-place writes and the return-type policy.

## Single-blocker ranking

Host `survey/reach.mjs` on the frozen samples at 46d4508 (all denominator
functions in brackets). "single" counts the functions that this blocker alone
stops.

| Workload | Blocker | Single, sample [all] | Taken |
|---|---|---|---|
| uniswap | callee with no source in the package (viem) | 4 [10] | no: needs a model of viem or stated assumptions |
| uniswap | `[]` on a non-array (`Partial<Record<number, V>>` tables) | 3 [3] | no: the tables are built with viem's `getAddress`, which hides the next blocker |
| remeda | `purryWithLazyN` dispatch | 2 [10] | yes |
| remeda | overloads that pick no call form (`isDeepEqual`, `isStrictEqual`, `sortedIndexBy`) | 3 [3] | partly: same-arity variants that differ only in types (`add`) are now modelled, but these three still refuse and also need conditional types or `NoInfer` |
| elysia | `for (; test; update)` | 2 [2] | yes |
| typebox | `unknown` read by type tests | 0 single, 375 present | yes, for its large reach |
| several | numeric `enum` members | — | yes, with the loop work |
| typebox, elysia | return-type policy | 1 + 3 [2 + 7] | no: out of scope |

Single-blocker reach can overstate a blocker when a refusal stops the
measurement early. With `purryWithLazyN` accepted, all ten remeda functions that
use it stop at blockers inside their generic workers (`T[number]`,
`T extends {}`, `@ts-` comments), so it unlocks 0 functions on its own.

After the changes, the functions blocked only by the policy that functions a
guarantee reaches must write out their types are: 4 sampled (elysia 3, typebox
1), and 10 across all denominator functions (elysia 7, typebox 3). The policy is
unchanged.

## Soundness gates (in the after image)

- **numeric enums, `for (;;)`:** the three new gaps bridges check with only
  `propext`, `Classical.choice` and `Quot.sound`. `mutate.py` planted 16 wrong
  views and all 16 fail. The 90 gaps bridges on main and the 35 rem bridges
  regenerate byte-identically.
- **`unknown` guards:** a four-function example (`IsString`, `IsObject`,
  `IsUint16Array`, `Describe`) agrees with Node on 800 of 800 results, and all
  four guarantees are verified. A hook that seeded the wrong built-in class and
  the wrong `typeof` literal is caught by the Node comparison. Inputs come only
  from a pool that covers every `typeof` result and built-in class. A replayed
  name outside the pool, or a value with an unreadable prototype chain (a
  revoked proxy), is refused rather than encoded (`differential.test.mjs`).
- **`purryWithLazyN`:** a `firstN` example agrees with Node on 400 of 400 results
  across both call forms, and both guarantees are verified. Its bridge is
  generated now, but it stops at the return, like every `purryN` overlay bridge
  in the baseline. Two seeded wrong views are caught. A data-last form that
  drops its argument gives 135 disagreements, all on `f(n)(data)`. An
  off-by-one slice gives 101, on the data-first form.
