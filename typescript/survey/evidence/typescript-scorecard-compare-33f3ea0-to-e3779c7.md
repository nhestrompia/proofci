# TypeScript scorecard comparison

Before: revision `33f3ea0bee8f2c195d0d075f095d9c3c79efaf91`, image `ghcr.io/nhestrompia/proofci-toolchain@sha256:e32e9d4555956b3f63c2c4b23aab3708ff5b4ffee1f9ce7a3d911509c117aad7`
After: revision `e3779c7ce0f990b12d6267465bba2d6fd4626ce0`, image `ghcr.io/nhestrompia/proofci-toolchain@sha256:63ade29ef36d60907204d507967a108dffb7e41aa93b1464e655a9044b47e124`

## Provenance and lock changes

- `proofci_revision`: `33f3ea0bee8f2c195d0d075f095d9c3c79efaf91` → `e3779c7ce0f990b12d6267465bba2d6fd4626ce0`
- `image`: `ghcr.io/nhestrompia/proofci-toolchain@sha256:e32e9d4555956b3f63c2c4b23aab3708ff5b4ffee1f9ce7a3d911509c117aad7` → `ghcr.io/nhestrompia/proofci-toolchain@sha256:63ade29ef36d60907204d507967a108dffb7e41aa93b1464e655a9044b47e124`
- `image_digest`: `sha256:e32e9d4555956b3f63c2c4b23aab3708ff5b4ffee1f9ce7a3d911509c117aad7` → `sha256:63ade29ef36d60907204d507967a108dffb7e41aa93b1464e655a9044b47e124`
- `lock_sha256`: `a9cf2f41a666531e9436b60ab3fcbdffefaf670db13d00765bd57228f2cce90d` → `1174d6b8cafdae9d0adcd90c17487cb01ed120e29bf898367d491ba4eec4ccd1`

## Aggregate stage deltas

Rows are exact per-function transitions over functions present in both artifacts. `yes → skipped/unadopted` is reported as inconclusive evidence loss, not as a regression; `yes → no/timeout/unavailable` is a regression.

| Stage | Common rows | Before yes | After yes | Δ yes | Δ fraction | Gained | Regressed | Positive→inconclusive |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `attempted` | 137 | 137 | 137 | +0 | +0.0000 | 0 | 0 | 0 |
| `translated` | 137 | 10 | 11 | +1 | +0.0073 | 1 | 0 | 0 |
| `compiled` | 137 | 10 | 11 | +1 | +0.0073 | 1 | 0 | 0 |
| `bridge_proved` | 137 | 6 | 6 | +0 | +0.0000 | 0 | 0 | 0 |
| `node_compared` | 137 | 9 | 11 | +2 | +0.0146 | 2 | 0 | 0 |
| `protected_required` | 137 | 9 | 9 | +0 | +0.0000 | 0 | 0 | 0 |

## Workload stage deltas

| Workload | Translated Δ | Compiled Δ | Bridge proved Δ | Node compared Δ | Protected required Δ | Inventory Δ | Sample |
|---|---:|---:|---:|---:|---:|---:|---|
| `upstream-uniswap-liquidity-launcher` | +1 | +1 | +0 | +2 | +0 | +0 | 32 common |
| `upstream-remeda` | +0 | +0 | +0 | +0 | +0 | +0 | 32 common |
| `overlay-uniswap-sdk` | +0 | +0 | +0 | +0 | +0 | +0 | 3 common |
| `overlay-remeda-purry` | +0 | +0 | +0 | +0 | +0 | +0 | 3 common |
| `synthetic-ledger-control` | +0 | +0 | +0 | +0 | +0 | +0 | 3 common |
| `upstream-typebox-validation` | +0 | +0 | +0 | +0 | +0 | +0 | 32 common |
| `upstream-elysia-backend` | +0 | +0 | +0 | +0 | +0 | +0 | 32 common |

## Regression gate

- Stage regressions (`yes → no/timeout/unavailable`): **0**
- Newly differing comparable Node inputs: **0**
- Gate result: **PASS**

## Aggregate Node input coverage and parity

- Row coverage: 9 → 11 rows (+2; fraction +0.0146)
- Measured input coverage: 2044/2400 → 2444/2800 (fraction +0.0212)
- Comparable input parity: 2044/2044 → 2444/2444 matched (fraction +0.0000)
- Differed inputs: 0 → 0 (+0)

## Newly gained functions

`upstream-uniswap-liquidity-launcher` `src/instantLaunchFees.ts::creatorFeesAccumulated` `translated` (no → yes); `upstream-uniswap-liquidity-launcher` `src/instantLaunchFees.ts::creatorFeesAccumulated` `compiled` (skipped → yes); `upstream-uniswap-liquidity-launcher` `src/addresses.ts::selectTokenFactory` `node_compared` (unavailable → yes); `upstream-uniswap-liquidity-launcher` `src/instantLaunchFees.ts::creatorFeesAccumulated` `node_compared` (skipped → yes)

## Regressed functions

none

## Node input coverage and parity deltas

| Workload | Rows compared | Inputs measured | Comparable inputs matched | Differed inputs | Newly differing inputs |
|---|---:|---:|---:|---:|---:|
| `upstream-uniswap-liquidity-launcher` | 0 → 2 (+2) | 0/0 → 400/400 (fraction n/a) | 0/0 → 400/400 (fraction n/a) | +0 | 0 |
| `upstream-remeda` | 0 → 0 (+0) | 0/0 → 0/0 (fraction n/a) | 0/0 → 0/0 (fraction n/a) | +0 | 0 |
| `overlay-uniswap-sdk` | 3 → 3 (+0) | 544/600 → 544/600 (fraction +0.0000) | 544/544 → 544/544 (fraction +0.0000) | +0 | 0 |
| `overlay-remeda-purry` | 3 → 3 (+0) | 979/1200 → 979/1200 (fraction +0.0000) | 979/979 → 979/979 (fraction +0.0000) | +0 | 0 |
| `synthetic-ledger-control` | 3 → 3 (+0) | 521/600 → 521/600 (fraction +0.0000) | 521/521 → 521/521 (fraction +0.0000) | +0 | 0 |
| `upstream-typebox-validation` | 0 → 0 (+0) | 0/0 → 0/0 (fraction n/a) | 0/0 → 0/0 (fraction n/a) | +0 | 0 |
| `upstream-elysia-backend` | 0 → 0 (+0) | 0/0 → 0/0 (fraction n/a) | 0/0 → 0/0 (fraction n/a) | +0 | 0 |

## Blocker shifts

- `upstream-uniswap-liquidity-launcher` first blocker: 1 → 0 (-1; shrank) `no`: src/instantLaunchFees.ts:N: only a built-in error class, or a subclass whose constructor is just `_`, can be thrown
- `upstream-uniswap-liquidity-launcher` bridge after compile: 0 → 1 (+1; grew) `no`: the bridge could not be generated: unknown name BigInt
- `upstream-uniswap-liquidity-launcher` Node after compile: 1 → 0 (-1; shrank) `unavailable`: the Node process that runs the comparison exited with status N; its last output was: e (file:///opt/proofci/typescript/differential.mjs:N:N) at differential (file:///opt/proofci/ty
- `upstream-remeda` first blocker: 0 → 1 (+1; grew) `no`: src/takeLastWhile.ts:N: this code turns off compiler errors with a `_` comment
- `upstream-remeda` first blocker: 0 → 1 (+1; grew) `no`: src/swapProps.ts:N: the type `_` is not supported yet
- `upstream-remeda` first blocker: 1 → 0 (-1; shrank) `no`: src/swapProps.ts:N: empty records are not supported
- `upstream-remeda` first blocker: 1 → 0 (-1; shrank) `no`: src/sum.ts:N: this type is not supported yet
- `upstream-remeda` first blocker: 0 → 1 (+1; grew) `no`: src/sum.ts:N: this code turns off compiler errors with a `_` comment
- `upstream-remeda` first blocker: 1 → 0 (-1; shrank) `no`: src/sortBy.ts:N: the type `_` is not supported yet
- `upstream-remeda` first blocker: 0 → 1 (+1; grew) `no`: src/sortBy.ts:N: rest parameters are not supported yet
- `upstream-remeda` first blocker: 0 → 1 (+1; grew) `no`: src/purry.ts:N: this code turns off compiler errors with a `_` comment
- `upstream-typebox-validation` first blocker: 4 → 0 (-4; shrank) `no`: src/syntax/mapping.ts:N: the type `_` is not supported yet
- `upstream-typebox-validation` first blocker: 0 → 4 (+4; grew) `no`: src/syntax/mapping.ts:N: add a return type of `_`: functions a guarantee reaches must write out their types
- `upstream-typebox-validation` first blocker: 3 → 2 (-1; shrank) `no`: src/type/sets/set.ts:N: the type `_` is not supported yet
- `upstream-typebox-validation` first blocker: 0 → 1 (+1; grew) `no`: src/type/sets/set.ts:N: `_` is changed in place, so it must start as a new array or object
- `upstream-typebox-validation` first blocker: 0 → 1 (+1; grew) `no`: src/type/recursive/recursive.ts:N: this write is not supported yet
- `upstream-typebox-validation` first blocker: 1 → 0 (-1; shrank) `no`: src/type/recursive/recursive.ts:N: empty records are not supported
- `upstream-typebox-validation` first blocker: 1 → 0 (-1; shrank) `no`: src/parser/runtime/types.ts:N: the type `_` is not supported yet
- `upstream-typebox-validation` first blocker: 0 → 1 (+1; grew) `no`: src/parser/runtime/types.ts:N: rest parameters are not supported yet
- `upstream-elysia-backend` first blocker: 5 → 1 (-4; shrank) `no`: src/utils.ts:N: the type `_` is not supported yet
- `upstream-elysia-backend` first blocker: 0 → 4 (+4; grew) `no`: src/schema.ts:N: this code turns off compiler errors with a `_` comment
- `upstream-elysia-backend` first blocker: 0 → 3 (+3; grew) `no`: src/utils.ts:N: `_` is changed in place, but it may be shared with the caller
- `upstream-elysia-backend` first blocker: 1 → 3 (+2; grew) `no`: src/utils.ts:N: add a return type of `_`: functions a guarantee reaches must write out their types
- `upstream-elysia-backend` first blocker: 2 → 0 (-2; shrank) `no`: src/schema.ts:N: the type `_` is not supported yet
- `upstream-elysia-backend` first blocker: 0 → 2 (+2; grew) `no`: src/adapter/utils.ts:N: add a return type of `_`: functions a guarantee reaches must write out their types
- `upstream-elysia-backend` first blocker: 1 → 0 (-1; shrank) `no`: src/ws/index.ts:N: this use of a generic type has no arguments to read
- `upstream-elysia-backend` first blocker: 0 → 1 (+1; grew) `no`: src/ws/index.ts:N: add a return type of `_`: functions a guarantee reaches must write out their types

## Latency deltas

| Workload | Metric | Median Δ s | p90 Δ s | Max Δ s | n Δ |
|---|---|---:|---:|---:|---:|
| `upstream-uniswap-liquidity-launcher` | `bridge_batch_wall` | -72.669 | -70.175 | -70.175 | +1 |
| `upstream-uniswap-liquidity-launcher` | `bridge_proved_per_function` | -62.400 | -62.400 | -62.400 | +0 |
| `upstream-uniswap-liquidity-launcher` | `compile_batch_wall` | -157.141 | -152.896 | -152.896 | +1 |
| `upstream-uniswap-liquidity-launcher` | `node_batch_wall` | +3.273 | +3.967 | +3.967 | +1 |
| `upstream-uniswap-liquidity-launcher` | `translation_batch_wall` | +0.817 | -5.677 | -7.141 | -16 |
| `upstream-remeda` | `bridge_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-remeda` | `bridge_proved_per_function` | n/a | n/a | n/a | +0 |
| `upstream-remeda` | `compile_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-remeda` | `node_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-remeda` | `translation_batch_wall` | +0.655 | +0.467 | -0.899 | -32 |
| `overlay-uniswap-sdk` | `bridge_batch_wall` | +1.519 | +1.519 | +1.519 | +0 |
| `overlay-uniswap-sdk` | `bridge_proved_per_function` | +1.300 | +1.300 | +1.300 | +0 |
| `overlay-uniswap-sdk` | `compile_batch_wall` | +33.277 | +33.277 | +33.277 | +0 |
| `overlay-uniswap-sdk` | `node_batch_wall` | +11.395 | +11.395 | +11.395 | +0 |
| `overlay-uniswap-sdk` | `translation_batch_wall` | +0.319 | +0.319 | +0.319 | +0 |
| `overlay-remeda-purry` | `bridge_batch_wall` | +76.096 | +76.096 | +76.096 | +0 |
| `overlay-remeda-purry` | `bridge_proved_per_function` | +69.800 | +74.000 | +74.000 | +0 |
| `overlay-remeda-purry` | `compile_batch_wall` | +19.370 | +19.370 | +19.370 | +0 |
| `overlay-remeda-purry` | `node_batch_wall` | +9.454 | +9.454 | +9.454 | +0 |
| `overlay-remeda-purry` | `translation_batch_wall` | +1.240 | +1.240 | +1.240 | +0 |
| `synthetic-ledger-control` | `bridge_batch_wall` | +2.978 | +2.978 | +2.978 | +0 |
| `synthetic-ledger-control` | `bridge_proved_per_function` | +2.800 | +2.800 | +2.800 | +0 |
| `synthetic-ledger-control` | `compile_batch_wall` | +1.733 | +1.733 | +1.733 | +0 |
| `synthetic-ledger-control` | `node_batch_wall` | +6.971 | +6.971 | +6.971 | +0 |
| `synthetic-ledger-control` | `translation_batch_wall` | +0.150 | +0.150 | +0.150 | +0 |
| `upstream-typebox-validation` | `bridge_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-typebox-validation` | `bridge_proved_per_function` | n/a | n/a | n/a | +0 |
| `upstream-typebox-validation` | `compile_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-typebox-validation` | `node_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-typebox-validation` | `translation_batch_wall` | +0.176 | +0.519 | -5.059 | -32 |
| `upstream-elysia-backend` | `bridge_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-elysia-backend` | `bridge_proved_per_function` | n/a | n/a | n/a | +0 |
| `upstream-elysia-backend` | `compile_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-elysia-backend` | `node_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-elysia-backend` | `translation_batch_wall` | -0.054 | -1.003 | -5.766 | -32 |
