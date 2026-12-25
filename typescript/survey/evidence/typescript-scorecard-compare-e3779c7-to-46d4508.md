# TypeScript scorecard comparison

Before: revision `e3779c7ce0f990b12d6267465bba2d6fd4626ce0`, image `ghcr.io/nhestrompia/proofci-toolchain@sha256:63ade29ef36d60907204d507967a108dffb7e41aa93b1464e655a9044b47e124`
After: revision `46d45088b3f3789d004cf519d66ba307172facbb`, image `proofci-6c:base-46d4508`

## Provenance and lock changes

- `proofci_revision`: `e3779c7ce0f990b12d6267465bba2d6fd4626ce0` → `46d45088b3f3789d004cf519d66ba307172facbb`
- `image`: `ghcr.io/nhestrompia/proofci-toolchain@sha256:63ade29ef36d60907204d507967a108dffb7e41aa93b1464e655a9044b47e124` → `proofci-6c:base-46d4508`
- `image_digest`: `sha256:63ade29ef36d60907204d507967a108dffb7e41aa93b1464e655a9044b47e124` → `sha256:6b60d712e2d1e16274f89d9baa261d85e0a959146949422ad1df6f2f079185f9`
- `lock_sha256`: `1174d6b8cafdae9d0adcd90c17487cb01ed120e29bf898367d491ba4eec4ccd1` → `80a18fb8023fb0449000265979530b0cb676151010240a33ac1b64d664559664`

## Aggregate stage deltas

Rows are exact per-function transitions over functions present in both artifacts. `yes → skipped/unadopted` is reported as inconclusive evidence loss, not as a regression; `yes → no/timeout/unavailable` is a regression.

| Stage | Common rows | Before yes | After yes | Δ yes | Δ fraction | Gained | Regressed | Positive→inconclusive |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `attempted` | 137 | 137 | 137 | +0 | +0.0000 | 0 | 0 | 0 |
| `translated` | 137 | 11 | 11 | +0 | +0.0000 | 0 | 0 | 0 |
| `compiled` | 137 | 11 | 11 | +0 | +0.0000 | 0 | 0 | 0 |
| `bridge_proved` | 137 | 6 | 6 | +0 | +0.0000 | 0 | 0 | 0 |
| `node_compared` | 137 | 11 | 11 | +0 | +0.0000 | 0 | 0 | 0 |
| `protected_required` | 137 | 9 | 9 | +0 | +0.0000 | 0 | 0 | 0 |

## Workload stage deltas

| Workload | Translated Δ | Compiled Δ | Bridge proved Δ | Node compared Δ | Protected required Δ | Inventory Δ | Sample |
|---|---:|---:|---:|---:|---:|---:|---|
| `upstream-uniswap-liquidity-launcher` | +0 | +0 | +0 | +0 | +0 | +0 | 32 common |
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

- Row coverage: 11 → 11 rows (+0; fraction +0.0000)
- Measured input coverage: 2444/2800 → 2445/2800 (fraction +0.0004)
- Comparable input parity: 2444/2444 → 2445/2445 matched (fraction +0.0000)
- Differed inputs: 0 → 0 (+0)

## Newly gained functions

none

## Regressed functions

none

## Node input coverage and parity deltas

| Workload | Rows compared | Inputs measured | Comparable inputs matched | Differed inputs | Newly differing inputs |
|---|---:|---:|---:|---:|---:|
| `upstream-uniswap-liquidity-launcher` | 2 → 2 (+0) | 400/400 → 400/400 (fraction +0.0000) | 400/400 → 400/400 (fraction +0.0000) | +0 | 0 |
| `upstream-remeda` | 0 → 0 (+0) | 0/0 → 0/0 (fraction n/a) | 0/0 → 0/0 (fraction n/a) | +0 | 0 |
| `overlay-uniswap-sdk` | 3 → 3 (+0) | 544/600 → 544/600 (fraction +0.0000) | 544/544 → 544/544 (fraction +0.0000) | +0 | 0 |
| `overlay-remeda-purry` | 3 → 3 (+0) | 979/1200 → 979/1200 (fraction +0.0000) | 979/979 → 979/979 (fraction +0.0000) | +0 | 0 |
| `synthetic-ledger-control` | 3 → 3 (+0) | 521/600 → 522/600 (fraction +0.0017) | 521/521 → 522/522 (fraction +0.0000) | +0 | 0 |
| `upstream-typebox-validation` | 0 → 0 (+0) | 0/0 → 0/0 (fraction n/a) | 0/0 → 0/0 (fraction n/a) | +0 | 0 |
| `upstream-elysia-backend` | 0 → 0 (+0) | 0/0 → 0/0 (fraction n/a) | 0/0 → 0/0 (fraction n/a) | +0 | 0 |

## Blocker shifts

- `upstream-uniswap-liquidity-launcher` first blocker: 0 → 4 (+4; grew) `no`: ../../node_modules/.bun/viem@N.N.N+1fb4c65d43e298b9/node_modules/viem/_types/clients/createClient.d.ts:N: the type `_` is not supported yet
- `upstream-uniswap-liquidity-launcher` first blocker: 8 → 5 (-3; shrank) `no`: src/reads.ts:N: the type `_` is not supported yet
- `upstream-uniswap-liquidity-launcher` first blocker: 1 → 0 (-1; shrank) `no`: src/instantLaunch.ts:N: this call isn't to a function the translator can see
- `upstream-uniswap-liquidity-launcher` first blocker: 1 → 0 (-1; shrank) `no`: src/instantLaunch.ts:N: the type `_` is not supported yet
- `upstream-uniswap-liquidity-launcher` first blocker: 0 → 1 (+1; grew) `no`: src/instantLaunch.ts:N: `_` is not supported on tuples yet
- `upstream-uniswap-liquidity-launcher` first blocker: 1 → 0 (-1; shrank) `no`: src/config/blocks.ts:N: only a variable or field can be tested against null for now
- `upstream-uniswap-liquidity-launcher` first blocker: 0 → 1 (+1; grew) `no`: src/config/blocks.ts:N: `_` is only supported on arrays for now
- `upstream-uniswap-liquidity-launcher` bridge after compile: 0 → 1 (+1; grew) `no`: the bridge theorem did not check: (lean.unknownIdentifier): Unknown identifier `_`
- `upstream-uniswap-liquidity-launcher` bridge after compile: 1 → 0 (-1; shrank) `no`: the bridge could not be generated: unknown name BigInt
- `upstream-remeda` first blocker: 1 → 0 (-1; shrank) `no`: src/hasSubObject.ts:N: `_` returns tuples, which are not supported yet
- `upstream-remeda` first blocker: 0 → 1 (+1; grew) `no`: src/hasSubObject.ts:N: `_` is not supported yet
- `overlay-remeda-purry` bridge after compile: 2 → 3 (+1; grew) `no`: the bridge theorem did not check: STUCK at the return: the returned value did not match; it was last working on the return (Core source: `_`)
- `overlay-remeda-purry` bridge after compile: 1 → 0 (-1; shrank) `no`: the bridge could not be generated: callee rejected: src/divide.ts:N: `_` is used from both safe-integer and double code — give each mode its own copy
- `upstream-typebox-validation` first blocker: 2 → 0 (-2; shrank) `no`: src/type/sets/set.ts:N: the type `_` is not supported yet
- `upstream-typebox-validation` first blocker: 0 → 2 (+2; grew) `no`: src/type/sets/set.ts:N: rest and variadic tuple elements are not supported
- `upstream-elysia-backend` first blocker: 2 → 0 (-2; shrank) `no`: src/sucrose.ts:N: the type `_` is not supported yet
- `upstream-elysia-backend` first blocker: 0 → 2 (+2; grew) `no`: src/sucrose.ts:N: a `_` loop needs a declaration

## Latency deltas

| Workload | Metric | Median Δ s | p90 Δ s | Max Δ s | n Δ |
|---|---|---:|---:|---:|---:|
| `upstream-uniswap-liquidity-launcher` | `bridge_batch_wall` | +7.773 | +7.870 | +7.870 | +0 |
| `upstream-uniswap-liquidity-launcher` | `bridge_proved_per_function` | +3.650 | +5.200 | +5.200 | +1 |
| `upstream-uniswap-liquidity-launcher` | `compile_batch_wall` | -7.909 | -11.742 | -11.742 | +0 |
| `upstream-uniswap-liquidity-launcher` | `node_batch_wall` | +6.090 | +6.172 | +6.172 | +0 |
| `upstream-uniswap-liquidity-launcher` | `translation_batch_wall` | +2.656 | +7.884 | +7.884 | +0 |
| `upstream-remeda` | `bridge_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-remeda` | `bridge_proved_per_function` | n/a | n/a | n/a | +0 |
| `upstream-remeda` | `compile_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-remeda` | `node_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-remeda` | `translation_batch_wall` | +1.980 | +2.947 | +2.947 | +0 |
| `overlay-uniswap-sdk` | `bridge_batch_wall` | +1.924 | +1.924 | +1.924 | +0 |
| `overlay-uniswap-sdk` | `bridge_proved_per_function` | -1.800 | +1.200 | +1.200 | +0 |
| `overlay-uniswap-sdk` | `compile_batch_wall` | -39.185 | -39.185 | -39.185 | +0 |
| `overlay-uniswap-sdk` | `node_batch_wall` | -6.883 | -6.883 | -6.883 | +0 |
| `overlay-uniswap-sdk` | `translation_batch_wall` | +0.058 | +0.058 | +0.058 | +0 |
| `overlay-remeda-purry` | `bridge_batch_wall` | -41.967 | -41.967 | -41.967 | +0 |
| `overlay-remeda-purry` | `bridge_proved_per_function` | -53.150 | -45.200 | -45.200 | +1 |
| `overlay-remeda-purry` | `compile_batch_wall` | -17.966 | -17.966 | -17.966 | +0 |
| `overlay-remeda-purry` | `node_batch_wall` | +78.068 | +78.068 | +78.068 | +0 |
| `overlay-remeda-purry` | `translation_batch_wall` | +0.365 | +0.365 | +0.365 | +0 |
| `synthetic-ledger-control` | `bridge_batch_wall` | +169.891 | +169.891 | +169.891 | +0 |
| `synthetic-ledger-control` | `bridge_proved_per_function` | +113.300 | +161.600 | +161.600 | +0 |
| `synthetic-ledger-control` | `compile_batch_wall` | +2.800 | +2.800 | +2.800 | +0 |
| `synthetic-ledger-control` | `node_batch_wall` | +40.661 | +40.661 | +40.661 | +0 |
| `synthetic-ledger-control` | `translation_batch_wall` | +1.144 | +1.144 | +1.144 | +0 |
| `upstream-typebox-validation` | `bridge_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-typebox-validation` | `bridge_proved_per_function` | n/a | n/a | n/a | +0 |
| `upstream-typebox-validation` | `compile_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-typebox-validation` | `node_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-typebox-validation` | `translation_batch_wall` | +2.491 | +2.669 | +2.669 | +0 |
| `upstream-elysia-backend` | `bridge_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-elysia-backend` | `bridge_proved_per_function` | n/a | n/a | n/a | +0 |
| `upstream-elysia-backend` | `compile_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-elysia-backend` | `node_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-elysia-backend` | `translation_batch_wall` | +2.880 | +3.901 | +3.901 | +0 |
