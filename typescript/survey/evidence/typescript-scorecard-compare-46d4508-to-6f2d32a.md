# TypeScript scorecard comparison

Before: revision `46d45088b3f3789d004cf519d66ba307172facbb`, image `proofci-6c:base-46d4508`
After: revision `6f2d32adae248d27c8a1de0d591c0b61324daac4`, image `proofci-6c:after-6f2d32a`

## Provenance and lock changes

- `proofci_revision`: `46d45088b3f3789d004cf519d66ba307172facbb` → `6f2d32adae248d27c8a1de0d591c0b61324daac4`
- `image`: `proofci-6c:base-46d4508` → `proofci-6c:after-6f2d32a`
- `image_digest`: `sha256:6b60d712e2d1e16274f89d9baa261d85e0a959146949422ad1df6f2f079185f9` → `sha256:39495720a8ace0dcb28ef04bf14f73465bb422617d34a0d994da34811a793574`
- `lock_sha256`: `80a18fb8023fb0449000265979530b0cb676151010240a33ac1b64d664559664` → `4c9e200e18471e7103f8c6bef43bb10bc431303f0655b570c7a93c3783c00d62`

## Aggregate stage deltas

Rows are exact per-function transitions over functions present in both artifacts. `yes → skipped/unadopted` is reported as inconclusive evidence loss, not as a regression; `yes → no/timeout/unavailable` is a regression.

| Stage | Common rows | Before yes | After yes | Δ yes | Δ fraction | Gained | Regressed | Positive→inconclusive |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `attempted` | 137 | 137 | 137 | +0 | +0.0000 | 0 | 0 | 0 |
| `translated` | 137 | 11 | 18 | +7 | +0.0511 | 7 | 0 | 0 |
| `compiled` | 137 | 11 | 18 | +7 | +0.0511 | 7 | 0 | 0 |
| `bridge_proved` | 137 | 6 | 6 | +0 | +0.0000 | 0 | 0 | 0 |
| `node_compared` | 137 | 11 | 18 | +7 | +0.0511 | 7 | 0 | 0 |
| `protected_required` | 137 | 9 | 9 | +0 | +0.0000 | 0 | 0 | 0 |

## Workload stage deltas

| Workload | Translated Δ | Compiled Δ | Bridge proved Δ | Node compared Δ | Protected required Δ | Inventory Δ | Sample |
|---|---:|---:|---:|---:|---:|---:|---|
| `upstream-uniswap-liquidity-launcher` | +0 | +0 | +0 | +0 | +0 | +0 | 32 common |
| `upstream-remeda` | +1 | +1 | +0 | +1 | +0 | +0 | 32 common |
| `overlay-uniswap-sdk` | +0 | +0 | +0 | +0 | +0 | +0 | 3 common |
| `overlay-remeda-purry` | +0 | +0 | +0 | +0 | +0 | +0 | 3 common |
| `synthetic-ledger-control` | +0 | +0 | +0 | +0 | +0 | +0 | 3 common |
| `upstream-typebox-validation` | +4 | +4 | +0 | +4 | +0 | +0 | 32 common |
| `upstream-elysia-backend` | +2 | +2 | +0 | +2 | +0 | +0 | 32 common |

## Regression gate

- Stage regressions (`yes → no/timeout/unavailable`): **0**
- Newly differing comparable Node inputs: **0**
- Gate result: **PASS**

## Aggregate Node input coverage and parity

- Row coverage: 11 → 18 rows (+7; fraction +0.0511)
- Measured input coverage: 2445/2800 → 3845/4200 (fraction +0.0423)
- Comparable input parity: 2445/2445 → 3845/3845 matched (fraction +0.0000)
- Differed inputs: 0 → 0 (+0)

## Newly gained functions

`upstream-remeda` `src/isDate.ts::isDate` `translated` (no → yes); `upstream-remeda` `src/isDate.ts::isDate` `compiled` (skipped → yes); `upstream-remeda` `src/isDate.ts::isDate` `node_compared` (skipped → yes); `upstream-typebox-validation` `src/value/guard/guard.ts::IsInt32Array` `translated` (no → yes); `upstream-typebox-validation` `src/value/guard/guard.ts::IsObject` `translated` (no → yes); `upstream-typebox-validation` `src/value/guard/guard.ts::IsString` `translated` (no → yes); `upstream-typebox-validation` `src/value/guard/guard.ts::IsUint16Array` `translated` (no → yes); `upstream-typebox-validation` `src/value/guard/guard.ts::IsInt32Array` `compiled` (skipped → yes); `upstream-typebox-validation` `src/value/guard/guard.ts::IsObject` `compiled` (skipped → yes); `upstream-typebox-validation` `src/value/guard/guard.ts::IsString` `compiled` (skipped → yes); `upstream-typebox-validation` `src/value/guard/guard.ts::IsUint16Array` `compiled` (skipped → yes); `upstream-typebox-validation` `src/value/guard/guard.ts::IsInt32Array` `node_compared` (skipped → yes); `upstream-typebox-validation` `src/value/guard/guard.ts::IsObject` `node_compared` (skipped → yes); `upstream-typebox-validation` `src/value/guard/guard.ts::IsString` `node_compared` (skipped → yes); `upstream-typebox-validation` `src/value/guard/guard.ts::IsUint16Array` `node_compared` (skipped → yes); `upstream-elysia-backend` `src/sucrose.ts::bracketPairRange` `translated` (no → yes); `upstream-elysia-backend` `src/sucrose.ts::bracketPairRangeReverse` `translated` (no → yes); `upstream-elysia-backend` `src/sucrose.ts::bracketPairRange` `compiled` (skipped → yes); `upstream-elysia-backend` `src/sucrose.ts::bracketPairRangeReverse` `compiled` (skipped → yes); `upstream-elysia-backend` `src/sucrose.ts::bracketPairRange` `node_compared` (skipped → yes); `upstream-elysia-backend` `src/sucrose.ts::bracketPairRangeReverse` `node_compared` (skipped → yes)

## Regressed functions

none

## Node input coverage and parity deltas

| Workload | Rows compared | Inputs measured | Comparable inputs matched | Differed inputs | Newly differing inputs |
|---|---:|---:|---:|---:|---:|
| `upstream-uniswap-liquidity-launcher` | 2 → 2 (+0) | 400/400 → 400/400 (fraction +0.0000) | 400/400 → 400/400 (fraction +0.0000) | +0 | 0 |
| `upstream-remeda` | 0 → 1 (+1) | 0/0 → 200/200 (fraction n/a) | 0/0 → 200/200 (fraction n/a) | +0 | 0 |
| `overlay-uniswap-sdk` | 3 → 3 (+0) | 544/600 → 544/600 (fraction +0.0000) | 544/544 → 544/544 (fraction +0.0000) | +0 | 0 |
| `overlay-remeda-purry` | 3 → 3 (+0) | 979/1200 → 979/1200 (fraction +0.0000) | 979/979 → 979/979 (fraction +0.0000) | +0 | 0 |
| `synthetic-ledger-control` | 3 → 3 (+0) | 522/600 → 522/600 (fraction +0.0000) | 522/522 → 522/522 (fraction +0.0000) | +0 | 0 |
| `upstream-typebox-validation` | 0 → 4 (+4) | 0/0 → 800/800 (fraction n/a) | 0/0 → 800/800 (fraction n/a) | +0 | 0 |
| `upstream-elysia-backend` | 0 → 2 (+2) | 0/0 → 400/400 (fraction n/a) | 0/0 → 400/400 (fraction n/a) | +0 | 0 |

## Blocker shifts

- `upstream-uniswap-liquidity-launcher` first blocker: 5 → 1 (-4; shrank) `no`: src/reads.ts:N: the type `_` is not supported yet
- `upstream-uniswap-liquidity-launcher` first blocker: 0 → 4 (+4; grew) `no`: src/reads.ts:N: `_` is only supported as the type of a function's own parameter, read by `_`, `_` and `_`/`_` tests
- `upstream-uniswap-liquidity-launcher` first blocker: 2 → 0 (-2; shrank) `no`: src/chains.ts:N: reading a module-level `_` or `_`
- `upstream-uniswap-liquidity-launcher` first blocker: 0 → 2 (+2; grew) `no`: src/addresses.ts:N: this function has no source in the package
- `upstream-remeda` first blocker: 1 → 0 (-1; shrank) `no`: src/isEmptyish.ts:N: the type `_` is not supported yet
- `upstream-remeda` first blocker: 0 → 1 (+1; grew) `no`: src/isEmptyish.ts:N: an `_` value is only compared with `_` or `_`
- `upstream-remeda` first blocker: 1 → 0 (-1; shrank) `no`: src/isDate.ts:N: the type `_` is not supported yet
- `upstream-remeda` first blocker: 0 → 1 (+1; grew) `no`: src/intersection.ts:N: this code turns off compiler errors with a `_` comment
- `upstream-remeda` first blocker: 1 → 0 (-1; shrank) `no`: src/intersection.ts:N: `_` is a remeda `_`/`_`-style dispatch helper: its `_` fusion metadata has no model yet
- `upstream-remeda` first blocker: 0 → 1 (+1; grew) `no`: src/dropLast.ts:N: the type `_` is not supported yet
- `upstream-remeda` first blocker: 1 → 0 (-1; shrank) `no`: src/dropLast.ts:N: `_` is a remeda `_`/`_`-style dispatch helper: its `_` fusion metadata has no model yet
- `upstream-remeda` bridge after compile: 0 → 1 (+1; grew) `no`: the bridge could not be generated: `_` other than on a caught error
- `upstream-typebox-validation` first blocker: 8 → 0 (-8; shrank) `no`: src/type/schema/schema.ts:N: the type `_` is not supported yet
- `upstream-typebox-validation` first blocker: 0 → 8 (+8; grew) `no`: src/type/schema/schema.ts:N: `_` is only supported as the type of a function's own parameter, read by `_`, `_` and `_`/`_` tests
- `upstream-typebox-validation` first blocker: 6 → 0 (-6; shrank) `no`: src/value/guard/guard.ts:N: the type `_` is not supported yet
- `upstream-typebox-validation` first blocker: 4 → 0 (-4; shrank) `no`: src/type/guard/type.ts:N: the type `_` is not supported yet
- `upstream-typebox-validation` first blocker: 0 → 3 (+3; grew) `no`: src/type/guard/type.ts:N: a record of dynamic keys is only read and written with string keys
- `upstream-typebox-validation` first blocker: 0 → 1 (+1; grew) `no`: src/value/guard/guard.ts:N: this call isn't to a function the translator can see
- `upstream-typebox-validation` first blocker: 0 → 1 (+1; grew) `no`: src/value/guard/guard.ts:N: a record of dynamic keys is only read and written with string keys
- `upstream-typebox-validation` first blocker: 0 → 1 (+1; grew) `no`: src/type/guard/type.ts:N: `_` is not supported yet
- `upstream-typebox-validation` bridge after compile: 0 → 2 (+2; grew) `no`: the bridge could not be generated: no encoding for unknown
- `upstream-typebox-validation` bridge after compile: 0 → 2 (+2; grew) `no`: the bridge could not be generated: `_` other than on a caught error
- `upstream-elysia-backend` first blocker: 2 → 0 (-2; shrank) `no`: src/sucrose.ts:N: a `_` loop needs a declaration
- `upstream-elysia-backend` bridge after compile: 0 → 2 (+2; grew) `no`: the bridge could not be generated: no encoding for tuple

## Latency deltas

| Workload | Metric | Median Δ s | p90 Δ s | Max Δ s | n Δ |
|---|---|---:|---:|---:|---:|
| `upstream-uniswap-liquidity-launcher` | `bridge_batch_wall` | -4.038 | -6.555 | -6.555 | +0 |
| `upstream-uniswap-liquidity-launcher` | `bridge_proved_per_function` | -3.400 | -4.900 | -4.900 | +0 |
| `upstream-uniswap-liquidity-launcher` | `compile_batch_wall` | -0.047 | -0.415 | -0.415 | +0 |
| `upstream-uniswap-liquidity-launcher` | `node_batch_wall` | -3.515 | -3.831 | -3.831 | +0 |
| `upstream-uniswap-liquidity-launcher` | `translation_batch_wall` | -2.444 | -5.611 | -5.611 | +0 |
| `upstream-remeda` | `bridge_batch_wall` | n/a | n/a | n/a | +1 |
| `upstream-remeda` | `bridge_proved_per_function` | n/a | n/a | n/a | +0 |
| `upstream-remeda` | `compile_batch_wall` | n/a | n/a | n/a | +1 |
| `upstream-remeda` | `node_batch_wall` | n/a | n/a | n/a | +1 |
| `upstream-remeda` | `translation_batch_wall` | -1.522 | -1.838 | -1.838 | +0 |
| `overlay-uniswap-sdk` | `bridge_batch_wall` | +0.741 | +0.741 | +0.741 | +0 |
| `overlay-uniswap-sdk` | `bridge_proved_per_function` | +1.400 | +1.300 | +1.300 | +0 |
| `overlay-uniswap-sdk` | `compile_batch_wall` | -0.419 | -0.419 | -0.419 | +0 |
| `overlay-uniswap-sdk` | `node_batch_wall` | -2.401 | -2.401 | -2.401 | +0 |
| `overlay-uniswap-sdk` | `translation_batch_wall` | -0.255 | -0.255 | -0.255 | +0 |
| `overlay-remeda-purry` | `bridge_batch_wall` | -24.435 | -24.435 | -24.435 | +0 |
| `overlay-remeda-purry` | `bridge_proved_per_function` | -13.500 | -19.900 | -19.900 | +0 |
| `overlay-remeda-purry` | `compile_batch_wall` | -1.741 | -1.741 | -1.741 | +0 |
| `overlay-remeda-purry` | `node_batch_wall` | -75.356 | -75.356 | -75.356 | +0 |
| `overlay-remeda-purry` | `translation_batch_wall` | -0.724 | -0.724 | -0.724 | +0 |
| `synthetic-ledger-control` | `bridge_batch_wall` | -162.750 | -162.750 | -162.750 | +0 |
| `synthetic-ledger-control` | `bridge_proved_per_function` | -110.500 | -155.600 | -155.600 | +0 |
| `synthetic-ledger-control` | `compile_batch_wall` | -4.924 | -4.924 | -4.924 | +0 |
| `synthetic-ledger-control` | `node_batch_wall` | -44.430 | -44.430 | -44.430 | +0 |
| `synthetic-ledger-control` | `translation_batch_wall` | -1.284 | -1.284 | -1.284 | +0 |
| `upstream-typebox-validation` | `bridge_batch_wall` | n/a | n/a | n/a | +1 |
| `upstream-typebox-validation` | `bridge_proved_per_function` | n/a | n/a | n/a | +0 |
| `upstream-typebox-validation` | `compile_batch_wall` | n/a | n/a | n/a | +1 |
| `upstream-typebox-validation` | `node_batch_wall` | n/a | n/a | n/a | +1 |
| `upstream-typebox-validation` | `translation_batch_wall` | -2.530 | -3.344 | -3.344 | +0 |
| `upstream-elysia-backend` | `bridge_batch_wall` | n/a | n/a | n/a | +1 |
| `upstream-elysia-backend` | `bridge_proved_per_function` | n/a | n/a | n/a | +0 |
| `upstream-elysia-backend` | `compile_batch_wall` | n/a | n/a | n/a | +1 |
| `upstream-elysia-backend` | `node_batch_wall` | n/a | n/a | n/a | +1 |
| `upstream-elysia-backend` | `translation_batch_wall` | -2.251 | -2.937 | -2.937 | +0 |
