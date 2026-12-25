# TypeScript scorecard comparison

Before: revision `46d45088b3f3789d004cf519d66ba307172facbb`, image `proofci-6c:base-46d4508`
After: revision `6f2d32adae248d27c8a1de0d591c0b61324daac4`, image `proofci-6c:after-6f2d32a`

## Provenance and lock changes

- `proofci_revision`: `46d45088b3f3789d004cf519d66ba307172facbb` → `6f2d32adae248d27c8a1de0d591c0b61324daac4`
- `image`: `proofci-6c:base-46d4508` → `proofci-6c:after-6f2d32a`
- `image_digest`: `sha256:6b60d712e2d1e16274f89d9baa261d85e0a959146949422ad1df6f2f079185f9` → `sha256:39495720a8ace0dcb28ef04bf14f73465bb422617d34a0d994da34811a793574`
- `lock_sha256`: `fb2f3e2ad732bb74bb023442f814e32b98078fe8147456fe00ee0f8b18175eb0` → `da0d3a20056074fb6e844c61ce04f7e735b1982b18c12da46aa27b3781a07610`

## Aggregate stage deltas

Rows are exact per-function transitions over functions present in both artifacts. `yes → skipped/unadopted` is reported as inconclusive evidence loss, not as a regression; `yes → no/timeout/unavailable` is a regression.

| Stage | Common rows | Before yes | After yes | Δ yes | Δ fraction | Gained | Regressed | Positive→inconclusive |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `attempted` | 32 | 32 | 32 | +0 | +0.0000 | 0 | 0 | 0 |
| `translated` | 32 | 0 | 0 | +0 | +0.0000 | 0 | 0 | 0 |
| `compiled` | 32 | 0 | 0 | +0 | +0.0000 | 0 | 0 | 0 |
| `bridge_proved` | 32 | 0 | 0 | +0 | +0.0000 | 0 | 0 | 0 |
| `node_compared` | 32 | 0 | 0 | +0 | +0.0000 | 0 | 0 | 0 |
| `protected_required` | 32 | 0 | 0 | +0 | +0.0000 | 0 | 0 | 0 |

## Workload stage deltas

| Workload | Translated Δ | Compiled Δ | Bridge proved Δ | Node compared Δ | Protected required Δ | Inventory Δ | Sample |
|---|---:|---:|---:|---:|---:|---:|---|
| `upstream-colord` | +0 | +0 | +0 | +0 | +0 | +0 | 32 common |

## Regression gate

- Stage regressions (`yes → no/timeout/unavailable`): **0**
- Newly differing comparable Node inputs: **0**
- Gate result: **PASS**

## Aggregate Node input coverage and parity

- Row coverage: 0 → 0 rows (+0; fraction +0.0000)
- Measured input coverage: 0/0 → 0/0 (fraction n/a)
- Comparable input parity: 0/0 → 0/0 matched (fraction n/a)
- Differed inputs: 0 → 0 (+0)

## Newly gained functions

none

## Regressed functions

none

## Node input coverage and parity deltas

| Workload | Rows compared | Inputs measured | Comparable inputs matched | Differed inputs | Newly differing inputs |
|---|---:|---:|---:|---:|---:|
| `upstream-colord` | 0 → 0 (+0) | 0/0 → 0/0 (fraction n/a) | 0/0 → 0/0 (fraction n/a) | +0 | 0 |

## Blocker shifts

No blocker category changed.

## Latency deltas

| Workload | Metric | Median Δ s | p90 Δ s | Max Δ s | n Δ |
|---|---|---:|---:|---:|---:|
| `upstream-colord` | `bridge_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-colord` | `bridge_proved_per_function` | n/a | n/a | n/a | +0 |
| `upstream-colord` | `compile_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-colord` | `node_batch_wall` | n/a | n/a | n/a | +0 |
| `upstream-colord` | `translation_batch_wall` | -0.002 | -0.260 | -0.260 | +0 |
