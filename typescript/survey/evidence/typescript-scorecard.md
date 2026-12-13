# TypeScript coverage scorecard

Measured ProofCI revision `33f3ea0bee8f2c195d0d075f095d9c3c79efaf91` with toolchain `ghcr.io/nhestrompia/proofci-toolchain@sha256:e32e9d4555956b3f63c2c4b23aab3708ff5b4ffee1f9ce7a3d911509c117aad7`.
The historical `82/1457` number is **not comparable** and is not used anywhere in this scorecard.

Cells are independent, not mutually exclusive funnel states. For example, a function can count as both bridge-proved and Node-compared. `unadopted` and `unavailable` are explicit states rather than zero-looking blanks. For Node comparison, row coverage counts every sampled function whose comparison executed, including one that found a disagreement; measured input coverage counts agree plus differ outcomes against every pinned generated input; input parity separately counts matched versus differed comparable inputs, so a differed input is never counted as agreement and an excluded input is never counted as covered.

## Lock digest migration

The raw measurement rows predate the lock-digest correction. They are reused only because the migration record below discloses the original measurement settings and those settings still match the checked-in lock; no measurement outcome was relabeled or rerun.

- Legacy workload-only digest: `9793762a0e98213555ceeaf141c18c5b05d04ded0d02788498b1f44a41476cc0`
- Canonical full-lock digest: `ef440424dfc8fd9de899152bfe07000d69b46d085081db4590ea4fd7892e22f1`
- Migration reason: correct lock digest coverage from the workload list alone to the canonical full lock so measurement-setting drift invalidates evidence reuse

## Denominator and selection

The denominator is a deliberately scoped syntactic inventory: exported non-type function declarations, plus variables initialized directly by a function or arrow, in production `.ts` files below the selected package. It is **not** a claim to inventory the package's whole public API. Test, documentation, example, script, fixture/mock/story, generated, benchmark, declaration, dependency-vendored and build-output files or directories are excluded; so are `.mts`/`.cts`/`.tsx` files, methods, type-only exports, callables created by wrappers or other expressions, re-exports whose implementation lives in another module, and every symlinked file or directory. For `upstream-remeda`, `src/internal/` is also excluded; those helpers can still be translated as callees. The sample is a deterministic hash ordering keyed by the frozen seed and workload id, written to `scorecard.lock.json` before any upstream classification ran.

| Workload | Evidence class | Denominator | Frozen sample | Attempted | Translated | Compiled | Bridge proved | Node compared | Existing required guarantee |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-uniswap-liquidity-launcher | upstream | 105 | 32/105 (30.5%) | 32/32 (100.0%) | 1/32 (3.1%) | 1/32 (3.1%)<br>skipped 31 | 1/32 (3.1%)<br>skipped 31 | 0/32 rows compared (0.0%); no pinned input counts; no comparable inputs<br>skipped 31, unavailable 1 | 0/32 (0.0%)<br>unadopted 32 |
| upstream-remeda | upstream | 163 | 32/163 (19.6%) | 32/32 (100.0%) | 0/32 (0.0%) | 0/32 (0.0%)<br>skipped 32 | 0/32 (0.0%)<br>skipped 32 | 0/32 rows compared (0.0%); no pinned input counts; no comparable inputs<br>skipped 32 | 0/32 (0.0%)<br>unadopted 32 |
| overlay-uniswap-sdk | overlay-fixture | 3 | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 2/3 (66.7%) | 3/3 rows compared (100.0%); 544/600 inputs measured (90.7%); 544/544 comparable inputs matched (100.0%)<br>56 inputs excluded | 3/3 (100.0%) |
| overlay-remeda-purry | overlay-fixture | 3 | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 0/3 (0.0%) | 3/3 rows compared (100.0%); 979/1200 inputs measured (81.6%); 979/979 comparable inputs matched (100.0%)<br>221 inputs excluded | 3/3 (100.0%) |
| synthetic-ledger-control | synthetic | 3 | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 rows compared (100.0%); 521/600 inputs measured (86.8%); 521/521 comparable inputs matched (100.0%)<br>79 inputs excluded | 3/3 (100.0%) |

## Node input coverage and exclusions

These totals are summed from the pinned per-function `cases` across every row, including a row whose generated inputs were wholly excluded. Rows without recorded counts contribute no inputs. `failed` means the model could not evaluate the case. The counts do not distinguish safe-integer limits from other causes, such as an unrepresentable input or division by zero. `skipped` means the Node outcome was unmodelled. Neither kind is an agreement or a disagreement.

| Workload | Rows with input counts | Inputs counted | Measured coverage | Agree | Differ | Failed/model limit | Skipped/unmodelled | Excluded |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-uniswap-liquidity-launcher | 0/32 | 0 | no pinned input counts | 0 | 0 | 0 | 0 | 0 |
| upstream-remeda | 0/32 | 0 | no pinned input counts | 0 | 0 | 0 | 0 | 0 |
| overlay-uniswap-sdk | 3/3 | 600 | 544/600 (90.7%) | 544 | 0 | 56 | 0 | 56 |
| overlay-remeda-purry | 3/3 | 1200 | 979/1200 (81.6%) | 979 | 0 | 221 | 0 | 221 |
| synthetic-ledger-control | 3/3 | 600 | 521/600 (86.8%) | 521 | 0 | 79 | 0 | 79 |

### overlay-uniswap-sdk per-function input exclusions
- `src/phases.ts::getActiveSpendingPhase`: 56/200 generated inputs excluded — 56 outside the model; measured 144/200.

### overlay-remeda-purry per-function input exclusions
- `src/divide.ts::divide`: 221/400 generated inputs excluded — 221 outside the model; measured 179/400.

### synthetic-ledger-control per-function input exclusions
- `src/ledger.ts::calculateFee`: 60/200 generated inputs excluded — 60 outside the model; measured 140/200.
- `src/ledger.ts::sumAmounts`: 16/200 generated inputs excluded — 16 outside the model; measured 184/200.
- `src/ledger.ts::transfer`: 3/200 generated inputs excluded — 3 outside the model; measured 197/200.

Infrastructure-affected Node rows are reported separately and are not counted as input exclusions:
- upstream-uniswap-liquidity-launcher: `src/addresses.ts::selectTokenFactory`

## Dependency installation

| Workload | State | Detail |
|---|---|---|
| upstream-uniswap-liquidity-launcher | installed | bun 1.3.14, scripts disabled, 14 module roots |
| upstream-remeda | installed | npm 11.17.0, scripts disabled, 2 module roots |
| overlay-uniswap-sdk | not-needed | the workload declares no runtime dependency lockfile |
| overlay-remeda-purry | not-needed | the workload declares no runtime dependency lockfile |
| synthetic-ledger-control | not-needed | the workload declares no runtime dependency lockfile |

## Refusal reasons

Reasons are normalized only by folding source locations, quoted names and numbers; no construct is renamed.

### upstream-uniswap-liquidity-launcher
- 8× src/reads.ts:N: the type `_` is not supported yet
- 5× src/encode.ts:N: this function has no source in the package
- 3× /work/batch-N/extract/code/node_modules/.bun/viem@N.N.N+1fb4c65d43e298b9/node_modules/viem/_types/constants/number.d.ts is outside the translated package
- 2× src/chains.ts:N: reading a module-level `_` or `_`
- 2× src/addresses.ts:N: `_` is only supported on arrays for now
- 2× src/salts.ts:N: this function has no source in the package
- 1× src/config/blocks.ts:N: only a variable or field can be tested against null for now
- 1× ../v3-sdk/src/utils/tickMath.ts:N: reading a module-level `_` or `_`
- 1× src/format.ts:N: a double can't be printed yet — format it in the host, or compare against an exact value
- 1× src/instantLaunch.ts:N: this call isn't to a function the translator can see
- 1× src/instantLaunch.ts:N: the type `_` is not supported yet
- 1× src/instantLaunchFees.ts:N: only a built-in error class, or a subclass whose constructor is just `_`, can be thrown

### upstream-remeda
- 1× src/allPass.ts:N: empty records are not supported
- 1× src/anyPass.ts:N: empty records are not supported
- 1× src/clone.ts:N: `_` is changed in place, but it may be shared with the caller
- 1× src/conditional.ts:N: `_` is not a plain field
- 1× src/dropLast.ts:N: the type `_` is not supported yet
- 1× src/dropWhile.ts:N: the type `_` is not supported yet
- 1× src/flat.ts:N: the type `_` is not supported yet
- 1× src/fromKeys.ts:N: this code turns off compiler errors with a `_` comment
- 1× src/hasSubObject.ts:N: `_` returns tuples, which are not supported yet
- 1× src/intersection.ts:N: `_` could itself be `_` or `_`, which a union with them would hide; write `_` to rule that out
- 1× src/isDate.ts:N: the type `_` is not supported yet
- 1× src/isDeepEqual.ts:N: the type `_` is not supported yet

### overlay-uniswap-sdk
No translation refusals in the frozen sample.

### overlay-remeda-purry
No translation refusals in the frozen sample.

### synthetic-ledger-control
No translation refusals in the frozen sample.

## Latency

Bridge values are per function. Batch wall times are operational evidence, not per-function proof latency.

| Scope | n | Median s | p90 s | Max s |
|---|---:|---:|---:|---:|
| upstream-uniswap-liquidity-launcher translation batch | 20 | 2.29 | 9.599 | 11.063 |
| upstream-uniswap-liquidity-launcher compile batch | 1 | 166.169 | 166.169 | 166.169 |
| upstream-uniswap-liquidity-launcher bridge batch | 1 | 75.873 | 75.873 | 75.873 |
| upstream-uniswap-liquidity-launcher Node batch | 1 | 0.507 | 0.507 | 0.507 |
| upstream-uniswap-liquidity-launcher bridge/function | 1 | 66.7 | 66.7 | 66.7 |
| upstream-remeda translation batch | 36 | 1.619 | 2.56 | 3.926 |
| upstream-remeda compile batch | 0 | None | None | None |
| upstream-remeda bridge batch | 0 | None | None | None |
| upstream-remeda Node batch | 0 | None | None | None |
| upstream-remeda bridge/function | 0 | None | None | None |
| overlay-uniswap-sdk translation batch | 1 | 0.436 | 0.436 | 0.436 |
| overlay-uniswap-sdk compile batch | 1 | 7.178 | 7.178 | 7.178 |
| overlay-uniswap-sdk bridge batch | 1 | 5.25 | 5.25 | 5.25 |
| overlay-uniswap-sdk Node batch | 1 | 5.656 | 5.656 | 5.656 |
| overlay-uniswap-sdk bridge/function | 3 | 4.3 | 4.3 | 4.3 |
| overlay-remeda-purry translation batch | 1 | 0.382 | 0.382 | 0.382 |
| overlay-remeda-purry compile batch | 1 | 1.147 | 1.147 | 1.147 |
| overlay-remeda-purry bridge batch | 1 | 5.13 | 5.13 | 5.13 |
| overlay-remeda-purry Node batch | 1 | 10.069 | 10.069 | 10.069 |
| overlay-remeda-purry bridge/function | 2 | 2.75 | 4.2 | 4.2 |
| synthetic-ledger-control translation batch | 1 | 0.792 | 0.792 | 0.792 |
| synthetic-ledger-control compile batch | 1 | 1.53 | 1.53 | 1.53 |
| synthetic-ledger-control bridge batch | 1 | 3.393 | 3.393 | 3.393 |
| synthetic-ledger-control Node batch | 1 | 7.267 | 7.267 | 7.267 |
| synthetic-ledger-control bridge/function | 3 | 2.3 | 2.4 | 2.4 |

## Protection evidence

For fixture workloads, `protected_required` means an already checked-in required `proofci.yaml` guarantee for that exact function reached status `verified` when the pinned verifier ran. The temporary first-adoption harness exits nonzero because it has no prior accepted base state and reports conservative unknown-base downgrades; the raw JSON keeps `passed=false` and the full report rather than hiding that distinction.

| Workload | Required guarantees verified | Harness exit |
|---|---|---|
| overlay-uniswap-sdk | 3/3 | 1 |
| overlay-remeda-purry | 3/3 | 1 |
| synthetic-ledger-control | 3/3 | 1 |

## Uncertainty

Intervals are Wilson 95% intervals for the frozen hash sample treated as a simple random sample. They quantify binomial sampling uncertainty only; they do not cover selection bias in the chosen repositories, installer differences, host load, or the fact that downstream stages are conditional on translation.

| Workload | Translated/sample (95% Wilson) | Bridge-proved/sample | Node rows compared/sample |
|---|---|---|---|
| upstream-uniswap-liquidity-launcher | 1/32 [0.005, 0.157] | 1/32 [0.005, 0.157] | 0/32 [0.000, 0.107] |
| upstream-remeda | 0/32 [0.000, 0.107] | 0/32 [0.000, 0.107] | 0/32 [0.000, 0.107] |
| overlay-uniswap-sdk | 3/3 [0.439, 1.000] | 2/3 [0.208, 0.939] | 3/3 [0.439, 1.000] |
| overlay-remeda-purry | 3/3 [0.439, 1.000] | 0/3 [0.000, 0.561] | 3/3 [0.439, 1.000] |
| synthetic-ledger-control | 3/3 [0.439, 1.000] | 3/3 [0.439, 1.000] | 3/3 [0.439, 1.000] |

## Generated-data drift checks

| Workload | Check | Result | Detail |
|---|---|---|---|
| upstream-uniswap-liquidity-launcher | inventory denominator unchanged | PASS | frozen 105, now 105 |
| upstream-uniswap-liquidity-launcher | inventory hash unchanged | PASS | 280baa947125e5992f456e998a96212519fa70158e7dd13656cd6cafc787053c |
| upstream-uniswap-liquidity-launcher | sample selection unchanged | PASS | 32 deterministic targets |
| upstream-uniswap-liquidity-launcher | package tree hash unchanged | PASS | f1d7c8a7f2022067ff417ed9b99f41ee9ff19843524cae27a86be6366bdb55f5 |
| upstream-uniswap-liquidity-launcher | dependency lockfile unchanged | PASS | 91f0dece569c17732c5b7771242d28d651905776f928cef2f46ea718fade5645 |
| upstream-uniswap-liquidity-launcher | upstream has no adoption manifest | PASS | proofci manifest absent |
| upstream-remeda | inventory denominator unchanged | PASS | frozen 163, now 163 |
| upstream-remeda | inventory hash unchanged | PASS | c6e194db00b00ad6400bad51a496f593985cb9f3d3967c8681809386e10c7f7b |
| upstream-remeda | sample selection unchanged | PASS | 32 deterministic targets |
| upstream-remeda | package tree hash unchanged | PASS | 4db3f58fae8881d220b99f2effc8a35f5b9aa3591abc2a062b67488fb84ad8a6 |
| upstream-remeda | dependency lockfile unchanged | PASS | b7019cf92bfc929ec33d7c4d01bc98d5fa2f9c6e25258372bd2d46839bf7f40b |
| upstream-remeda | upstream has no adoption manifest | PASS | proofci manifest absent |
| overlay-uniswap-sdk | inventory denominator unchanged | PASS | frozen 3, now 3 |
| overlay-uniswap-sdk | inventory hash unchanged | PASS | e9ec87fad49024c32c876c666a72a6d41b584040b32cca1b742c320550ac5708 |
| overlay-uniswap-sdk | sample selection unchanged | PASS | 3 deterministic targets |
| overlay-uniswap-sdk | package tree hash unchanged | PASS | 7448b64521ec275954f7f69d1363c96292a7df8d59b391db1ef65f24dc1ee6aa |
| overlay-remeda-purry | inventory denominator unchanged | PASS | frozen 3, now 3 |
| overlay-remeda-purry | inventory hash unchanged | PASS | d3bd4a43a00d0fb1e3dbc077d058fc127cd84994c7377a3862423e75961e3a4b |
| overlay-remeda-purry | sample selection unchanged | PASS | 3 deterministic targets |
| overlay-remeda-purry | package tree hash unchanged | PASS | df3d7936bb514bf4986e917d7d338db7e6fd972c8c4cfbd403fa55a83154ca17 |
| synthetic-ledger-control | inventory denominator unchanged | PASS | frozen 3, now 3 |
| synthetic-ledger-control | inventory hash unchanged | PASS | f2d475d5dc2fbed4ba59b5632dfcc98af1e9846349901266aae03d34f4904925 |
| synthetic-ledger-control | sample selection unchanged | PASS | 3 deterministic targets |
| synthetic-ledger-control | package tree hash unchanged | PASS | 7698affc4811591314e8cd9d89f303c07dc517047e9e8da1e0eae2dd7decbb34 |

## Reproduce

```sh
python3 typescript/survey/scorecard.py run --lock typescript/survey/scorecard.lock.json --work-dir .scratch/scorecard-run --out-dir typescript/survey/evidence --repo-root . --skip-protection
python3 typescript/survey/scorecard.py protect --lock typescript/survey/scorecard.lock.json --evidence typescript/survey/evidence/typescript-scorecard.json --work-dir .scratch/scorecard-protection --repo-root .
python3 typescript/survey/scorecard.py check --lock typescript/survey/scorecard.lock.json --evidence typescript/survey/evidence/typescript-scorecard.json
```

Raw per-function rows, exact commands, container output tails, install records and report metadata are in the companion JSON artifact.
