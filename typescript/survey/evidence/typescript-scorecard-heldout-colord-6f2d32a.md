# TypeScript coverage scorecard

Measured ProofCI revision `6f2d32adae248d27c8a1de0d591c0b61324daac4` with toolchain `proofci-6c:after-6f2d32a`.
The historical `82/1457` number is **not comparable** and is not used anywhere in this scorecard.

Cells are independent, not mutually exclusive funnel states. For example, a function can count as both bridge-proved and Node-compared. `unadopted` and `unavailable` are explicit states rather than zero-looking blanks. For Node comparison, row coverage counts every sampled function whose comparison executed, including one that found a disagreement; measured input coverage counts agree plus differ outcomes against every pinned generated input; input parity separately counts matched versus differed comparable inputs, so a differed input is never counted as agreement and an excluded input is never counted as covered.

## Denominator and selection

The denominator is a deliberately scoped syntactic inventory: exported non-type function declarations, plus variables initialized directly by a function or arrow, in production `.ts` files below the selected package. It is **not** a claim to inventory the package's whole public API. Test, documentation, example, script, fixture/mock/story, generated, benchmark, declaration, dependency-vendored and build-output files or directories are excluded; so are `.mts`/`.cts`/`.tsx` files, methods, type-only exports, callables created by wrappers or other expressions, re-exports whose implementation lives in another module, and every symlinked file or directory. No workload has an additional exclusion. Excluded files can still be translated as callees when production code imports them. The sample is a deterministic hash ordering keyed by the frozen seed and workload id, written to `scorecard.lock.json` before any upstream classification ran.

| Workload | Evidence class | Category | Denominator | Frozen sample | Attempted | Translated | Compiled | Bridge proved | Node compared | Existing required guarantee |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-colord | upstream | not labelled | 106 | 32/106 (30.2%) | 32/32 (100.0%) | 0/32 (0.0%) | 0/32 (0.0%)<br>skipped 32 | 0/32 (0.0%)<br>skipped 32 | 0/32 rows compared (0.0%); no pinned input counts; no comparable inputs<br>skipped 32 | 0/32 (0.0%)<br>unadopted 32 |

## First and downstream blockers

The first blocker is the first causal stage, translation or Lean compile, that did not reach `yes`. Bridge and Node comparison are independent downstream stages, so their rows count only functions whose Lean compilation succeeded. Cascaded skips are not called downstream blockers; they are listed as unmeasured in the coverage-gap details below.

| Workload | First blocker | Bridge after compile | Node after compile |
|---|---|---|---|
| upstream-colord | 20× no: src/types.ts:N: this type is not supported yet; 2× no: src/types.ts:N: a type that recurs through an inline object type is not supported yet; 1× no: src/colorModels/cmyk.ts:N: only plain destructuring is supported for now; 1× no: src/colorModels/hsl.ts:N: only plain destructuring is supported for now; 1× no: src/colorModels/lab.ts:N: `_` is changed in place, so it must start as a new array or object; 1× no: src/colorModels/oklab.ts:N: only plain destructuring is supported for now | none | none |

## Unmeasured stages and uncovered functions

`no` is a measured negative result. `skipped`, `timeout`, `unavailable` and `unadopted` are unmeasured or not-applicable states, not negative evidence. A function is uncovered for a stage here when that stage did not reach `yes`; because cells are independent, one function can appear in more than one downstream list.

<details><summary>upstream-colord: translated 32/32; compiled 32/32; bridge_proved 32/32; node_compared 32/32; protected_required 32/32</summary>

- `translated`: 32/32 did not reach `yes` (`no` 32); unmeasured/not-applicable 0, measured negative 32. Functions: `src/colorModels/cmyk.ts::cmykaToRgba` (no), `src/colorModels/cmyk.ts::parseCmyka` (no), `src/colorModels/cmyk.ts::rgbaToCmyka` (no), `src/colorModels/cmyk.ts::roundCmyka` (no), `src/colorModels/hex.ts::parseHex` (no), `src/colorModels/hex.ts::rgbaToHex` (no), `src/colorModels/hsl.ts::hsvaToHsla` (no), `src/colorModels/hsl.ts::parseHsla` (no), `src/colorModels/hslString.ts::rgbaToHslaString` (no), `src/colorModels/hsv.ts::hsvaToRgba` (no), `src/colorModels/hwbString.ts::rgbaToHwbaString` (no), `src/colorModels/lab.ts::clampLaba` (no), `src/colorModels/lab.ts::labaToRgba` (no), `src/colorModels/lab.ts::roundLaba` (no), `src/colorModels/labString.ts::parseLabaString` (no), `src/colorModels/lch.ts::rgbaToLcha` (no), `src/colorModels/oklab.ts::parseOklaba` (no), `src/colorModels/oklab.ts::rgbaToOklaba` (no), `src/colorModels/oklabString.ts::parseOklabaString` (no), `src/colorModels/oklabString.ts::rgbaToOklabaString` (no), `src/colorModels/oklchString.ts::rgbaToOklchaString` (no), `src/colorModels/rgb.ts::roundRgba` (no), `src/colorModels/rgbString.ts::parseRgbaString` (no), `src/colorModels/xyz.ts::clampXyza` (no), `src/colorModels/xyz.ts::parseXyza` (no), `src/get/getBrightness.ts::getBrightness` (no), `src/get/getPerceivedDifference.ts::getDeltaE00` (no), `src/helpers.ts::clamp` (no), `src/helpers.ts::parseHue` (no), `src/parse.ts::parse` (no), `src/plugins/names.ts::namesPlugin` (no), `src/plugins/oklch.ts::oklchPlugin` (no)
- `compiled`: 32/32 did not reach `yes` (`skipped` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/colorModels/cmyk.ts::cmykaToRgba` (skipped), `src/colorModels/cmyk.ts::parseCmyka` (skipped), `src/colorModels/cmyk.ts::rgbaToCmyka` (skipped), `src/colorModels/cmyk.ts::roundCmyka` (skipped), `src/colorModels/hex.ts::parseHex` (skipped), `src/colorModels/hex.ts::rgbaToHex` (skipped), `src/colorModels/hsl.ts::hsvaToHsla` (skipped), `src/colorModels/hsl.ts::parseHsla` (skipped), `src/colorModels/hslString.ts::rgbaToHslaString` (skipped), `src/colorModels/hsv.ts::hsvaToRgba` (skipped), `src/colorModels/hwbString.ts::rgbaToHwbaString` (skipped), `src/colorModels/lab.ts::clampLaba` (skipped), `src/colorModels/lab.ts::labaToRgba` (skipped), `src/colorModels/lab.ts::roundLaba` (skipped), `src/colorModels/labString.ts::parseLabaString` (skipped), `src/colorModels/lch.ts::rgbaToLcha` (skipped), `src/colorModels/oklab.ts::parseOklaba` (skipped), `src/colorModels/oklab.ts::rgbaToOklaba` (skipped), `src/colorModels/oklabString.ts::parseOklabaString` (skipped), `src/colorModels/oklabString.ts::rgbaToOklabaString` (skipped), `src/colorModels/oklchString.ts::rgbaToOklchaString` (skipped), `src/colorModels/rgb.ts::roundRgba` (skipped), `src/colorModels/rgbString.ts::parseRgbaString` (skipped), `src/colorModels/xyz.ts::clampXyza` (skipped), `src/colorModels/xyz.ts::parseXyza` (skipped), `src/get/getBrightness.ts::getBrightness` (skipped), `src/get/getPerceivedDifference.ts::getDeltaE00` (skipped), `src/helpers.ts::clamp` (skipped), `src/helpers.ts::parseHue` (skipped), `src/parse.ts::parse` (skipped), `src/plugins/names.ts::namesPlugin` (skipped), `src/plugins/oklch.ts::oklchPlugin` (skipped)
- `bridge_proved`: 32/32 did not reach `yes` (`skipped` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/colorModels/cmyk.ts::cmykaToRgba` (skipped), `src/colorModels/cmyk.ts::parseCmyka` (skipped), `src/colorModels/cmyk.ts::rgbaToCmyka` (skipped), `src/colorModels/cmyk.ts::roundCmyka` (skipped), `src/colorModels/hex.ts::parseHex` (skipped), `src/colorModels/hex.ts::rgbaToHex` (skipped), `src/colorModels/hsl.ts::hsvaToHsla` (skipped), `src/colorModels/hsl.ts::parseHsla` (skipped), `src/colorModels/hslString.ts::rgbaToHslaString` (skipped), `src/colorModels/hsv.ts::hsvaToRgba` (skipped), `src/colorModels/hwbString.ts::rgbaToHwbaString` (skipped), `src/colorModels/lab.ts::clampLaba` (skipped), `src/colorModels/lab.ts::labaToRgba` (skipped), `src/colorModels/lab.ts::roundLaba` (skipped), `src/colorModels/labString.ts::parseLabaString` (skipped), `src/colorModels/lch.ts::rgbaToLcha` (skipped), `src/colorModels/oklab.ts::parseOklaba` (skipped), `src/colorModels/oklab.ts::rgbaToOklaba` (skipped), `src/colorModels/oklabString.ts::parseOklabaString` (skipped), `src/colorModels/oklabString.ts::rgbaToOklabaString` (skipped), `src/colorModels/oklchString.ts::rgbaToOklchaString` (skipped), `src/colorModels/rgb.ts::roundRgba` (skipped), `src/colorModels/rgbString.ts::parseRgbaString` (skipped), `src/colorModels/xyz.ts::clampXyza` (skipped), `src/colorModels/xyz.ts::parseXyza` (skipped), `src/get/getBrightness.ts::getBrightness` (skipped), `src/get/getPerceivedDifference.ts::getDeltaE00` (skipped), `src/helpers.ts::clamp` (skipped), `src/helpers.ts::parseHue` (skipped), `src/parse.ts::parse` (skipped), `src/plugins/names.ts::namesPlugin` (skipped), `src/plugins/oklch.ts::oklchPlugin` (skipped)
- `node_compared`: 32/32 did not reach `yes` (`skipped` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/colorModels/cmyk.ts::cmykaToRgba` (skipped), `src/colorModels/cmyk.ts::parseCmyka` (skipped), `src/colorModels/cmyk.ts::rgbaToCmyka` (skipped), `src/colorModels/cmyk.ts::roundCmyka` (skipped), `src/colorModels/hex.ts::parseHex` (skipped), `src/colorModels/hex.ts::rgbaToHex` (skipped), `src/colorModels/hsl.ts::hsvaToHsla` (skipped), `src/colorModels/hsl.ts::parseHsla` (skipped), `src/colorModels/hslString.ts::rgbaToHslaString` (skipped), `src/colorModels/hsv.ts::hsvaToRgba` (skipped), `src/colorModels/hwbString.ts::rgbaToHwbaString` (skipped), `src/colorModels/lab.ts::clampLaba` (skipped), `src/colorModels/lab.ts::labaToRgba` (skipped), `src/colorModels/lab.ts::roundLaba` (skipped), `src/colorModels/labString.ts::parseLabaString` (skipped), `src/colorModels/lch.ts::rgbaToLcha` (skipped), `src/colorModels/oklab.ts::parseOklaba` (skipped), `src/colorModels/oklab.ts::rgbaToOklaba` (skipped), `src/colorModels/oklabString.ts::parseOklabaString` (skipped), `src/colorModels/oklabString.ts::rgbaToOklabaString` (skipped), `src/colorModels/oklchString.ts::rgbaToOklchaString` (skipped), `src/colorModels/rgb.ts::roundRgba` (skipped), `src/colorModels/rgbString.ts::parseRgbaString` (skipped), `src/colorModels/xyz.ts::clampXyza` (skipped), `src/colorModels/xyz.ts::parseXyza` (skipped), `src/get/getBrightness.ts::getBrightness` (skipped), `src/get/getPerceivedDifference.ts::getDeltaE00` (skipped), `src/helpers.ts::clamp` (skipped), `src/helpers.ts::parseHue` (skipped), `src/parse.ts::parse` (skipped), `src/plugins/names.ts::namesPlugin` (skipped), `src/plugins/oklch.ts::oklchPlugin` (skipped)
- `protected_required`: 32/32 did not reach `yes` (`unadopted` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/colorModels/cmyk.ts::cmykaToRgba` (unadopted), `src/colorModels/cmyk.ts::parseCmyka` (unadopted), `src/colorModels/cmyk.ts::rgbaToCmyka` (unadopted), `src/colorModels/cmyk.ts::roundCmyka` (unadopted), `src/colorModels/hex.ts::parseHex` (unadopted), `src/colorModels/hex.ts::rgbaToHex` (unadopted), `src/colorModels/hsl.ts::hsvaToHsla` (unadopted), `src/colorModels/hsl.ts::parseHsla` (unadopted), `src/colorModels/hslString.ts::rgbaToHslaString` (unadopted), `src/colorModels/hsv.ts::hsvaToRgba` (unadopted), `src/colorModels/hwbString.ts::rgbaToHwbaString` (unadopted), `src/colorModels/lab.ts::clampLaba` (unadopted), `src/colorModels/lab.ts::labaToRgba` (unadopted), `src/colorModels/lab.ts::roundLaba` (unadopted), `src/colorModels/labString.ts::parseLabaString` (unadopted), `src/colorModels/lch.ts::rgbaToLcha` (unadopted), `src/colorModels/oklab.ts::parseOklaba` (unadopted), `src/colorModels/oklab.ts::rgbaToOklaba` (unadopted), `src/colorModels/oklabString.ts::parseOklabaString` (unadopted), `src/colorModels/oklabString.ts::rgbaToOklabaString` (unadopted), `src/colorModels/oklchString.ts::rgbaToOklchaString` (unadopted), `src/colorModels/rgb.ts::roundRgba` (unadopted), `src/colorModels/rgbString.ts::parseRgbaString` (unadopted), `src/colorModels/xyz.ts::clampXyza` (unadopted), `src/colorModels/xyz.ts::parseXyza` (unadopted), `src/get/getBrightness.ts::getBrightness` (unadopted), `src/get/getPerceivedDifference.ts::getDeltaE00` (unadopted), `src/helpers.ts::clamp` (unadopted), `src/helpers.ts::parseHue` (unadopted), `src/parse.ts::parse` (unadopted), `src/plugins/names.ts::namesPlugin` (unadopted), `src/plugins/oklch.ts::oklchPlugin` (unadopted)

</details>

## Node input coverage and exclusions

These totals are summed from the pinned per-function `cases` across every row, including a row whose generated inputs were wholly excluded. Rows without recorded counts contribute no inputs. `failed` means the model could not evaluate the case. The counts do not distinguish safe-integer limits from other causes, such as an unrepresentable input or division by zero. `skipped` means the Node outcome was unmodelled. Neither kind is an agreement or a disagreement.

| Workload | Rows with input counts | Inputs counted | Measured coverage | Agree | Differ | Failed/model limit | Skipped/unmodelled | Excluded |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-colord | 0/32 | 0 | no pinned input counts | 0 | 0 | 0 | 0 | 0 |

## Dependency installation

| Workload | State | Detail |
|---|---|---|
| upstream-colord | installed | npm 11.17.0, scripts disabled, 1 module roots |

## Refusal reasons

Reasons are normalized only by folding source locations, quoted names and numbers; no construct is renamed.

### upstream-colord
- 20× src/types.ts:N: this type is not supported yet
- 2× src/types.ts:N: a type that recurs through an inline object type is not supported yet
- 1× src/colorModels/cmyk.ts:N: only plain destructuring is supported for now
- 1× src/colorModels/hsl.ts:N: only plain destructuring is supported for now
- 1× src/colorModels/lab.ts:N: `_` is changed in place, so it must start as a new array or object
- 1× src/colorModels/oklab.ts:N: only plain destructuring is supported for now
- 1× src/colorModels/xyz.ts:N: only plain destructuring is supported for now
- 1× src/helpers.ts:N: add `_` and `_`: functions a guarantee reaches must write out their types
- 1× src/helpers.ts:N: add `_`: functions a guarantee reaches must write out their types
- 1× src/types.ts:N: unions must be tagged records
- 1× src/plugins/names.ts:N: this code replaces a built-in, which changes what translated code means
- 1× src/plugins/oklch.ts:N: this code replaces a built-in, which changes what translated code means

## Latency

Bridge values are per function. Batch wall times are operational evidence, not per-function proof latency.

| Scope | n | Median s | p90 s | Max s |
|---|---:|---:|---:|---:|
| upstream-colord translation batch | 4 | 0.661 | 0.678 | 0.678 |
| upstream-colord compile batch | 0 | None | None | None |
| upstream-colord bridge batch | 0 | None | None | None |
| upstream-colord Node batch | 0 | None | None | None |
| upstream-colord bridge/function | 0 | None | None | None |

## Protection evidence

For fixture workloads, `protected_required` means an already checked-in required `proofci.yaml` guarantee for that exact function reached status `verified` when the pinned verifier ran. The temporary first-adoption harness exits nonzero because it has no prior accepted base state and reports conservative unknown-base downgrades; the raw JSON keeps `passed=false` and the full report rather than hiding that distinction.

| Workload | Required guarantees verified | Harness exit |
|---|---|---|

## Uncertainty

Intervals are Wilson 95% intervals for the frozen hash sample treated as a simple random sample. They quantify binomial sampling uncertainty only; they do not cover selection bias in the chosen repositories, installer differences, host load, or the fact that downstream stages are conditional on translation.

| Workload | Translated/sample (95% Wilson) | Bridge-proved/sample | Node rows compared/sample |
|---|---|---|---|
| upstream-colord | 0/32 [0.000, 0.107] | 0/32 [0.000, 0.107] | 0/32 [0.000, 0.107] |

## Generated-data drift checks

| Workload | Check | Result | Detail |
|---|---|---|---|
| upstream-colord | inventory denominator unchanged | PASS | frozen 106, now 106 |
| upstream-colord | inventory hash unchanged | PASS | 757b82c00ecf9634a26a39ad965189f20ec591423c7e95384575145b8b7bbea3 |
| upstream-colord | sample selection unchanged | PASS | 32 deterministic targets |
| upstream-colord | package tree hash unchanged | PASS | a806e75ff6404a26db54e46d3667a4d8153d06ac80f91e7559f8c7c475fc9421 |
| upstream-colord | dependency lockfile unchanged | PASS | da61b96be33a207af9c16ef772351370130fe323d2737dc46ebda2db54b775f7 |
| upstream-colord | upstream has no adoption manifest | PASS | proofci manifest absent |

## Reproduce

```sh
python3 typescript/survey/scorecard.py run --lock typescript/survey/scorecard.lock.json --work-dir .scratch/scorecard-run --out-dir typescript/survey/evidence --repo-root . --skip-protection
python3 typescript/survey/scorecard.py protect --lock typescript/survey/scorecard.lock.json --evidence typescript/survey/evidence/typescript-scorecard.json --work-dir .scratch/scorecard-protection --repo-root .
python3 typescript/survey/scorecard.py check --lock typescript/survey/scorecard.lock.json --evidence typescript/survey/evidence/typescript-scorecard.json
```

Raw per-function rows, exact commands, container output tails, install records and report metadata are in the companion JSON artifact.
