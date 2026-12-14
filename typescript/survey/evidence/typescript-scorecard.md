# TypeScript coverage scorecard

Measured ProofCI revision `33f3ea0bee8f2c195d0d075f095d9c3c79efaf91` with toolchain `ghcr.io/nhestrompia/proofci-toolchain@sha256:e32e9d4555956b3f63c2c4b23aab3708ff5b4ffee1f9ce7a3d911509c117aad7`.
The historical `82/1457` number is **not comparable** and is not used anywhere in this scorecard.

Cells are independent, not mutually exclusive funnel states. For example, a function can count as both bridge-proved and Node-compared. `unadopted` and `unavailable` are explicit states rather than zero-looking blanks. For Node comparison, row coverage counts every sampled function whose comparison executed, including one that found a disagreement; measured input coverage counts agree plus differ outcomes against every pinned generated input; input parity separately counts matched versus differed comparable inputs, so a differed input is never counted as agreement and an excluded input is never counted as covered.

## Lock digest migration

The raw measurement rows predate the lock-digest correction. They are reused only because the migration record below discloses the original measurement settings and those settings still match the checked-in lock; no measurement outcome was relabeled or rerun.

- Legacy workload-only digest: `9793762a0e98213555ceeaf141c18c5b05d04ded0d02788498b1f44a41476cc0`
- Canonical full-lock digest: `ef440424dfc8fd9de899152bfe07000d69b46d085081db4590ea4fd7892e22f1`
- Migration reason: correct lock digest coverage from the workload list alone to the canonical full lock so measurement-setting drift invalidates evidence reuse
- Corpus extension: add validation and backend upstream workloads without rerunning historical rows
- Added workloads: `upstream-typebox-validation`, `upstream-elysia-backend`
- Historical lock digest preserved: `ef440424dfc8fd9de899152bfe07000d69b46d085081db4590ea4fd7892e22f1`
- The canonical digest above is the unchanged historical subset. The top-level `lock_sha256` covers the extended append-only lock.

## Denominator and selection

The denominator is a deliberately scoped syntactic inventory: exported non-type function declarations, plus variables initialized directly by a function or arrow, in production `.ts` files below the selected package. It is **not** a claim to inventory the package's whole public API. Test, documentation, example, script, fixture/mock/story, generated, benchmark, declaration, dependency-vendored and build-output files or directories are excluded; so are `.mts`/`.cts`/`.tsx` files, methods, type-only exports, callables created by wrappers or other expressions, re-exports whose implementation lives in another module, and every symlinked file or directory. `upstream-remeda` also excludes `^src/internal/`; `overlay-remeda-purry` also excludes `^src/internal/`; `upstream-elysia-backend` also excludes `^build\.ts$`. Excluded files can still be translated as callees when production code imports them. The sample is a deterministic hash ordering keyed by the frozen seed and workload id, written to `scorecard.lock.json` before any upstream classification ran.

| Workload | Evidence class | Category | Denominator | Frozen sample | Attempted | Translated | Compiled | Bridge proved | Node compared | Existing required guarantee |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-uniswap-liquidity-launcher | upstream | not labelled | 105 | 32/105 (30.5%) | 32/32 (100.0%) | 1/32 (3.1%) | 1/32 (3.1%)<br>skipped 31 | 1/32 (3.1%)<br>skipped 31 | 0/32 rows compared (0.0%); no pinned input counts; no comparable inputs<br>skipped 31, unavailable 1 | 0/32 (0.0%)<br>unadopted 32 |
| upstream-remeda | upstream | not labelled | 163 | 32/163 (19.6%) | 32/32 (100.0%) | 0/32 (0.0%) | 0/32 (0.0%)<br>skipped 32 | 0/32 (0.0%)<br>skipped 32 | 0/32 rows compared (0.0%); no pinned input counts; no comparable inputs<br>skipped 32 | 0/32 (0.0%)<br>unadopted 32 |
| overlay-uniswap-sdk | overlay-fixture | not labelled | 3 | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 2/3 (66.7%) | 3/3 rows compared (100.0%); 544/600 inputs measured (90.7%); 544/544 comparable inputs matched (100.0%)<br>56 inputs excluded | 3/3 (100.0%) |
| overlay-remeda-purry | overlay-fixture | not labelled | 3 | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 0/3 (0.0%) | 3/3 rows compared (100.0%); 979/1200 inputs measured (81.6%); 979/979 comparable inputs matched (100.0%)<br>221 inputs excluded | 3/3 (100.0%) |
| synthetic-ledger-control | synthetic | not labelled | 3 | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 (100.0%) | 3/3 rows compared (100.0%); 521/600 inputs measured (86.8%); 521/521 comparable inputs matched (100.0%)<br>79 inputs excluded | 3/3 (100.0%) |
| upstream-typebox-validation | upstream | validation | 494 | 32/494 (6.5%) | 32/32 (100.0%) | 0/32 (0.0%) | 0/32 (0.0%)<br>skipped 32 | 0/32 (0.0%)<br>skipped 32 | 0/32 rows compared (0.0%); no pinned input counts; no comparable inputs<br>skipped 32 | 0/32 (0.0%)<br>unadopted 32 |
| upstream-elysia-backend | upstream | backend | 129 | 32/129 (24.8%) | 32/32 (100.0%) | 0/32 (0.0%) | 0/32 (0.0%)<br>skipped 32 | 0/32 (0.0%)<br>skipped 32 | 0/32 rows compared (0.0%); no pinned input counts; no comparable inputs<br>skipped 32 | 0/32 (0.0%)<br>unadopted 32 |

## First and downstream blockers

The first blocker is the first causal stage, translation or Lean compile, that did not reach `yes`. Bridge and Node comparison are independent downstream stages, so their rows count only functions whose Lean compilation succeeded. Cascaded skips are not called downstream blockers; they are listed as unmeasured in the coverage-gap details below.

| Workload | First blocker | Bridge after compile | Node after compile |
|---|---|---|---|
| upstream-uniswap-liquidity-launcher | 8× no: src/reads.ts:N: the type `_` is not supported yet; 5× no: src/encode.ts:N: this function has no source in the package; 3× no: /work/batch-N/extract/code/node_modules/.bun/viem@N.N.N+1fb4c65d43e298b9/node_modules/viem/_types/constants/number.d.ts is outside the translated package; 2× no: src/chains.ts:N: reading a module-level `_` or `_`; 2× no: src/addresses.ts:N: `_` is only supported on arrays for now; 2× no: src/salts.ts:N: this function has no source in the package | none | 1× unavailable: the Node process that runs the comparison exited with status N; its last output was: e (file:///opt/proofci/typescript/differential.mjs:N:N) at differential (file:///opt/proofci/ty |
| upstream-remeda | 1× no: src/allPass.ts:N: empty records are not supported; 1× no: src/anyPass.ts:N: empty records are not supported; 1× no: src/clone.ts:N: `_` is changed in place, but it may be shared with the caller; 1× no: src/conditional.ts:N: `_` is not a plain field; 1× no: src/dropLast.ts:N: the type `_` is not supported yet; 1× no: src/dropWhile.ts:N: the type `_` is not supported yet | none | none |
| overlay-uniswap-sdk | none | 1× no: the bridge theorem did not check: Tactic `_` failed: There are no additional binders or `_` bindings in the goal to introduce | none |
| overlay-remeda-purry | none | 2× no: the bridge theorem did not check: STUCK at the return: the returned value did not match; it was last working on the return (Core source: `_`); 1× no: the bridge could not be generated: callee rejected: src/divide.ts:N: `_` is used from both safe-integer and double code — give each mode its own copy | none |
| synthetic-ledger-control | none | none | none |
| upstream-typebox-validation | 8× no: src/type/schema/schema.ts:N: the type `_` is not supported yet; 6× no: src/value/guard/guard.ts:N: the type `_` is not supported yet; 4× no: src/syntax/mapping.ts:N: the type `_` is not supported yet; 4× no: src/type/guard/type.ts:N: the type `_` is not supported yet; 3× no: src/type/sets/set.ts:N: the type `_` is not supported yet; 2× no: src/type/registry/format.ts:N: add a return type of `_`: functions a guarantee reaches must write out their types | none | none |
| upstream-elysia-backend | 5× no: src/utils.ts:N: the type `_` is not supported yet; 3× no: src/sucrose.ts:N: add a return type of `_`: functions a guarantee reaches must write out their types; 2× no: src/schema.ts:N: the type `_` is not supported yet; 2× no: node_modules/@sinclair/typebox/build/esm/type/schema/anyschema.d.mts:N: union members need a string `_` field; 2× no: src/sucrose.ts:N: the type `_` is not supported yet; 1× no: src/adapter/bun/handler.ts:N: the type `_` is not supported yet | none | none |

## Unmeasured stages and uncovered functions

`no` is a measured negative result. `skipped`, `timeout`, `unavailable` and `unadopted` are unmeasured or not-applicable states, not negative evidence. A function is uncovered for a stage here when that stage did not reach `yes`; because cells are independent, one function can appear in more than one downstream list.

<details><summary>upstream-uniswap-liquidity-launcher: translated 31/32; compiled 31/32; bridge_proved 31/32; node_compared 32/32; protected_required 32/32</summary>

- `translated`: 31/32 did not reach `yes` (`no` 31); unmeasured/not-applicable 0, measured negative 31. Functions: `src/addresses.ts::getCreatorFeesPositionRecipient` (no), `src/addresses.ts::getInstantLaunchContracts` (no), `src/addresses.ts::getInstantLaunchStrategy` (no), `src/addresses.ts::getLauncherAddresses` (no), `src/build.ts::buildPermit2ApproveLauncherTx` (no), `src/config/blocks.ts::hasKnownBlockTime` (no), `src/config/positions.ts::percentToTickOffset` (no), `src/encode.ts::encodeAuctionParams` (no), `src/encode.ts::encodeConfigData` (no), `src/encode.ts::encodeCreateToken` (no), `src/encode.ts::encodeErc20Approve` (no), `src/encode.ts::encodeMigrate` (no), `src/encode.ts::encodePermit2Approve` (no), `src/encode.ts::encodeTokenSplitterConfig` (no), `src/format.ts::formatFeePercent` (no), `src/instantLaunch.ts::getInstantLaunchPoolKeys` (no), `src/instantLaunch.ts::quoteInstantLaunchBuy` (no), `src/instantLaunchFees.ts::creatorFeesAccumulated` (no), `src/lock.ts::buildLockRecipient` (no), `src/poolId.ts::computeGraffiti` (no), `src/quickLaunch.ts::isPermanentTimelock` (no), `src/reads.ts::erc20AllowanceCall` (no), `src/reads.ts::erc20BalanceCall` (no), `src/reads.ts::getErc20Decimals` (no), `src/reads.ts::getRegisteredInitializer` (no), `src/reads.ts::permit2AllowanceCall` (no), `src/reads.ts::predictTokenAddressCall` (no), `src/reads.ts::readContract` (no), `src/reads.ts::remainingSupplyCall` (no), `src/salts.ts::computeInitializerSalt` (no), `src/salts.ts::computeLauncherSalt` (no)
- `compiled`: 31/32 did not reach `yes` (`skipped` 31); unmeasured/not-applicable 31, measured negative 0. Functions: `src/addresses.ts::getCreatorFeesPositionRecipient` (skipped), `src/addresses.ts::getInstantLaunchContracts` (skipped), `src/addresses.ts::getInstantLaunchStrategy` (skipped), `src/addresses.ts::getLauncherAddresses` (skipped), `src/build.ts::buildPermit2ApproveLauncherTx` (skipped), `src/config/blocks.ts::hasKnownBlockTime` (skipped), `src/config/positions.ts::percentToTickOffset` (skipped), `src/encode.ts::encodeAuctionParams` (skipped), `src/encode.ts::encodeConfigData` (skipped), `src/encode.ts::encodeCreateToken` (skipped), `src/encode.ts::encodeErc20Approve` (skipped), `src/encode.ts::encodeMigrate` (skipped), `src/encode.ts::encodePermit2Approve` (skipped), `src/encode.ts::encodeTokenSplitterConfig` (skipped), `src/format.ts::formatFeePercent` (skipped), `src/instantLaunch.ts::getInstantLaunchPoolKeys` (skipped), `src/instantLaunch.ts::quoteInstantLaunchBuy` (skipped), `src/instantLaunchFees.ts::creatorFeesAccumulated` (skipped), `src/lock.ts::buildLockRecipient` (skipped), `src/poolId.ts::computeGraffiti` (skipped), `src/quickLaunch.ts::isPermanentTimelock` (skipped), `src/reads.ts::erc20AllowanceCall` (skipped), `src/reads.ts::erc20BalanceCall` (skipped), `src/reads.ts::getErc20Decimals` (skipped), `src/reads.ts::getRegisteredInitializer` (skipped), `src/reads.ts::permit2AllowanceCall` (skipped), `src/reads.ts::predictTokenAddressCall` (skipped), `src/reads.ts::readContract` (skipped), `src/reads.ts::remainingSupplyCall` (skipped), `src/salts.ts::computeInitializerSalt` (skipped), `src/salts.ts::computeLauncherSalt` (skipped)
- `bridge_proved`: 31/32 did not reach `yes` (`skipped` 31); unmeasured/not-applicable 31, measured negative 0. Functions: `src/addresses.ts::getCreatorFeesPositionRecipient` (skipped), `src/addresses.ts::getInstantLaunchContracts` (skipped), `src/addresses.ts::getInstantLaunchStrategy` (skipped), `src/addresses.ts::getLauncherAddresses` (skipped), `src/build.ts::buildPermit2ApproveLauncherTx` (skipped), `src/config/blocks.ts::hasKnownBlockTime` (skipped), `src/config/positions.ts::percentToTickOffset` (skipped), `src/encode.ts::encodeAuctionParams` (skipped), `src/encode.ts::encodeConfigData` (skipped), `src/encode.ts::encodeCreateToken` (skipped), `src/encode.ts::encodeErc20Approve` (skipped), `src/encode.ts::encodeMigrate` (skipped), `src/encode.ts::encodePermit2Approve` (skipped), `src/encode.ts::encodeTokenSplitterConfig` (skipped), `src/format.ts::formatFeePercent` (skipped), `src/instantLaunch.ts::getInstantLaunchPoolKeys` (skipped), `src/instantLaunch.ts::quoteInstantLaunchBuy` (skipped), `src/instantLaunchFees.ts::creatorFeesAccumulated` (skipped), `src/lock.ts::buildLockRecipient` (skipped), `src/poolId.ts::computeGraffiti` (skipped), `src/quickLaunch.ts::isPermanentTimelock` (skipped), `src/reads.ts::erc20AllowanceCall` (skipped), `src/reads.ts::erc20BalanceCall` (skipped), `src/reads.ts::getErc20Decimals` (skipped), `src/reads.ts::getRegisteredInitializer` (skipped), `src/reads.ts::permit2AllowanceCall` (skipped), `src/reads.ts::predictTokenAddressCall` (skipped), `src/reads.ts::readContract` (skipped), `src/reads.ts::remainingSupplyCall` (skipped), `src/salts.ts::computeInitializerSalt` (skipped), `src/salts.ts::computeLauncherSalt` (skipped)
- `node_compared`: 32/32 did not reach `yes` (`skipped` 31, `unavailable` 1); unmeasured/not-applicable 32, measured negative 0. Functions: `src/addresses.ts::getCreatorFeesPositionRecipient` (skipped), `src/addresses.ts::getInstantLaunchContracts` (skipped), `src/addresses.ts::getInstantLaunchStrategy` (skipped), `src/addresses.ts::getLauncherAddresses` (skipped), `src/addresses.ts::selectTokenFactory` (unavailable), `src/build.ts::buildPermit2ApproveLauncherTx` (skipped), `src/config/blocks.ts::hasKnownBlockTime` (skipped), `src/config/positions.ts::percentToTickOffset` (skipped), `src/encode.ts::encodeAuctionParams` (skipped), `src/encode.ts::encodeConfigData` (skipped), `src/encode.ts::encodeCreateToken` (skipped), `src/encode.ts::encodeErc20Approve` (skipped), `src/encode.ts::encodeMigrate` (skipped), `src/encode.ts::encodePermit2Approve` (skipped), `src/encode.ts::encodeTokenSplitterConfig` (skipped), `src/format.ts::formatFeePercent` (skipped), `src/instantLaunch.ts::getInstantLaunchPoolKeys` (skipped), `src/instantLaunch.ts::quoteInstantLaunchBuy` (skipped), `src/instantLaunchFees.ts::creatorFeesAccumulated` (skipped), `src/lock.ts::buildLockRecipient` (skipped), `src/poolId.ts::computeGraffiti` (skipped), `src/quickLaunch.ts::isPermanentTimelock` (skipped), `src/reads.ts::erc20AllowanceCall` (skipped), `src/reads.ts::erc20BalanceCall` (skipped), `src/reads.ts::getErc20Decimals` (skipped), `src/reads.ts::getRegisteredInitializer` (skipped), `src/reads.ts::permit2AllowanceCall` (skipped), `src/reads.ts::predictTokenAddressCall` (skipped), `src/reads.ts::readContract` (skipped), `src/reads.ts::remainingSupplyCall` (skipped), `src/salts.ts::computeInitializerSalt` (skipped), `src/salts.ts::computeLauncherSalt` (skipped)
- `protected_required`: 32/32 did not reach `yes` (`unadopted` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/addresses.ts::getCreatorFeesPositionRecipient` (unadopted), `src/addresses.ts::getInstantLaunchContracts` (unadopted), `src/addresses.ts::getInstantLaunchStrategy` (unadopted), `src/addresses.ts::getLauncherAddresses` (unadopted), `src/addresses.ts::selectTokenFactory` (unadopted), `src/build.ts::buildPermit2ApproveLauncherTx` (unadopted), `src/config/blocks.ts::hasKnownBlockTime` (unadopted), `src/config/positions.ts::percentToTickOffset` (unadopted), `src/encode.ts::encodeAuctionParams` (unadopted), `src/encode.ts::encodeConfigData` (unadopted), `src/encode.ts::encodeCreateToken` (unadopted), `src/encode.ts::encodeErc20Approve` (unadopted), `src/encode.ts::encodeMigrate` (unadopted), `src/encode.ts::encodePermit2Approve` (unadopted), `src/encode.ts::encodeTokenSplitterConfig` (unadopted), `src/format.ts::formatFeePercent` (unadopted), `src/instantLaunch.ts::getInstantLaunchPoolKeys` (unadopted), `src/instantLaunch.ts::quoteInstantLaunchBuy` (unadopted), `src/instantLaunchFees.ts::creatorFeesAccumulated` (unadopted), `src/lock.ts::buildLockRecipient` (unadopted), `src/poolId.ts::computeGraffiti` (unadopted), `src/quickLaunch.ts::isPermanentTimelock` (unadopted), `src/reads.ts::erc20AllowanceCall` (unadopted), `src/reads.ts::erc20BalanceCall` (unadopted), `src/reads.ts::getErc20Decimals` (unadopted), `src/reads.ts::getRegisteredInitializer` (unadopted), `src/reads.ts::permit2AllowanceCall` (unadopted), `src/reads.ts::predictTokenAddressCall` (unadopted), `src/reads.ts::readContract` (unadopted), `src/reads.ts::remainingSupplyCall` (unadopted), `src/salts.ts::computeInitializerSalt` (unadopted), `src/salts.ts::computeLauncherSalt` (unadopted)

</details>

<details><summary>upstream-remeda: translated 32/32; compiled 32/32; bridge_proved 32/32; node_compared 32/32; protected_required 32/32</summary>

- `translated`: 32/32 did not reach `yes` (`no` 32); unmeasured/not-applicable 0, measured negative 32. Functions: `src/allPass.ts::allPass` (no), `src/anyPass.ts::anyPass` (no), `src/clone.ts::clone` (no), `src/conditional.ts::conditional` (no), `src/dropLast.ts::dropLast` (no), `src/dropWhile.ts::dropWhile` (no), `src/flat.ts::flat` (no), `src/fromKeys.ts::fromKeys` (no), `src/hasSubObject.ts::hasSubObject` (no), `src/intersection.ts::intersection` (no), `src/isDate.ts::isDate` (no), `src/isDeepEqual.ts::isDeepEqual` (no), `src/isEmptyish.ts::isEmptyish` (no), `src/isNonNull.ts::isNonNull` (no), `src/isNot.ts::isNot` (no), `src/isNullish.ts::isNullish` (no), `src/isStrictEqual.ts::isStrictEqual` (no), `src/isSymbol.ts::isSymbol` (no), `src/mapToObj.ts::mapToObj` (no), `src/median.ts::median` (no), `src/nthBy.ts::nthBy` (no), `src/objOf.ts::objOf` (no), `src/partialBind.ts::partialBind` (no), `src/partialLastBind.ts::partialLastBind` (no), `src/prop.ts::prop` (no), `src/purry.ts::purry` (no), `src/set.ts::set` (no), `src/sortBy.ts::sortBy` (no), `src/sortedIndexBy.ts::sortedIndexBy` (no), `src/sum.ts::sum` (no), `src/swapProps.ts::swapProps` (no), `src/takeLastWhile.ts::takeLastWhile` (no)
- `compiled`: 32/32 did not reach `yes` (`skipped` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/allPass.ts::allPass` (skipped), `src/anyPass.ts::anyPass` (skipped), `src/clone.ts::clone` (skipped), `src/conditional.ts::conditional` (skipped), `src/dropLast.ts::dropLast` (skipped), `src/dropWhile.ts::dropWhile` (skipped), `src/flat.ts::flat` (skipped), `src/fromKeys.ts::fromKeys` (skipped), `src/hasSubObject.ts::hasSubObject` (skipped), `src/intersection.ts::intersection` (skipped), `src/isDate.ts::isDate` (skipped), `src/isDeepEqual.ts::isDeepEqual` (skipped), `src/isEmptyish.ts::isEmptyish` (skipped), `src/isNonNull.ts::isNonNull` (skipped), `src/isNot.ts::isNot` (skipped), `src/isNullish.ts::isNullish` (skipped), `src/isStrictEqual.ts::isStrictEqual` (skipped), `src/isSymbol.ts::isSymbol` (skipped), `src/mapToObj.ts::mapToObj` (skipped), `src/median.ts::median` (skipped), `src/nthBy.ts::nthBy` (skipped), `src/objOf.ts::objOf` (skipped), `src/partialBind.ts::partialBind` (skipped), `src/partialLastBind.ts::partialLastBind` (skipped), `src/prop.ts::prop` (skipped), `src/purry.ts::purry` (skipped), `src/set.ts::set` (skipped), `src/sortBy.ts::sortBy` (skipped), `src/sortedIndexBy.ts::sortedIndexBy` (skipped), `src/sum.ts::sum` (skipped), `src/swapProps.ts::swapProps` (skipped), `src/takeLastWhile.ts::takeLastWhile` (skipped)
- `bridge_proved`: 32/32 did not reach `yes` (`skipped` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/allPass.ts::allPass` (skipped), `src/anyPass.ts::anyPass` (skipped), `src/clone.ts::clone` (skipped), `src/conditional.ts::conditional` (skipped), `src/dropLast.ts::dropLast` (skipped), `src/dropWhile.ts::dropWhile` (skipped), `src/flat.ts::flat` (skipped), `src/fromKeys.ts::fromKeys` (skipped), `src/hasSubObject.ts::hasSubObject` (skipped), `src/intersection.ts::intersection` (skipped), `src/isDate.ts::isDate` (skipped), `src/isDeepEqual.ts::isDeepEqual` (skipped), `src/isEmptyish.ts::isEmptyish` (skipped), `src/isNonNull.ts::isNonNull` (skipped), `src/isNot.ts::isNot` (skipped), `src/isNullish.ts::isNullish` (skipped), `src/isStrictEqual.ts::isStrictEqual` (skipped), `src/isSymbol.ts::isSymbol` (skipped), `src/mapToObj.ts::mapToObj` (skipped), `src/median.ts::median` (skipped), `src/nthBy.ts::nthBy` (skipped), `src/objOf.ts::objOf` (skipped), `src/partialBind.ts::partialBind` (skipped), `src/partialLastBind.ts::partialLastBind` (skipped), `src/prop.ts::prop` (skipped), `src/purry.ts::purry` (skipped), `src/set.ts::set` (skipped), `src/sortBy.ts::sortBy` (skipped), `src/sortedIndexBy.ts::sortedIndexBy` (skipped), `src/sum.ts::sum` (skipped), `src/swapProps.ts::swapProps` (skipped), `src/takeLastWhile.ts::takeLastWhile` (skipped)
- `node_compared`: 32/32 did not reach `yes` (`skipped` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/allPass.ts::allPass` (skipped), `src/anyPass.ts::anyPass` (skipped), `src/clone.ts::clone` (skipped), `src/conditional.ts::conditional` (skipped), `src/dropLast.ts::dropLast` (skipped), `src/dropWhile.ts::dropWhile` (skipped), `src/flat.ts::flat` (skipped), `src/fromKeys.ts::fromKeys` (skipped), `src/hasSubObject.ts::hasSubObject` (skipped), `src/intersection.ts::intersection` (skipped), `src/isDate.ts::isDate` (skipped), `src/isDeepEqual.ts::isDeepEqual` (skipped), `src/isEmptyish.ts::isEmptyish` (skipped), `src/isNonNull.ts::isNonNull` (skipped), `src/isNot.ts::isNot` (skipped), `src/isNullish.ts::isNullish` (skipped), `src/isStrictEqual.ts::isStrictEqual` (skipped), `src/isSymbol.ts::isSymbol` (skipped), `src/mapToObj.ts::mapToObj` (skipped), `src/median.ts::median` (skipped), `src/nthBy.ts::nthBy` (skipped), `src/objOf.ts::objOf` (skipped), `src/partialBind.ts::partialBind` (skipped), `src/partialLastBind.ts::partialLastBind` (skipped), `src/prop.ts::prop` (skipped), `src/purry.ts::purry` (skipped), `src/set.ts::set` (skipped), `src/sortBy.ts::sortBy` (skipped), `src/sortedIndexBy.ts::sortedIndexBy` (skipped), `src/sum.ts::sum` (skipped), `src/swapProps.ts::swapProps` (skipped), `src/takeLastWhile.ts::takeLastWhile` (skipped)
- `protected_required`: 32/32 did not reach `yes` (`unadopted` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/allPass.ts::allPass` (unadopted), `src/anyPass.ts::anyPass` (unadopted), `src/clone.ts::clone` (unadopted), `src/conditional.ts::conditional` (unadopted), `src/dropLast.ts::dropLast` (unadopted), `src/dropWhile.ts::dropWhile` (unadopted), `src/flat.ts::flat` (unadopted), `src/fromKeys.ts::fromKeys` (unadopted), `src/hasSubObject.ts::hasSubObject` (unadopted), `src/intersection.ts::intersection` (unadopted), `src/isDate.ts::isDate` (unadopted), `src/isDeepEqual.ts::isDeepEqual` (unadopted), `src/isEmptyish.ts::isEmptyish` (unadopted), `src/isNonNull.ts::isNonNull` (unadopted), `src/isNot.ts::isNot` (unadopted), `src/isNullish.ts::isNullish` (unadopted), `src/isStrictEqual.ts::isStrictEqual` (unadopted), `src/isSymbol.ts::isSymbol` (unadopted), `src/mapToObj.ts::mapToObj` (unadopted), `src/median.ts::median` (unadopted), `src/nthBy.ts::nthBy` (unadopted), `src/objOf.ts::objOf` (unadopted), `src/partialBind.ts::partialBind` (unadopted), `src/partialLastBind.ts::partialLastBind` (unadopted), `src/prop.ts::prop` (unadopted), `src/purry.ts::purry` (unadopted), `src/set.ts::set` (unadopted), `src/sortBy.ts::sortBy` (unadopted), `src/sortedIndexBy.ts::sortedIndexBy` (unadopted), `src/sum.ts::sum` (unadopted), `src/swapProps.ts::swapProps` (unadopted), `src/takeLastWhile.ts::takeLastWhile` (unadopted)

</details>

<details><summary>overlay-uniswap-sdk: translated 0/3; compiled 0/3; bridge_proved 1/3; node_compared 0/3; protected_required 0/3</summary>

- `translated`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none
- `compiled`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none
- `bridge_proved`: 1/3 did not reach `yes` (`no` 1); unmeasured/not-applicable 0, measured negative 1. Functions: `src/phases.ts::getActiveSpendingPhase` (no)
- `node_compared`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none
- `protected_required`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none

</details>

<details><summary>overlay-remeda-purry: translated 0/3; compiled 0/3; bridge_proved 3/3; node_compared 0/3; protected_required 0/3</summary>

- `translated`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none
- `compiled`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none
- `bridge_proved`: 3/3 did not reach `yes` (`no` 3); unmeasured/not-applicable 0, measured negative 3. Functions: `src/clamp.ts::clamp` (no), `src/divide.ts::divide` (no), `src/join.ts::join` (no)
- `node_compared`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none
- `protected_required`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none

</details>

<details><summary>synthetic-ledger-control: translated 0/3; compiled 0/3; bridge_proved 0/3; node_compared 0/3; protected_required 0/3</summary>

- `translated`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none
- `compiled`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none
- `bridge_proved`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none
- `node_compared`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none
- `protected_required`: 0/3 did not reach `yes` (none); unmeasured/not-applicable 0, measured negative 0. Functions: none

</details>

<details><summary>upstream-typebox-validation: translated 32/32; compiled 32/32; bridge_proved 32/32; node_compared 32/32; protected_required 32/32</summary>

- `translated`: 32/32 did not reach `yes` (`no` 32); unmeasured/not-applicable 0, measured negative 32. Functions: `src/parser/runtime/types.ts::String` (no), `src/syntax/mapping.ts::KeywordBigIntMapping` (no), `src/syntax/mapping.ts::KeywordBooleanMapping` (no), `src/syntax/mapping.ts::LiteralBooleanMapping` (no), `src/syntax/mapping.ts::OptionalMapping` (no), `src/syntax/parser.ts::Constructor` (no), `src/syntax/parser.ts::GenericArgumentsList` (no), `src/syntax/parser.ts::Mapped` (no), `src/syntax/parser.ts::Parameter` (no), `src/syntax/parser.ts::ParameterList_0` (no), `src/syntax/parser.ts::Record` (no), `src/syntax/parser.ts::Uppercase` (no), `src/type/bigint/bigint.ts::BigInt` (no), `src/type/guard/kind.ts::IsLiteral` (no), `src/type/guard/type.ts::IsArgument` (no), `src/type/guard/type.ts::IsComputed` (no), `src/type/guard/type.ts::IsInteger` (no), `src/type/guard/type.ts::IsProperties` (no), `src/type/keyof/keyof-property-keys.ts::KeyOfPropertyKeys` (no), `src/type/recursive/recursive.ts::Recursive` (no), `src/type/registry/format.ts::Delete` (no), `src/type/registry/format.ts::Has` (no), `src/type/sets/set.ts::SetIntersectMany` (no), `src/type/sets/set.ts::SetIsSubset` (no), `src/type/sets/set.ts::SetUnionMany` (no), `src/value/delta/delta.ts::Patch` (no), `src/value/guard/guard.ts::IsAsyncIterator` (no), `src/value/guard/guard.ts::IsInstanceObject` (no), `src/value/guard/guard.ts::IsInt32Array` (no), `src/value/guard/guard.ts::IsObject` (no), `src/value/guard/guard.ts::IsString` (no), `src/value/guard/guard.ts::IsUint16Array` (no)
- `compiled`: 32/32 did not reach `yes` (`skipped` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/parser/runtime/types.ts::String` (skipped), `src/syntax/mapping.ts::KeywordBigIntMapping` (skipped), `src/syntax/mapping.ts::KeywordBooleanMapping` (skipped), `src/syntax/mapping.ts::LiteralBooleanMapping` (skipped), `src/syntax/mapping.ts::OptionalMapping` (skipped), `src/syntax/parser.ts::Constructor` (skipped), `src/syntax/parser.ts::GenericArgumentsList` (skipped), `src/syntax/parser.ts::Mapped` (skipped), `src/syntax/parser.ts::Parameter` (skipped), `src/syntax/parser.ts::ParameterList_0` (skipped), `src/syntax/parser.ts::Record` (skipped), `src/syntax/parser.ts::Uppercase` (skipped), `src/type/bigint/bigint.ts::BigInt` (skipped), `src/type/guard/kind.ts::IsLiteral` (skipped), `src/type/guard/type.ts::IsArgument` (skipped), `src/type/guard/type.ts::IsComputed` (skipped), `src/type/guard/type.ts::IsInteger` (skipped), `src/type/guard/type.ts::IsProperties` (skipped), `src/type/keyof/keyof-property-keys.ts::KeyOfPropertyKeys` (skipped), `src/type/recursive/recursive.ts::Recursive` (skipped), `src/type/registry/format.ts::Delete` (skipped), `src/type/registry/format.ts::Has` (skipped), `src/type/sets/set.ts::SetIntersectMany` (skipped), `src/type/sets/set.ts::SetIsSubset` (skipped), `src/type/sets/set.ts::SetUnionMany` (skipped), `src/value/delta/delta.ts::Patch` (skipped), `src/value/guard/guard.ts::IsAsyncIterator` (skipped), `src/value/guard/guard.ts::IsInstanceObject` (skipped), `src/value/guard/guard.ts::IsInt32Array` (skipped), `src/value/guard/guard.ts::IsObject` (skipped), `src/value/guard/guard.ts::IsString` (skipped), `src/value/guard/guard.ts::IsUint16Array` (skipped)
- `bridge_proved`: 32/32 did not reach `yes` (`skipped` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/parser/runtime/types.ts::String` (skipped), `src/syntax/mapping.ts::KeywordBigIntMapping` (skipped), `src/syntax/mapping.ts::KeywordBooleanMapping` (skipped), `src/syntax/mapping.ts::LiteralBooleanMapping` (skipped), `src/syntax/mapping.ts::OptionalMapping` (skipped), `src/syntax/parser.ts::Constructor` (skipped), `src/syntax/parser.ts::GenericArgumentsList` (skipped), `src/syntax/parser.ts::Mapped` (skipped), `src/syntax/parser.ts::Parameter` (skipped), `src/syntax/parser.ts::ParameterList_0` (skipped), `src/syntax/parser.ts::Record` (skipped), `src/syntax/parser.ts::Uppercase` (skipped), `src/type/bigint/bigint.ts::BigInt` (skipped), `src/type/guard/kind.ts::IsLiteral` (skipped), `src/type/guard/type.ts::IsArgument` (skipped), `src/type/guard/type.ts::IsComputed` (skipped), `src/type/guard/type.ts::IsInteger` (skipped), `src/type/guard/type.ts::IsProperties` (skipped), `src/type/keyof/keyof-property-keys.ts::KeyOfPropertyKeys` (skipped), `src/type/recursive/recursive.ts::Recursive` (skipped), `src/type/registry/format.ts::Delete` (skipped), `src/type/registry/format.ts::Has` (skipped), `src/type/sets/set.ts::SetIntersectMany` (skipped), `src/type/sets/set.ts::SetIsSubset` (skipped), `src/type/sets/set.ts::SetUnionMany` (skipped), `src/value/delta/delta.ts::Patch` (skipped), `src/value/guard/guard.ts::IsAsyncIterator` (skipped), `src/value/guard/guard.ts::IsInstanceObject` (skipped), `src/value/guard/guard.ts::IsInt32Array` (skipped), `src/value/guard/guard.ts::IsObject` (skipped), `src/value/guard/guard.ts::IsString` (skipped), `src/value/guard/guard.ts::IsUint16Array` (skipped)
- `node_compared`: 32/32 did not reach `yes` (`skipped` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/parser/runtime/types.ts::String` (skipped), `src/syntax/mapping.ts::KeywordBigIntMapping` (skipped), `src/syntax/mapping.ts::KeywordBooleanMapping` (skipped), `src/syntax/mapping.ts::LiteralBooleanMapping` (skipped), `src/syntax/mapping.ts::OptionalMapping` (skipped), `src/syntax/parser.ts::Constructor` (skipped), `src/syntax/parser.ts::GenericArgumentsList` (skipped), `src/syntax/parser.ts::Mapped` (skipped), `src/syntax/parser.ts::Parameter` (skipped), `src/syntax/parser.ts::ParameterList_0` (skipped), `src/syntax/parser.ts::Record` (skipped), `src/syntax/parser.ts::Uppercase` (skipped), `src/type/bigint/bigint.ts::BigInt` (skipped), `src/type/guard/kind.ts::IsLiteral` (skipped), `src/type/guard/type.ts::IsArgument` (skipped), `src/type/guard/type.ts::IsComputed` (skipped), `src/type/guard/type.ts::IsInteger` (skipped), `src/type/guard/type.ts::IsProperties` (skipped), `src/type/keyof/keyof-property-keys.ts::KeyOfPropertyKeys` (skipped), `src/type/recursive/recursive.ts::Recursive` (skipped), `src/type/registry/format.ts::Delete` (skipped), `src/type/registry/format.ts::Has` (skipped), `src/type/sets/set.ts::SetIntersectMany` (skipped), `src/type/sets/set.ts::SetIsSubset` (skipped), `src/type/sets/set.ts::SetUnionMany` (skipped), `src/value/delta/delta.ts::Patch` (skipped), `src/value/guard/guard.ts::IsAsyncIterator` (skipped), `src/value/guard/guard.ts::IsInstanceObject` (skipped), `src/value/guard/guard.ts::IsInt32Array` (skipped), `src/value/guard/guard.ts::IsObject` (skipped), `src/value/guard/guard.ts::IsString` (skipped), `src/value/guard/guard.ts::IsUint16Array` (skipped)
- `protected_required`: 32/32 did not reach `yes` (`unadopted` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/parser/runtime/types.ts::String` (unadopted), `src/syntax/mapping.ts::KeywordBigIntMapping` (unadopted), `src/syntax/mapping.ts::KeywordBooleanMapping` (unadopted), `src/syntax/mapping.ts::LiteralBooleanMapping` (unadopted), `src/syntax/mapping.ts::OptionalMapping` (unadopted), `src/syntax/parser.ts::Constructor` (unadopted), `src/syntax/parser.ts::GenericArgumentsList` (unadopted), `src/syntax/parser.ts::Mapped` (unadopted), `src/syntax/parser.ts::Parameter` (unadopted), `src/syntax/parser.ts::ParameterList_0` (unadopted), `src/syntax/parser.ts::Record` (unadopted), `src/syntax/parser.ts::Uppercase` (unadopted), `src/type/bigint/bigint.ts::BigInt` (unadopted), `src/type/guard/kind.ts::IsLiteral` (unadopted), `src/type/guard/type.ts::IsArgument` (unadopted), `src/type/guard/type.ts::IsComputed` (unadopted), `src/type/guard/type.ts::IsInteger` (unadopted), `src/type/guard/type.ts::IsProperties` (unadopted), `src/type/keyof/keyof-property-keys.ts::KeyOfPropertyKeys` (unadopted), `src/type/recursive/recursive.ts::Recursive` (unadopted), `src/type/registry/format.ts::Delete` (unadopted), `src/type/registry/format.ts::Has` (unadopted), `src/type/sets/set.ts::SetIntersectMany` (unadopted), `src/type/sets/set.ts::SetIsSubset` (unadopted), `src/type/sets/set.ts::SetUnionMany` (unadopted), `src/value/delta/delta.ts::Patch` (unadopted), `src/value/guard/guard.ts::IsAsyncIterator` (unadopted), `src/value/guard/guard.ts::IsInstanceObject` (unadopted), `src/value/guard/guard.ts::IsInt32Array` (unadopted), `src/value/guard/guard.ts::IsObject` (unadopted), `src/value/guard/guard.ts::IsString` (unadopted), `src/value/guard/guard.ts::IsUint16Array` (unadopted)

</details>

<details><summary>upstream-elysia-backend: translated 32/32; compiled 32/32; bridge_proved 32/32; node_compared 32/32; protected_required 32/32</summary>

- `translated`: 32/32 did not reach `yes` (`no` 32); unmeasured/not-applicable 0, measured negative 32. Functions: `src/adapter/bun/handler.ts::createStaticHandler` (no), `src/adapter/utils.ts::handleSet` (no), `src/adapter/utils.ts::mergeStatus` (no), `src/adapter/utils.ts::tee` (no), `src/adapter/web-standard/handler.ts::mapResponse` (no), `src/compose.ts::createHoc` (no), `src/schema.ts::getCookieValidator` (no), `src/schema.ts::getSchemaValidator` (no), `src/schema.ts::hasElysiaMeta` (no), `src/schema.ts::hasRef` (no), `src/schema.ts::mergeObjectSchemas` (no), `src/schema.ts::resolveSchema` (no), `src/sucrose.ts::bracketPairRange` (no), `src/sucrose.ts::bracketPairRangeReverse` (no), `src/sucrose.ts::findAlias` (no), `src/sucrose.ts::findParameterReference` (no), `src/sucrose.ts::isContextPassToFunction` (no), `src/sucrose.ts::mergeInference` (no), `src/sucrose.ts::sucrose` (no), `src/type-system/format.ts::parseDateTimeEmptySpace` (no), `src/type-system/utils.ts::compile` (no), `src/type-system/utils.ts::validateFile` (no), `src/universal/utils.ts::isCloudflareWorker` (no), `src/utils.ts::filterGlobalHook` (no), `src/utils.ts::form` (no), `src/utils.ts::injectChecksum` (no), `src/utils.ts::isSafeObjectKey` (no), `src/utils.ts::localHookToLifeCycleStore` (no), `src/utils.ts::mergeDeep` (no), `src/utils.ts::promoteEvent` (no), `src/utils.ts::safeAssign` (no), `src/ws/index.ts::createWSMessageParser` (no)
- `compiled`: 32/32 did not reach `yes` (`skipped` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/adapter/bun/handler.ts::createStaticHandler` (skipped), `src/adapter/utils.ts::handleSet` (skipped), `src/adapter/utils.ts::mergeStatus` (skipped), `src/adapter/utils.ts::tee` (skipped), `src/adapter/web-standard/handler.ts::mapResponse` (skipped), `src/compose.ts::createHoc` (skipped), `src/schema.ts::getCookieValidator` (skipped), `src/schema.ts::getSchemaValidator` (skipped), `src/schema.ts::hasElysiaMeta` (skipped), `src/schema.ts::hasRef` (skipped), `src/schema.ts::mergeObjectSchemas` (skipped), `src/schema.ts::resolveSchema` (skipped), `src/sucrose.ts::bracketPairRange` (skipped), `src/sucrose.ts::bracketPairRangeReverse` (skipped), `src/sucrose.ts::findAlias` (skipped), `src/sucrose.ts::findParameterReference` (skipped), `src/sucrose.ts::isContextPassToFunction` (skipped), `src/sucrose.ts::mergeInference` (skipped), `src/sucrose.ts::sucrose` (skipped), `src/type-system/format.ts::parseDateTimeEmptySpace` (skipped), `src/type-system/utils.ts::compile` (skipped), `src/type-system/utils.ts::validateFile` (skipped), `src/universal/utils.ts::isCloudflareWorker` (skipped), `src/utils.ts::filterGlobalHook` (skipped), `src/utils.ts::form` (skipped), `src/utils.ts::injectChecksum` (skipped), `src/utils.ts::isSafeObjectKey` (skipped), `src/utils.ts::localHookToLifeCycleStore` (skipped), `src/utils.ts::mergeDeep` (skipped), `src/utils.ts::promoteEvent` (skipped), `src/utils.ts::safeAssign` (skipped), `src/ws/index.ts::createWSMessageParser` (skipped)
- `bridge_proved`: 32/32 did not reach `yes` (`skipped` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/adapter/bun/handler.ts::createStaticHandler` (skipped), `src/adapter/utils.ts::handleSet` (skipped), `src/adapter/utils.ts::mergeStatus` (skipped), `src/adapter/utils.ts::tee` (skipped), `src/adapter/web-standard/handler.ts::mapResponse` (skipped), `src/compose.ts::createHoc` (skipped), `src/schema.ts::getCookieValidator` (skipped), `src/schema.ts::getSchemaValidator` (skipped), `src/schema.ts::hasElysiaMeta` (skipped), `src/schema.ts::hasRef` (skipped), `src/schema.ts::mergeObjectSchemas` (skipped), `src/schema.ts::resolveSchema` (skipped), `src/sucrose.ts::bracketPairRange` (skipped), `src/sucrose.ts::bracketPairRangeReverse` (skipped), `src/sucrose.ts::findAlias` (skipped), `src/sucrose.ts::findParameterReference` (skipped), `src/sucrose.ts::isContextPassToFunction` (skipped), `src/sucrose.ts::mergeInference` (skipped), `src/sucrose.ts::sucrose` (skipped), `src/type-system/format.ts::parseDateTimeEmptySpace` (skipped), `src/type-system/utils.ts::compile` (skipped), `src/type-system/utils.ts::validateFile` (skipped), `src/universal/utils.ts::isCloudflareWorker` (skipped), `src/utils.ts::filterGlobalHook` (skipped), `src/utils.ts::form` (skipped), `src/utils.ts::injectChecksum` (skipped), `src/utils.ts::isSafeObjectKey` (skipped), `src/utils.ts::localHookToLifeCycleStore` (skipped), `src/utils.ts::mergeDeep` (skipped), `src/utils.ts::promoteEvent` (skipped), `src/utils.ts::safeAssign` (skipped), `src/ws/index.ts::createWSMessageParser` (skipped)
- `node_compared`: 32/32 did not reach `yes` (`skipped` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/adapter/bun/handler.ts::createStaticHandler` (skipped), `src/adapter/utils.ts::handleSet` (skipped), `src/adapter/utils.ts::mergeStatus` (skipped), `src/adapter/utils.ts::tee` (skipped), `src/adapter/web-standard/handler.ts::mapResponse` (skipped), `src/compose.ts::createHoc` (skipped), `src/schema.ts::getCookieValidator` (skipped), `src/schema.ts::getSchemaValidator` (skipped), `src/schema.ts::hasElysiaMeta` (skipped), `src/schema.ts::hasRef` (skipped), `src/schema.ts::mergeObjectSchemas` (skipped), `src/schema.ts::resolveSchema` (skipped), `src/sucrose.ts::bracketPairRange` (skipped), `src/sucrose.ts::bracketPairRangeReverse` (skipped), `src/sucrose.ts::findAlias` (skipped), `src/sucrose.ts::findParameterReference` (skipped), `src/sucrose.ts::isContextPassToFunction` (skipped), `src/sucrose.ts::mergeInference` (skipped), `src/sucrose.ts::sucrose` (skipped), `src/type-system/format.ts::parseDateTimeEmptySpace` (skipped), `src/type-system/utils.ts::compile` (skipped), `src/type-system/utils.ts::validateFile` (skipped), `src/universal/utils.ts::isCloudflareWorker` (skipped), `src/utils.ts::filterGlobalHook` (skipped), `src/utils.ts::form` (skipped), `src/utils.ts::injectChecksum` (skipped), `src/utils.ts::isSafeObjectKey` (skipped), `src/utils.ts::localHookToLifeCycleStore` (skipped), `src/utils.ts::mergeDeep` (skipped), `src/utils.ts::promoteEvent` (skipped), `src/utils.ts::safeAssign` (skipped), `src/ws/index.ts::createWSMessageParser` (skipped)
- `protected_required`: 32/32 did not reach `yes` (`unadopted` 32); unmeasured/not-applicable 32, measured negative 0. Functions: `src/adapter/bun/handler.ts::createStaticHandler` (unadopted), `src/adapter/utils.ts::handleSet` (unadopted), `src/adapter/utils.ts::mergeStatus` (unadopted), `src/adapter/utils.ts::tee` (unadopted), `src/adapter/web-standard/handler.ts::mapResponse` (unadopted), `src/compose.ts::createHoc` (unadopted), `src/schema.ts::getCookieValidator` (unadopted), `src/schema.ts::getSchemaValidator` (unadopted), `src/schema.ts::hasElysiaMeta` (unadopted), `src/schema.ts::hasRef` (unadopted), `src/schema.ts::mergeObjectSchemas` (unadopted), `src/schema.ts::resolveSchema` (unadopted), `src/sucrose.ts::bracketPairRange` (unadopted), `src/sucrose.ts::bracketPairRangeReverse` (unadopted), `src/sucrose.ts::findAlias` (unadopted), `src/sucrose.ts::findParameterReference` (unadopted), `src/sucrose.ts::isContextPassToFunction` (unadopted), `src/sucrose.ts::mergeInference` (unadopted), `src/sucrose.ts::sucrose` (unadopted), `src/type-system/format.ts::parseDateTimeEmptySpace` (unadopted), `src/type-system/utils.ts::compile` (unadopted), `src/type-system/utils.ts::validateFile` (unadopted), `src/universal/utils.ts::isCloudflareWorker` (unadopted), `src/utils.ts::filterGlobalHook` (unadopted), `src/utils.ts::form` (unadopted), `src/utils.ts::injectChecksum` (unadopted), `src/utils.ts::isSafeObjectKey` (unadopted), `src/utils.ts::localHookToLifeCycleStore` (unadopted), `src/utils.ts::mergeDeep` (unadopted), `src/utils.ts::promoteEvent` (unadopted), `src/utils.ts::safeAssign` (unadopted), `src/ws/index.ts::createWSMessageParser` (unadopted)

</details>

## Node input coverage and exclusions

These totals are summed from the pinned per-function `cases` across every row, including a row whose generated inputs were wholly excluded. Rows without recorded counts contribute no inputs. `failed` means the model could not evaluate the case. The counts do not distinguish safe-integer limits from other causes, such as an unrepresentable input or division by zero. `skipped` means the Node outcome was unmodelled. Neither kind is an agreement or a disagreement.

| Workload | Rows with input counts | Inputs counted | Measured coverage | Agree | Differ | Failed/model limit | Skipped/unmodelled | Excluded |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| upstream-uniswap-liquidity-launcher | 0/32 | 0 | no pinned input counts | 0 | 0 | 0 | 0 | 0 |
| upstream-remeda | 0/32 | 0 | no pinned input counts | 0 | 0 | 0 | 0 | 0 |
| overlay-uniswap-sdk | 3/3 | 600 | 544/600 (90.7%) | 544 | 0 | 56 | 0 | 56 |
| overlay-remeda-purry | 3/3 | 1200 | 979/1200 (81.6%) | 979 | 0 | 221 | 0 | 221 |
| synthetic-ledger-control | 3/3 | 600 | 521/600 (86.8%) | 521 | 0 | 79 | 0 | 79 |
| upstream-typebox-validation | 0/32 | 0 | no pinned input counts | 0 | 0 | 0 | 0 | 0 |
| upstream-elysia-backend | 0/32 | 0 | no pinned input counts | 0 | 0 | 0 | 0 | 0 |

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
| upstream-typebox-validation | installed | npm 11.17.0, scripts disabled, 1 module roots |
| upstream-elysia-backend | installed | bun 1.3.14, scripts disabled, 1 module roots |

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

### upstream-typebox-validation
- 8× src/type/schema/schema.ts:N: the type `_` is not supported yet
- 6× src/value/guard/guard.ts:N: the type `_` is not supported yet
- 4× src/syntax/mapping.ts:N: the type `_` is not supported yet
- 4× src/type/guard/type.ts:N: the type `_` is not supported yet
- 3× src/type/sets/set.ts:N: the type `_` is not supported yet
- 2× src/type/registry/format.ts:N: add a return type of `_`: functions a guarantee reaches must write out their types
- 1× src/parser/runtime/types.ts:N: the type `_` is not supported yet
- 1× the name `_` has no Lean spelling yet
- 1× src/type/guard/kind.ts:N: the type `_` is not supported yet
- 1× src/type/recursive/recursive.ts:N: empty records are not supported
- 1× src/value/delta/delta.ts:N: the type `_` is not supported yet

### upstream-elysia-backend
- 5× src/utils.ts:N: the type `_` is not supported yet
- 3× src/sucrose.ts:N: add a return type of `_`: functions a guarantee reaches must write out their types
- 2× src/schema.ts:N: the type `_` is not supported yet
- 2× node_modules/@sinclair/typebox/build/esm/type/schema/anyschema.d.mts:N: union members need a string `_` field
- 2× src/sucrose.ts:N: the type `_` is not supported yet
- 1× src/adapter/bun/handler.ts:N: the type `_` is not supported yet
- 1× src/types.ts:N: this type is not supported yet
- 1× src/adapter/utils.ts:N: the type `_` is not supported yet
- 1× src/adapter/utils.ts:N: assignment inside a nested function is not supported yet
- 1× src/adapter/web-standard/handler.ts:N: the type `_` is not supported yet
- 1× src/compose.ts:N: this code turns off compiler errors with a `_` comment
- 1× src/types.ts:N: union members need a string `_` field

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
| upstream-typebox-validation translation batch | 36 | 2.217 | 3.061 | 8.639 |
| upstream-typebox-validation compile batch | 0 | None | None | None |
| upstream-typebox-validation bridge batch | 0 | None | None | None |
| upstream-typebox-validation Node batch | 0 | None | None | None |
| upstream-typebox-validation bridge/function | 0 | None | None | None |
| upstream-elysia-backend translation batch | 36 | 2.188 | 3.704 | 8.467 |
| upstream-elysia-backend compile batch | 0 | None | None | None |
| upstream-elysia-backend bridge batch | 0 | None | None | None |
| upstream-elysia-backend Node batch | 0 | None | None | None |
| upstream-elysia-backend bridge/function | 0 | None | None | None |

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
| upstream-typebox-validation | 0/32 [0.000, 0.107] | 0/32 [0.000, 0.107] | 0/32 [0.000, 0.107] |
| upstream-elysia-backend | 0/32 [0.000, 0.107] | 0/32 [0.000, 0.107] | 0/32 [0.000, 0.107] |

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
| upstream-typebox-validation | inventory denominator unchanged | PASS | frozen 494, now 494 |
| upstream-typebox-validation | inventory hash unchanged | PASS | 050cb80bbb9d9443fc078ed26da443dc5bd4dd1c93c40c022ec5698aaf8c1e0e |
| upstream-typebox-validation | sample selection unchanged | PASS | 32 deterministic targets |
| upstream-typebox-validation | package tree hash unchanged | PASS | 8749245779a83d9c902031a5b9d7e0901ff0bf56f582d20b49dbb9585e080346 |
| upstream-typebox-validation | dependency lockfile unchanged | PASS | 7b9fbdf4ad124b549692c4244dce21483ddcd42f4080386cb04106e9ea173e4b |
| upstream-typebox-validation | upstream has no adoption manifest | PASS | proofci manifest absent |
| upstream-elysia-backend | inventory denominator unchanged | PASS | frozen 129, now 129 |
| upstream-elysia-backend | inventory hash unchanged | PASS | a4dbc098f81f04bfb4efba00fb4f5f8020288e73bd2fdbf21c48fc0562bb84ad |
| upstream-elysia-backend | sample selection unchanged | PASS | 32 deterministic targets |
| upstream-elysia-backend | package tree hash unchanged | PASS | c15ecff585d355b1a25f75f37824b4c95675eea051057ba6b221311d5a02de6a |
| upstream-elysia-backend | dependency lockfile unchanged | PASS | 1e9ef9725947f7bd596aff14a34d388cfd938e052e03c3a9490b7596407acaff |
| upstream-elysia-backend | upstream has no adoption manifest | PASS | proofci manifest absent |

## Reproduce

```sh
python3 typescript/survey/scorecard.py run --lock typescript/survey/scorecard.lock.json --work-dir .scratch/scorecard-run --out-dir typescript/survey/evidence --repo-root . --skip-protection
python3 typescript/survey/scorecard.py protect --lock typescript/survey/scorecard.lock.json --evidence typescript/survey/evidence/typescript-scorecard.json --work-dir .scratch/scorecard-protection --repo-root .
python3 typescript/survey/scorecard.py check --lock typescript/survey/scorecard.lock.json --evidence typescript/survey/evidence/typescript-scorecard.json
```

Raw per-function rows, exact commands, container output tails, install records and report metadata are in the companion JSON artifact.
