# Retrospective pilot: trusted per-guarantee verification records

This is an offline, read-only retrospective against frozen public history and ProofCI v0.3.2 cost evidence. It does not implement reuse, write a cache, fork a project, add a service, activate a production gate, or do proof-bundle work.

## Verdict

Reusable per-guarantee records still cannot be justified from existing artifacts: signed trusted records are absent, so conservative realized saving is **0 seconds**. The new consecutive real-history windows are screening evidence only. Path-disjoint rows are **prospective overlaps**, not input-equivalence hits, because no exact observable input digest exists to compare.

## Frozen sample and separation

- Frozen at: `2026-12-06T22:41:51Z`; original purposive sample freeze: `2026-12-06T21:53:36Z`.
- Rows: 66 total = 40 predeclared consecutive real-history rows + 21 legacy purposive TypeScript edge rows + 4 owned Rust controls + 1 separated upstream negative-control row.
- Real-history rows are reported only per language. Legacy purposive rows and controls are preserved but separated; they are not population evidence. 3 remeda PRs naturally appear both in the consecutive window and the preserved purposive legacy cohort; cohorts are never pooled, so they are not double-counted.
- Every row carries exact base/head commit IDs. Changed-file lists are complete only when the paginated GitHub PR file entries, the PR `changed_files` count, and a frozen-revision git diff count all agree.

## Predeclared consecutive windows

Window membership was fixed in `real-history-window-plan.json` before file hits were classified: the 20 most recently merged non-draft PRs at or before `2026-12-06T22:00:00Z`, in merge order, with no hit-based exclusion or substitution.

| language | upstream | overlay version | merged range | consecutive cross-check | PRs |
|---|---|---|---|---|---|
| rust | `serde-rs/json` | `serde-json-value-number-v1` | `2025-07-31T23:20:48Z` … `2026-12-06T18:59:02Z` | PASS | 1371, 1361, 1355, 1333, 1345, 1347, 1346, 1334, 1331, 1324, 1306, 1304, 1305, 1295, 1285, 1286, 1271, 1264, 1268, 1265 |
| typescript | `remeda/remeda` | `remeda-purry-release-v2.62.4-v1` | `2026-11-09T14:35:20Z` … `2026-12-06T14:23:26Z` | PASS | 1514, 1515, 1516, 1518, 1512, 1511, 1510, 1506, 1505, 1504, 1503, 1501, 1500, 1499, 1498, 1494, 1497, 1496, 1495, 1493 |

The Rust upstream is `serde-rs/json` at fixture ref `v1.0.156` / commit `bbb495a07e53941da7a80032f1e873dc6ea95872`. The TypeScript upstream is `remeda/remeda` at fixture ref `v2.62.4` / commit `b7d47c0acee6a7ae55f1e2312d275e50a0612e73`, reusing the versioned purry fixture overlay. These are counterfactual protected overlays: upstream never adopted ProofCI. The consecutive cross-check passes only when an independent GitHub merged-date search over the window date range reproduces exactly the same top-20 merge sequence; its query and URLs are frozen in `sample-manifest.json`.

## Method and conservative unknowns

The classifier treats path evidence as a screen only. Policy, contract/proof module, runtime/build/lockfile, target, shared dependency, caller, test, coverage, and strength inputs make rows unknown. Rename handling evaluates **both** `filename` (new path) and `previous_filename` (old path); deletions count as changed inputs; unknown or missing file statuses are malformed inputs; paginated-file mismatches, scan truncation, missing completeness metadata, or failed frozen-revision diff verification make the whole row `unknown_requires_full_verification`.

`prospective_whole_input_overlap` means no old or new changed path intersects the conservative overlay. It is not a hit. A row becomes `input_equivalence_hit` only when exact observable inputs match; no frozen artifact carries the digests needed for that status.

## Real-history classification

| language | samples | prospective overlap | conditional candidate | unknown | exact input hit | verified file completeness |
|---|---:|---:|---:|---:|---:|---:|
| rust | 20 | 0 | 1 | 19 | 0 | 20/20 |
| typescript | 20 | 2 | 3 | 15 | 0 | 20/20 |

Observed prospective-overlap rates use the Wilson interval only as uncertainty display; the rows are consecutive windows, not a claim about all future history.

| language | prospective rate | Wilson 95% interval |
|---|---:|---:|
| rust | 0.0% | 0.0%–16.1% |
| typescript | 10.0% | 2.8%–30.1% |

## Cost evidence: ceilings versus modeled estimates

Costs are the v0.3.2 owned-fixture cold-miss medians, used as a proxy because no upstream-specific ProofCI cost exists. Rust median: 29.0 verifier seconds and 93.5 Action seconds. TypeScript median: 27.9 verifier seconds and 77.0 Action seconds. TypeScript verification lanes overlap, so phase durations are never summed.

Three different quantities are deliberately separate:

1. **Simple absolute ceiling:** every sample cannot save more than its full cold verifier or Action cost. This is provable but trivial.
2. **Simple whole-sample ceiling:** a prospective whole-input overlap cannot save more than the full cost of that sample, and only if exact observable inputs actually match. Rows requiring full verification contribute zero to this whole-sample ceiling.
3. **Modeled guarantee-weighted estimate:** conditional candidates are weighted by guarantee count. This is only a model, not an upper bound, because guarantees do not have equal measured cost and overlapping lanes may make critical-path saving smaller.

Window totals and per-cold-Action values are also separate. Dividing by the number of window rows gives the expected value per cold Action under the model; the window total is not a per-Action saving.

| language | metric | window total s | per cold Action s | percent of one cold run |
|---|---|---:|---:|---:|
| rust | absolute verifier ceiling | 581.0 | 29.0 | 100.0% |
| rust | whole-sample verifier ceiling | 0.0 | 0.0 | 0.0% |
| rust | modeled guarantee-weighted verifier estimate | 87.2 | 4.4 | 15.0% |
| rust | absolute Action ceiling | 1870.0 | 93.5 | 100.0% |
| rust | whole-sample Action ceiling | 0.0 | 0.0 | 0.0% |
| typescript | absolute verifier ceiling | 557.0 | 27.9 | 100.0% |
| typescript | whole-sample verifier ceiling | 55.7 | 2.8 | 10.0% |
| typescript | modeled guarantee-weighted verifier estimate | 139.2 | 7.0 | 25.0% |
| typescript | absolute Action ceiling | 1540.0 | 77.0 | 100.0% |
| typescript | whole-sample Action ceiling | 154.0 | 7.7 | 10.0% |

The modeled verifier estimate includes full-sample cost for prospective overlaps plus guarantee-count-weighted conditional candidates. It is not evidence that the critical path would fall by that amount. Conservative realized saving today remains 0 because signed trusted records and exact input digests are unavailable.

## Representative pilot go/no-go

The decision rule was predeclared before hit classification in `real-history-window-plan.json`; it is a product threshold for whether expensive pilot instrumentation is worth doing, not a correctness proof.

| language | verdict | completeness check | prospective overlap check | modeled estimate check |
|---|---|---|---|---|
| rust | **NO-GO** | PASS | FAIL | PASS |
| typescript | **NO-GO** | PASS | FAIL | PASS |

Rust verdict: **NO-GO** for representative pilot testing. TypeScript verdict: **NO-GO** for representative pilot testing.

## Cohort separation

| cohort/language | samples | prospective | conditional | unknown | exact hits | verified completeness |
|---|---:|---:|---:|---:|---:|---:|
| owned_rust_control/rust | 4 | 0 | 0 | 4 | 0 | 4/4 |
| purposive_typescript_edge_enriched/typescript | 21 | 4 | 1 | 16 | 0 | 21/21 |
| real_history_consecutive_window/rust | 20 | 0 | 1 | 19 | 0 | 20/20 |
| real_history_consecutive_window/typescript | 20 | 2 | 3 | 15 | 0 | 20/20 |
| upstream_negative_control/typescript | 1 | 0 | 0 | 1 | 0 | 1/1 |

The owned Rust demo rows remain controls. The legacy TypeScript rows remain purposively edge-enriched and biased; neither cohort is pooled with the consecutive windows.

### Median phase evidence (not additive)

| language | extract | equivalence | bridge | contract | vacuity | proofs | mutation | critical-path total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| rust | 4.8 | 0.0 | 0.0 | 8.4 | 0.0 | 15.9 | 0.0 | 29.0 |
| typescript | 0.8 | 0.6 | 9.4 | 13.7 | 22.2 | 13.6 | 0.0 | 27.9 |

### Per-sample classifications

X/P/C/U counts are exact-input-hit, prospective-overlap, conditional-candidate, and unknown guarantee counts. Path hits are screening evidence only.

| sample | cohort | classification | guarantees X/P/C/U | policy/proof/env hits | dep/shared hits | verification-only hits | affected units |
|---|---|---|---|---:|---:|---:|---|
| `rust-demo-ledger-pr-1` | owned_rust_control | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 1/0 | 0 | fees,transfer |
| `rust-demo-ledger-pr-2` | owned_rust_control | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 1/0 | 0 | fees,transfer |
| `rust-demo-ledger-pr-3` | owned_rust_control | `unknown_requires_full_verification` | 0/0/0/4 | 1/0/1 | 0/0 | 0 | none |
| `rust-demo-ledger-pr-4` | owned_rust_control | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/2 | 1/0 | 0 | fees,transfer |
| `ts-umami-can-view-link-pr-4317` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/2 | 0/0/0 | 4/3 | 3 | can-view-link |
| `ts-umami-can-view-link-pr-4823` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/2 | 0/0/0 | 2/2 | 3 | none |
| `ts-umami-can-view-link-pr-4846` | purposive_typescript_edge_enriched | `prospective_whole_input_overlap` | 0/2/0/0 | 0/0/0 | 0/0 | 0 | none |
| `ts-umami-can-view-link-pr-4845` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/2 | 0/0/2 | 0/0 | 0 | none |
| `ts-t3code-effect-pr-49373` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 2/1 | 0 | resolve-project-thread |
| `ts-t3code-effect-pr-39489` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 9/8 | 3 | resolve-interaction-mode |
| `ts-t3code-effect-pr-50154` | purposive_typescript_edge_enriched | `prospective_whole_input_overlap` | 0/4/0/0 | 0/0/0 | 0/0 | 0 | none |
| `ts-uniswap-launcher-pr-664` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/3 | 0/0/0 | 2/1 | 2 | pricing,tick-spacing |
| `ts-uniswap-launcher-pr-792` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/3 | 0/0/0 | 2/2 | 3 | none |
| `ts-uniswap-launcher-pr-780` | purposive_typescript_edge_enriched | `prospective_whole_input_overlap` | 0/3/0/0 | 0/0/0 | 0/0 | 0 | none |
| `ts-uniswap-launcher-pr-793` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/3 | 0/0/1 | 0/0 | 0 | none |
| `ts-actual-spending-pr-9844` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/2 | 0/0/0 | 2/1 | 0 | spending-phase |
| `ts-actual-spending-pr-9872` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/2 | 0/0/0 | 3/2 | 0 | spending-phase |
| `ts-actual-spending-pr-9861` | purposive_typescript_edge_enriched | `prospective_whole_input_overlap` | 0/2/0/0 | 0/0/0 | 0/0 | 0 | none |
| `ts-actual-spending-pr-9873` | purposive_typescript_edge_enriched | `per_guarantee_candidate_conditional` | 0/0/2/0 | 0/0/0 | 0/0 | 6 | none |
| `ts-date-fns-parse-pr-4191` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/43 | 45/43 | 1541 | day-of-year,leap-year,time |
| `ts-date-fns-parse-pr-4401` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/4 | 0/0 | 0 | none |
| `ts-date-fns-parse-pr-4392` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/7 | 1/1 | 7 | none |
| `ts-remeda-purry-pr-1495` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/0 | 27/24 | 147 | clamp,divide,join |
| `ts-remeda-purry-pr-1518` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/3 | 0/0 | 0 | none |
| `ts-remeda-purry-pr-1515` | purposive_typescript_edge_enriched | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/2 | 0/0 | 0 | none |
| `ts-remeda-purry-pr-1281` | upstream_negative_control | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/0 | 3/0 | 156 | clamp,divide,join |
| `real-history-rust-serde-json-value-number-pr-1371` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 1/1 | 1 | none |
| `real-history-rust-serde-json-value-number-pr-1361` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/2/2 | 0/0/0 | 1/0 | 1 | json-value |
| `real-history-rust-serde-json-value-number-pr-1355` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/2/2 | 0/0/0 | 1/0 | 1 | json-number |
| `real-history-rust-serde-json-value-number-pr-1333` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/1 | 1/1 | 0 | none |
| `real-history-rust-serde-json-value-number-pr-1345` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 1/1 | 2 | none |
| `real-history-rust-serde-json-value-number-pr-1347` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/2/2 | 0/0/0 | 1/0 | 1 | json-number |
| `real-history-rust-serde-json-value-number-pr-1346` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 1/1 | 1 | none |
| `real-history-rust-serde-json-value-number-pr-1334` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/3 | 0/0 | 1 | none |
| `real-history-rust-serde-json-value-number-pr-1331` | real_history_consecutive_window | `per_guarantee_candidate_conditional` | 0/0/4/0 | 0/0/0 | 0/0 | 2 | none |
| `real-history-rust-serde-json-value-number-pr-1324` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 1/1 | 1 | none |
| `real-history-rust-serde-json-value-number-pr-1306` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 2/1 | 1 | json-number |
| `real-history-rust-serde-json-value-number-pr-1304` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/1 | 4/3 | 2 | json-number |
| `real-history-rust-serde-json-value-number-pr-1305` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/1 | 0/0 | 0 | none |
| `real-history-rust-serde-json-value-number-pr-1295` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 2/2 | 0 | none |
| `real-history-rust-serde-json-value-number-pr-1285` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/1 | 0/0 | 1 | none |
| `real-history-rust-serde-json-value-number-pr-1286` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/1 | 0/0 | 0 | none |
| `real-history-rust-serde-json-value-number-pr-1271` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 1/1 | 0 | none |
| `real-history-rust-serde-json-value-number-pr-1264` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 1/1 | 0 | none |
| `real-history-rust-serde-json-value-number-pr-1268` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/4 | 0/0/0 | 1/1 | 0 | none |
| `real-history-rust-serde-json-value-number-pr-1265` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/2/2 | 0/0/0 | 1/0 | 0 | json-value |
| `real-history-ts-remeda-purry-pr-1514` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/4 | 0/0 | 6 | none |
| `real-history-ts-remeda-purry-pr-1515` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/2 | 0/0 | 0 | none |
| `real-history-ts-remeda-purry-pr-1516` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/1 | 0/0 | 0 | none |
| `real-history-ts-remeda-purry-pr-1518` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/3 | 0/0 | 0 | none |
| `real-history-ts-remeda-purry-pr-1512` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/5 | 0/0 | 0 | none |
| `real-history-ts-remeda-purry-pr-1511` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/6 | 0/0 | 0 | none |
| `real-history-ts-remeda-purry-pr-1510` | real_history_consecutive_window | `prospective_whole_input_overlap` | 0/6/0/0 | 0/0/0 | 0/0 | 0 | none |
| `real-history-ts-remeda-purry-pr-1506` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/0 | 2/2 | 5 | none |
| `real-history-ts-remeda-purry-pr-1505` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/2 | 0/0 | 0 | none |
| `real-history-ts-remeda-purry-pr-1504` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/0 | 5/5 | 23 | none |
| `real-history-ts-remeda-purry-pr-1503` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/0 | 4/4 | 7 | none |
| `real-history-ts-remeda-purry-pr-1501` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/0 | 1/1 | 4 | none |
| `real-history-ts-remeda-purry-pr-1500` | real_history_consecutive_window | `per_guarantee_candidate_conditional` | 0/0/6/0 | 0/0/0 | 0/0 | 2 | none |
| `real-history-ts-remeda-purry-pr-1499` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/0 | 13/13 | 25 | none |
| `real-history-ts-remeda-purry-pr-1498` | real_history_consecutive_window | `prospective_whole_input_overlap` | 0/6/0/0 | 0/0/0 | 0/0 | 0 | none |
| `real-history-ts-remeda-purry-pr-1494` | real_history_consecutive_window | `per_guarantee_candidate_conditional` | 0/0/6/0 | 0/0/0 | 0/0 | 11 | none |
| `real-history-ts-remeda-purry-pr-1497` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/2 | 0/0 | 0 | none |
| `real-history-ts-remeda-purry-pr-1496` | real_history_consecutive_window | `per_guarantee_candidate_conditional` | 0/0/6/0 | 0/0/0 | 0/0 | 3 | none |
| `real-history-ts-remeda-purry-pr-1495` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/0 | 27/24 | 147 | clamp,divide,join |
| `real-history-ts-remeda-purry-pr-1493` | real_history_consecutive_window | `unknown_requires_full_verification` | 0/0/0/6 | 0/0/0 | 19/16 | 175 | clamp,divide,join |

## Negative controls

| control | result | evidence |
|---|---|---|
| `rust-demo-pr3-policy-weakening` | PASS | classification=unknown_requires_full_verification |
| `rust-demo-pr2-planted-rounding` | PASS | classification=unknown_requires_full_verification |
| `rust-demo-pr4-dependency-helper` | PASS | classification=unknown_requires_full_verification |
| `v032-rust-failing` | PASS | {"fees/fee-capped": "unproven", "fees/zero-amount": "unproven", "transfer/conservation": "verified", "transfer/rejects-overdraft": "verified"} |
| `v032-ts-failing` | PASS | {"pricing/bounded-drift": "unproven", "pricing/on-a-tick": "unproven", "spending-phase/earliest-before-any": "verified", "spending-phase/last-started": "verified", "tick-spacing/positive": "unproven"} |
| `remeda-pr1281-comment-only` | PASS | classification=unknown_requires_full_verification; target-file comment edits remain unknown rather than assumed equivalent |

The full v0.3.2 failing reports still show per-guarantee outcome asymmetry, but those reports do not supply trusted input digests or signed verdict records.

## Exact sources

Primary frozen inputs are exact immutable objects in `sample-manifest.json`: each row stores the GitHub PR detail URL, paginated file URLs, PR HTML URL, base SHA, head SHA, merge SHA, merge timestamp, frozen-diff merge base, entry counts, and verification status. The selection scan URLs are in `real_history_windows[].selection_scan_pages`.

| window | PR | merged at | base SHA | head SHA |
|---|---:|---|---|---|
| `rust-serde-json-consecutive-v1` | 1371 | `2026-12-06T18:59:02Z` | `8c535a260ce561eaab4111aafc29038eb9f77ff3` | `54ccea4805ddc0fc7b9749189cc408c0f5081913` |
| `rust-serde-json-consecutive-v1` | 1361 | `2026-12-06T18:43:15Z` | `8c535a260ce561eaab4111aafc29038eb9f77ff3` | `ff28c353577a12b9a59633c20bd200645a116aed` |
| `rust-serde-json-consecutive-v1` | 1355 | `2026-10-16T03:46:11Z` | `20572a6d066958542d79cdd6cf1a7cd9f0c8e1f8` | `4db7fd645b7403b8137d2ea5b27ee2330c6b26db` |
| `rust-serde-json-consecutive-v1` | 1333 | `2026-10-11T15:27:03Z` | `afdf6fc67247dd7fa4fcde1381e6ecc6bcc7a30e` | `35ca8ef0bc2f0d2e5be5fbb93374811f100399af` |
| `rust-serde-json-consecutive-v1` | 1345 | `2026-10-11T13:50:43Z` | `afdf6fc67247dd7fa4fcde1381e6ecc6bcc7a30e` | `452afa2630f1d568ba06a5f43ad2e2f5303ac000` |
| `rust-serde-json-consecutive-v1` | 1347 | `2026-10-10T16:43:48Z` | `afdf6fc67247dd7fa4fcde1381e6ecc6bcc7a30e` | `d8bbd390f0f04331ff3e66fc2e0d7cd40faa06c0` |
| `rust-serde-json-consecutive-v1` | 1346 | `2026-10-10T16:40:57Z` | `afdf6fc67247dd7fa4fcde1381e6ecc6bcc7a30e` | `65a38ed64553347f4e67e9e57421e1d8bca3e21a` |
| `rust-serde-json-consecutive-v1` | 1334 | `2026-07-28T21:54:33Z` | `de8500740cdcabffb9734f503e4889def823cf10` | `99edc94fc340fe3bccad69794f29d2ed14e15156` |
| `rust-serde-json-consecutive-v1` | 1331 | `2026-07-20T05:53:58Z` | `827a315bf2198558f0325b07bcc1e2cd973aba2f` | `0406d96860e9d8b9252e2002fa3e626ae48ca1b0` |
| `rust-serde-json-consecutive-v1` | 1324 | `2026-05-21T20:23:39Z` | `5d30df60e916e9b8fc46c74794007ff271fdfbbf` | `2037b634f9dccbddc11cff189ebeb5854fa0e01c` |
| `rust-serde-json-consecutive-v1` | 1306 | `2026-01-06T16:21:26Z` | `8b291c4c5620476d6834c69fbfb24d13a24d4596` | `eeb2bcd3f2fd2300de21381e23b3cebd33bfca30` |
| `rust-serde-json-consecutive-v1` | 1304 | `2025-12-23T22:11:48Z` | `75ad7e6b4eb8a26560300d2d7332d6dd8cd5b277` | `e757a3d8813bfacad8354ae3af89fa19a471da6b` |
| `rust-serde-json-consecutive-v1` | 1305 | `2025-12-22T12:02:15Z` | `01182e54b5dbadee79696bd472b67391e92679af` | `a09210adf529842b912db6f69ad9858ad2f90e16` |
| `rust-serde-json-consecutive-v1` | 1295 | `2025-11-04T17:24:53Z` | `ce410dd77926181445321ce178fbc492a44328aa` | `250dc8a37b98a0a94d669609cb353c41885ce540` |
| `rust-serde-json-consecutive-v1` | 1285 | `2025-09-13T23:31:44Z` | `6beb6cd596a00f8838dc0cfc8876ed8fd065896f` | `d21e8ce7a7cc0bab2d53293de42b6343ef1d9144` |
| `rust-serde-json-consecutive-v1` | 1286 | `2025-09-13T23:26:41Z` | `0bf5d87003aebbbb2b46c96e668283215971d98d` | `1dbc803749213eca37080cc7f29f5aee3ac18941` |
| `rust-serde-json-consecutive-v1` | 1271 | `2025-08-19T04:02:30Z` | `cd55b5a0ff5f88f1aeb7a77c1befc9ddb3205201` | `fd35a02901648230ac04657a12b85f5c90fb9106` |
| `rust-serde-json-consecutive-v1` | 1264 | `2025-08-19T03:49:07Z` | `c1826ebcccb1a520389c6b78ad3da15db279220d` | `0c0e9f6bfad856db30f389496d64ac2577d8c13b` |
| `rust-serde-json-consecutive-v1` | 1268 | `2025-08-19T03:45:57Z` | `cd55b5a0ff5f88f1aeb7a77c1befc9ddb3205201` | `bea0fe6b3e1d06dcd46a38be42f775f22f6c2b8e` |
| `rust-serde-json-consecutive-v1` | 1265 | `2025-07-31T23:20:48Z` | `cd55b5a0ff5f88f1aeb7a77c1befc9ddb3205201` | `9206cc0150fa17d44296db96149f00a142691ead` |
| `typescript-remeda-consecutive-v1` | 1514 | `2026-12-06T14:23:26Z` | `0ad74822d850d5c50fadd60f3c62942cddfa3202` | `040f9c500782875c7c8dacea1f334522bbf2465b` |
| `typescript-remeda-consecutive-v1` | 1515 | `2026-12-06T11:35:35Z` | `2a8002fc9fbd114948e75ef188f060d4a32a8e6b` | `642b474eba7e8875b8fce5a05c1e3207ae27a7eb` |
| `typescript-remeda-consecutive-v1` | 1516 | `2026-12-06T10:27:49Z` | `871241ca7299c38d6ec6a4e0b4a5b6c7a432fc14` | `0773731d07928fde2e044a13c3e55cd7832cbe69` |
| `typescript-remeda-consecutive-v1` | 1518 | `2026-12-02T18:08:51Z` | `5170daa78ea2d6c180a11c2c02899c5a01535238` | `db34b702f90b8a8bc3777a2e3fb41eebc84a4c63` |
| `typescript-remeda-consecutive-v1` | 1512 | `2026-12-02T07:57:29Z` | `e32a975369faae51eb9ec2e8591a73698561d405` | `2eb3bb0c47008549f16f48c40789baab22b1da9f` |
| `typescript-remeda-consecutive-v1` | 1511 | `2026-12-01T18:53:52Z` | `de9f3dd73931711f5e4b4220c90b73cc40b6626e` | `b9ea9f48687b3b70178e294c616a230f14452b39` |
| `typescript-remeda-consecutive-v1` | 1510 | `2026-12-01T15:19:06Z` | `b7d47c0acee6a7ae55f1e2312d275e50a0612e73` | `9086b0adfd22ee1447014b9f9d0317b19de9336b` |
| `typescript-remeda-consecutive-v1` | 1506 | `2026-11-24T17:29:13Z` | `9428d359d430fa7092c3c943a906b5d6418aa376` | `888477aa1974fa3aa2707a847c4ca2a870cdcc77` |
| `typescript-remeda-consecutive-v1` | 1505 | `2026-11-24T09:56:50Z` | `7d731022208fb26734d291439fc52b47f6506b98` | `b254f63e28aec32287c295b6f3a485040a157e70` |
| `typescript-remeda-consecutive-v1` | 1504 | `2026-11-23T13:48:59Z` | `c341f28abbb756b6437c9a7da468edb4528e1986` | `9cbd5c80d28df27cfa4a08d09e761da7e684ddd9` |
| `typescript-remeda-consecutive-v1` | 1503 | `2026-11-18T16:31:12Z` | `5bfad2a3bd053a2b44a0d07622e02af14170a3da` | `fb80bea06982c5ab731f5ed4593fc5294cbf3300` |
| `typescript-remeda-consecutive-v1` | 1501 | `2026-11-17T16:21:35Z` | `b979262801004ff32efbd5254c7351804d115259` | `549d6bd6b18c1b39eb956fb396a0029b8509f9f6` |
| `typescript-remeda-consecutive-v1` | 1500 | `2026-11-17T12:35:33Z` | `fa1d242d1c7812820f306ecbe21548858d1d999e` | `3daf65f8540e63a11a18c746c0a296336f9119fb` |
| `typescript-remeda-consecutive-v1` | 1499 | `2026-11-17T12:05:08Z` | `3baf05ffdb3c366ccebd733cb4dab6f2991ad92b` | `25809041a80c3f678719c68697edf4ee166af4c5` |
| `typescript-remeda-consecutive-v1` | 1498 | `2026-11-15T14:07:28Z` | `1120bf786f4c8e0f076b3d6df26906709c585f45` | `9010e9ab7fe6f8c860400197db5914fff602d8d9` |
| `typescript-remeda-consecutive-v1` | 1494 | `2026-11-15T11:31:53Z` | `0980748c9d8bafb624fe3ef08398487a3c0341b1` | `ce36e2d7d71f5b1f8a58b37ff457407d42c8a0f8` |
| `typescript-remeda-consecutive-v1` | 1497 | `2026-11-15T08:00:50Z` | `28444f419440b8d9210543d1faad55ba68c56895` | `3387615c8807bf1d92e7d43745358b8fc6b9ee72` |
| `typescript-remeda-consecutive-v1` | 1496 | `2026-11-13T14:24:22Z` | `c362e7cc2f426b2d2fde1f161a7d9ad636e16c6d` | `46b5f8f38f01bc5503ef210dace506d5a02ef14a` |
| `typescript-remeda-consecutive-v1` | 1495 | `2026-11-12T14:22:06Z` | `ec4d3f5dad1105c522c83ec4877e04937cb2405e` | `a1bb9aaad48a5df7452b5313d124a74471341b0e` |
| `typescript-remeda-consecutive-v1` | 1493 | `2026-11-09T14:35:20Z` | `004b09194f6d39f727118c0a71adc9986bcc13e1` | `49ee70ad71afa0fa57768061d72701e06a1dfe05` |

## Missing inputs preventing a defensible reuse claim

| missing input | samples | projects |
|---|---:|---:|
| Node behavior/runtime identity digest | 42 | 6 |
| action step decomposition (checkout/provenance/pull/verify/upload) | 66 | 8 |
| approved-recheck trust evidence for exact-head policy transitions | 66 | 8 |
| caller/coverage/strength control input digest | 42 | 6 |
| exact transitive dependency/extraction input digest | 66 | 8 |
| merge-queue merge-commit context versus PR head snapshot | 66 | 8 |
| per-guarantee/critical-path timing evidence | 66 | 8 |
| proof-module dependency evidence | 66 | 8 |
| signed trusted per-guarantee record | 66 | 8 |
| upstream-specific cold verification cost | 66 | 8 |

Upstream repositories never adopted ProofCI, so their rows are counterfactual: protected policy, contracts, proof modules, planted-mutant policy, dependency manifests, exact verification roots, and upstream-specific cold costs did not exist in that history. The consecutive windows therefore screen whether further representative pilot instrumentation is justified; they do not measure savings that occurred or prove that reuse is sound.

## Reproduce

```sh
cd experiments/verification-reuse-retrospective
python3 analyze.py --check
python3 -m unittest test_analyze.py -v
```

`analyze.py --check` uses only committed files in this directory, writes nothing, and exits nonzero if controls or generated outputs drift. `collect-real-history.py` is the network-using generator used to freeze the manifest; it is not part of the offline check. It verifies file completeness in disposable blobless upstream clones and never writes a production cache.
