# Retrospective pilot: trusted per-guarantee verification records

This is an offline, read-only retrospective against ProofCI v0.3.2 evidence. It does not implement reuse, write a cache, fork a project, add a service, or activate a production gate.

## Verdict

Reusable per-guarantee records cannot be justified from the historical evidence as it exists today. The input-overlap analysis finds a small upper-bound opportunity, but the conservative realized saving is **0 seconds** because none of the v0.3.2 artifacts is a signed trusted per-guarantee verification record with the input digests needed to rely on it. The pilot does **not** support a 70% saving claim.

## Frozen sample

- Frozen at: `2026-12-06T21:53:36Z`
- Samples: 26 real PR base/head pairs (2400 changed-file entries), using exact commit IDs in `sample-manifest.json`.
- Rust: owned proofci-demo PRs 1-4 only. These are controls, not representative upstream history.
- TypeScript: 22 purposively stratified PRs across umami, t3code, Uniswap/sdks, actualbudget/actual, date-fns, and remeda — upstreams represented by owned benchmark fixtures.
- The upstream sample is intentionally enriched for target, dependency, runtime, caller-surface, and helper edits. It is useful for edge-class coverage, not for a population hit-rate estimate.

## Method

The classifier is intentionally conservative. A changed policy, contract/proof module, runtime/build/lockfile input, target file, or broad dependency prefix makes the affected guarantee unknown. A dependency change that cannot be assigned to one target is treated as shared and contaminates every guarantee because exact transitive call/type/macro/compiler evidence is unavailable. Tests and caller-side source edits remain verification inputs; they are not assumed irrelevant. A whole-input input-equivalence case requires that no changed file intersect this overlay. Path-only equality is never enough for a real hit: the signed record and exact input digests are still missing.

## Classification

| classification | PR samples | guarantee rows |
|---|---:|---:|
| `conservative_whole_input_hit_input_equivalence` | 4/26 | 11/92 |
| `per_guarantee_candidate_conditional` | 1/26 | 2/92 |
| `unknown_requires_full_verification` | 21/26 | 79/92 |

`conservative_whole_input_hit_input_equivalence` means only that no changed file intersects the conservative input overlay. It is not a reusable hit today: signed trusted records are absent. `per_guarantee_candidate_conditional` means the guarantee overlay appears unchanged, but the verdict still needs full verification for caller/coverage/strength controls or another affected guarantee; reuse would be conditional on exact dependency evidence that was not recorded.

## Cost evidence and bounds

The benchmarked v0.3.2 action commit is `66e5e8d6673b5c4627584f3e1f96884cfc751c95`; release tag commit `c6820b0ea57ae553edd53a35c52b1ee18211a905` is the immediately following version-pin commit. v0.3.2 overlaps TypeScript verification lanes, so phase durations are evidence about work performed, not additive wall time. This analysis uses only the report critical-path `total` for verifier cost and never sums overlapping phase durations. `Action − verifier` is reported as unattributed delivery plus shared work; the artifacts do not decompose checkout, provenance verification, image pull, verification startup, or report upload.

| language | cold miss: median Action s | cold miss: median verifier s | median unattributed Action−verifier s | failing median verifier s | strict-input verifier s (%) | optimistic verifier upper bound s (%) | whole-image upper bound Action s (%) | conservative realized s today | signed trusted records |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| rust | 93.5 | 29.0 | 62.6 | 25.1 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 | 0/4 |
| typescript | 77.0 | 27.9 | 49.5 | 48.0 | 111.4 (18.2%) | 139.2 (22.7%) | 308.0 (18.2%) | 0.0 | 0/22 |

The optimistic verifier upper bound counts the full critical-path verifier total for whole-input equivalence cases and a guarantee-weighted fraction of that total for conditional candidates. It is deliberately generous: for TypeScript the proof, bridge, contract, vacuity, equivalence, and mutation lanes overlap, so eliminating one lane may not shorten the critical path at all. The whole-image upper bound is even more generous and uses full median Action time for input-equivalence cases; a real record validator would still need checkout/provenance/input validation work whose cost is missing. The strict-input column counts only whole-input equivalence cases and gives conditional per-guarantee candidates zero; it is the strict input-overlap estimate if a correct trusted-record mechanism existed, not a realizable v0.3.2 saving.

Percentages divide those totals by the full cold-cost baseline for the rows in scope: TypeScript is 22 × median cost (612.7 verifier seconds, 1694.0 Action seconds); Rust is 4 × median cost (116.2 verifier seconds, 374.0 Action seconds). Every unknown sample pays the full cold miss cost in this model. In the edit-class table the denominator is only the rows in that edit class, so a 100% upper bound inside a one-sample hit class is not a population saving estimate.

### Median phase evidence (not additive)

| language | extract | equivalence | bridge | contract | vacuity | proofs | mutation | critical-path total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| rust | 4.8 | 0.0 | 0.0 | 8.4 | 0.0 | 15.9 | 0.0 | 29.0 |
| typescript | 0.8 | 0.6 | 9.4 | 13.7 | 22.2 | 13.6 | 0.0 | 27.9 |

These are medians of per-run measurements. They are shown side by side only; no overlapping lane is summed. For TypeScript their sum exceeds the critical-path total because v0.3.2 runs them concurrently. The benchmark has only four repetitions per cell, so the medians are cost evidence for this pilot rather than stable production performance guarantees.

## By language and edit class

| language/edit class | samples | unknown | conditional candidate guarantee rows | whole-input guarantee rows | image-avoidance upper-bound samples | strict-input verifier s (%) | optimistic verifier s (%) | whole-image Action s (%) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| rust/additive-helper | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| rust/dependency-and-helper | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| rust/implementation-semantics | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| rust/policy-weakening | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/caller-coverage | 1 | 0 | 2 | 0 | 0 | 0.0 (0.0%) | 27.9 (100.0%) | 0.0 (0.0%) |
| typescript/caller-export-surface | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/comment-target-touch | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/dependency-effect-boundary | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/dependency-structure | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/docs-with-root-lock | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/helper-and-target-implementation | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/runtime-dependency | 2 | 2 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/runtime-identity | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/runtime-packaging | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/same-package-caller-surface | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/target-and-caller-coverage | 1 | 1 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/target-implementation | 5 | 5 | 0 | 0 | 0 | 0.0 (0.0%) | 0.0 (0.0%) | 0.0 (0.0%) |
| typescript/unrelated-ci | 1 | 0 | 0 | 3 | 1 | 27.9 (100.0%) | 27.9 (100.0%) | 77.0 (100.0%) |
| typescript/unrelated-localization | 1 | 0 | 0 | 2 | 1 | 27.9 (100.0%) | 27.9 (100.0%) | 77.0 (100.0%) |
| typescript/unrelated-other-package | 1 | 0 | 0 | 2 | 1 | 27.9 (100.0%) | 27.9 (100.0%) | 77.0 (100.0%) |
| typescript/unrelated-test-other-app | 1 | 0 | 0 | 4 | 1 | 27.9 (100.0%) | 27.9 (100.0%) | 77.0 (100.0%) |

### Per-sample classifications

W/C/U counts are whole-input, conditional-candidate, and unknown guarantee counts. The hit counts are path evidence used by the conservative overlay, not proof of semantic independence.

| sample | edit class | classification | guarantees W/C/U | policy/proof/env hits | dep/shared hits | caller-or-other verification-only hits | affected units |
|---|---|---|---|---:|---:|---:|---|
| `rust-demo-ledger-pr-1` | additive-helper | `unknown_requires_full_verification` | 0/0/4 | 0/0/0 | 1/0 | 0 | fees,transfer |
| `rust-demo-ledger-pr-2` | implementation-semantics | `unknown_requires_full_verification` | 0/0/4 | 0/0/0 | 1/0 | 0 | fees,transfer |
| `rust-demo-ledger-pr-3` | policy-weakening | `unknown_requires_full_verification` | 0/0/4 | 1/0/1 | 0/0 | 0 | none |
| `rust-demo-ledger-pr-4` | dependency-and-helper | `unknown_requires_full_verification` | 0/0/4 | 0/0/2 | 1/0 | 0 | fees,transfer |
| `ts-umami-can-view-link-pr-4317` | target-implementation | `unknown_requires_full_verification` | 0/0/2 | 0/0/0 | 4/3 | 3 | can-view-link |
| `ts-umami-can-view-link-pr-4823` | dependency-effect-boundary | `unknown_requires_full_verification` | 0/0/2 | 0/0/0 | 2/2 | 3 | none |
| `ts-umami-can-view-link-pr-4846` | unrelated-localization | `conservative_whole_input_hit_input_equivalence` | 2/0/0 | 0/0/0 | 0/0 | 0 | none |
| `ts-umami-can-view-link-pr-4845` | runtime-dependency | `unknown_requires_full_verification` | 0/0/2 | 0/0/2 | 0/0 | 0 | none |
| `ts-t3code-effect-pr-49373` | target-implementation | `unknown_requires_full_verification` | 0/0/4 | 0/0/0 | 2/1 | 0 | resolve-project-thread |
| `ts-t3code-effect-pr-39489` | target-implementation | `unknown_requires_full_verification` | 0/0/4 | 0/0/0 | 9/8 | 3 | resolve-interaction-mode |
| `ts-t3code-effect-pr-50154` | unrelated-test-other-app | `conservative_whole_input_hit_input_equivalence` | 4/0/0 | 0/0/0 | 0/0 | 0 | none |
| `ts-uniswap-launcher-pr-664` | target-implementation | `unknown_requires_full_verification` | 0/0/3 | 0/0/0 | 2/1 | 2 | pricing,tick-spacing |
| `ts-uniswap-launcher-pr-792` | same-package-caller-surface | `unknown_requires_full_verification` | 0/0/3 | 0/0/0 | 2/2 | 3 | none |
| `ts-uniswap-launcher-pr-780` | unrelated-ci | `conservative_whole_input_hit_input_equivalence` | 3/0/0 | 0/0/0 | 0/0 | 0 | none |
| `ts-uniswap-launcher-pr-793` | runtime-identity | `unknown_requires_full_verification` | 0/0/3 | 0/0/1 | 0/0 | 0 | none |
| `ts-actual-spending-pr-9844` | target-implementation | `unknown_requires_full_verification` | 0/0/2 | 0/0/0 | 2/1 | 0 | spending-phase |
| `ts-actual-spending-pr-9872` | target-and-caller-coverage | `unknown_requires_full_verification` | 0/0/2 | 0/0/0 | 3/2 | 0 | spending-phase |
| `ts-actual-spending-pr-9861` | unrelated-other-package | `conservative_whole_input_hit_input_equivalence` | 2/0/0 | 0/0/0 | 0/0 | 0 | none |
| `ts-actual-spending-pr-9873` | caller-coverage | `per_guarantee_candidate_conditional` | 0/2/0 | 0/0/0 | 0/0 | 6 | none |
| `ts-date-fns-parse-pr-4191` | dependency-structure | `unknown_requires_full_verification` | 0/0/4 | 0/0/32 | 45/43 | 1541 | day-of-year,leap-year,time |
| `ts-date-fns-parse-pr-4401` | runtime-packaging | `unknown_requires_full_verification` | 0/0/4 | 0/0/4 | 0/0 | 0 | none |
| `ts-date-fns-parse-pr-4392` | caller-export-surface | `unknown_requires_full_verification` | 0/0/4 | 0/0/7 | 1/1 | 7 | none |
| `ts-remeda-purry-pr-1495` | helper-and-target-implementation | `unknown_requires_full_verification` | 0/0/6 | 0/0/0 | 27/24 | 147 | clamp,divide,join |
| `ts-remeda-purry-pr-1518` | runtime-dependency | `unknown_requires_full_verification` | 0/0/6 | 0/0/3 | 0/0 | 0 | none |
| `ts-remeda-purry-pr-1515` | docs-with-root-lock | `unknown_requires_full_verification` | 0/0/6 | 0/0/2 | 0/0 | 0 | none |
| `ts-remeda-purry-pr-1281` | comment-target-touch | `unknown_requires_full_verification` | 0/0/6 | 0/0/0 | 3/0 | 156 | clamp,divide,join |

## Negative controls

| control | result | evidence |
|---|---|---|
| `rust-demo-pr3-policy-weakening` | PASS | classification=unknown_requires_full_verification |
| `rust-demo-pr2-planted-rounding` | PASS | classification=unknown_requires_full_verification |
| `rust-demo-pr4-dependency-helper` | PASS | classification=unknown_requires_full_verification |
| `v032-rust-failing` | PASS | {"fees/fee-capped": "unproven", "fees/zero-amount": "unproven", "transfer/conservation": "verified", "transfer/rejects-overdraft": "verified"} |
| `v032-ts-failing` | PASS | {"pricing/bounded-drift": "unproven", "pricing/on-a-tick": "unproven", "spending-phase/earliest-before-any": "verified", "spending-phase/last-started": "verified", "tick-spacing/positive": "unproven"} |
| `remeda-pr1281-comment-only` | PASS | classification=unknown_requires_full_verification; target-file comment edits remain unknown rather than assumed equivalent |

The full v0.3.2 failing reports show the required asymmetry: in Rust the fee guarantees are unproven while both transfer guarantees remain verified; in TypeScript the pricing/tick guarantees are unproven while both spending-phase guarantees remain verified. That confirms per-guarantee outcomes can differ, but it does not supply the dependency digests that would let a later run trust those outcomes without rechecking their inputs.

## Trusted-base and signed-record availability

- Signed toolchain-image provenance verification: available as a benchmark input fact. The Action used normal signed image resolution, the copied digest files pin the exact full and language images, and report `replay_context.image_provenance` is `verified`. This is toolchain provenance only; it is not a signed record of any guarantee verdict.
- Signed trusted base/per-guarantee verification records: **0% available** in every sampled case. `report.json` and `replay_context` are unsigned report metadata. They do not bind a guarantee outcome to a protected-base commit, policy/contract digest, extraction input digest, proof dependency graph, runtime/Node behavior identity, caller/coverage/strength inputs, or a signature.
- Approved rechecks are also missing as machine-readable trust input: the artifacts do not encode an approver-authorized exact-head policy transition in a signed record.

## Missing inputs preventing a defensible estimate

| missing input | samples | projects |
|---|---:|---:|
| Node behavior/runtime identity digest | 22 | 6 |
| action step decomposition (checkout/provenance/pull/verify/upload) | 26 | 7 |
| approved-recheck trust evidence for exact-head policy transitions | 26 | 7 |
| caller/coverage/strength control input digest | 22 | 6 |
| exact transitive dependency/extraction input digest | 26 | 7 |
| merge-queue merge-commit context versus PR head snapshot | 26 | 7 |
| per-guarantee/critical-path timing evidence | 26 | 7 |
| proof-module dependency evidence | 26 | 7 |
| signed trusted per-guarantee record | 26 | 7 |

In addition, upstream repositories never adopted ProofCI, so their rows are counterfactual: a protected `proofci.yaml`, contract, proof modules, planted-mutant policy, dependency manifests, and exact verification-root choice did not exist in that history. The analysis therefore reports upper bounds conditional on adoption rather than historical savings that actually occurred.

## Representativeness

- **Not representative for Rust.** The only Rust rows are the four owned demo PRs. They are excellent policy/helper/dependency controls but are synthetic and too few for a hit-rate estimate.
- **Useful but biased for TypeScript.** The 22 upstream rows are real history and exact commits, but they were purposively selected to cover target, helper, dependency, caller-surface, runtime, packaging, and unrelated edit classes. They overrepresent interesting misses relative to a consecutive random sample.
- **No pooling across languages.** Rust and TypeScript are reported separately throughout. The owned demo rows are not pooled into the upstream TypeScript evidence.
- **Snapshot caveat.** GitHub PR base/head IDs are exact, but they are not necessarily the merge-queue or protected-base merge commit a production gate would verify.

## Reproduce

```sh
cd experiments/verification-reuse-retrospective
python3 analyze.py --check
```

The command uses only committed files in this directory, regenerates `results.json` and `report.md`, and exits nonzero if the frozen controls or output hashes change. No network, Docker, cache writer, fork, or external service is used.
