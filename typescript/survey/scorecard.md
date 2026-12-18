# Reproducible TypeScript coverage scorecard

The scorecard is an evidence artifact, not a CI gate. It answers a narrow question: for a deterministic sample of production TypeScript functions, which independent measurement stages reached `yes` under the pinned ProofCI toolchain?

## Immutable inputs

`scorecard.config.json` names each workload, exact git or ProofCI revision, package path, inventory exclusions, dependency lockfile and sample size. `scorecard.lock.json` freezes the derived inputs before any workload outcome is measured:

- exact source revision and package tree hash;
- scoped inventory denominator and inventory hash;
- deterministic sample ordering from the frozen seed and workload id;
- dependency lockfile path, package manager and sha256;
- ProofCI source revision and pinned toolchain image digest.

Inventory exclusions are part of the denominator definition. They exclude tests, examples, generated files, build outputs, declarations, methods, type-only exports and wrapper-created callables, plus any workload-specific paths recorded in the lock. Excluded files may still be translated when a sampled production function imports them. Uncovered functions and unmeasured stages are listed explicitly in the generated markdown rather than treated as measured failures.

Historical rows are append-only evidence. Every historical workload must remain configured unchanged during an expansion. `expand` validates the old lock and evidence. It freezes only newly configured workloads and measures only those workloads. It fails if any historical row changes. A duplicate expansion with no newly configured workload is refused before dependency installation or measurement. The evidence metadata records the unchanged historical lock subset and the added workload ids.

## Measurement safety

Dependency installation uses the locked npm or bun lockfile in a private copied checkout with lifecycle scripts disabled. No upstream build, test or install script is run. Measurement runs inside the pinned toolchain image with no network, a read-only root filesystem, dropped capabilities, no-new-privileges, the repository seccomp profile, read-only source and dependency mounts, and one writable scratch mount. Inputs outside the generated model are recorded as failed or skipped input cases; they are not counted as agreements.

## Commands

Validate the checked-in artifact without measuring. With no paths, `check` uses the checked-in lock and evidence:

```sh
python3 typescript/survey/scorecard.py check
```

Append new workloads after editing `scorecard.config.json`:

```sh
python3 typescript/survey/scorecard.py expand \
  --config typescript/survey/scorecard.config.json \
  --lock typescript/survey/scorecard.lock.json \
  --evidence typescript/survey/evidence/typescript-scorecard.json \
  --work-dir .scratch/scorecard-expansion \
  --repo-root . \
  --reason "why this corpus extension is comparable"
```

Compare two scorecard artifacts without rerunning measurement:

```sh
python3 typescript/survey/scorecard.py compare \
  --before typescript/survey/evidence/typescript-scorecard.json \
  --after path/to/new-typescript-scorecard.json \
  --json path/to/comparison.json \
  --markdown path/to/comparison.md \
  --fail-on-regression
```

The comparison validates both artifact schemas, discloses revision, image, digest, lock, denominator and frozen-sample changes, and reports exact per-function stage transitions. A transition from `yes` to `no`, `timeout` or `unavailable` is a regression. A transition from `yes` to `skipped` or `unadopted` is reported separately as inconclusive evidence loss and does not trip the regression gate. The gate also fails when any comparable Node input newly disagrees, including on a newly compared function. JSON and Markdown output are deterministic for identical inputs.

The expansion command can take hours because bridge budgets are real measurement budgets. It is intentionally absent from default pull-request CI. Regenerating derived summaries without measurement is allowed only after evidence validation:

```sh
python3 typescript/survey/scorecard.py regenerate \
  --lock typescript/survey/scorecard.lock.json \
  --evidence typescript/survey/evidence/typescript-scorecard.json
```

## Reading the artifact

`evidence/typescript-scorecard.md` is the human report. `evidence/typescript-scorecard.json` is the raw evidence. Read them together:

- the main table reports independent cells, not a funnel;
- first blockers are separated from downstream bridge and Node blockers;
- `no` is a measured negative result, while `skipped`, `timeout`, `unavailable` and `unadopted` are unmeasured or not applicable;
- Node row coverage, measured input coverage, comparable-input parity, failed/model-limit inputs and skipped/unmodelled inputs are separate quantities;
- latency is operational evidence for the pinned host and budgets, not a performance guarantee;
- Wilson intervals quantify sampling uncertainty only, not repository selection bias or downstream conditional measurement.
