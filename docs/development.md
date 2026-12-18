# Development

## Build and test

```sh
docker buildx build -f toolchain/Dockerfile -t proofci-toolchain:dev --load .
docker run --rm --network none \
  --security-opt seccomp=unconfined --security-opt apparmor=unconfined --security-opt systempaths=unconfined \
  -v "$PWD:/src:ro" -w /src -e PYTHONPATH=/src \
  --entrypoint python3 proofci-toolchain:dev -m tests.run_scenarios --jobs 4
```

Building the image from scratch takes about 17 minutes.

The unit tests need no toolchain (`tests.test_typescript_deps` replaces the sandbox and
the package managers with fakes), so they also run with plain `python3 -m unittest
discover -s tests -t .` where PyYAML is installed. The translator's own tests are
`node --test typescript/translate.test.mjs`. `tests.test_examples` installs the
packages of `examples/ts-packages` and is skipped when the npm registry can't be reached.

## Bridge fixtures

`spike/core` holds the experiment that ties the Lean view of a TypeScript function to a
model of JavaScript. A new form the translator accepts needs a fixture there as well:
add a function to [`fixtures/gaps/gaps.ts`](../spike/core/fixtures/gaps/gaps.ts) and its
name to [`corpus-gaps.tsv`](../spike/core/corpus-gaps.tsv), then generate the bridges and
check each file with Lean inside the toolchain image:

```sh
cd spike/core && mkdir -p /tmp/gaps
CORPUS=$PWD/fixtures node bridge3.mjs corpus-gaps.tsv /tmp/gaps
# then, in the image with the spike's .lake volume: lake env lean /tmp/gaps/F0.lean
```

The action runs the same generator on every check: `spike/core/action_bridge.mjs` writes a bridge
for the view the translator wrote (not a fresh one), and `proofci/bridge.py` checks it in the sandbox
and classifies the result. The Lean side (Core, `F64`, the tactics) is built into the image by
`toolchain/bridge/install.sh`, from the files listed in the final stage of `toolchain/Dockerfile`
and in `.dockerignore`. A file the generator or the tactics newly need must be added to both. To
try it on an example, run `proofci check` in the image and read the "Does the Lean view match
JavaScript?" table; `PROOFCI_BRIDGE_TIMEOUT` and `PROOFCI_BRIDGE_BUDGET` (seconds) set the limits.

`tests/test_scenarios.py` has the end-to-end cases (`ts-bridge-*`). To plant a mistranslation in
the view the bridge must catch, it points `PROOFCI_TRANSLATOR` at `tests/fixtures/mistranslate_*.mjs`,
which runs the real translator and edits its output. That is the only way to do so; the action has
no setting that changes a view.

A bridge that proves must print only the standard axioms. `mutate.py` plants wrong
translations in proved files, and every one must fail to check.

## `async` fixtures

[`fixtures/async`](../spike/core/fixtures/async) holds `async` code in the shapes the survey found
(umami's `canViewLink`, a lobe-chat guard, polling loops, `try`/`catch`/`finally`), with the outside
calls it awaits listed in `effects.json`. The Lean view of an async function is compared with Node
on scripted answers for those calls. From `spike/core`, with the spike's Lean volume
(`proofci-spike-lake-dev`) built so that `lake build ProofciAsync` has run:

```sh
./asynccheck.sh /tmp/ac 40            # Node vs the view: results and the trace of calls must agree
./mutate_async.sh /tmp/ac /tmp/am     # plants wrong translations; each must be rejected by that comparison
node hazardcheck.mjs                  # the lost-update pattern is refused, and does lose updates in Node
```

A new `async` form needs a function in `async.ts` (and an effect in `effects.json` if it awaits a
new call), and a mutant kind in `mutate_async.py` if it is a new kind of control flow. The same
comparison runs in the action for `async` targets (`typescript/differential.mjs`).

## Toolchain

[`toolchain/Dockerfile`](../toolchain/Dockerfile) pins every component by
version and SHA-256:

- Lean 4.35.0
- Mathlib v4.35.0
- Aeneas nightly-2026.11.02
- Charon at the commit Aeneas pins
- Rust nightly-2026-09-17
- Node 24.19.0 with the TypeScript compiler (`typescript/package-lock.json`), its own npm,
  and pnpm and Yarn 1 pinned by `toolchain/package-managers/package-lock.json`. The
  package managers only install a TypeScript project's packages; see
  [packages](typescript.md#packages)

Mathlib is pruned to the modules Aeneas imports. The runtime image keeps the
`.olean`, `.olean.private`, `.olean.server` and `.ir` artifacts that Lean reads,
but editor metadata (`.ilean`) and generated dependency C files are zero-length
sentinels: Lake's up-to-date replay requires those output paths to exist, while
ProofCI's verifier never reads their contents. Per-module setup files, Mathlib's
`cache` downloader executable, Lean's source tree and static libraries are
omitted. This image is for verification and `proofci dev`; use a normal Lean
toolchain installation for incremental Mathlib or toolchain development. Images
are published for Linux x86_64 and arm64 with zstd compression level 9.

The image has two parts:

- **Toolchain base** (`--target toolchain`): Rust, Charon, Lean, Mathlib and Aeneas. It changes only when a pin in `toolchain/` changes, and `main` publishes it under a hash of `toolchain/`.
- **Release image** ([`toolchain/Release.Dockerfile`](../toolchain/Release.Dockerfile)): adds ProofCI's code on top in seconds.

When Aeneas or Lean changes, regenerate `typescript/lean-tokens.json` from
`Lean.Parser.getTokenTable`, keeping the identifier-shaped entries. Generated code
puts `«»` around those words, so a field called `name` still compiles.

## CI

Pull requests that leave `toolchain/` alone pull the published base and run the
scenarios as 5 parallel shards per architecture. Pull requests that change a pin
rebuild the base, which takes about 20 minutes. The `ci` job is the aggregate
status: it runs after the unit, plan and both mutually exclusive container
paths, and passes only when the path selected by `plan` passed while the other
path was skipped. Failure, cancellation, both paths or neither path fails the
aggregate; publishing on `main` is gated on it.

A dedicated image-test job on each architecture runs `python3 -m tests.image_only`
inside the offline toolchain container; when a pin forces the slow path, its
toolchain job runs the same command because the newly built image is local to
that runner. The runner names the required toolchain-only tests explicitly —
including the Effect-defect regression — and prints `PROOFCI_IMAGE_TESTS_OK`
only after every named test ran with zero skips, and the workflow step itself
fails unless that marker appears in the container output. The package examples
commit their dependency tarballs so this proof cannot be lost to an
offline-registry skip.

The action prints a small fixed set of phase timings for diagnosing cold-start
costs. `proofci-action verify_seconds=N outcome=success|failure` appears once
for each attestation check (at most twice: an optional language-image candidate
and the full image); the signed image is pulled only after this verification
succeeds. `proofci-action pull_seconds=N outcome=success|cached|failure` then
records the pull phase, including a failed pull. Inside the runner,
`proofci-runner fetch_seconds=N` and `proofci-runner check_seconds=N` are
printed even when those containers exit nonzero. These lines are diagnostics,
not benchmark evidence: compare them only with matched controls on equivalent
runners and image-cache state.

`main` publishes a multi-arch image for each commit and signs its build
provenance. Pushing a `vX.Y.Z` tag on a commit gives that commit's image the
version tag; nothing is rebuilt.

## Scenarios

[`tests/test_scenarios.py`](../tests/test_scenarios.py) runs the real toolchain
against adversarial changes to the example and checks every resulting status:

- **Wrong code:** a buggy fee, an overflowing transfer, a renamed function, a changed signature, a call into a library function with no model
- **Fake proofs:** `sorry`, a weakened statement, a fake model of the code, a committed fake translation, an extra `axiom`, `native_decide`, a theorem added with kernel checking switched off, citing the contract's own `sorry`
- **Attacks on the checker:** proof code that writes to the contract and model sources, or recompiles a weaker contract during the build; a dependency whose build script rewrites the code under test
- **Policy and contracts:** a weakened policy, statements that assume their result or constrain nothing
- **Scope:** `unsafe` code inside and outside the verified functions, a new dependency, a workspace member, a broken import

[`tests/test_models.py`](../tests/test_models.py) compares the standard-library
models with `rustc`.

### Scenario shard calibration

When `--output` is used, every sharded scenario run writes
`timing-<arch>-<shard>-of-<count>.json` beside the copied scenario reports in
its artifact directory. The summary records the
normalized architecture, shard coordinates, worker count and each scenario's
runner status and wall seconds. `tests/scenario-weights.json` keeps the original
`seconds` map as the backwards-compatible fallback; calibrated measurements live
in the additive `by_arch.amd64` and `by_arch.arm64` maps, with provenance counts
and the newest input timestamp. Never hand-write an architecture profile from a
run performed on another architecture.

After downloading scenario-report artifacts from one or more CI runs, preview a
calibration with:

```sh
python3 -m tests.calibrate_shards --inputs <artifact-dir>...
```

The dry run rejects malformed timing files, excludes failed, skipped, timed-out
and errored scenarios, aggregates repeated observations by median, and prints
the exact diff. Add `--write` for an atomic in-place update, `--aggregator trimmed-mean` for a
less sensitive central estimate, or `--prune-unknown` to drop weights for
scenarios removed from the live registry. Legacy artifact directories that only
contain per-scenario reports can be calibrated with `--arch amd64` or `--arch
arm64` because those reports predate embedded architecture metadata.

Audit the exact production partitioner without changing the weights file:

```sh
python3 -m tests.calibrate_shards --audit --arch amd64 --shards 11 --jobs 4 \
  --capacities 1,1,0.5,1,1,1,1,1,1,1,1 --pin ts-weak-guarantees:3
python3 -m tests.calibrate_shards --audit --arch arm64 --shards 8 --jobs 4 --json
```

The report lists each shard's scenarios, total weight, simulated thread-pool
makespan and critical scenario, plus the max/mean skew, max-min spread, missing
weights, stale weights and entries still using the generic fallback. CI-style
checks can use `--max-skew <ratio>` (or the explicit `--fail-on-skew <ratio>`)
and `--fail-on-missing`; use `--fail-on-uncalibrated` when every live scenario
must have an arch-specific profile rather than the generic fallback. They exit
1 on an unhealthy plan and 2 on invalid input.
