# Advisory dynamic-union pilot

This repository has a narrow, opt-in pilot for pure TypeScript functions that
narrow **untagged unions**. It is evidence gathering for the dynamic path in
`spike/dynamic`, not a change to the production typed translator and not a new
production verdict.

## How to run it

A pull request runs the pilot when it has the `dynamic-union-pilot` label. The
workflow is `.github/workflows/dynamic-union-pilot.yml`; it is separate from
required CI and is not a merge gate. It can also be run manually with
`workflow_dispatch`. The default image is the published TypeScript toolchain
closure for the pull request's base commit. For a manual run on a commit whose
image was not published, pass the `image` input.

Locally:

```sh
cd typescript && npm ci --ignore-scripts && cd ..
node typescript/dynamic-union-pilot.mjs run \
  --image ghcr.io/<owner>/proofci-toolchain:<main-sha>-typescript \
  --out .scratch/dynamic-union-pilot
```

The machine-readable report is `<out>/dynamic-pilot-report.json`.
`node typescript/dynamic-union-pilot.mjs run --disabled` writes the zero-work
report used to compare enabled and disabled cost.

An output directory can be reused. The harness removes only the fixed artifact
names it is about to replace; it never recursively deletes the caller-supplied
tree. Unrelated files and directories are preserved. A symlink in an artifact
path is unlinked rather than followed, so its target is not modified or
deleted. Lean source assembly and compiled artifacts use a fresh private
scratch directory inside each container invocation, so an `.olean` cannot be
reused across a changed source tree or image because of its timestamp.

## Fixtures

The positive fixtures are `toFloat` and `toInt`, copied with their upstream
documentation from MIT-licensed `KiraLT/common-stuff` at commit
`e8d844a7bc625769856fa1130f89eb2784aabbeb`. Both accept `string | number`, narrow
with `typeof`, and are refused by the production typed translator with the
stable refusal code `type-union`.

The unsupported fixture is Remeda's `sliceString`, copied from MIT-licensed
`remeda/remeda` at commit `800d4e823054b7ee999bc8b7c061f65b6be5805a`. Its
implementation parameter is also `string | number`, so the typed path refuses
it. Its data-last branch returns an arrow function, which is outside the
dynamic subset; the report carries the dynamic translator's source diagnostic
(`the expression \`ArrowFunction\` is not in the dynamic subset`) rather than
treating it as a proof or comparison failure.

A final manifest entry names a function that does not exist. It exercises
target-resolution error handling and proves that one bad entry does not erase
evidence for the other entries.

`pilot.json` is the fixture contract, not just input data. It states the
expected typed refusal status and code for every target, the expected dynamic
translation outcome, the proof target and theorem, the required mutation, and
which fixed cases are expected to be unmodeled. Generation embeds that contract
in the report. Checking fails if a target, refusal, case, or expected model
classification disappears or changes silently.

## Evidence labels

The report deliberately separates these labels:

- `typed_dynamic_bridge`: the existing typed-to-dynamic bridge. Every pilot
  union target reports this as unavailable because the production typed path
  refused the target. The pilot does not invent a typed output and does not
  claim bridge evidence.
- `dynamic_proof`: a theorem about `spike/dynamic`'s `Dyn.M` semantics. The
  checked theorem `toFloat_number_dynamic` proves the numeric branch of the
  dynamic lowering of `toFloat`: finite numeric input returns that input, and
  non-finite numeric input returns `undefined`. This is dynamic-only evidence.
- `dynamic_differential`: independent comparison of Node against the dynamic
  Lean semantics on the same fixed inputs. Agreement here is not a typed proof
  and not a bridge.
- `unsupported` / `error`: source-level dynamic translator diagnostics or
  target-resolution errors. Neither is silently converted into a passing or
  proof-like state.

The manifest also plants one intentionally wrong dynamic lowering of `toFloat`:
the finite/non-finite numeric result branches are inverted. Since no typed view
exists, the honest detector is the independent Node/dynamic differential.

A mutant detection has a narrow meaning. The correct and wrong modules must both
build, both comparisons must exit successfully, and every expected output row
must be present exactly once. A row is valid only in the pilot's
`<case> <precondition> <report>` grammar, with the expected number of echoed
inputs. Outcomes and echoed inputs must use the supported primitive encoding:
canonical non-NaN numeric bit patterns within 64 bits (with `NaN` spelled
literally), UTF-16 string code units within range, and canonical bigint
literals. The echoed inputs must match the case's recorded inputs exactly. On a
case the fixture marks as modeled, detection
requires a precondition-valid completed correct result that agrees with Node
and a precondition-valid completed wrong result that differs under the same
comparison rule. Missing rows, empty or malformed rows or metadata, errors,
timeouts, changed or false preconditions, input-echo mismatches, and `stuck`
results are classified but never counted as detections. Cases the fixture marks
as unmodeled are excluded from detection; they are evidence about the boundary
of the dynamic model, not agreements.

## Bounds

The pilot is deliberately small and fixed:

- at most 8 targets and 12 cases per function;
- deterministic fixture inputs only — primitive `string`/`number` values, not
  arbitrary repository code or generated object graphs; TypeScript module
  transpilation and evaluation both run in the Node child process bounded to 2
  seconds;
- Docker runs with no network, dropped capabilities, a read-only root, 2 CPUs,
  2 GiB memory, a 90-second timeout for every Lean invocation (including
  `Dyn.lean` and generated-module compilation), and a 240-second Docker
  timeout. A timed-out container is removed by name rather than left running;
- the advisory workflow itself has a 15-minute timeout;
- when the label is absent the workflow job does not start, so normal CI does
  no pilot work.

## Measured result

On the development host used for this patch, the final local enabled run using
`ghcr.io/nhestrompia/proofci-toolchain:33f3ea0bee8f2c195d0d075f095d9c3c79efaf91-typescript`
reported:

- wall time: `41.015401` seconds on the final evidence run. Warm runs on the
  same Docker Desktop host varied from about 10 to 90 seconds with host load;
  the hard bounds are the per-Lean, Docker and workflow timeouts above;
- coverage: 4 manifest targets, 3 real `type-union` typed refusals, 2 dynamic
  translations, 1 unsupported dynamic fixture, 1 target-resolution error;
- comparison: 15 fixed cases, 11 agreements, 4 `stuck` model stops, 0
  differences, 0 missing outputs, 0 false preconditions;
- dynamic proof: 1 checked dynamic-only theorem;
- typed-to-dynamic bridges: 0, as required for typed-path refusals;
- intentional wrong lowering: detected on exactly the 4 numeric cases by the
  independent Node/dynamic differential;
- negative controls copied from the real artifacts: empty `wrong.stdout` with
  `wrong.status=124` failed with 0 detections and classified the 7 modeled rows
  as missing; replacing all wrong outcomes with `stuck` also failed with 0
  detections and classified those rows as unmodeled;
- Docker timeout control: with the fixture timeout temporarily set to 1 second,
  the harness exited in 1.915352 seconds of harness wall time, removed the
  named container, left no `proofci-dynamic-union-*` container behind, and
  failed the report instead of passing on partial artifacts.

The disabled report covered 0 targets and 0 cases and reported `0.000001`
seconds on the final local run. That timing means disabled harness report
generation only; it excludes Node process startup, checkout, dependency
installation, and workflow orchestration. More importantly, label-absent CI
does not start the job, pull the image, install anything, run Node comparison
cases, or run Lean.

## Limits

- This is a pilot report, not a production ProofCI verdict. It does not make a
  function `proved` or `tested` in `report.json`, and the authoritative required
  CI semantics are unchanged.
- Fixed cases are evidence, not exhaustive input coverage.
- `stuck` means the spike model stopped. In particular, the spike's `Number`
  model does not cover fractional strings or non-numeric strings, so four cases
  are unmodeled rather than agreements.
- Only `toFloat` has a handwritten dynamic theorem. `toInt` has differential
  evidence only; `sliceString` is intentionally unsupported.
- Inputs are primitive values only. Objects, arrays, callbacks, recursion,
  mutation, async code, generic types and the rest of the dynamic subset's
  documented limits are outside this pilot.
- The workflow uses an already published toolchain image. It does not validate
  a changed toolchain closure; PRs that change `toolchain/` still rely on the
  required CI image-building path.
