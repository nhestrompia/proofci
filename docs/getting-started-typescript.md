# Getting started with TypeScript

This walks through adding ProofCI to an existing TypeScript repository in about
ten minutes, with a coding agent doing the work: the agent picks provable
functions, writes the contract and the proofs, and a human reads only the CI
result. You need Docker locally for the first run-through.

TypeScript support is [experimental](typescript.md#status-experimental): the
translator accepts a subset of TypeScript ([the supported
subset](typescript.md), kept honest in
[`docs/skills/proofci/constructs.json`](skills/proofci/constructs.json)), refuses
what it can't translate, and the released action `v0.1.1` is Rust-only — so the
TypeScript action can't be installed into another repository until the
TypeScript release: a commit pin resolves a toolchain image that is published
only for commits on `main`. Until then, everything below works through the CLI
and `proofci local`; for CI, build the toolchain image yourself
(`docker build -f toolchain/Dockerfile`) and pass it through the action's
`image` input (its provenance is not checked) — see section 7.

## 1. Install the CLI

From a checkout of this repository (Python ≥ 3.11, PyYAML):

```sh
pip install /path/to/proofci        # gives you the `proofci` command
# or, without installing:
PYTHONPATH=/path/to/proofci python3 -P -m proofci <command>
```

## 2. Scan: what qualifies, what is refused

`proofci scan --repo .` translates every exported function of the package and
reports each one as translated or refused:

```json
{
  "version": 1,
  "module": "TsInit",
  "functions": [
    { "function": "src/checkout.ts::total", "translated": true },
    { "function": "src/util.ts::kindOf", "translated": false,
      "reason": "src/util.ts:1: the type `unknown` is not supported yet",
      "code": "type-unknown",
      "hint": "write the type the value really has; `any` and `unknown` can only be narrowed by an `effects` entry's `narrowed` signature for awaited calls" }
  ],
  "summary": { "total": 2, "translated": 1, "refused": 1,
               "by_code": { "type-unknown": 1 } }
}
```

Every refusal comes with a `hint` — the smallest rewrite the translator accepts —
and a stable `code`. A refusal only blocks the functions that reach the
construct; the rest still scan. The full refusal table and the rewrites that
work are in [the TypeScript doc](typescript.md) and the skill's
[`reference/typescript-subset.md`](skills/proofci/reference/typescript-subset.md).

## 3. Init: scaffold the adoption

```sh
proofci init --repo . --json
```

`init` runs the same analysis as `scan`, picks the top `--limit` (default 3)
candidates — translated functions that other code calls, pure
decision/arithmetic helpers first, dead code never — and writes four files.
`--targets src/pricing.ts::fee` targets exactly those functions. It refuses to
overwrite anything, and it refuses a Rust package or a repo with no
`package.json`. Real output from `tests/fixtures/ts-init`:

```json
{
  "module": "TsInit",
  "targets": [ { "function": "src/pricing.ts::fee", "id": "fee", "theorem": "fee_spec" } ],
  "files": ["proofci.yaml", "proofci/Contract.lean", "proofci/Proofs.lean",
            ".github/workflows/proofci.yml"],
  "action": "nhestrompia/proofci@v0.1.1"
}
```

The generated `proofci/Contract.lean` holds one placeholder per target:

```lean
theorem fee_spec : False := by sorry
```

`False` mentions no function and can never be proved, so the check reports the
guarantee `contract-stale` until an agent writes a real statement — a scaffolded
guarantee can never pass trivially.

## 4. Replace the placeholders: contract, then proofs

In `proofci/Contract.lean`, replace each `False` with the real statement and
write the `/-- -/` doc comment as the plain-words claim a reviewer reads (the
statement shapes the checker accepts are in
[`reference/contracts.md`](skills/proofci/reference/contracts.md)). For
`fee(amount) = Math.min(amount, 500)`:

```lean
import TsInit
open Aeneas Aeneas.Std Result src.pricing

/-- The fee never exceeds the 500 cap. -/
theorem fee_spec (amount : Js.Num) :
    fee amount ⦃ r => r.val ≤ 500 ⦄ := by sorry
```

`f x ⦃ r => P r ⦄` means "the call succeeds and its result satisfies `P`".
Then prove each theorem, restated exactly, in `proofci/Proofs.lean`.

## 5. Iterate with `proofci dev`

```sh
proofci dev --repo . --json
```

`dev` translates the package and builds the proofs in a few seconds, printing
Lean's errors with file and line (`{"errors": [{"file": "Proofs.lean",
"line": 7, "message": "omega could not prove the goal: ..."}], "ok": false}`).
This is the loop to hand to an agent — the worked proof for the contract above
is two tactics:

```lean
theorem fee_spec (amount : Js.Num) :
    fee amount ⦃ r => r.val ≤ 500 ⦄ := by
  simp only [fee, Js.min, WP.spec_ok]
  by_cases h : amount.val ≤ 500 <;> simp [h]
```

## 6. `proofci local` before opening the PR

```sh
proofci local --repo .          # add --json for the report on stdout
```

`local` runs the real CI check in the toolchain image, on the host (it shells
out to `docker`), with your working tree as the head and the merge-base with
the default branch as the trusted base (`--base <ref>` overrides). The human
summary goes to stderr:

```
## ProofCI

**Result: passed** — all 1 required guarantees verified.

| | Guarantee | Function | Theorem | Required | Status |
|---|---|---|---|---|---|
| ✅ | `fee/spec` | `src/pricing.ts::fee` | `fee_spec` | yes | verified |

### Does the Lean view match JavaScript?

1 proved, 0 tested but not proved, 0 failed, of 1 function.
```

Exit `0` verified, `1` a guarantee failed, `2` an error — an error never prints
a passing report. The full report schema is in [agents.md](agents.md).

## 7. The generated workflow

`init` writes `.github/workflows/proofci.yml`:

```yaml
name: ProofCI
on:
  pull_request_target:          # the workflow and rules come from the base branch
    types: [opened, synchronize, reopened]
  merge_group:
  push:
    branches: [main]
permissions:
  contents: read
  pull-requests: read
jobs:
  proofci:
    runs-on: ubuntu-latest
    timeout-minutes: 30
    steps:
      - uses: nhestrompia/proofci@v0.1.1   # <- Rust-only release; see below for TypeScript
        with:
          path: .
```

It must be `pull_request_target`, not `pull_request` — otherwise a pull request
could edit the check that judges it.

One caveat until the TypeScript release: the `uses:` ref pins `v0.1.1`, which
is Rust-only, and pinning a commit SHA of this repository instead fails — the
action resolves `ghcr.io/.../proofci-toolchain:<sha>`, an image that exists
only for commits on `main` (the action errors with "images exist for commits
on its main branch"). The way to run TypeScript in CI today is to pin a commit
SHA **and** build the toolchain image yourself:

```yaml
      - uses: nhestrompia/proofci@<commit-sha>
        with:
          path: .
          image: ghcr.io/<you>/proofci-toolchain:<tag>   # built from toolchain/Dockerfile
```

The `image` input accepts any toolchain image — the action warns that its
provenance is not checked. Once TypeScript ships in a release, `uses:` a tag
and drop `image`.

## 8. Make the check required

In the repository settings, add `ProofCI / proofci` as a required status check
in branch protection or a ruleset. Without that, a failing check is only advice.

## 9. The first-adoption approval

The pull request that adds `proofci.yaml` runs the check too, and when the base
branch has no manifest it is a **first adoption**: every guarantee counts as new
(the doc-comment rule and the planted-defect sweep apply to all of them), and
the run blocks until a maintainer other than the author approves the whole
contract. The new manifest's `policy.approvers` isn't trusted until merged —
see [first adoption](getting-started.md#first-adoption).

## 10. Reading the report

Statuses per guarantee: `verified`, `unproven`, `contract-stale`,
`unsupported`, `error` ([details](getting-started.md#7-what-a-pull-request-then-sees)).
The labels that matter for TypeScript:

- **strength:** — a weak-guarantee flag: a verified guarantee that still
  verifies with a small defect planted in the code (it doesn't constrain the
  function), or whose hypotheses were never exercised. `require_strength: true`
  makes it block.
- **scope: example** — a fixed-input guarantee: the statement applies the
  target only to literal arguments, so it pins down one input, not the general
  case. `require_general: true` makes it block.
- **integers only** — `number` is modelled as a safe integer; the report notes
  how many generated inputs left the model (`0 inputs left the safe-integer
  model`). Contracts on a function the translator moved to binary64 doubles are
  stated on `Js.Dbl` — see [contracts on `number`](agents.md#contracts-on-number-doubles).
- **dead target** — a warning next to a function nothing in the repository
  calls (`these guarantees don't cover shipped code`), or a target that isn't
  exported so Node generated no inputs for it.
- per function: **proved** / **tested, not proved** / **failed** — how far the
  Lean view is trusted; `require_bridge` makes *tested, not proved* block.
  See [the TypeScript doc](typescript.md).

## 11. The optional PR comment

By default the action is read-only: `contents: read` and `pull-requests: read`
(the token only reads reviews to detect contract approvals). The report is the
job summary and an uploaded artifact.

To also post the report on the pull request, opt in with `comment: true` and
give the job `pull-requests: write`:

```yaml
permissions:
  contents: read
  pull-requests: write    # only needed for the comment
    ...
      - uses: nhestrompia/proofci@<commit-sha>   # as in §7: v0.1.1 has no `comment` input yet
        with:
          comment: true
          image: ghcr.io/<you>/proofci-toolchain:<tag>
```

The `comment` input ships with the TypeScript release — on `v0.1.1` it doesn't
exist. Until then it needs the same `@<commit-sha>` + `image` form as §7.

- **Sticky:** one comment, found by a marker and updated on each run — it is
  never duplicated.
- **Token isolation:** the step that runs pull-request code has no token at
  all; the write token only reaches the later comment step, which reads only
  the generated `report.json`.
- **Non-blocking:** the comment step is `continue-on-error` — if posting fails,
  the check result is unchanged and a warning is emitted.
- **Skipped events:** the comment posts only on `pull_request_target`; on
  `merge_group` and `push` there is nothing to post to, so it's skipped.

## 12. Point your agent at the skill

[`docs/skills/proofci/`](skills/proofci/SKILL.md) is an installable agent skill:
the supported subset with the smallest rewrites per refusal, the contract
checker's statement rules, proof patterns that worked, and a `gaps.jsonl` format
for recording what it missed. Copy it into the adopting repository:

```sh
mkdir -p .agents/skills
cp -r <proofci checkout>/docs/skills/proofci .agents/skills/proofci
```

or your agent's skills path (e.g. `.devin/skills/proofci/`), and paste the
command block from [agents.md](agents.md) into the repository's `AGENTS.md`.

## Where next

- [TypeScript support](typescript.md) — the supported subset, the bridge,
  `require_bridge` / `require_strength` / `require_general`, trusted parts
- [Proving TypeScript](proving-typescript.md) — worked contract and proof walkthrough
- [agents.md](agents.md) — every command, the `report.json` schema, gap logs
- [`examples/ts-bank`](../examples/ts-bank) — a complete adopted example
