# Running checks locally and the JSON output

These commands are for coding agents and for anyone who wants the check's result
as data rather than a CI summary. They don't change what the check decides — a
failure is a failure everywhere. To put this in front of a coding agent working
in a repository, paste the block below into that repository's `AGENTS.md`:

```md
## ProofCI

- `proofci init --repo . [--targets file::fn,...] [--limit N] --json` scaffolds the adoption:
  `proofci.yaml`, `proofci/Contract.lean` (one placeholder guarantee per target, which fails
  until a real statement replaces it), `proofci/Proofs.lean` and the CI workflow. It never
  overwrites files. TypeScript only.
- `proofci scan --repo . --json` lists which exported functions translate; each refusal
  carries a `hint` — the smallest rewrite the translator accepts.
- `proofci dev --repo . --json` iterates on proofs: Lean errors with file/line.
- `proofci prepare --repo . --json` exports `proofci/prepared-proof.tar.gz` after the proofs build; commit it with the proof source when the repository opts in to the experimental prepared-proof pilot. Never edit the bundle by hand. The bundle is advisory evidence only and never replaces the authoritative proof-source check.
- `proofci local --repo .` runs the real CI check in the toolchain image before
  you open a pull request; the JSON report goes to stdout.
- Never weaken a contract or edit `proofci.yaml` policy (`targets`, `assumes`,
  `effects`, `require_bridge`, `require_strength`, `require_general`, `behavior`) to make a check pass. Those changes are reported
  to a human approver.
- With each proof, commit buggy versions of the function under
  `proofci/mutants/<module path>/<function>/<name>.ts` (the whole module, only that
  function changed); the proofs must reject every one. Never delete or edit one that is
  already on the base branch — that is a policy change too.
```

## The agent skill

[`skills/proofci/`](skills/proofci/SKILL.md) is an installable agent skill: the
onboarding knowledge from pilot adoptions — the supported TypeScript subset,
every common refusal with the smallest rewrite, the contract-checker's
statement rules, proof patterns that worked, and a `proofci/gaps.jsonl` format
for recording what the skill missed. To install it in a repository a coding
agent works in, copy the directory to `.agents/skills/proofci/` (or your agent's
skills path, e.g. `.devin/skills/proofci/`):

```sh
mkdir -p .agents/skills
cp -r <proofci checkout>/docs/skills/proofci .agents/skills/proofci
```

`constructs.json` in the skill is the machine-readable version of the supported/
refused construct table; `typescript/constructs.test.mjs` keeps it honest
against the translator. The subset includes phase-1 `effect` support
(`Effect.gen`/`Effect.fn`/`pipe` combinators, `Schema.TaggedError`/`Data.TaggedError`
typed failures, sequential `all`/`forEach`, `R = never`; services, `Stream`,
`Fiber`, `Ref`, `Schedule` and `run*` inside translated code are refused with a
hint — see `reference/typescript-subset.md`).

## Commands

Install the CLI once from a ProofCI checkout (`pip install /path/to/proofci`,
needs Python ≥ 3.11 and PyYAML); without installing, run
`PYTHONPATH=/path/to/proofci python3 -P -m proofci` from the checkout instead.

```sh
proofci init --repo <dir> [--package <subdir>] [--targets f.ts::fn,...] [--limit N] [--vendor <dir>] [--work-dir <dir>] [--json]
proofci scan --repo <dir> [--package <subdir>] [--vendor <dir>] [--work-dir <dir>] [--json]
proofci local --repo <dir> [--path <subdir>] [--base <ref>] [--policy base|head] [--image <tag>] [--scan [--package <subdir>]] [--json] [--fetch]
proofci local --repo <dir> --replay <payload> --base <sha> --head <sha> [--path <subdir>] [--image <tag>] [--fetch]
proofci dev  --repo <dir> --json
proofci prepare --repo <dir> [--setup auto|pull|build|none] [--image <tag-or-digest>] [--fetch] [--json]
proofci gaps [<gaps.jsonl> ...]
```

`proofci gaps` aggregates the gap logs (`proofci/gaps.jsonl` in each adopting
repository — one JSON object per refusal/workaround/stuck proof, see the skill)
into a table ranked by time lost, so the constructs to design around (or fix
next) are visible across repositories.

## `proofci init` — onboarding a TypeScript repository

`init` runs the same analysis as `scan` (it is `scan`, not a copy of it) and
scaffolds the adoption in one step. With `--targets file::fn,...` it targets
exactly those functions — each must be exported and translate, or the run
fails with the scan's refusal and its `hint`. Without `--targets` it picks the
top `--limit` (default 3) candidates: translated functions that other code in
the repository calls, ranked so pure decision/arithmetic helpers (annotated
`boolean`/`number`/`bigint` returns) come first; dead code is never a default
target.

It writes four files and refuses to run when any of them already exists (exit
2, nothing written):

- `proofci.yaml` — the manifest: `language: typescript`, the package,
  `require_bridge: true` (with a comment: a guarantee verifies only when its
  function's view is proved to match JavaScript; the manifest default stays
  `false`), and one `spec` guarantee per target named `<fn>_spec`.
- `proofci/Contract.lean` — imports the translated module, then one placeholder
  per target: a `/-- TODO ... -/` doc comment and `theorem <name> : False :=
  by sorry`. `False` mentions no function and cannot be proved, so the check
  reports the guarantee `contract-stale` until an agent writes a real
  statement — a scaffolded guarantee can never pass trivially.
- `proofci/Proofs.lean` — the module import only; the proofs go here.
- `.github/workflows/proofci.yml` — the `pull_request_target` workflow from
  [getting started](getting-started.md#6-add-the-workflow-and-make-it-required).

`init` is TypeScript-only: a Cargo package (or a Rust `proofci.yaml`) is
refused with a pointer to the Rust walkthrough. A repository with no
`package.json` is refused too.

`--json` prints the document to stdout (`module`, `targets`, `files`, `next`);
the human summary goes to stderr. Errors exit 2.

## `proofci scan` — the fast pass

Translates every exported function in the package and prints:

```json
{
  "version": 1,
  "module": "TsBank",
  "functions": [
    { "function": "src/ledger.ts::transfer", "translated": true },
    { "function": "src/util.ts::hash", "translated": false,
      "reason": "src/util.ts:3: `any` is not supported yet",
      "hint": "write the real type",
      "code": "type-any" }
  ],
  "summary": { "total": 2, "translated": 1, "refused": 1,
               "by_code": { "type-any": 1 } }
}
```

Every exported function gets an entry: it either translates or is refused.
`reason` is the unsupported construct with its file and line; `hint` is the
"How to fix" line the report shows (from `typescript/hints.mjs`), and is absent
when there is no suggested rewrite. A refusal only blocks the functions that
reach the unsupported construct — an unsupported type or file never hides the
functions that don't use it.

A file the translator crashes on (e.g. a TypeScript debug failure) is reported
the same way with code `translator-crash`, and the rest of the package still
scans. If Node itself dies mid-scan (crash, OOM, timeout), the result is the
last checkpoint: functions of files it never reached carry `"translated": false,
"skipped": true`, `summary.skipped` counts them, and `files_skipped` lists those
files.

`code` is a stable, machine-readable name for the refusal, defined in
`typescript/hints.mjs` (`type-<name>` for an unsupported built-in or well-known
type, `type-named` for any adopter-named type, `compile-error`,
`outside-package`, `missing-types`, `null-check`, `optional-chain`,
`in-place-mutation`, `mixed-number-modes`, `unassigned-on-path`,
`returns-nothing`, a kebab-case construct name such as `typeof-expression`,
a fixed-string code such as `rest-parameters` or `module-level-mutable`,
or `other`). Codes never name a variable, member or user type, so a rename
can't move a refusal between buckets. Codes are an interface: they are added
but never renamed, so `summary.by_code` can count missing features across
repositories.

## `report.json` additions

`check`/`local` also report `first_adoption`: `true` when the base branch has
no `proofci.yaml` at all — the pull request introduces ProofCI. The candidate's
manifest is used, every guarantee counts as new (the /-- doc-comment rule and
the planted-defect sweep apply to all of them), and the run is a policy change:
it blocks until a maintainer other than the author approves the whole contract.
The new manifest's `policy.approvers` is not trusted yet; it takes effect once
merged.


## `proofci prepare` — prepared-proof bundles (experimental)

`prepare` runs the proof build in the pinned toolchain, exports the checked
`Proofs` module as Lean NDJSON, validates it against an independently exported
`Contract` challenge with comparator plus nanoda, and writes the bounded data
artifact `proofci/prepared-proof.tar.gz`. The JSON schema is
`proofci-prepare-v1`; important fields are `ok`, `bundle.path`, `bundle.bytes`,
`bundle.sha256`, `bundle.unchanged`, `export_bytes`, `theorems`, `seconds` and
`diagnostics[]`. Errors exit non-zero and are machine-readable even when the
human message is on stderr.

The artifact is input data for CI, never a verdict. `proofci check --prepared`
and `proofci local --prepared` recompute the trusted challenge and all freshness
hashes and evaluate the bundle as experimental advisory evidence. The ordinary
proof-source gate always remains authoritative because the artifact cannot prove
that the adjacent `Proofs.lean` produced the export. See
[prepared proofs](prepared-proofs.md) for the exact promise, trust boundary,
setup modes, diagnostic codes and a short onboarding example.

## `proofci local` — CI on your machine

Runs `check` inside the toolchain image with the same flags as CI
(`--network none`, dropped capabilities, read-only root). The pull-request
scenario is reproduced with `git`: the trusted base defaults to the merge-base
of HEAD with the remote's default branch (the point your pull request's real
base grew from — an agent that committed its own contract edits can't make HEAD
the trusted base), and `--base` names a different ref when you need one. The
commit used is printed to stderr and in the JSON as `base`. Your working tree,
uncommitted changes included, is the head.

`--policy base` is the default and what CI enforces. `--policy head` takes the
manifest, contract and policy from your working tree — useful while iterating,
and the run's stderr says plainly that the result is not what CI decides.
`--fetch` runs the package install first and keeps the network on for that step
only; it needs a `proofci.yaml`. `--replay <payload>` instead replays one embedded
TypeScript behaviour difference: `--base` and `--head` are pinned revisions,
`--path` names the repository-relative package directory without requiring it
to exist in the default-branch working tree, `git archive` materializes clean
checkouts of exactly that tree (the working tree is ignored), the
comparison runs with networking disabled, exit 0 means the exact recorded
outcomes and async effect traces reproduced, and stdout is a JSON verdict (`reproduced`,
`not-reproduced`, or `diverges-differently`). `--scan` runs `scan` inside the image instead,
so a machine without the toolchain can still list functions.

The report goes to stdout, the human-readable summary to stderr. Exit codes:
`0` verified, `1` a guarantee failed, `2` the run errored. An error or a crash
never prints a passing report. `PROOFCI_*` tuning variables the check honours
(`PROOFCI_BRIDGE_TIMEOUT`, `PROOFCI_BRIDGE_BUDGET`, `PROOFCI_MUTATION_FULL`,
`PROOFCI_MUTANTS`, `PROOFCI_MUTATION_BUDGET`, `PROOFCI_PARALLEL_JUDGES`) are
passed through to the container; no other environment is.

## `report.json` (version 1)

The object `check` and `local` print (`base` is added by `local` only):

| Field | Contents |
|---|---|
| `passed` | `true` only when every guarantee verified and every bridge check passed |
| `base` | The commit `local` checked out as the trusted base |
| `language`, `policy_source`, `policy_changes`, `policy_approvers` | As in CI |
| `guarantees[]` | `target`, `guarantee`, `function`, `theorem`, `status` (`VERIFIED`, `UNPROVEN`, `UNSUPPORTED`, `CONTRACT_STALE`, `ERROR`), `reason`, `hint`, `bridge`, `claim`, `previous_claim`, `statement`, `statement_view` (the statement rendered in the target's own syntax — `raw Lean:` prefixed when it cannot be rendered faithfully), `hypotheses`, `scope` (`example` when the statement checks only literal inputs), `inputs` (`integers` when number inputs are modelled as safe-integer `Js.Num`), `excluded` (boundary inputs the hypotheses rule out, as `"name = value"` strings), `infrastructure` (`true` when the guarantee is unjudged because tooling failed — Node crashed or timed out — shown in the report as an infrastructure failure, still failing closed), `warnings`, `errors` (structured Lean errors, see below) |
| `invalid_contract` | `true` when an approved contract is missing a required `/--` doc comment; blocks like a failed guarantee |
| `downgrades[]` | Functions proved on the base branch but not proved now; an entry the policy's `accept_downgrades` didn't accept blocks the run |
| `stale_accepts[]` | `accept_downgrades` entries that name no downgrade here |
| `behavior[]` | TypeScript only: base-vs-PR results `{function, compared, count, differences, reason, for, accepted, broad, blocking, tested, skipped}` — `for` names the new target a compared caller now calls; `broad` marks an export of an affected module that is not a target (its `tested` inputs were generated, not proved), which blocks only when it is a target or `blocking` is true (`behavior: block`) |
| `stale_changes[]` | `accept_changes` entries carried over from the base — reported, never honoured |
| `reproductions[]` | TypeScript only: exact replay evidence for behaviour differences. Entries carry `function`, `input`, `baseOutcome`, `headOutcome`, and either `payload` plus (in pinned CI runs) one copyable `command`, or `error` saying why no command was embedded. The payload is compressed inert data: input, effect traces, signature and import metadata; it is validated and decoded inside the sandbox, never executed |
| `replay_context` | When a pinned runner produced the report: the exact `base`/`head` revisions, repository path, policy and toolchain `image` copied as report metadata. It is not itself trust evidence: PR rendering rebuilds the command only when the runner supplies those fields through its trusted environment |
| `require_fractional` | `true` when the active policy blocks on integer-modelled (`inputs: integers`) guarantees |
| `escapes[]` | Verified guarantees a planted defect still passed; each names `guarantee`, `theorem`, `function`, `accepts` (one plain sentence per mutant: what the guarantee would also accept) |
| `mutants[]` | TypeScript only: committed mutants (`<lean dir>/mutants/<module path>/<function>/<name>.ts`), one entry each: `mutant` (`<file>::<function>/<name>`), `function`, `name`, `file`, `origin` (`base` or `head`), `outcome` (`killed`, `survived`, `equivalent`, `invalid`, `skipped`, `error`), `reason`, `code` (`mutant-invalid` when invalid), `ts` (TypeScript `file:line` of the changed line) and `src` (that line), `killed_by` (the function's verified guarantee theorems that reject it), `budget` (`true` when skipped because `PROOFCI_MUTATION_BUDGET` ran out), `infrastructure` (`true` for `error`), `blocking` (a crash, or a base mutant not killed — including one skipped for budget). A survived mutant also appears in `escapes[]` |
| `mutant_counts` | Counts of `mutants[]` per `outcome` |
| `require_strength` | `true` when the active policy blocks on `escapes` |
| `require_general` | `true` when the active policy blocks on `example`-scoped guarantees |
| `functions[]` | Per translated function: `function`, `status` (`proved`, `tested`, `failed`), `reason`, `hint`, `warnings` (e.g. nothing in the repository imports the function, or the target is not exported), `node_cases` (Node comparisons that ran and agreed; `0` means none ran), `node` (cases by kind: `agree`, `differ`, `failed`, `skipped`), `not_compared` (why no comparison ran, when `node_cases` is 0 — a `tested` function with it set is reported as *not compared with Node*, never as tested), `assumptions` (assumed outside calls, declared effects and services the view relies on) |
| `disagreements[]` | Inputs where Node and the Lean view differ, as `"<function> [<input>, …]"` strings. When the Node comparison itself fails (crash, OOM, timeout), the functions report `the comparison with Node did not run — a ProofCI infrastructure failure` with the output tail, still failing closed |
| `bridge_summary` | Counts per bridge status |
| `prepared` | Experimental prepared-proof advisory state when enabled: `state` (`accepted`, `rejected`, `prepared-checker-error`, `bundle-missing`, `bundle-invalid`, `bundle-stale`, `bundle-unsupported`), `advisory: true`, `authoritative: false`, `source_parity`, `reason`, bundle/challenge hashes, sizes and seconds. Absent/`null` when the pilot is off |
| `diagnostics[]` | Stable machine-readable operational and proof diagnostics: `code`, `category`, `message`, `action`, plus guarantee/theorem/file/line/column/goal/evidence when available. Fallback categories are distinct from actual verification failures |
| `notes`, `timings_seconds` | Report notes and per-phase seconds |

Structured errors (`errors` on guarantees and contract failures):

```json
{ "file": "proofci/Proofs.lean", "line": 12, "column": 5, "message": "unsolved goals" }
```

`dev --json` prints `{"ok": bool, "unsupported": {target: {reason, hint}},
"errors": [...], "guarantees": [{guarantee, function, theorem, verified, reason, claim, hypotheses}]}`.

The schema is covered by `tests/test_agent_interface.py`.

## Contracts on `number` (doubles)

A function the translator moved to IEEE-754 binary64 (`Js.Dbl`) needs its contract
stated on `Js.Dbl` — a stale `Js.Num` contract is `CONTRACT_STALE` with the
construct that flipped the mode in `reason`. Write exact decimals as
`dbl!"12.99"`; write bounds and monotonicity on `x.f.toRatD` (the exact rational
of a finite double) using the lemmas in `spike/core/F64.lean`, and guard on
`x.f.isFin = true` when the contract needs a finite value. Double proof files
start with `set_option exponentiation.threshold 4096` + `maxRecDepth 100000`;
unfold the view with `simp [Js.Dbl.add, Js.Dbl.sub, Js.Dbl.mul, Js.Dbl.div,
Js.Dbl.math, WP.spec_ok]` and rewrite with `Js.Dbl.toRat_eq` to reach `toRatD`.
See `examples/ts-dbl` for a worked contract and proofs.
