# Running checks locally and the JSON output

These commands are for coding agents and for anyone who wants the check's result
as data rather than a CI summary. They don't change what the check decides — a
failure is a failure everywhere. To put this in front of a coding agent working
in a repository, paste the block below into that repository's `AGENTS.md`:

```md
## ProofCI

- `proofci init --repo . [--package <dir> | --crate <dir>] [--targets ...] [--preview] --json`
  scaffolds the adoption: `proofci.yaml`, `proofci/Contract.lean` (one placeholder guarantee
  per target, which fails until a real statement replaces it), `proofci/Proofs.lean` and the
  CI workflow. It never overwrites files. TypeScript targets are `file::fn` (or ranked by
  default); Rust targets are explicit `crate::function` paths in one library crate.
- `proofci doctor --repo . --json` checks the host, Docker sandbox and adoption files without
  changing anything. Exit 0 means no error-severity check failed; warnings are allowed.
- `proofci capabilities --json` lists the supported and refused language constructs and the CLI's
  machine-readable commands. Add `--query <text>` to look up one construct or refusal code.
- `proofci scan --repo . --json` lists which exported functions translate; each refusal
  carries a `hint` — the smallest rewrite the translator accepts. The scan also carries the
  translated signature metadata used for contract authoring.
- `proofci suggest --repo . [--target file.ts::fn] --json` proposes ranked, advisory Lean
  guarantee candidates from translated signatures. It never writes files; review every domain
  precondition before adopting a candidate.
- `proofci explain --report report.json --json` explains a check report; `proofci explain --repo . --json`
  statically explains configured guarantees, proof placeholders, policy flags and contract quality.
- `proofci dev --repo . --json` iterates on proofs: Lean errors with file/line.
- `proofci skill` prints the ProofCI skill shipped with this CLI (`--reference <name>` one
  reference document); `proofci mcp` serves every command as an MCP tool.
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
for recording what the skill missed. The CLI ships it, so the text always matches the
installed version. To install it in a repository a coding agent works in:

```sh
proofci skill --install .claude/skills     # writes .claude/skills/proofci/{SKILL.md,constructs.json,reference/}
proofci skill --install .agents/skills     # or your agent's skills path, e.g. .devin/skills
proofci skill > SKILL.md                   # just the entry point
proofci skill --reference proving          # one reference document
```

`--install DIR` writes into `DIR/proofci/` (or into `DIR` itself when it is named
`proofci`), reports each file as `written`, `unchanged` or `overwritten`, and
refuses — writing nothing — when a file there has different content (pass
`--force` to replace it) or a path on the way is a symlink. `--json` prints the
same report as a document. Re-run it after upgrading the CLI.

`constructs.json` in the skill is the machine-readable version of the supported/
refused construct table; `typescript/constructs.test.mjs` keeps it honest
against the translator. The subset includes `effect` support for `Effect.gen`/`Effect.fn`/`pipe`
combinators, typed failures, sequential `all`/`forEach`, declared services, and
`Effect.promise`/`Effect.tryPromise` only when the thunk is exactly one declared
promise-returning `effects` call whose receiver and arguments are pure values
(a helper call or other potentially throwing prelude there is refused rather
than evaluated before the thunk). Deferred captures of the thunk and of a
`tryPromise` rejection mapper must stay unchanged: primitive snapshots and an
oracle-owned opaque handle itself are accepted; ordinary object data is refused,
even when `readonly` or never written in the file. Helper and constructor
references are accepted only when their transitive closures cannot reach mutable
state or a reference cycle. Promise rejection is modelled only for
`Error` objects, by `name` and `message`; other thrown payloads are outside
the model. Streams, `Fiber`, `Ref`, `Schedule`, arbitrary
promise callbacks, interruption and `run*` inside translated code are refused
with a hint — see `reference/typescript-subset.md`).

## Commands

Install the CLI once from a ProofCI checkout (`pip install /path/to/proofci`,
needs Python ≥ 3.10). Without installing, run
`PYTHONPATH=/path/to/proofci python3 -P -m proofci` from the checkout instead;
that direct form needs PyYAML, plus tomli on Python 3.10.

```sh
proofci doctor [--repo <dir>] [--image <image>] [--json]
proofci capabilities [--language all|typescript|rust] [--category all|supported|refused|effect|commands] [--query <text>] [--json]
proofci init --repo <dir> [--package <subdir> | --crate <subdir>] [--targets f.ts::fn,...|crate::fn,...] [--limit N] [--preview] [--vendor <dir>] [--work-dir <dir>] [--json]
proofci scan --repo <dir> [--package <subdir>] [--vendor <dir>] [--work-dir <dir>] [--json]
proofci suggest --repo <dir> [--target f.ts::fn ...] [--vendor <dir>] [--work-dir <dir>] [--json]
proofci explain [target|guarantee|theorem] [--repo <dir> | --report report.json] [--json]
proofci local --repo <dir> [--path <subdir>] [--base <ref>] [--policy base|head] [--image <tag>] [--scan [--package <subdir>]] [--json] [--fetch]
proofci local --repo <dir> --replay <payload> --base <sha> --head <sha> [--path <subdir>] [--image <tag>] [--fetch]
proofci dev  --repo <dir> --json
proofci check --base <dir> --head <dir> [--policy base|head] --json      # in the toolchain image
proofci fetch --base <dir> --head <dir> --out <dir> --json
proofci replay --base <dir> --head <dir> --payload <payload> [--json]    # in the toolchain image
proofci gaps [<gaps.jsonl> ...] [--json]
proofci skill [--reference <name> | --install <dir> [--force]] [--json]
proofci mcp [--root <dir> ...] [--cache-dir <dir>]
```

### Machine-readable output

Every command has a machine-readable mode except `mcp`, which *is* one (it
speaks JSON-RPC on stdout and nothing else):

| Command | JSON | Notes |
|---|---|---|
| `check` | `--json` | The report document `--report` writes; the Markdown summary moves to stderr. Exit codes unchanged. |
| `fetch` | `--json` | `{"status": "fetched" \| "unsupported" \| "download-failed" \| "error", "out", "reason"}`; exit 0/0/3/2. |
| `replay` | always | The replay verdict; `--json` is accepted for symmetry. |
| `scan` | always | `--json` is accepted for symmetry. |
| `local` | always | The JSON report goes to stdout; the human summary to stderr. |
| `dev`, `init`, `suggest`, `explain`, `gaps`, `doctor`, `capabilities`, `skill` | `--json` | Human text without it. |
| `mcp` | n/a | A protocol server; each tool's result carries the command's JSON document. |

`dev --json` also reports its cache: `cache.translation` is `reused` when the
translated, assembled Lean workspace in `--work-dir` was built from the same
code, `proofci.yaml`, vendored dependencies and toolchain (only the proofs and
contract are rebuilt), and `rebuilt` otherwise, with `cache.reason`.

## MCP server

`proofci mcp` serves the commands as [Model Context Protocol](https://modelcontextprotocol.io)
tools over stdio, with no extra dependency. Each tool validates its arguments
against a JSON Schema, runs the matching `proofci <command> --json` in a child
process and returns `{"command", "exit_code", "document", "stderr", "seconds"}`
as structured content (and the same JSON as text). `document` is the command's
own JSON document, so a `check` result through MCP is exactly the CLI's; a result
is `isError` only when the command could not produce its document (exit 2).
`check` and `local` results add `verdict`: `passed` (exit 0), `failed` (exit 1)
or `error`.

| Tool | Command | Where it runs |
|---|---|---|
| `capabilities`, `skill`, `explain`, `gaps`, `doctor` | the same names | anywhere |
| `local` (`scan`, `replay` modes too) | `proofci local` | host with Docker |
| `dev`, `check`, `replay`, `scan`, `suggest`, `init` | the same names | in the toolchain image (or a host with bwrap, Lean and Aeneas) |

Set it up in Claude Code on a host:

```sh
claude mcp add proofci -- proofci mcp
```

or inside the toolchain image, where `dev`, `check` and `scan` work (the
`proofci-dev` volume keeps the warm workspaces between sessions):

```sh
claude mcp add proofci -- docker run -i --rm --network none \
  --security-opt seccomp=unconfined --security-opt apparmor=unconfined --security-opt systempaths=unconfined \
  -v "$PWD:/repo" -v proofci-dev:/tmp/proofci-dev \
  ghcr.io/nhestrompia/proofci-toolchain:v0.3.2 mcp --root /repo --cache-dir /tmp/proofci-dev/mcp
```

Any other MCP client takes the same command in its JSON configuration:

```json
{
  "mcpServers": {
    "proofci": { "command": "proofci", "args": ["mcp"] }
  }
}
```

**The warm `dev` loop.** The server keeps one `dev` workspace per repository
(and vendor directory) under its cache directory for as long as it runs, and
`proofci dev` reuses the translated, assembled Lean workspace in it while the
cache key — the candidate's code, `proofci.yaml`, the vendored dependencies and
the toolchain (ProofCI's code and Lean runtime, the translator, the Aeneas/Lean
pins, the binaries) — is unchanged. Editing only `Proofs.lean` or
`Contract.lean` therefore skips translation and the cold workspace build; any
change to the code, the manifest or the toolchain rebuilds it. Each `dev` result
carries `workspace: {"path", "calls", "translation": "reused" | "rebuilt",
"warm", "reason"}`; pass `fresh: true` to discard the workspace.

**Safety.**

- Every path argument must resolve, symlinks included, inside one of the
  server's roots (`--root`, repeatable; default the working directory). Relative
  paths are relative to the first root. `package`/`crate` arguments must stay
  inside the repository.
- Tools cannot name a file to write: the server chooses every work, report and
  scratch directory, inside its private cache directory (`--cache-dir`, default
  `$PROOFCI_MCP_CACHE` or `<tmp>/proofci-mcp-<uid>`, mode 0700, refused if it is a
  symlink or another user's). Only `dev` (the generated `proofci/views/`) and
  `init` (the scaffold, never overwriting) write into the repository, exactly as
  their CLI commands do.
- Children never inherit `PROOFCI_POLICY_APPROVED` or `PROOFCI_REPLAY_*`, the
  facts only the CI runner may assert: `check` with `policy: "head"` is never
  reported as approved here, and replay commands are never attached.
- Children start in the cache directory, not the repository, so a repository
  cannot shadow the `proofci` package; string values are passed as `--opt=value`
  (and `explain`'s target after `--`), so a value can never become a flag.
- `notifications/cancelled` stops the call's whole process group (SIGTERM, which
  the Docker client forwards to its container, then SIGKILL after 10 s); the
  cancelled request gets no response. When the client closes stdin, calls in
  flight finish and are answered; SIGTERM or SIGINT stops them at once.

`proofci gaps` aggregates the gap logs (`proofci/gaps.jsonl` in each adopting
repository — one JSON object per refusal/workaround/stuck proof, see the skill)
into a table ranked by time lost, so the constructs to design around (or fix
next) are visible across repositories.

## `proofci doctor` — machine readiness

`proofci doctor` is read-only. It checks the Python and git environment, CPU
architecture, the packaged seccomp profile, the Docker binary and daemon, and
whether the selected toolchain image already exists locally. It never pulls an
image, runs repository code, or invokes a package manager. With `--repo`, it
also validates `proofci.yaml`, the contract and proof files, the lockfile, and
the security-sensitive shape of `.github/workflows/proofci.yml`. An unadopted
repository is a warning with the exact `proofci init` command for a detected
TypeScript or Rust project.

With `--json`, stdout is a versioned document with `checks` and bounded
`next_actions`. Exit 0 means no error-severity check failed. Exit 1 means at
least one error-severity check failed. Exit 2 means the command line or `--repo`
path is invalid.

## `proofci capabilities` — capability discovery

`proofci capabilities` reads the checked-in `docs/skills/proofci/constructs.json`
and the translator's own `typescript/effect.mjs` tables. It does not scan a
repository or start Docker. The JSON document lists the CLI commands, their
purpose and `--json` support, TypeScript's supported and refused constructs,
and the supported and refused Effect producers and combinators. `--language`,
`--category`, and `--query` narrow the document. If the capability data is
missing or malformed, the command fails closed with exit 2.

## `proofci init` — onboarding a repository

For TypeScript, `init` runs the same analysis as `scan` (it is `scan`, not a
copy of it) and scaffolds the adoption in one step. With `--targets
file::fn,...` it targets exactly those functions — each must be exported and
translate, or the run fails with the scan's refusal and its `hint`. Without
`--targets` it picks the top `--limit` (default 3) candidates: translated
functions that other code in the repository calls, ranked so pure
decision/arithmetic helpers (annotated `boolean`/`number`/`bigint` returns)
come first; dead code is never a default target.

For Rust, `init` is deliberately explicit: pass `--crate <subdir>` outside a
single-crate repository root and always pass `--targets crate::function,...`.
It validates one library crate with the extractor's staging rules and checks
the form of the target paths. It does not parse Rust source or run Charon or
Aeneas during init; the JSON discovery object therefore reports
`target_resolution: "path-form-only"` and `translation: "not-run"`. It refuses
multiple candidate crates, binary-only or procedural-macro crates, custom
`[lib]` names, symlinked or escaping crate paths, duplicate targets, and target
paths in another crate. Target existence and translation are checked afterwards
by `proofci dev`. See [rust-init.md](rust-init.md) for the reviewed fee-cap path.

Both flows write four files and refuse to run when any of them already exists
(exit 2, nothing written):

- `proofci.yaml` — the manifest. TypeScript adds `language: typescript`, the
  package and `require_bridge: true` (with a comment: a guarantee verifies
  only when its function's view is proved to match JavaScript; the manifest
  default stays `false`). Rust names the crate directory. Each target gets one
  `spec` guarantee named `<fn>_spec`.
- `proofci/Contract.lean` — imports the translated module, then one placeholder
  per target: a `/-- TODO ... -/` doc comment and `theorem <name> : False :=
  by sorry`. `False` mentions no function and cannot be proved, so the check
  reports the guarantee `contract-stale` until an agent writes a real
  statement — a scaffolded guarantee can never pass trivially.
- `proofci/Proofs.lean` — the module import only; the proofs go here.
- `.github/workflows/proofci.yml` — the `pull_request_target` workflow from
  [getting started](getting-started.md#6-add-the-workflow-and-make-it-required).

`--preview` performs the same validation and prints the planned files without
creating or modifying anything. `--json` prints the document to stdout
(`language`, `module`, `targets`, `files`, Rust discovery diagnostics, `next`);
the human summary goes to stderr. Errors exit 2.

## `proofci suggest` — advisory guarantee candidates

`suggest` reads the scan's translated signature metadata and ranks non-vacuous
Lean 4 guarantee candidates: totality on a reviewed domain, numeric bounds,
conservation and exact totals, output presence for `Option`, guard soundness,
record-field preservation, and unary same-type idempotency. Each candidate has
`id`, `title`, `category`, `strength` (`high`/`medium`/`low`), `rationale`,
`contract_lean`, `proof_sketch_lean`, `likely_catches` and `advisory: true`.

The command is strictly read-only: it never edits `proofci.yaml`,
`Contract.lean` or `Proofs.lean`. Candidates are hypotheses about intent, not
proofs. In particular, review domain preconditions (`0 ≤ amount.val`,
`rateBps.val ≤ 10000`, balance coverage, ordering bounds) before copying a
statement into `Contract.lean`. The generator refuses tautologies (`True`,
`x = x`) and never emits the `theorem ... : False := by sorry` scaffold as a
suggestion.

## `proofci explain` and contract quality

`explain --report report.json` explains verification evidence already produced
by `check`/`local`: status, proof obligations, scope, assumptions, mutation
evidence, counterexamples/replay rows, next actions, and bridge status. The
wording is exact: `tested` means differential Node comparisons ran; it is not a
formal bridge proof. `require_bridge` is reported when the policy requires the
stronger proof.

`explain --repo <dir>` does static read-only inspection instead: configured
targets, the statements present in `Contract.lean`, `sorry`/`admit`/`axiom`
placeholders in proofs, policy flags, missing contract theorems, and the next
command to run. An optional positional target, guarantee, function or theorem
filters both modes. Invalid arguments, a missing manifest/report, or malformed
report JSON exit 2.

Contract quality is transparent evidence, not a score. Each guarantee carries
`quality` with a grade and machine-readable `signals`; the report also has
`contract_quality.counts` and per-guarantee rows. Grades mean:

- `vacuous`: `False`/`True`/reflexive tautologies, impossible hypotheses, or
  verifier-reported vacuity.
- `weak`: fixed-example scope, zero killed behavioural mutants after mutation
  ran, a proof placeholder, or missing verification evidence. This is a warning,
  not itself a proof failure.
- `adequate`: a general non-trivial statement with formal-bridge or differential
  evidence, and mutant kills or explicit `mutation_not_run` evidence.
- `strong`: a general non-trivial statement with a formal bridge (or Rust formal
  extraction), non-vacuity evidence, and at least one behavioural mutant killed.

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

Every exported function gets an entry: it either translates or is refused. The
document also carries `signatures` (translated parameter/result shapes and Lean
names), plus record/effect metadata when present; `suggest` consumes these types
and never executes the package. `reason` is the unsupported construct with its file and line; `hint` is the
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

`assurance_delta` is the structured base-vs-PR assurance comparison. It reports
`status` (`compared`, `initial_adoption`, `not_compared` or `baseline_unavailable`), added,
removed, modified and unchanged guarantees, verification and bridge posture,
bridge downgrades, directional policy posture (`tightened`, `relaxed`, `mixed`,
`changed` or `unchanged`) and mutation-strength counts. Theorem/statement diffs
are marked `changed` unless enforcement direction is explicit; ProofCI does not
claim a formula diff is logically stronger or weaker without proof.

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
| `guarantees[]` | `target`, `guarantee`, `function`, `theorem`, `status`, `reason`, `hint`, bridge and claim evidence, `statement_view`, hypotheses, scope and input modelling, excluded boundary inputs, infrastructure failures, warnings, theorem-specific `mutants_tested`/`mutants_killed`/`mutants_survived`, `quality` (contract-quality grade, severity, signals and explanation), and structured Lean `errors` |
| `assurance_delta` | Structured base-vs-PR assurance delta: guarantee additions/removals/modifications/unchanged count, verification counts, disjoint bridge posture (`proved`, actually `tested`, `failed`, `not_compared`) plus downgrades, directional policy posture, and mutation counts. `initial_adoption`, `not_compared` and `baseline_unavailable` are reported honestly rather than inventing a missing base |
| `invalid_contract` | `true` when an approved contract is missing a required `/--` doc comment; blocks like a failed guarantee |
| `downgrades[]` | Functions proved on the base branch but not proved now; an entry the policy's `accept_downgrades` didn't accept blocks the run |
| `stale_accepts[]` | `accept_downgrades` entries that name no downgrade here |
| `behavior[]` | TypeScript only: base-vs-PR results `{function, compared, count, differences, reason, for, accepted, broad, blocking, tested, skipped}` — `for` names the new target a compared caller now calls; `broad` marks an export of an affected module that is not a target (its `tested` inputs were generated, not proved), which blocks only when it is a target or `blocking` is true (`behavior: block`) |
| `behavior_summary` | TypeScript only: exact base-comparison totals from the comparison artifact. `required` and `broad` report each phase's `status` (`complete`, `partial`, `not-run`, `disabled`) and counts (`compared`, `same`, `differ`, `not_compared`; required also `records`, broad also `exports` and `skipped`). `total` is the distinct aggregate: if a recovered checkpoint ever overlaps the normally disjoint required and broad lanes, that function counts once there while the per-phase counts retain the evidence. If overlapping lanes disagree about the outcome, the aggregate conservatively counts the function as differing |
| `stale_changes[]` | `accept_changes` entries carried over from the base — reported, never honoured |
| `reproductions[]` | TypeScript only: exact replay evidence for behaviour differences. Entries carry `function`, `input`, `baseOutcome`, `headOutcome`, and either `payload` plus (in pinned CI runs) one copyable `command`, or `error` saying why no command was embedded. The payload is compressed inert data: input, effect traces, signature and import metadata; it is validated and decoded inside the sandbox, never executed |
| `replay_context` | When a pinned runner produced the report: the exact `base`/`head` revisions, repository path, policy and toolchain `image` copied as report metadata. It is not itself trust evidence: PR rendering rebuilds the command only when the runner supplies those fields through its trusted environment |
| `require_fractional` | `true` when the active policy blocks on integer-modelled (`inputs: integers`) guarantees |
| `escapes[]` | Verified guarantees a planted defect still passed; each names `guarantee`, `theorem`, `function`, `accepts` (one plain sentence per mutant: what the guarantee would also accept) |
| `mutants[]` | TypeScript only: committed mutants (`<lean dir>/mutants/<module path>/<function>/<name>.ts`), one entry each: `mutant` (`<file>::<function>/<name>`), `function`, `name`, `file`, `origin` (`base` or `head`), `outcome` (`killed`, `survived`, `equivalent`, `invalid`, `skipped`, `error`), `reason`, `code` (`mutant-invalid` when invalid), `ts` (TypeScript `file:line` of the changed line) and `src` (that line), `killed_by` (the function's verified guarantee theorems that reject it), `budget` (`true` when skipped because `PROOFCI_MUTATION_BUDGET` ran out), `infrastructure` (`true` for `error`), `blocking` (a crash, or a base mutant not killed — including one skipped for budget). A survived mutant also appears in `escapes[]` |
| `mutant_counts` | Counts of `mutants[]` per `outcome` |
| `contract_quality` | Transparent contract-quality summary: `counts` by grade and one row per guarantee. Each row repeats the target/theorem and carries `grade`, `severity`, machine-readable `signals` (scope, bridge formality, mutation counts, vacuity/triviality and proof-placeholder evidence) and a human explanation |
| `require_bridge` | `true`, or the functions for which the active policy requires a formal bridge proof rather than differential Node evidence |
| `require_strength` | `true` when the active policy blocks on `escapes` |
| `require_general` | `true` when the active policy blocks on `example`-scoped guarantees |
| `functions[]` | Per translated function: `function`, `status` (`proved`, `tested`, `failed`), `reason`, `hint`, `warnings` (e.g. nothing in the repository imports the function, or the target is not exported), `node_cases` (Node comparisons that ran and agreed; `0` means none ran), `node` (cases by kind: `agree`, `differ`, `failed`, `skipped`), `not_compared` (why no comparison ran, when `node_cases` is 0 — a `tested` function with it set is reported as *not compared with Node*, never as tested), `assumptions` (assumed outside calls, declared effects and services the view relies on) |
| `disagreements[]` | Inputs where Node and the Lean view differ, as `"<function> [<input>, …]"` strings. When the Node comparison itself fails (crash, OOM, timeout), the functions report `the comparison with Node did not run — a ProofCI infrastructure failure` with the output tail, still failing closed |
| `bridge_summary` | Counts per bridge status |
| `next_actions[]` | Bounded additive diagnostics for agents, at most 8 entries. Each action has a stable `code` (`proof-failed`, `behavior-differs`, `behavior-uncompared`, `unsupported`, `model-disagreement`, `infrastructure-error`), `category`, `blocking`, `message`, `action`, the subject identifiers that apply, and bounded `evidence` copied from the report. Proof actions carry the obligation and observed `proof_cause`; their `file`/`line`/`column` point at the causal proof failure when one is attributed. Behaviour actions reference a reproduction by index and carry a replay command only when the trusted runner context already validated one; overlapping checkpoint rows produce at most one action per function and result, while `behavior[]` retains the rows. `behavior-uncompared` is missing evidence, not evidence of a behavior difference. These actions never change the verdict, and a model disagreement or infrastructure failure must not be treated as candidate misconduct |
| `next_actions_truncated` | How many additional derived actions were omitted by the 8-action bound |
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
