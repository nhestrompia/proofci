# Commands and the adoption loop

## Invocation

Install the CLI once from a ProofCI checkout (Python ≥ 3.10; a direct checkout run also needs PyYAML, plus tomli on Python 3.10):

```sh
pip install /path/to/proofci
proofci <command> ...
```

`scan`, `gaps`, `local`, `fetch`, `doctor` and `capabilities` work anywhere the package is installed.
`dev`/`check` additionally need the toolchain (run them inside the image — see
"In the image"). Without installing, the equivalent is
`PYTHONPATH=/path/to/proofci python3 -P -m proofci <command>`; `-P` matters:
a repo that has a `proofci/` contract directory would otherwise shadow the
package. On a host without `bwrap`, run everything inside the toolchain image
instead (see "In the image" below).

## What works today

```sh
# Check host, Docker sandbox and repository adoption readiness. Read-only:
# no image pulls, no repository code, no package-manager lifecycle scripts.
# Exit 0 = no errors (warnings allowed), 1 = an error-severity check failed,
# 2 = invalid arguments or --repo path.
proofci doctor [--repo <dir>] [--image <image>] [--json]

# Discover the supported/refused TypeScript subset, Effect surface and CLI
# commands without repository scanning or Docker startup. Backed by
# docs/skills/proofci/constructs.json and typescript/effect.mjs.
proofci capabilities [--language all|typescript|rust] [--category all|supported|refused|effect|commands] [--query <text>] [--json]

# Scaffold the adoption. TypeScript: runs the scan and picks targets
# (--targets file::fn,... or the top --limit ranked ones — translated, called,
# decision/arithmetic first; dead code is never a default). Rust: pass one
# library crate and explicit `--targets crate::function,...`; init validates
# the crate shape and target path form. It does not parse Rust source or run
# Charon/Aeneas. Both write
# proofci.yaml, proofci/Contract.lean (a `/-- TODO -/` + `theorem <name> :
# False := by sorry` placeholder per target that fails `contract-stale` until a
# real statement replaces it), proofci/Proofs.lean (imports only) and
# .github/workflows/proofci.yml. Refuses ambiguity, unsafe crate paths and
# overwriting anything (exit 2). --preview writes nothing. --json: document on
# stdout, summary on stderr.
proofci init --repo <dir> [--package <subdir> | --crate <subdir>] [--targets f.ts::fn,...|crate::fn,...] [--limit N] [--preview] [--json]

# List which exported functions translate; each refusal has reason + hint +
# a stable `code`; `summary.by_code` counts them. Per-function: a refusal or a
# file-level translator crash (`translator-crash`) blocks only the functions
# that reach it. The JSON document goes to stdout; logs stay on stderr.
# (exit 2 = fatal failure.) The JSON also carries translated signature,
# record and effect metadata; `suggest` consumes those types without
# executing the package.
proofci scan --repo <dir> [--package <subdir>] [--vendor <dir>] [--json]

# Ranked advisory Lean guarantee candidates from translated signatures.
# Read-only: nothing in proofci.yaml or proofci/*.lean changes. Without
# --target it uses proofci.yaml targets, or scan-translated exports in an
# unadopted repo. Review domain preconditions before adopting candidates.
proofci suggest --repo <dir> [--target f.ts::fn ...] [--json]

# Explain evidence without re-running the check: either a saved report or a
# static read-only inspection of the adoption. `tested` remains differential
# Node evidence, not a bridge proof. Invalid input exits 2.
proofci explain [target-or-theorem] [--repo <dir> | --report report.json] [--json]

# Fast iteration: translate + typecheck the contract, print Lean errors.
# The emitted Lean view is also copied to <repo>/proofci/views/ when the repo
# is writable.
proofci dev --repo <dir> --json      # errors may be truncated; `cache.translation`
                                     # says whether the translation was reused
proofci dev --repo <dir> --show      # full Lean errors + the view

# The CI check itself, inside the toolchain image. --json prints the report
# document on stdout (the Markdown summary moves to stderr); exit 0 passed,
# 1 not verified / unapproved policy change, 2 error.
proofci check --base <dir> --head <dir> [--policy base|head] --json

# The real CI check, in the toolchain image. Runs on the host from anywhere
# (it shells out to docker); scan/dev still need bwrap on the host — without
# it, run them inside the image ("In the image" below).
# `--json`: the JSON report goes to stdout; the readable summary stays on
# stderr — don't pipe them together (`2>&1`) when a tool consumes stdout.
# `--scan` runs scan inside the image.
proofci local --repo <dir> [--image proofci-toolchain:dev] [--scan [--package <subdir>]] [--json] [--fetch]
# Replay one report-embedded TypeScript mismatch against clean pinned revisions.
proofci local --repo <dir> --replay <payload> --base <sha> --head <sha> [--image <tag>] [--fetch]

# This skill, as shipped with the installed CLI (always matches its version).
proofci skill [--reference commands|contracts|proving|report|typescript-subset] [--json]
proofci skill --install .claude/skills [--force]   # writes .claude/skills/proofci/

# Every command above as an MCP tool over stdio, with a warm `dev` workspace.
proofci mcp [--root <dir> ...] [--cache-dir <dir>]
```

**MCP.** `claude mcp add proofci -- proofci mcp` (any other client:
`{"command": "proofci", "args": ["mcp"]}`). Tools: `check`, `local`, `dev`,
`explain`, `replay`, `suggest`, `scan`, `init`, `gaps`, `doctor`,
`capabilities`, `skill`. Each returns `{command, exit_code, document, stderr}`
where `document` is the command's own `--json` output — the same verdicts and
exit codes as the CLI. Paths must stay inside the server's `--root`s; the server
picks every work directory itself. For `dev`/`check`/`scan`, run the server in
the toolchain image (`docker run -i --rm ... <image> mcp --root /repo`, see
`docs/agents.md#mcp-server`). The `dev` tool keeps the translated workspace warm
between calls: after editing only `Proofs.lean`, the next call reports
`workspace.translation: "reused"` and rebuilds just the proofs; a change to the
code, `proofci.yaml`, dependencies or the toolchain rebuilds it. Cancel a long
call with `notifications/cancelled`.

**First adoption**: when the base ref has no `proofci.yaml` at all, the run is
a first adoption — the candidate's manifest is used, every guarantee counts as
new, and the run is a policy change that blocks until a maintainer who is NOT
the pull-request author approves the contract. The new manifest's
`policy.approvers` isn't trusted yet; it takes effect once merged. `local`
reports `first_adoption: true` for this; no `--base` flag is needed.

`PROOFCI_*` tuning variables the check honours (`PROOFCI_BRIDGE_TIMEOUT`,
`PROOFCI_BRIDGE_BUDGET`, `PROOFCI_MUTATION_FULL`, `PROOFCI_MUTANTS`,
`PROOFCI_MUTATION_BUDGET`, `PROOFCI_PARALLEL_JUDGES`, `PROOFCI_NODE_HEAP`) pass
through to the container; no other environment is. `PROOFCI_NODE_HEAP` is a
number of megabytes (at most 16384) and becomes Node's `--max-old-space-size`
for the Node-comparison stage (large files can exceed the default ~4 GB heap);
it is the only Node flag the check accepts.


A TypeScript behaviour difference can carry exact replay evidence in
`report.json`. In CI the first one is rendered as a single copyable
`proofci local --replay ...` command. It is derived only from the pinned
base/head revisions, validated payload, repository path/policy and the
toolchain image supplied through the runner's trusted environment — never
from a shell string stored in the report. The command runs from the clone root
and passes that directory as `--path`, so it still works when the package path
is absent from the default-branch working tree. It fetches only lockfile-pinned
dependencies when `--fetch` is present, then runs the recorded input and
async effect trace with networking disabled. Exit 0 means the exact recorded
outcomes and effect traces reproduced;
the JSON verdict is `reproduced`, `not-reproduced`, or `diverges-differently`.
The payload is compressed data (input, trace, signature and import metadata),
never executable code.

Use `proofci doctor --repo . --json` before onboarding a clean machine. Its
`next_actions` are bounded and machine-readable. Use `proofci capabilities
--query <construct> --json` before rewriting TypeScript: refusal rows carry the
stable `code`, the reason substring and the smallest known workaround.

Gotchas from the pilots:

- `proofci local` needs `docker` on the host but no longer needs the checkout:
  it finds `seccomp.json` beside the package or at the image's install path.
- `proofci fetch --out <dir>`: the vendor dir must be OUTSIDE the repo or the
  copy recurses forever. `chmod 777` the dir.
- pnpm workspace `link:` deps resolve against the staged checkout and install
  fine; a `link:` pointing outside the repo is refused. Yarn 2+ (Berry) still
  can't be installed — produce a package-lock/pnpm-lock/Yarn 1 lockfile and
  vendor it.
- Only `local` takes `--image`. `scan`/`dev` on the host need `bwrap` — on a
  host without it, run them inside the toolchain image ("In the image").
- Manifest requires ≥1 guarantee per target — a target listed only to test
  translation must be dropped or given a guarantee.
- Targets must be `export const`/named exports to be compared with Node
  ("not exported" otherwise — still proved, just not differentially tested).

## In the image (no bwrap, or Lean iteration)

```sh
OPTS="--security-opt seccomp=unconfined --security-opt apparmor=unconfined --security-opt systempaths=unconfined"
docker run --rm --network none $OPTS -v "$PWD:/repo" -v proofci-dev:/tmp/proofci-dev \
  -w /tmp/proofci-dev -e PYTHONPATH=/opt/proofci --entrypoint python3 proofci-toolchain:dev \
  -m proofci dev --repo /repo --show

# `scan` inside the image too — a `-w` inside dev's work tree must be its root,
# or the tool lands on a directory a later `dev` treats as stale.
docker run --rm --network none $OPTS -v "$PWD:/repo" \
  -w /repo -e PYTHONPATH=/opt/proofci --entrypoint python3 proofci-toolchain:dev \
  -m proofci scan --repo /repo --json
```

`dev` on the host fails cryptically (`/opt/aeneas/...` missing) — that's
"run inside the image". Mount the volume at `/tmp/proofci-dev` (dev's default
work dir) and the repo **read-write**: `dev` creates its work files
world-writable (no `chmod 777` needed) and copies the emitted Lean view to
`/repo/proofci/views/`, readable on the host. Fastest proof loop (~10–20×
faster than `dev`): copy `proofci/Proofs.lean` + `Contract.lean` into the
`proofci-dev` volume's lean dir and run `lake env lean Proofs.lean` there.

## The loop

0. **Scaffold** (a repo with no `proofci.yaml` yet): `proofci init --repo . --json`
   writes the manifest, a placeholder contract that fails until filled in, an
   empty proofs file and the CI workflow. Give it `--targets` when you already
   know the functions; Rust always needs explicit `crate::function` targets.
   Fix each refusal it reports before re-running. Then continue at step 4 —
   the statements are yours to write, init only places them.
1. **Pick targets.** Pure functions that decide something a reviewer cares
   about: money, limits, parsing, permissions, ordering. Small named helpers
   (`isLeapYear`, `validateCode`) are ideal first targets. Skip async/Prisma
   handlers — extract their pure cores instead (see typescript-subset.md).
2. **Declare** in `proofci.yaml` (`targets` + `guarantees`).
3. **Check translation** with `dev --show` or `scan`. On `unsupported`, refactor
   the code, not the goal.
4. **State guarantees** in `proofci/Contract.lean` with `/--` doc comments,
   ending `:= by sorry`. Shapes: see contracts.md — the checker has opinions.
   `proofci suggest --repo . --json` can supply ranked non-vacuous starting
   statements. They are advisory and never written for you: inspect their
   domain preconditions and strengthen them before adoption.
5. **Prove** in `proofci/Proofs.lean`; iterate with `dev` / `lake env lean`.
6. **Run `local`** and read the report. A first adoption reports
   `first_adoption: true` and blocks for maintainer approval in CI — locally
   you read the report as usual. `proofci explain --report report.json --json`
   turns the evidence into a concise breakdown; `proofci explain --repo . --json`
   statically inspects guarantees, proof placeholders, policy flags and contract
   quality. Reports include transparent `quality` rows (`vacuous`, `weak`,
   `adequate`, `strong`) with machine-readable signals: scope, bridge formality,
   mutation kills, vacuity/triviality and proof placeholders — never an opaque
   score. Zero mutant kills or example scope are warnings, not proof failures.
7. **Try to break it**: flip a comparison in the source; the check must block.
8. Commit `proofci.yaml`, `proofci/Contract.lean`, `proofci/Proofs.lean`,
   the code refactors, and `proofci/gaps.jsonl`.
