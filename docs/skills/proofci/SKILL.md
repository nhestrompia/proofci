---
name: proofci
description: Adopt ProofCI's formal verification in a TypeScript repository — pick provable functions, satisfy the translator's supported subset, write contract guarantees that pass the checker, prove them in Lean, and read the report. Use when working in a repo that has (or is adding) a proofci.yaml manifest and proofci/*.lean contract files.
---

# ProofCI for coding agents

ProofCI blocks a pull request unless every guarantee in `proofci.yaml` is proved
about a Lean *view* of the code. Agents write the code, the guarantees and the
proofs; a human reads only the final report. Your job: get each guarantee to
`verified` without weakening any contract or policy.

Everything below was verified against the translator. The machine-readable table
of supported and refused constructs is in `constructs.json` next to this file and
is covered by a sync test — trust it over memory.

## Read first

- `reference/commands.md` — the exact commands that work today
  (`init`/`local`/`scan`/`dev`/`check`, the `proofci mcp` tools, and what a
  first-adoption run means) and the loop:
  scaffold → pick → declare → translate → state → prove → check. `proofci init`
  writes the manifest, a placeholder contract that fails until filled in, and
  the workflow in a repo that has none yet — start there.
- `reference/typescript-subset.md` — what the translator accepts, every common
  refusal, and the smallest rewrite that works.
- `reference/contracts.md` — guarantee statement shapes the contract checker
  accepts and rejects. Read before writing `Contract.lean`.
- `reference/proving.md` — Lean proof patterns and gotchas (`Bind.bind` vs
  `Std.bind`, `simp only [WP.spec_ok]`, missing `Js.*` step lemmas, bridge
  timeouts).
- `reference/report.md` — what `verified`, `tested, not proved` and `blocked`
  mean for the human reading the report.
- `constructs.json` — the tested table: every supported and refused construct
  with a minimal snippet.

## Tools

`proofci skill` prints this file as shipped with the installed CLI
(`--reference <name>` prints one reference document; `--install .claude/skills`
writes the whole skill). With an MCP client, `claude mcp add proofci -- proofci mcp`
exposes every command as a tool (`check`, `local`, `dev`, `explain`, `replay`,
`suggest`, `scan`, `init`, `gaps`, `doctor`, `capabilities`, `skill`) returning
the command's own JSON document and exit code. Prefer its `dev` tool for the
proof loop: it keeps the translation warm, so a call after editing only
`Proofs.lean` rebuilds just the proofs.

## Contract first, then code

Write the guarantees **before** touching the function's code. Preferably hand
it to a separate subagent that sees only the issue/spec and the function's
signature + doc comment — never the implementation — so it cannot write claims
the current code already satisfies instead of claims the spec demands:

1. Guarantee agent: writes the plain-English claims (they become the required
   `/-- ... -/` doc comments) plus the Lean statements, guided by
   `reference/contracts.md`.
2. Code agent: writes/changes the implementation to satisfy them.
3. The code agent **may not weaken** a guarantee afterward; any change to the
   statement goes back through the reviewer.

Write **paired** guarantees — a one-sided claim proves nothing:

- Boolean decisions (permission checks, validators): "returns `true` when …"
  **and** "returns `false` when …".
- Filters/lookups: "kept/found **exactly when** …" (an `∀` both ways).
- Parsers: "accepts every valid input" **and** "rejects every invalid input".

Then the trivial-implementation self-check: *does my guarantee also pass for an
identity function, a constant, or an always-fail?* If yes, it pins down nothing
— strengthen it before writing any code. (CI will run this check too; run it
yourself first.)

Then commit the bugs you tried to rule out. For each target, write two or three
plausible buggy versions — an off-by-one, a flipped comparison, a dropped case,
a constant — as `proofci/mutants/<module path>/<function>/<name>.ts`: a copy of
the whole module in which **only that function's body** differs (e.g.
`proofci/mutants/src/text.ts/take/off-by-one.ts`). CI translates each one,
checks in Node that it really behaves differently, and builds your proofs
against it: a verified guarantee of that function must reject it (killed); a
failing helper or canary lemma doesn't count. A mutant every guarantee still accepts is a
weak guarantee (an escape); one that behaves like the code is ignored; one that
touches anything else or doesn't translate is `mutant-invalid`. See
`reference/proving.md#committed-mutants`.

## Non-negotiable rules

- Never weaken a contract, edit `proofci.yaml` policy (`targets`, `assumes`,
  `effects`, `require_bridge`, `require_strength`, `require_general`,
  committed mutants already on the base branch (`proofci/mutants/`),
  `require_fractional`, `accept_downgrades`, `accept_changes`, `behavior`) to make a check pass, or
  remove a `/--` doc comment. Those changes are reported to a human approver.
- Every contract theorem needs a `/-- ... -/` doc comment: the plain-English
  claim a reviewer reads.
- Guarantees are **general**: bound variables, not literal-only arguments — a
  statement that checks one fixed input is labelled `example` in the report.
  A fixed-input case may supplement a general guarantee, never replace it.
- Refactor the *code* to fit the supported subset (extract a pure core), never
  the statement to fit the code. The original code must call the extracted
  function; a parallel copy it never calls is dead code ProofCI will flag.
  The extraction must keep behaviour **identical**: CI runs the base version
  and your version in Node on the same generated inputs and reports every
  differing input — and because a changed body is what moved, each function
  that already existed on the base and now calls your extracted target is
  compared too (one that can't be isolated, like a class method, is reported
  as `could not be compared`, never skipped silently — it blocks). If the behaviour
  change is intended, mark it with `accept_changes` in `proofci.yaml` — that
  is a policy change, shown in the report, and blocks until a maintainer
  approves it. An entry marks only the change it was added for: once it is on
  the base it is stale and never applies again, so list a function per change,
  not permanently. When the change is not intended, fix the extraction instead.
  The same comparison also covers every export of a module the pull request
  affected (itself or through an import), including exports the translator
  refuses — inputs come from the TypeScript parameter types. Those are reported
  as `tested on N generated inputs, not proved` and don't block, unless the
  policy sets `behavior: block`; an export whose inputs can't be generated or
  whose return can't be compared is listed as `not compared` with a reason.
- If a proof only goes through by making the statement false or vacuous, stop —
  that's a real bug in the code. Report it.

## The gap log — required

Every refusal, workaround, stuck proof or tool failure costs discovery time;
record each so the next adopter starts where you finished. Keep
`proofci/gaps.jsonl` in the adopting repository, one JSON object per line:

```json
{"function": "src/foo.ts::bar", "construct": "typeof guard", "code": "typeof-expression", "refusal": "src/foo.ts:3: `TypeOfExpression` is not supported yet", "workaround": "test for null/undefined instead", "minutes": 8, "resolved": true}
```

Fields: `function` (file::name), `construct` (short name of what blocked you),
`code` (see below), `refusal` (the message or Lean error), `workaround` (what you did),
`minutes` (time spent, integer), `resolved` (true/false — a stuck bridge or an
unsupported function you abandoned is `false`). Add a line the moment something
blocks or surprises you, not at the end.

`code` is a stable, documented name — copy a refusal's `code` field verbatim
from `scan --json` output, or use `other` when it has none. For everything
that is not a translator refusal, pick from this fixed list (codes are an
interface: they're added but never renamed — don't invent your own):

| Code | When |
|---|---|
| `setup-cli` | invoking the CLI itself: packaging, PYTHONPATH, a flag the CLI rejects |
| `setup-env` | the environment fights you: docker volume ownership, a missing sandbox tool |
| `setup-deps` | dependency install/fetch fails (lockfile format, workspace `link:`, private registry) |
| `scan-crash` | a scan aborts on one file or function instead of reporting it |
| `contract-shape` | the contract checker rejects a statement shape |
| `proof-bind` | bind/spec friction: `Bind.bind` vs `Std.bind`, `WP.spec_bind`, missing `Js.*` step lemmas |
| `proof-tactic` | other Lean dead-ends: `simp`/`split`/`cases`/`omega`, unsolved metavariables |
| `proof-view` | the emitted view is hard to reason about (opaque defs, `_proof_` numerals) |
| `bridge-stuck` | a bridge proof times out or comes back STUCK |
| `bridge-refusal` | bridge generation refuses or crashes |
| `node-crash` | the Node comparison crashes, runs out of memory, or times out |
| `behavior-diff` | the base-vs-PR behaviour comparison reports differing inputs, or can't run |
| `behavior-generator` | a broad export's inputs can't be generated from its parameter types |
| `behavior-uncomparable` | a broad export's return value can't be compared (function, class instance, async) |
| `behavior-cap` | an export was over the behaviour check's function cap and not compared |
| `behavior-budget` | the behaviour check ran out of its time budget before this export |
| `mutant-invalid` | a committed mutant is refused, does not compile, or changes more than its function |
| `report-gap` | the report misleads or omits something a reader needs |
| `docs-gap` | the skill or other docs were wrong or missing the needed step |

`proofci gaps <file> [<file> ...]` aggregates these logs (one argument per repo)
into a table ranked by total minutes lost; `--json` prints the same rows as
JSON for cross-pilot tooling. Rows group by a known `code` when set; `other`,
empty and unrecognized codes group by normalized `construct` text instead, and
the table shows how many distinct repos each row spans. Run it before choosing
targets: constructs ranked high are the ones to design around first.
