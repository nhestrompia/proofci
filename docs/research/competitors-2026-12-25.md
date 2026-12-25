# What ProofCI can learn from tla-ts, spock, PDD Kit and LemmaScript

Reviewed on December 25, 2026 from each project's public README and docs. This updates [the December 2 comparison](proof-ci-competitors.md). Nothing here was benchmarked; the claims are the projects' own.

## The four tools

| Tool | What the user writes | What it checks | What a pass means |
| --- | --- | --- | --- |
| [tla-ts](https://github.com/aidenybai/tla-ts) | Plain TypeScript. Module `let`s are state, exported mutators are actions, exported boolean functions are invariants. `npx tla file.ts`, no config. | It transpiles to TLA+ and model checks every order of actions with its own TLC reimplementation. | No violation within finite bounds. `number` is −3..3, `string` is `""`, `"a"`, `"b"`, and arrays have at most 3 elements. Callbacks become tables, and functions it can't bound are skipped with a printed reason, still exiting 0. A pass is bounded evidence, not a proof. |
| [spock](https://github.com/leostera/spock) | A typed, Rust-like spec language. Each model declares whether it must hold or must fail. | Explicit-state model checking, compiled to machine code and optionally run on GPU. `spock prove` checks inductive invariants for every size. `spock trace` replays NDJSON logs of real runs against the spec. | Every state of the model was explored, or an inductive proof holds. The core semantics are mechanized in Lean. It checks the model; it does not prove the code matches the model. |
| [PDD Kit](https://githubnext.com/projects/pdd-kit/) (GitHub Next with Microsoft Research, MIT) | Plain-language requirements. An agent asks questions on "decision cards" and records the answers in an intent artifact. Two reviewers sign it off. | Formalizable intent becomes Verus `ensures` clauses that the agent proves. The rest is checked by tests and an LLM gap review. The PR carries a receipt. | A Verus proof for the formal part, with an explicit trusted boundary. Tests are labelled as evidence, not proof. |
| [LemmaScript](https://github.com/midspiral/LemmaScript) | TypeScript with `//@ requires`, `//@ ensures`, `//@ invariant`. | It generates Dafny or Lean (Velvet) code that a person or LLM proves. It also has a reusable Actions workflow, `claimcheck` (does the plain-language contract match the formal one?) and `guard` (runtime precondition wrappers). | A proof of the generated model. Generated files must stay additions-only diffs. |

## Where ProofCI is already ahead

- **A proof that the translation matches the source.** ProofCI checks a per-function theorem that the Lean view matches the JavaScript semantics, plus Node comparison and a TS-to-Core lowering. tla-ts and LemmaScript trust their transpiler; spock only checks the model.
- **Unbounded results.** A proved guarantee holds for every input, not −3..3. tla-ts's own docs show a passing run missing `run(() => true, [0, 0, 3])`.
- **Protected statements across PRs.** The statement comes from the base branch, policy changes need approval, and committed mutants must keep failing. None of the four protects the spec from the PR that changes the code.
- **Weak-spec defenses.** Vacuity checks, contract-quality grading, mutation attribution and trivial-implementation mutants already catch what PDD Kit calls "vibe verification", such as a login that refuses everyone.

## Where they are ahead, and what to build

Ordered by expected adoption impact per unit of work.

1. **Guarantees written in TypeScript.** Users of tla-ts and LemmaScript never open a proof language to state what must hold; ProofCI users have to replace `False` in `Contract.lean`.
   - *Build:* `proofci/guarantees.ts`, where each exported boolean predicate over the target's inputs and result is a guarantee. Translate it with the existing translator into the Lean statement, show both in the PR, and keep the Lean file as the protected artifact. Start with arithmetic and comparison predicates (`fee(a) <= cap`), then `implies`/`iff` helpers.
   - *Accept when:* the init flow for a fee cap needs zero Lean edits to state the rule. The generated statement round-trips, and a mutated predicate is rejected the same way a mutated Lean statement is.
2. **Module state and action invariants (tla-ts's model, proved instead of bounded).** Much real TypeScript is a module or class holding state and mutators, a shape ProofCI doesn't address.
   - *Build:* treat module `let`s as state and exported mutators as actions. Generate one theorem per action, "the invariant before implies the invariant after". Together these are the inductive proof spock offers, for every size, on the real code. Use the differential to run random action sequences in Node first, so a violation shows the shortest action sequence, as spock and tla-ts do.
   - *Accept when:* a counter or ledger module with a seeded overdraft bug fails with a replayable action sequence, and the fixed one proves.
3. **Recording an existing test suite (spock's trace conformance).** Generated inputs miss realistic data.
   - *Build:* a Vitest/Jest setup file that records every call to a target function (arguments, result, thrown error) as NDJSON. `proofci replay --trace run.jsonl` then checks each record against the Lean model and points to the first line that disagrees.
   - *Payoff:* every team with a test suite gets Node-vs-model agreement on real inputs, and the `tested` evidence counts real inputs.
4. **Agent entry points.** tla-ts gives agents a one-line prompt and `llms.txt`; spock prints a skill and runs an MCP server with 16 tools and JSON on every command.
   - *Build:* publish `llms.txt` (from `docs/skills/proofci`), a `proofci skill` command that prints SKILL.md, and an MCP server over the existing `check`, `explain`, `suggest`, `gaps`, `doctor`, `capabilities` and `replay` commands. Make sure every command has `--json`.
5. **Intent questions before the proof (PDD Kit's decision cards).** `proofci suggest` proposes guarantees, but doesn't ask the questions that separate "only when" from "exactly when".
   - *Build:* when a suggested guarantee is one-directional, or the trivial-implementation mutant (refuse everything, return a constant) survives it, `suggest` and the PR comment ask in plain language whether the converse should hold too, and offer the stronger statement. This reuses machinery ProofCI already has.
6. **Runtime guards for assumptions (LemmaScript's `guard`).** Guarantees often rest on contract hypotheses and `assumes`/`effects` entries.
   - *Build:* generate a wrapper module that checks those preconditions at runtime at application boundaries, so an assumption that is broken in production fails loudly instead of voiding the proof silently.
7. **Warm cache and speed.** spock answers an unchanged check from a cache and keeps a warm daemon. The verification-reuse experiment covers the CI side. Locally, a `proofci dev --watch` that keeps Lean workspaces warm would shorten the agent's fix-and-rerun loop.

## Not worth copying

- Bounded "pass" verdicts that exit 0 after skipping functions (tla-ts). ProofCI's fail-closed reporting is a trust advantage, so keep it.
- A new spec language (spock). TypeScript predicates (item 1) are a lower barrier for TypeScript teams than any new language.
