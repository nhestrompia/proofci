# Reading the report

The report is the deliverable a human reads — your guarantees, their doc-comment
claims, and how far each function's translation is trusted.

## Statuses

- **verified** (guarantee): the Lean kernel (and nanoda) accepted a proof of the
  exact protected statement about the code as translated. Covers only the
  listed guarantees.
- **proved** (function): the auto-generated *bridge* theorem checked — the
  Lean view means what the code means under ProofCI's model of JavaScript.
- **tested, not proved** (function): the bridge could not be generated or
  timed out (120 s cap), and the Node comparison found no difference. The
  guarantee still holds **of the Lean view**; that the view matches JavaScript
  is differentially tested, not proved. `require_bridge: true` in
  `proofci.yaml` makes this block.
- **not proved; not compared with Node: *reason*** (function): the bridge did
  not check *and* no Node comparison ran on the function (`node_cases: 0`) —
  e.g. it relies on an assumed outside call, so there is no body to run. The
  guarantee holds of the Lean view only; nothing checked the view against
  JavaScript. Never describe such a function as tested. `require_bridge: true`
  (which `proofci init` scaffolds) makes this block too.
- **failed**: Node and the view disagreed — blocked, and a translator/runtime
  bug; report it, never prove around it.
- **blocked** (verdict): a guarantee failed, a contract is stale, a downgrade
  wasn't accepted, or a required bridge didn't check.

## Reading the machine-readable next actions

`report.json` also carries additive `next_actions` for agents: at most 8 bounded,
evidence-backed actions, blocking items first, with `next_actions_truncated` counting the rest. Read
them as diagnostics, not as a second verdict — `passed` remains authoritative.
A `proof-failed` action points at the guarantee, theorem, obligation and
observed proof cause. Its Lean location is the causal proof failure when one is
attributed, not merely the theorem where the failure surfaced. A
`behavior-differs` action points at exact base-vs-PR evidence and, when CI
supplied trusted pins, one validated replay command. A `behavior-uncompared`
action means comparison evidence is missing; it is not evidence that behavior
changed. Overlapping checkpoint rows produce at most one action for the same
function and result; `behavior[]` retains the per-lane rows. `unsupported` means
the code is outside the translator's supported model. `model-disagreement`
means ProofCI's own model is incomplete. `infrastructure-error` means tooling
failed before judgment. Never treat a model disagreement or an infrastructure
error as candidate misconduct, and
never weaken the contract to make an unsupported construct pass.

`behavior_summary` is the exact comparison ledger behind the human summary:
required and broad phases report their own completion status and counts, while
`total` deduplicates any overlapping recovered checkpoint entry. If overlapping
lanes disagree about the outcome, the total conservatively counts the function
as differing. Prefer these counts over counting the exceptional `behavior[]`
rows yourself — clean same results are intentionally not listed there.

## What to tell the human

- "Verified" is verified *of the Lean view*. The "Does the Lean view match
  JavaScript?" section says how far that translation is trusted per function.
- `compared with Node: N results agree, M inputs left the safe-integer model` —
  M inputs exceeded the model (e.g. past 2^53); the comparison can't speak to
  them.
- Vacuity warnings ("none of the 60 generated inputs satisfies the
  hypotheses") mean the fuzzer couldn't exercise the guarantee's hypotheses —
  not that the guarantee is weak; read it as a review signal.
- `contract warnings` flag statement shapes that may not constrain the code —
  including the `∃`-restatement the checker itself forces for relational
  properties. The doc-comment claim beside each theorem is what keeps it
  honest; a statement can satisfy the checker vacuously otherwise.
- Under each claim, `the statement (in TypeScript terms)` (or `Rust terms` for a
  Rust target) shows the theorem itself rendered back in the target's syntax —
  `f(args) returns (without panicking/throwing) r with r ≤ 500`, hypotheses as
  `for all a, b where …:`, failures as `fails with Tag`. Integer arithmetic on
  `.val`/`Nat`/`Int` carries an `(exact integers)` marker, and a Nat
  subtraction the statement doesn't prove non-negative shows as
  `max(0, a - b)`. A wrong statement under a correct-sounding claim is visible
  without reading Lean. When the statement can't be rendered faithfully it
  shows as `the statement (Lean, shown as written)` instead — never a
  paraphrase that could misstate it.
- `scope: example` (`checks one fixed input only`) labels a guarantee whose
  statement applies the target only to literal arguments — it pins down that
  one input, not the general case. A warning, not a failure, unless
  `require_general: true` is set; a function whose guarantees are ALL examples
  is called out under its name.
- `inputs: integers` labels a guarantee whose number inputs are modelled as
  safe integers (`Js.Num`) — generated inputs are integer-valued only, so a
  fractional argument at a real call site (e.g. `12.5` from a decimal
  promotion) is outside what the guarantee covers. A label, not a failure,
  unless `require_fractional: true` is set.
- `excludes: name = value` labels a guarantee whose hypotheses rule out a
  boundary input the generator always draws (`0`, `-1`, the empty string or
  array, the safe-integer extremes, `null`/`undefined`) — the guarantee is
  verified but never covers that input. A precondition like `d ≠ 0` is
  legitimate; the label is what keeps it visible, not a failure. In
  `report.json` the pairs are the guarantee's `excluded` field and the same
  finding appears among its `warnings`.
- `Behaviour changes against the base` lists every function that already
  existed on the protected base whose PR version returns or throws differently
  on the same generated inputs — each differing input is shown as a TypeScript
  call. When a target is new (an extraction, say), each function the base
  already had whose body changed and that now calls it is compared instead —
  its row says `calls the new <target>` — and a caller that can't be isolated
  (a class member, for instance) is reported as `could not be compared` with
  the reason, not skipped silently, and it still blocks — fail closed. The
  only rows that warn without blocking are the declared skips, shown as `not
  compared` (⚠️) with the reason: a function that relies on an assumed outside
  call — there is no modelled body to run — or one with no signature to
  generate inputs for. The section also lists every export of a module the pull
  request affected — changed itself, or through a transitive import — that
  already existed on the base, including exports the translator refuses: its
  inputs are generated from the TypeScript parameter types, and a difference is
  shown as `tested on N generated inputs, not proved` and warns without
  blocking (unless the policy sets `behavior: block`, which accepts through the
  same `accept_changes` mechanism). An export whose inputs can't be generated
  or whose return can't be compared (a function, a class instance, `async`) is
  listed as `not compared` with the reason, never dropped silently. A
  difference is marked
  `accepted: yes` only when `accept_changes` in `proofci.yaml` names the
  function; a PR that adds itself to `accept_changes` is reported as a policy
  change and blocks until a maintainer approves it (then the column reads
  `yes`). Entries the base already carried are stale — they approved the
  change they were added for — so they appear under `stale_changes` and are
  never honoured.
- Function warnings sit next to each target: `nothing in the repository calls
  f; these guarantees don't cover shipped code` means no other source file
  imports the function (a proved parallel copy of shipped code does not count),
  and `f is not exported — Node generates no inputs` means the differential
  comparison had nothing to exercise.
- `the comparison with Node did not run — a ProofCI infrastructure failure,
  not a disagreement: <output tail>` means Node crashed, OOM'd or timed out.
  It still blocks (fail closed), but it is a tooling problem to report, not a
  verdict on the code.
- `the hypothesis-witness check could not run for <theorem>` names the
  theorem(s) the check failed on and carries the trimmed Lean error; other
  theorems are still checked individually.
- `downgrades`: a function proved on the base that is anything less now blocks
  (fail closed). On a first adoption (`first_adoption: true`) there is no base
  contract, so every guarantee counts as new and the run blocks until a
  maintainer — not the PR author — approves it.


- `Reproduce a concrete TypeScript difference` gives one copyable command for
  the first concrete base-vs-PR mismatch when the runner supplies trusted pins
  for it. It clean-checks-out the exact base and candidate revisions, uses the
  runner-validated toolchain image (with override images explicitly described
  as unverified), and replays the recorded input; for async code the recorded
  effect answers and event-loop timing are replayed too. Exit 0 means the exact
  outcomes and effect traces reproduced. The long payload argument is compressed
  data, validated before use and decoded inside the sandbox — never code run
  on the host. If the section instead names an embedding error, the behaviour
  difference still stands; only the copyable replay is unavailable.
- `Reviewer summary` at the top is the first-screen readout: protected rule,
  pass/block verdict, the blocking reason, proof/bridge counts, comparison
  counts, and the assumptions the verdict rests on. Details below remain the
  source of the full statements and reasons.

## Where the report can mislead

- Hypotheses are rendered verbatim (`hlen : xs.length ≤ 9007199254740991`) —
  they read cryptic; the doc comment should translate them to English ("list
  shorter than JS's safe-integer max").
- `the bridge theorem did not check: STUCK` still means either the tactics'
  limits or a wrong view — but the reason now names the construct the proof
  was working on (e.g. `a \`while\` loop`, with the Core source), the same in
  `report.json`, so the rewrite to try starts there.
