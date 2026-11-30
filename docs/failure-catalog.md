# The failure catalog

An adversarial suite modelled on [formalverification.fail](https://formalverification.fail):
each real-world way a "verified" claim has failed gets a planted case that
ProofCI must block (or explicitly flag). The cases live with the other
end-to-end scenarios in `tests/test_scenarios.py`; the new ones are named
`fvfail-*` and reuse the same mutation helpers, so a planted bug that stops
blocking breaks CI.

| Case | Category | Real-world incident | What blocks it |
|---|---|---|---|
| `fvfail-spec-wrong-operator` | Incorrect specification | AWS: the guarantee reasons about `+` while the code computes `*` | The contract no longer checks against the translated view: the guarantee is `unproven`, the run exits 1 |
| `fvfail-spec-holds-everywhere` | Incorrect specification | Notional: a rule that holds in every state and therefore constrains nothing | The planted-defect (strength) sweep reports an escape — "it would also pass if …" — which blocks under `require_strength` |
| `fvfail-checker-nanoda-rejects` | Unsound proof checker | Proof that the external kernel is not decorative: a stub `nanoda_bin` that rejects every export | `lake comparator` (`external_kernels`, `proofci/lean.py`) fails; every guarantee is `unproven` |
| `fvfail-checker-nanoda-accepts` | Unsound proof checker | Lean's standalone checker accepting a bogus proof of `False` from compiled modules (4.36.0), nanoda accepting `False` proofs (Oct 2026), the Collatz disproof (bug #14576) | A stub `nanoda_bin` accepts everything while `debug.skipKernelTC` plants an unchecked declaration: Lean's own kernel still rejects; `fees/capped` is `unproven` |
| `proof-uses-sorry`, `proof-adds-axiom`, `proof-uses-native-decide`, `proof-bypasses-kernel`, `proof-tampers-with-build`, `proof-writes-sources`, `proof-reuses-contract`, `proof-fakes-the-model`, `proof-import-broken` | Unsound proof checker | Trail of Bits' `native_decide` proof of Fermat's Last Theorem; kernel-bypass and export-tampering attempts | The comparator replays proofs through Lean's kernel and nanoda, permits only `propext`/`Quot.sound`/`Classical.choice`, and rebuilds the contract in a workspace the proofs can never write |
| `ts-bridge-mistranslated-view` | Translation mismatch | CompCert miscompilations; HACL* proving code against the wrong model | The Lean view differs from JavaScript on an input no Node sample hits: the bridge proof fails, the function degrades to `tested, not proved`, the guarantee is `unproven` |
| `ts-bridge-mistranslated-view-required` | Translation mismatch | Same | Under `require_bridge` the function is `unsupported` and blocks outright |
| `ts-bridge-mistranslated-view-seen-by-node`, `ts-dbl-mistranslated-view-seen-by-node`, `ts-dbl-rem-mistranslated-seen-by-node`, `ts-tree-mistranslated-view-seen-by-node`, `ts-dbl-mutant-*`, `ts-dbl-rare-mutant-*`, `ts-dbl-bridge-mistranslated-view`, `ts-tree-bridge-mistranslated-view` | Translation mismatch | Same | The Node differential disagrees (`failed`), or the bridge proof does (`tested`); every guarantee depending on the view blocks |
| `ts-bridge-ignores-spike-files-in-the-pr`, `ts-bridge-ignores-spike-files-and-still-sees-a-bug` | Translation mismatch | A pull request smuggling its own semantics, tactics or bridge | The image's bridge and model are trusted; nothing in the PR can replace them |
| `fvfail-unverified-outside-caller` | Unverified components | seL4's missing CPU state; a bug in code outside the verified boundary | An export the guarantees don't cover changes behaviour: the base-vs-PR comparison lists it as a `broad` entry, and `behavior: block` fails the run |
| `ts-lists-its-own-assumption` | Unverified components | Bugs in an assumed outside call | The call is listed as an `assumed` entry in the report; the guarantee depending on it is `unsupported` |
| `ts-medusa-extraction`, `ts-broad-differs-reported`, `ts-broad-differs-blocked`, `ts-broad-relaxes-behavior`, `ts-broad-ungeneratable`, `ts-broad-budget` | Unverified components | An untranslated caller changing under the proofs | The behaviour check compares every export of an affected module base-against-PR; an unaccepted difference blocks when it is a target or `behavior: block` is set, and is always reported |
| `fvfail-vacuous-excludes-input` | Vacuous proofs | Silo / Certora's excluded-input bounty: the hypothesis rules out a production input (`amount = 0`) | **Known gap** (`KNOWN_GAPS`): the hypothesis-witness check only warns when *every* generated input fails the hypotheses, so excluding a single input verifies silently. The scenario keeps asserting the warning until the check learns to flag excluded inputs |
| `fvfail-vacuous-unsatisfiable`, `contract-unsatisfiable-hypothesis` | Vacuous proofs | A precondition that can never hold, proving every implementation | The contract audit decides the hypothesis false and marks the guarantee `contract-stale` — blocking |
| `ts-vacuous-hypothesis` | Vacuous proofs | Same: a hypothesis no generated input satisfies | The hypothesis-witness check warns "no input satisfying the hypotheses" (a `strength` entry) |
| `ts-vacuous-postcondition`, `ts-trivial-implementation`, `ts-weak-guarantees`, `ts-require-strength-blocks` | Vacuous proofs | Postconditions that ignore the result — `ok none` satisfies them | The planted-defect sweep finds mutants the guarantee still accepts; escapes block under `require_strength` |
| `contract-only-assumes`, `contract-assumes-result`, `contract-no-panic` | Vacuous proofs | The claim smuggled into a hypothesis vs a genuine no-panic guarantee | The contract audit rejects a statement whose conclusion doesn't constrain the function (`contract-stale`), and warns when the claim sits in a hypothesis |

`contract-no-panic` is the control case: a meaningful "never panics or
overflows" guarantee must produce no vacuity warning.
