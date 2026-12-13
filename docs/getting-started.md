# Getting started

This walks through adding ProofCI to a Rust repository, from nothing to a
required check that blocks a pull request breaking a proved guarantee. You
need Docker locally. The example is a crate `bank` with a function
`bank::withdraw`. For TypeScript repositories, see [Getting started with
TypeScript](getting-started-typescript.md).

## 1. Pick a function and a guarantee

Good first guarantees are about pure logic:

- arithmetic that must not overflow or panic
- a result that stays within bounds
- a state change that conserves a total
- a rejection that must happen

Pick a function whose behaviour you can state precisely in one sentence:

> `withdraw(balance, amount)` never panics, and returns `None` exactly when `amount > balance`.

ProofCI translates only what that function calls. The rest of the crate can
use async, I/O, FFI or `unsafe`. The function itself must stay within what
Aeneas translates: integers, structs, enums, `Option`/`Result`, `?`, loops,
`Vec`, references, closures.

For one supported library crate, `proofci init --repo . --targets
crate::function` can scaffold the manifest, placeholder contract, proof file
and workflow safely; `--preview` shows the plan first. Outside a single-crate
repository root, pass `--crate <subdir>`. Init checks the crate shape and target
path form, not Rust source or translation. The scaffold never counts as a proof:
replace its `False` placeholder before the adoption means anything. A complete
small example, including a boundary defect the proof rejects, is in
[Rust adoption with init](rust-init.md). The rest of this guide shows the same
files by hand.

## 2. Declare it in `proofci.yaml`

At the repository root:

```yaml
version: 1
crate: .              # directory of the Cargo package (a workspace member is fine)
lean: proofci         # where Contract.lean and Proofs.lean live

targets:
  - id: withdraw
    function: bank::withdraw          # crate name (with _ for -) :: path
    guarantees:
      - id: rejects-overdraft
        theorem: withdraw_rejects_overdraft
      - id: exact
        theorem: withdraw_exact

# Optional: who may approve a pull request that changes this file or the contract.
policy:
  approvers: [your-github-login]
```

## 3. See the Lean translation

If the crate has crates.io dependencies, download them once (this step needs
network; everything else runs offline):

```sh
IMAGE=ghcr.io/nhestrompia/proofci-toolchain:v0.3.2
OPTS="--security-opt seccomp=unconfined --security-opt apparmor=unconfined --security-opt systempaths=unconfined"
docker run --rm $OPTS -v "$PWD:/repo:ro" -v "$PWD/.proofci-vendor:/vendor" \
  $IMAGE fetch --base /repo --head /repo --out /vendor
```

Add `.proofci-vendor/` to `.gitignore`.

Create `proofci/Contract.lean` with only an import for now:

```lean
import Bank            -- the crate name in UpperCamelCase
```

Then run `dev`. It translates the crate and keeps the result in a Docker
volume:

```sh
docker run --rm --network none $OPTS -v "$PWD:/repo:ro" -v "$PWD/.proofci-vendor:/vendor:ro" \
  -v proofci-dev:/tmp/proofci-dev $IMAGE dev --repo /repo --vendor /vendor
```

To read the generated Lean, run
`docker run --rm -v proofci-dev:/w alpine cat /w/lean/Bank.lean`. Each Rust
function becomes a Lean `def` returning `Result`. A panic or an overflow is a
failed `Result`.

## 4. Write the contract

`proofci/Contract.lean` states each guarantee. Every statement ends in
`sorry`, because the proofs live elsewhere.

```lean
import Bank
open Aeneas Aeneas.Std Result bank

/-- Withdrawing more than the balance is rejected. -/
theorem withdraw_rejects_overdraft (balance amount : Std.U64) (h : balance.val < amount.val) :
    withdraw balance amount = ok none := by sorry

/-- Otherwise the new balance is exactly the difference (and nothing panics). -/
theorem withdraw_exact (balance amount : Std.U64) (h : amount.val ≤ balance.val) :
    withdraw balance amount ⦃ r => ∃ b, r = some b ∧ b.val = balance.val - amount.val ⦄ := by sorry
```

`f x ⦃ r => P r ⦄` means "the call succeeds (no panic, no overflow) and its
result satisfies `P`". `f x ⦃ _ => True ⦄` on its own is the guarantee
"never panics or overflows".

The `/-- ... -/` line above each theorem is the claim the report shows to the
person reading the result — write it for them, in plain words. A policy change
that adds a guarantee without one, or removes an existing one, is reported
`contract-stale` even after approval. An old contract whose theorems have no
doc comments keeps working, but the report says where the claim is missing.

The contract is the part people must review: ProofCI checks that proofs match
it exactly, not that it says the right thing. It does flag statements that
cannot constrain the code:

- the function appears only in a hypothesis
- a hypothesis assumes the result
- the conclusion is trivially true
- the theorem has no `/--` doc comment, so the report cannot say what it claims

## 5. Write the proofs

`proofci/Proofs.lean` restates each theorem exactly and proves it. Run `dev`
after each edit; it prints Lean's errors and unsolved goals in a few seconds:

```lean
import Bank
import ProofciSpecs     -- extra step lemmas shipped with ProofCI (optional)
open Aeneas Aeneas.Std Result bank

theorem withdraw_rejects_overdraft (balance amount : Std.U64) (h : balance.val < amount.val) :
    withdraw balance amount = ok none := by
  unfold withdraw
  rw [if_pos (by scalar_tac)]   -- `amount > balance` holds, so take the first branch

theorem withdraw_exact (balance amount : Std.U64) (h : amount.val ≤ balance.val) :
    withdraw balance amount ⦃ r => ∃ b, r = some b ∧ b.val = balance.val - amount.val ⦄ := by
  unfold withdraw
  step*
```

Coding agents are good at this loop: give them the contract, the generated
Lean, [writing proofs](writing-proofs.md) and the `dev` command.

When the proofs build, run the final check (`--judge`) or the exact CI
command:

```sh
docker run --rm --network none $OPTS -v "$PWD:/base:ro" -v "$PWD:/head:ro" \
  -v "$PWD/.proofci-vendor:/vendor:ro" $IMAGE check --base /base --head /head --vendor /vendor
```

## 6. Add the workflow and make it required

`.github/workflows/proofci.yml`, committed to the default branch:

```yaml
name: ProofCI
on:
  pull_request_target:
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
      - uses: nhestrompia/proofci@v0.3.2
        with:
          path: .
```

Then, in the repository settings, add `ProofCI / proofci` as a required status
check in branch protection (or a ruleset). Without that, a failing check is
only advice.

### Optional pull request comment

The default is read-only. The action can update one marked comment on pull
requests instead of making reviewers open the artifact. Opt in only when
wanted, and grant write access only to this job:

```yaml
jobs:
  proofci:
    permissions:
      contents: read
      pull-requests: write
    steps:
      - uses: nhestrompia/proofci@v0.3.2
        with:
          comment: true
```

The comment is skipped on `merge_group` and push runs. It is generated after
the check from the report file only; the GitHub token is not passed to the
check container or checkout step. Report text is treated as untrusted and
mentions, HTML, markdown control characters, and oversized content are
neutralized.

Use `pull_request_target`, not `pull_request`. Under `pull_request` a pull
request can edit the workflow that judges it. ProofCI warns if you get this
wrong.

### Repeated checks in one job

One job normally needs one ProofCI invocation. If it invokes the action more
than once, leave `artifact-name` empty: the default artifact name includes a
unique suffix for that invocation. If you set `artifact-name`, give every
invocation a different value. The `report` output points to the selected JSON file. Each invocation writes a fresh report directory;
a later failing invocation neither reads nor uploads an earlier invocation's
report.

## First adoption

The pull request that adds `proofci.yaml` runs the check too. When the base
branch has no `proofci.yaml` at all, the run is a **first adoption**: the new
manifest and contract are used and every target and guarantee counts as new —
each theorem needs its `/--` doc comment and all verified guarantees are swept
for planted defects. The verdict stays blocked until a maintainer other than the pull request's
author approves the commit and the job is re-run; approval accepts the whole
contract. The manifest's own `policy.approvers` list is not trusted yet — it
takes effect once it is merged.

The check stays fail-closed the same way as everywhere else: only a base with
no manifest file at all counts as a first adoption. Deleting or renaming
`proofci.yaml` in a repository that already has one is reported as a policy
change, and a manifest that is a symlink or otherwise unreadable is an error,
not an adoption.

## 7. What a pull request then sees

| Change | Result |
|---|---|
| Code still satisfies the guarantees and the proofs still check | ✅ passed |
| Proofs need updating after a refactor | ❌ `unproven`, with Lean's error; update `Proofs.lean` in the same PR |
| Code breaks a guarantee | ❌ `unproven`; no proof can exist |
| Signature changed so the contract no longer type-checks | ⚠️ `contract-stale`; a maintainer updates the contract (a policy change) |
| A hypothesis can never hold (`a ≠ a`, a closed condition that decides to false) | ⚠️ `contract-stale`; the guarantee is vacuous — it would prove for any code |
| Code reaches something ProofCI cannot translate | ⛔ `unsupported`, with the source line |
| Guarantee removed or contract weakened | blocked until an approver approves that exact commit |

A proved guarantee can still be weak: its entry under "What each guarantee says"
gets a **strength:** line when no input satisfying its hypotheses is found among
the generated ones (the guarantee's conclusion was never exercised), when no defect could be planted in its function at
all, or when it still verifies against small defects planted in the translated
code (it doesn't constrain the function; the line names the TypeScript location and what the wrong implementation does).
An escape is also named in the verdict, and `require_strength: true` in
`proofci.yaml` makes it block — see [TypeScript](typescript.md). The
hypothesis check is cheap and runs on every TypeScript verification;
the planted-defect check runs only on guarantees whose statement is new or
changed in the pull request (set `PROOFCI_MUTATION_FULL=1` to sweep every
verified guarantee).

A guarantee that only applies the target to literal arguments — `f (js!"x")`,
not `f x` — is labelled **scope: example** in the report; it pins down one
input, not the general case. `require_general: true` in `proofci.yaml` makes
it block — see [TypeScript](typescript.md). The report also warns next to a
function when nothing in the repository imports it (a proved copy of shipped
code) or when the target isn't exported and Node generated no inputs.

See [the demo repository](https://github.com/nhestrompia/proofci-demo/pulls)
for live examples.
