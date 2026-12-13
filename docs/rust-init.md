# Rust adoption with `proofci init`

This guide adds ProofCI to one Rust library crate. It uses
[`examples/rust-cap`](../examples/rust-cap): an inclusive fee-cap rule, an exact
contract and a proof, plus a planted off-by-one experiment the proof rejects.

`init` writes starting files. It does not verify them. It validates the Cargo
crate shape with the same staging rules the checker uses and checks the form of
the target paths you name. It does not parse Rust source, and it does not run
Charon or Aeneas. `proofci dev` and `proofci local` check target existence,
translation, and proofs with the real toolchain.

## What init accepts

Rust init accepts:

- one library crate (`src/lib.rs` or a standard `[lib] path`), including a
  workspace member named with `--crate`;
- targets passed explicitly with `--targets crate::function[,crate::other,...]`;
- target paths that start with the selected crate name.

It refuses binary-only crates, procedural-macro crates, custom `[lib]` names,
duplicate targets, target paths in another crate, escaping or symlinked crate
paths, existing output files, and ambiguous checkouts. When both Rust and
TypeScript are present at the repository root, pass `--crate` or `--package`
explicitly. Outside a single-crate repository root, pass `--crate` explicitly.

Because init does not parse Rust source, it cannot tell yet whether an existing
item is a free function, a method, or a typo. That distinction is safe to defer:
the generated contract proves nothing, and `proofci dev` fails until the target
translates and the proof checks.

## 1. Preview the files

Use a crate like [`tests/fixtures/rust-init`](../tests/fixtures/rust-init):

```toml
[package]
name = "cap-rules"
version = "0.1.0"
edition = "2021"
```

```rust
/// Admits fees up to and including the cap.
pub fn fee_within_cap(fee: u64, cap: u64) -> bool {
    fee <= cap
}
```

Run:

```sh
proofci init --repo . --crate . --targets cap_rules::fee_within_cap --preview --json
```

Nothing is written. The JSON names the files that would be written and includes
their exact contents in `file_contents`. Its discovery object reports
`target_resolution: "path-form-only"` and `translation: "not-run"`.

## 2. Write the scaffold

```sh
proofci init --repo . --crate . --targets cap_rules::fee_within_cap --json
```

At a single-crate repository root, `--crate .` may be omitted. The command writes:

- `proofci.yaml`, the manifest;
- `proofci/Contract.lean`, one placeholder per target;
- `proofci/Proofs.lean`, imports and room for the proofs;
- `.github/workflows/proofci.yml`, the CI workflow.

It never overwrites an existing file. A rerun exits 2 before analysis and leaves
the first scaffold byte-for-byte intact.

The generated contract theorem is honest scaffolding:

```lean
theorem fee_within_cap_spec : False := by sorry
```

That placeholder proves nothing. `False` mentions no function, and ProofCI
rejects the `sorry`. Replace the whole theorem before the adoption means
anything.

## 3. Replace the placeholder with the fee-cap rule

A cap-only statement such as "fees may not exceed the cap" is weak on its own.
It says nothing about whether valid fees are admitted. The example states both
sides of the inclusive boundary exactly:

```lean
import CapRules
open Aeneas Aeneas.Std Result cap_rules

/-- The cap is inclusive: exactly at or below it is admitted, and above it is rejected. -/
theorem fee_within_cap_spec (fee cap : Std.U64) :
    fee_within_cap fee cap ⦃ r =>
      (fee.val ≤ cap.val → r = true) ∧
      (cap.val < fee.val → r = false) ⦄ := by sorry
```

`fee_within_cap fee cap ⦃ r => P r ⦄` means the call does not panic or overflow
and its result satisfies `P`. The `/-- ... -/` sentence is the claim a reviewer
sees in the report.

Prove the theorem, restated exactly, in `proofci/Proofs.lean`:

```lean
import CapRules
open Aeneas Aeneas.Std Result cap_rules

theorem fee_within_cap_spec (fee cap : Std.U64) :
    fee_within_cap fee cap ⦃ r =>
      (fee.val ≤ cap.val → r = true) ∧
      (cap.val < fee.val → r = false) ⦄ := by
  unfold fee_within_cap
  step*
```

These files are exactly [`examples/rust-cap`](../examples/rust-cap). For harder
statements and proof patterns, continue with [the Rust walkthrough](getting-started.md)
and [writing proofs](writing-proofs.md).

## 4. Iterate, then run the real check

Use the fast loop while writing the proof:

```sh
proofci dev --repo . --json
```

Before opening the pull request, run the real check:

```sh
proofci local --repo . --json
```

The clean `examples/rust-cap` crate verifies with the pinned toolchain. The
report is `passed: true`, and `fee-within-cap/spec` is `verified`.

## 5. Show that a defect blocks

Change the inclusive boundary to an exclusive one:

```diff
-    fee <= cap
+    fee < cap
```

Run the real check again with the clean crate as the trusted base and the edited
crate as the candidate. The run exits 1, the report is `passed: false`, and
`fee-within-cap/spec` is `unproven`. Lean's remaining goal exposes the defect:

```lean
⊢ (↑fee ≤ ↑cap → decide (fee < cap) = true) ∧
  (↑cap < ↑fee → decide (fee < cap) = false)
```

The first conjunct is false when `fee = cap`: the contract requires acceptance,
while the mutated implementation rejects. Restore the source after the experiment.

## Limits

`init` does not prove anything, infer good targets, parse Rust items, or establish
that Aeneas accepts a target. Those limits are deliberate. The first Rust
adoption stays explicit and reviewable, and the meaningful guarantee is the exact
statement written after scaffolding.
