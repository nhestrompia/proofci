# Upgrading the pinned Lean toolchain

`toolchain/Dockerfile` pins Lean (`LEAN_VERSION` + per-architecture SHA256),
Aeneas (`AENEAS_RELEASE`), Charon (`CHARON_COMMIT`) and the Rust toolchain.
`nanoda_bin` ships inside the Lean release, so it bumps with `LEAN_VERSION`.
These pins are the trusted base of every check: bumping them needs a
deliberate review, not a routine dependency update.

## The rule

Before merging a pin bump:

1. **Review the soundness record since the current pin.** Check:
   - The Lean release notes for every version between the old and new pin.
   - [formalverification.fail](https://formalverification.fail) and the Lean
     issue tracker for kernel soundness bugs. Bugs recorded since the 4.35.0
     pin, each with its primary source:
     - leanprover/lean4[#16730](https://github.com/leanprover/lean4/issues/16730)
       (2026-11-24): the compiled-module `leanchecker` accepted two modules
       together proving `False` with no axioms — replay never compared the
       stored `numParams`/`numIndices` of other mutual-block members. The
       maintainers removed the compiled-module checking mode; the export-based
       path `lake comparator` uses was not affected.
     - [Postmortem for kernel bug #14576](https://leodemoura.github.io/blog/2026-8-1-postmortem-for-kernel-soundness-bug-14576/)
       (2026-08-01): the kernel accepted an invalid disproof of Collatz that
       reduced to `False`; an older nanoda accepted it too, for a different
       reason.
     - [Trail of Bits](https://blog.trailofbits.com/2026/09/09/a-proof-of-fermats-last-theorem-that-fits-the-margin/)
       (2026-09-09): a `String.Slice` contradiction between the logical
       definition and compiled code yielded an invalid proof of Fermat's Last
       Theorem via `native_decide`, which adds an axiom trusting the
       compiler's answer.
   - The nanoda repository for kernel fixes since the pin — nanoda has
     accepted axiom-free proofs of `False`
     ([ammkrn/nanoda_lib#60](https://github.com/ammkrn/nanoda_lib/issues/60):
     an unchecked `nfields` on a nested inductive's recursor rule, fixed
     2026-10-27), and `lake comparator` trusts it as the second kernel
     (`external_kernels` in `proofci/lean.py`).
   - Aeneas/Charon changelogs for translation-semantics changes; the Charon
     pin must stay at the commit Aeneas pins, and Aeneas's
     `backends/lean/lake-manifest.json` pins must keep building.
   - Any advisory affecting the sandbox (`lake comparator`, bubblewrap).

2. **Write the review into the PR.** The PR body must list: the advisories
   and changelog entries read, which of them change what ProofCI trusts
   (kernel, nanoda, exported-proof checking, translator, Aeneas model), and
   the residual risk accepted. "Read the release notes, nothing relevant" is
   a valid review; a missing review is not.

3. **Rerun the full failure catalog on both architectures.** The whole
   scenario suite — including every `fvfail-*` case in
   `tests/test_scenarios.py` (see [the failure catalog](failure-catalog.md)) —
   must pass on amd64 **and** arm64:

   ```sh
   docker run --rm --network none --cap-drop ALL --security-opt no-new-privileges \
     --read-only --tmpfs /tmp:exec,mode=1777 \
     --security-opt seccomp=action/seccomp.json \
     --security-opt apparmor=unconfined --security-opt systempaths=unconfined \
     -v "$PWD:/src:ro" -v /tmp/scen:/scenarios -w /src \
     -e PYTHONPATH=/src -e PYTHONDONTWRITEBYTECODE=1 \
     --entrypoint python3 proofci-toolchain:dev \
     -m tests.run_scenarios --jobs 4 --output /scenarios
   ```

   The `toolchain (amd64)` / `toolchain (arm64)` CI jobs run this; both must
   be green before merge. A case that stopped blocking is a regression in the
   trusted base — it is reported, never "fixed" by weakening the scenario.

4. **Bump every pin together.** Lean, nanoda (via the Lean tarball),
   Aeneas and Charon move as one reviewed unit, with the matching SHA256 /
   release checksums updated in `toolchain/Dockerfile`. Do not bump Lean
   without confirming the pinned Aeneas release builds against it.
