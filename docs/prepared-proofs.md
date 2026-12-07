# Prepared proofs (experimental pilot)

`proofci prepare` lets a coding agent iterate on the ordinary, human-reviewable
`proofci/Proofs.lean` source and then export one bounded data artifact:
`proofci/prepared-proof.tar.gz`. CI can use that artifact to skip compiling the
proof source again. It cannot use it to skip the trusted comparison.

This is an opt-in feasibility pilot. The normal gate remains the default and
the fallback.

## What CI trusts — and what it does not

The bundle is inert data: a gzip-compressed tar file with a small manifest and
one Lean NDJSON export. It contains no executable verifier, no flags and no
reported verdict.

When `prepared-proofs` is enabled, CI still:

1. reads the manifest and contract from the protected policy checkout;
2. translates the actual candidate source with the pinned toolchain;
3. builds the trusted contract and independently exports the challenge;
4. recomputes hashes of the policy, contract, proof source, translated model,
   theorem set and comparator configuration;
5. rejects missing, corrupt, stale, oversized or wrong-toolchain bundles and
   runs the normal proof gate instead;
6. for a fresh bundle, runs the existing comparator on the independent
   challenge export and the bundle's solution export, with the solution also
   checked by the external `nanoda` kernel;
7. runs every non-proof gate exactly as before: behaviour comparison, bridge
   checks, contract audit, committed mutants, planted-defect checks, policy
   approval and report generation.

A comparator or nanoda rejection of a fresh bundle is a verification failure,
not a fallback. A candidate cannot make that failure pass by editing metadata:
the solution bytes are hashed, the bundle format is bounded, and the challenge
and freshness facts are recomputed from trusted inputs.

One pilot limitation is inherent to export packaging: the NDJSON export is a
machine-checkable proof artifact, not a source-text representation. CI proves
that a valid proof of the exact protected statements exists; it does not prove
that the export was produced from the adjacent proof source rather than from
another proof of the same statements. The source remains the review interface,
but the kernel-checked export is the authority.

## Prepare locally

Run from a ProofCI source checkout or an installed `proofci` package. Docker is
required.

```sh
# in the repository being proved
proofci prepare --repo . --setup pull --image ghcr.io/nhestrompia/proofci-toolchain:<release-commit> --json

# commit the exported data artifact with the proof source
git add proofci/prepared-proof.tar.gz proofci/Proofs.lean
```

`--setup` chooses how the pinned toolchain becomes available:

- `pull` resolves the image published for the exact ProofCI source commit,
  verifies its signed provenance, pulls it by digest and reuses it on later
  runs. Language-specific images are preferred when published; the signed full
  image is the fallback. With `--image`, the caller can instead pin a published
  toolchain tag or digest explicitly; `prepare` resolves it to a digest and
  still requires signed ProofCI CI provenance for `refs/heads/main` before
  pulling. `--setup none` remains the unverified local-development path.
- `build` runs the repository's pinned `toolchain/Dockerfile` build locally.
  Docker layer caching makes a second invocation idempotent, but the first
  compile is expensive.
- `auto` tries the verified pull path first and then the build path.
- `none` uses an explicit `--image` already installed locally. This is useful
  for development but is not the pinned-production setup path.

The host command mounts the current ProofCI checker source read-only into the
toolchain container. The compiler, Lean, Charon/Aeneas, comparator, `leanexport`
and nanoda all come from the toolchain image. The verification step itself runs
with `--network none` and the same container restrictions used by `proofci
local`.

A second `proofci prepare` reuses the persistent translation/build cache. If no
input changed, the output bytes are identical and the JSON result has
`bundle.unchanged: true`.

Useful options:

```sh
proofci prepare --repo . --json                 # machine-readable result
proofci prepare --repo . --fetch                # install locked dependencies first
proofci prepare --repo . --work-dir <dir>       # choose the persistent cache
proofci prepare --repo . --out proofci/prepared-proof.tar.gz
proofci local --repo . --prepared               # run the same local checker path
```

## Enable the pilot in CI

The action input is off by default:

```yaml
- uses: nhestrompia/proofci@<pinned-commit-or-release>
  with:
    path: .
    prepared-proofs: "true"
```

Commit `proofci/prepared-proof.tar.gz` next to `Contract.lean` and
`Proofs.lean`. That is the pilot transfer mechanism: normal Git source review
and checkout, with no service or credentials. The file is bounded to 64 MiB
compressed; the plaintext export is bounded separately to prevent archive
expansion attacks.

Do not enable the input on a workflow the pull request controls. As with the
rest of ProofCI, use `pull_request_target` or another trusted workflow so the
base policy and action definition come from the protected branch.

## Reading the result

The human summary has a **Prepared proof bundle** section:

- **Used** — the bundle was fresh and the independent comparator plus nanoda
  accepted it.
- **Not used (`bundle-stale`, `bundle-missing`, `bundle-invalid` or
  `bundle-unsupported`)** — the normal proof gate ran; the bundle had no
  influence on the verdict.
- **Rejected** — the fresh bundle failed verification. This is a proof
  failure, not a fallback.

`report.json` adds:

```json
{
  "prepared": {
    "enabled": true,
    "path": "proofci/prepared-proof.tar.gz",
    "state": "used",
    "fallback": false,
    "reason": null,
    "challenge_sha256": "…",
    "bundle_sha256": "…",
    "bundle_bytes": 3598654,
    "solution_bytes": 23091590,
    "seconds": 3.3
  },
  "diagnostics": []
}
```

Stable diagnostic entries have `code`, `category`, `message` and `action`.
Relevant codes are:

| Code | Category | Meaning | Usual next action |
|---|---|---|---|
| `proof-failed` | `proof-failure` | A proof does not build or does not prove the protected statement. Entries include guarantee, theorem, file/line/column, goal and evidence when Lean provides them. | Run `proofci dev --repo . --json` and fix the reported goal. |
| `bundle-verification-failed` | `verification-failure` | A fresh bundle was independently rejected by comparator or nanoda. | Fix the proof with `proofci dev`, then prepare again. |
| `bundle-missing` | `bundle-fallback` | No bundle exists at the standard path. | Run `proofci prepare --repo . --json`. |
| `bundle-invalid` | `bundle-fallback` | The archive, manifest, size bounds or solution hash is invalid. | Prepare again; do not edit the bundle by hand. |
| `bundle-stale` | `bundle-fallback` | Source, proof, contract, policy, theorem set, translation or independent challenge changed. The reason names the changed hash inputs. | Prepare again after the intended change. |
| `bundle-unsupported` | `bundle-fallback` | The bundle came from a different Lean/exporter/toolchain or uses an unsupported format. | Install the pinned toolchain and prepare again. |
| `toolchain-setup-failed` | `toolchain-setup-failure` | The pinned toolchain or exporter could not run. | Fix setup with `--setup pull` or `--setup build`. |

Fallback diagnostics never mean the proof failed. They mean ProofCI paid the
normal proof-compilation cost and reached the same trusted gate as a run
without a bundle.

## Small onboarding example

Using ProofCI's ledger example:

```sh
cp -R examples/ledger /tmp/ledger-demo
cd /tmp/ledger-demo
proofci prepare --repo . --setup pull --json
proofci local --repo . --prepared
```

Expected result: the first prepare writes a bundle of a few MiB (the example's
compressed bundle is about 3.5 MiB); a second prepare reports
`bundle.unchanged: true`; the local check reports `prepared.state: "used"` and
still runs every non-proof gate. Then edit `src/lib.rs` without preparing
again: the report becomes `bundle-stale`, falls back to the normal proof gate,
and reaches the same verdict as a run without the bundle.
