# Prepared proofs (experimental advisory pilot)

`proofci prepare` lets a coding agent iterate on the ordinary, human-reviewable
`proofci/Proofs.lean` source and then export one bounded data artifact:
`proofci/prepared-proof.tar.gz`. CI can independently evaluate that artifact as
experimental advisory evidence.

**The artifact does not replace the proof-source gate.** An NDJSON export is a
kernel-checkable proof artifact, not source text. A matching `proofs_sha256`
says only which source bytes were present when the bundle claims to have been
prepared; it does not prove that those bytes produced the export. One valid
export can even be paired with an adjacent `Proofs.lean` that does not build.
For that reason the production verdict is always the authoritative full gate:
CI translates the candidate, builds the protected contract, compiles the
adjacent proof source, and judges those proofs exactly as it does without a
bundle. Use the pilot for diagnostics and experimentation, not as a production
speedup guarantee.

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
5. classifies missing, corrupt, stale, oversized or wrong-toolchain bundles;
6. for a fresh bundle, runs the existing comparator on the independent
   challenge export and the bundle's solution export, with the solution also
   checked by the external `nanoda` kernel;
7. **always compiles and judges the adjacent proof source through the normal
   authoritative proof gate**;
8. runs every non-proof gate exactly as before: behaviour comparison, bridge
   checks, contract audit, committed mutants, planted-defect checks, policy
   approval and report generation.

An accepted bundle means precisely this: a valid proof of the exact protected
statements exists in the submitted export. It does **not** mean the adjacent
`Proofs.lean` elaborates or was the source of that export. A rejected bundle is
also advisory: it cannot make a good proof source fail. Conversely, an accepted
bundle cannot make a broken proof source pass. Semantic proof failures reported
in the verdict come from the authoritative source gate. Checker timeouts,
missing checker binaries, input-immutability violations and other operational
failures are reported as checker infrastructure, not as semantic proof
failures.

## Prepare locally

Docker is required. Run from a ProofCI source checkout or an installed
`proofci` package, but the available setup modes differ:

| Installation | Verified pull | Local build |
|---|---|---|
| ProofCI source checkout | `--setup pull` resolves the image published for the exact checkout commit when one exists and verifies signed provenance before pulling by digest. | `--setup build` builds the checkout's pinned `toolchain/Dockerfile`. `auto` tries verified pull first, then this build. |
| Installed `proofci` package | Pass `--setup pull --image <published-tag-or-digest>` explicitly. The package has no Git commit or Dockerfile from which `auto` can derive a release image. | Not available in the package. Use a source checkout for `--setup build`. |

With `--image`, `pull` resolves the reference to a digest and requires signed
ProofCI CI provenance for `refs/heads/main` before pulling. `auto` never falls
back to an arbitrary local `proofci-toolchain:dev`. `--setup none` is the only
unverified mode and is intended for local development with an explicitly
selected already-installed image.

```sh
# in the repository being proved; use a real published release commit or digest
proofci prepare --repo . --setup pull \
  --image ghcr.io/nhestrompia/proofci-toolchain:<release-commit> --json

# commit the exported data artifact with the proof source
git add proofci/prepared-proof.tar.gz proofci/Proofs.lean
```

## Host filesystem boundary

The host command does not chmod caller work or dependency directories and does
not empty a `--vendor` directory. Each invocation creates its own tool-owned
staging directory, mounts the candidate read-only at `/repo`, mounts any
pre-existing dependency cache read-only, and gives the container write access
only to the invocation's work and artifact staging directories. `--fetch`
seeds that staging area with a copy of the selected dependency cache, then
installs into the copy instead of modifying the selected cache. Host-side ProofCI validates the staged artifact digest and
then atomically installs exactly the requested output file in the repository.
Temporary staging is removed at the end of the invocation; concurrent
invocations use independent staging directories.

Because invocation staging is temporary, a repeated `proofci prepare` may repeat
translation and proof compilation. If no input changed, the output bytes are
still deterministic and the JSON result reports `bundle.unchanged: true`
without rewriting the existing artifact.

Useful options:

```sh
proofci prepare --repo . --json                 # machine-readable result
proofci prepare --repo . --fetch                # staged locked dependency install first
proofci prepare --repo . --work-dir <dir>       # parent for per-invocation staging
proofci prepare --repo . --vendor <dir>         # read an existing dependency cache
proofci prepare --repo . --out proofci/prepared-proof.tar.gz
proofci local --repo . --prepared               # evaluate the bundle and run the full gate
```

## Enable the advisory pilot in CI

The action input is off by default:

```yaml
- uses: nhestrompia/proofci@<pinned-commit-or-release>
  with:
    path: .
    prepared-proofs: "true"
```

Commit `proofci/prepared-proof.tar.gz` next to `Contract.lean` and
`Proofs.lean`. The file is bounded to 64 MiB compressed; the plaintext export
is bounded separately to prevent archive expansion attacks.

Do not enable the input on a workflow the pull request controls. As with the
rest of ProofCI, use `pull_request_target` or another trusted workflow so the
base policy and action definition come from the protected branch.

## Reading the result

The human summary has a **Prepared proof bundle (experimental advisory)**
section:

- **Accepted** — the bundle was fresh and comparator plus nanoda accepted the
  export artifact. This is evidence about the artifact, not proof that the
  adjacent source produced it; the full source gate still decided the verdict.
- **Rejected** — the fresh artifact was rejected. This is advisory evidence,
  not itself the verdict; the full source gate still decided the verdict.
- **Checker infrastructure error** — the advisory checker could not run. This
  is operational, never a semantic proof failure.
- **Not evaluated (`bundle-stale`, `bundle-missing`, `bundle-invalid` or
  `bundle-unsupported`)** — the artifact could not apply to this run; the full
  source gate still decided the verdict.

`report.json` adds a `prepared` object such as:

```json
{
  "prepared": {
    "enabled": true,
    "experimental": true,
    "advisory": true,
    "authoritative": false,
    "authoritative_gate": "full-proof-source-check",
    "source_parity": "not-established",
    "path": "proofci/prepared-proof.tar.gz",
    "state": "accepted",
    "artifact_verdict": "accepted",
    "reason": null,
    "challenge_sha256": "…",
    "bundle_sha256": "…",
    "bundle_bytes": 3598654,
    "solution_bytes": 23091590,
    "seconds": 3.3
  }
}
```

Stable diagnostic entries have `code`, `category`, `message` and `action`.
Relevant codes are:

| Code | Category | Meaning | Usual next action |
|---|---|---|---|
| `proof-failed` | `proof-failure` | The authoritative proof-source gate found a proof that does not build or does not prove the protected statement. Entries include guarantee, theorem, file/line/column, goal and evidence when Lean provides them. | Run `proofci dev --repo . --json` and fix the reported goal. |
| `bundle-verification-failed` | `verification-advisory` | A fresh prepared export was independently rejected by comparator or nanoda. This is artifact evidence only, not the verdict. | Compare with the authoritative gate; repair the proof or regenerate the bundle. |
| `prepared-checker-error` | `checker-infrastructure` | The advisory comparator/checker could not run because of infrastructure. | Report or fix the checker infrastructure problem; use the normal gate verdict. |
| `bundle-missing` | `bundle-fallback` | No bundle exists at the standard path. | Run `proofci prepare --repo . --json`. |
| `bundle-invalid` | `bundle-fallback` | The archive, manifest, size bounds or solution hash is invalid. | Prepare again; do not edit the bundle by hand. |
| `bundle-stale` | `bundle-fallback` | Source, proof, contract, policy, theorem set, translation or independent challenge changed. The reason names the changed hash inputs. | Prepare again after the intended change. |
| `bundle-unsupported` | `bundle-fallback` | The bundle came from a different Lean/exporter/toolchain or uses an unsupported format. | Install the pinned toolchain and prepare again. |
| `toolchain-setup-failed` | `toolchain-setup-failure` | The pinned toolchain or exporter could not run. | Fix setup with `--setup pull` or `--setup build`. |

Fallback and advisory diagnostics never mean the proof failed. `proof-failed`
is reserved for the authoritative semantic proof gate.

## Small onboarding example

Using ProofCI's ledger example:

```sh
cp -R examples/ledger /tmp/ledger-demo
cd /tmp/ledger-demo
proofci prepare --repo . --setup pull --image <published-image> --json
proofci local --repo . --prepared
```

Expected result: the first prepare writes a bundle of a few MiB; a second
prepare reports `bundle.unchanged: true`; the local check reports
`prepared.state: "accepted"` with `prepared.authoritative: false`, while the
guarantee verdict still comes from compiling and judging the adjacent proof
source. Then edit `src/lib.rs` without preparing again: the report becomes
`bundle-stale` and reaches exactly the same authoritative verdict as a run
without the bundle.
