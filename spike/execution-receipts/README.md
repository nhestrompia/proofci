# ProofCI execution-receipt feasibility spike

Experimental, non-production evidence for the real TypeScript pricing defect from
`proofci-demo` run `47890249449`. This directory is isolated under `spike/`; it
does not change ProofCI's verifier and is not a production gate design.

## Result

A real RISC Zero **non-dev-mode composite receipt** was generated and verified
for a deliberately narrow slice of the actual benchmark: exact replay of the two
first base-vs-candidate behavioral counterexample inputs, using the exact
fixture source trees, exact original report bytes, exact input corpus payloads,
and exact commits/path/toolchain image identity.

This is **not complete behavior verification** and **not gate success**. The
journal hard-codes `complete_behavior_verification: false` and
`gate_success: false`; the semantic verifier rejects any receipt that does not
do so. The clean receipt verdict is `pass-exact-evidence-prefix-not-complete`,
never `pass-full-behavior`. The failing receipt has verification outcome
`valid-failing-exact-evidence` while `application_passed_within_exact_scope` is
false, so a valid failing receipt cannot be confused with a passing application.

The budget comparison is negative. These are different budgets and must not be
collapsed:

- the original complete clean ProofCI report spent **27.5 s** in the verifier
  and the complete failing report spent **65.5 s**;
- local proof generation for only this exact-evidence replay took **45.46 s**
  clean and **94.61 s** failing on an Apple M5/32 GiB machine, before attempting
  TypeScript translation, general Node semantics, Lean/kernel/nanoda checking,
  sandboxing, package/image verification, or corpus generation in-guest;
- cryptographic verification of a fixed receipt is fast locally (**0.011–0.012
  s** typed `Receipt::verify_with_context`) and on cold hosted runners
  (**0.015–0.023 s**), but cold installation/build of the trusted verifier
  dominates ordinary hosted verification wall time.

No whole-CI savings claim is made. The hosted receipt measurement covers only
verification of two fixed exact-scope receipts. It does not cover hosted
proving or the complete ProofCI Action. The independent full-Action baseline is
preserved in `proofci-demo` at `.github/workflows/preinstalled-floor.yml` and
the original run `47890249449`; the duplicate baseline run triggered by the
measurement-only branch push was canceled because that baseline already existed.

## Exact benchmark evidence

- GitHub Actions run: `47890249449` (proofci-demo)
- base: `16887987c2becb9feac05025b982c7edf8230afb`
- head: `2ebaa3a4958822d829bc0ee096b4cc4a66f4b342`
- ProofCI action: `nhestrompia/proofci@c6820b0ea57ae553edd53a35c52b1ee18211a905`
- toolchain image: `ghcr.io/nhestrompia/proofci-toolchain@sha256:a9244188c54bcf9244c52e52c6ca6316f88e602d68a29a80e66fd79959d1bc77`
- defect: `benchmarks/ts-real-failing/src/constants.ts` changes
  `AUCTION_TICK_DIVISOR` from `100n` to `99n`

The full report corpus has 203 inputs per function. The exact ProofCI generator
is reproduced in `tools/gen_corpus.mjs`; it reproduces the report counts and
first evidence exactly:

- `deriveAuctionPricing`: 53 differences, first input `990n`
- `deriveAuctionTickSpacing`: 60 differences, first input `26166669n`

The completed receipts execute only those two first inputs. The executed corpus
payloads are pinned in `verifier-config.json` by SHA-256 and exact bigint values:
pricing `990n`; tick spacing `26166669n`.

## Guest toolchain and kernel provenance

The measured guest uses RISC Zero `risc0-zkvm` 3.1.0, `cargo-risczero` 3.1.0,
`r0vm` 3.1.0, and the rustup `risc0` toolchain (`rustc 1.97.0-dev (c980f4866
2026-06-30)`). `guest/Cargo.lock` pins the exact crate graph. The build uses
`cargo +risc0 build --release --locked --target riscv32im-risc0-zkvm-elf`.

The RISC Zero kernel ELF is not checked in. It comes from the locked
`risc0-zkos-v1compat` 2.2.3 crates.io archive:

- crate archive SHA-256: `b8b0b598ba7946354b10ca5c56e382de801e6c7fce9fccad0396ec436bc5072b`
- archive member: `risc0-zkos-v1compat-2.2.3/elfs/v1compat.elf`
- kernel SHA-256: `7ffd942e4e8babd771094f549ad080cfea8ecb2c05c986e275c011f41979d921`
- kernel size: 32,392 bytes

`tools/package_guest.py` reads the locked crate archive from the Cargo registry
cache. It does not download a separate copy. The packager validates the archive,
extracts the kernel member in memory, validates the kernel digest, size, and
32-bit RISC-V ELF header, and writes the R0BF package.
`tools/verify_guest_build.py` then checks the packaged user and kernel bytes,
recomputes the guest image ID with `r0vm`, and requires that ID to match both
`verifier-config.json` and `results/image-id.txt`. A missing tool, missing
crate, bad digest, malformed package, or image-ID mismatch exits nonzero. A
mismatch is a failed reproduction. Do not edit trusted image IDs or digests to
force a match.

`evidence/risc0-zkos-v1compat.provenance.json` records the same crate and kernel
provenance. `results/guest-rebuild-provenance.json` records the successful
rebuild checks, and `results/guest-provenance-controls.json` records the tamper
controls.

## Guest and verifier correctness boundary

The guest (`guest/src/main.rs`):

1. reads the exact base and candidate fixture files;
2. computes canonical source manifest SHA-256 digests in-guest;
3. reads exact binary input corpus payloads and computes their SHA-256 digests
   in-guest;
4. reads the original report bytes and computes their SHA-256 digest in-guest;
5. extracts the exact divisor declaration line from the pinned fixture;
6. replays the two exact evidence inputs with the small pricing arithmetic
   model;
7. cross-checks the report-derived first evidence, report context, guarantee
   statuses, counts, tested corpus size, commits, path, and toolchain image;
8. commits all of those identity and scope fields to the journal.

The handwritten arithmetic model is valid only for the exact pinned fixture
files. It is not a general TypeScript or JavaScript enforcement mechanism.
Source matching by loose substring shape is intentionally gone; the semantic
verifier compares exact manifest and file digests instead.

The host verifier (`tools/verify_receipt.py` plus `verifier/src/main.rs`):

- decodes bytes with the official typed `risc0_zkvm::Receipt` API using the
  same `bincode::deserialize` format as `cargo risczero verify`;
- rejects `InnerReceipt::Fake` before verification and uses
  `VerifierContext::default().with_dev_mode(false)`;
- verifies with `Receipt::verify_with_context` against the guest image ID in
  the checked-in trusted `verifier-config.json`, not an image ID supplied as a
  verification-time input;
- requires the configured composite receipt kind;
- inspects only the authenticated `receipt.journal.bytes` exposed by the typed
  `Receipt`; the old heuristic byte-scanning extractor is removed;
- independently distills the pinned original report, recomputes current source,
  report, input JSON/frame, corpus, commit, path, image, and case identities,
  and compares them with both the trusted configuration and the authenticated
  journal for clean and failing cases.

A zero exit from `verify_receipt.py` means only that the fixed receipt and
exact-scope evidence binding are valid. It never means complete verification,
production gate success, or a passing application; the JSON output exposes those
fields separately.

## Outside the guest / unconstrained or host-checked data

These parts of real ProofCI remain outside the guest:

- TypeScript compilation and translation to Lean
- general Node.js module loading and JavaScript runtime semantics
- deterministic corpus generation for all 203 cases
- report distillation from JSON into the small evidence input
- Lean, Lake, kernel, nanoda and proof-script checking
- bridge proof generation/checking
- package installation, sandboxing, Docker image provenance and process isolation

The original report bytes are hashed in-guest, but their distillation into the
small structured evidence input is host-side and must be trusted or separately
reproduced. Guarantee statuses are report evidence, not independently proved in
the guest. The fixture has no dependency lockfile, so dependency binding is
limited to the exact fixture tree digests.

## Local measurements

Local machine: MacBook Pro, Apple M5, 32 GiB RAM, macOS; `risc0-r0vm 3.1.0`,
`cargo-risczero 3.1.0`, RISC Zero Rust toolchain `risc0`. `RAYON_NUM_THREADS=8`.
Receipts were generated sequentially after the guest change.

| experiment | wall | CPU user | peak memory | receipt | typed cryptographic verify |
|---|---:|---:|---:|---:|---:|
| exact clean evidence replay | 45.46 s | 326.15 s | 4.66 GiB peak footprint | 273,628 bytes | 0.012233 s |
| exact failing evidence replay | 94.61 s | 686.27 s | 9.23 GiB peak footprint | 286,916 bytes | 0.011461 s |

Exact `time -l` output is in `results/*-exact-prove.time`; typed verifier output
and semantic checks are in `results/*-exact-verification.json`. The failing
input carries the larger failing report and behavior evidence, so its proof is
larger and more expensive than the clean input.

## Hosted cold verification measurement

Measured on `nhestrompia/proofci-demo` branch
`bench/v032-preinstalled-floor-20261207` at commit
`07fb90c90d6d3e3d7a86b95cf94d5d85fe89ab0f`, run
`47963733216`: <https://github.com/nhestrompia/proofci-demo/actions/runs/47963733216>.

Each matrix job used a separate fresh GitHub-hosted standard Linux x64 runner
(`ubuntu-24.04`). There were three clean and three failing samples. No hosted
proving was run. Each job measured checkout separately from queue, installed an
isolated pinned Rust toolchain through a SHA-256-checked rustup installer,
downloaded crates and built the typed verifier without relying on warm Cargo or
RISC Zero tooling, bound the checked-out benchmark inputs, cryptographically
verified the fixed receipt, validated semantics, and uploaded the result.
Queue is not included in verification wall.

Median (range) across three samples per case:

| case | queue | checkout | verifier install/download + build | binding inputs | crypto verify | artifact upload | job wall excluding queue |
|---|---:|---:|---:|---:|---:|---:|---:|
| clean | 2 s (2–3 s) | 4 s (1–5 s) | 31.56 s (29.94–35.46 s) | 0.004 s | 0.015 s (0.015–0.017 s) | 1 s (1–2 s) | 41 s (39–45 s) |
| failing | 2 s (2–43 s) | 1 s (1 s) | 39.03 s (35.43–41.02 s) | 0.006 s | 0.022 s (0.018–0.023 s) | 1 s (1–2 s) | 46 s (40–46 s) |

The 43 s failing queue sample was waiting behind the other fresh jobs; it is
queueing noise, not verification work. Publication inside the measurement script
was 0.002–0.003 s, plus the artifact upload shown above. Per-sample raw JSON is
in `results/hosted/`; aggregate statistics are in
`results/hosted-verification-summary.json`.

This measurement is an ordinary cold hosted verification measurement only. It
cannot be compared as a savings against the full ProofCI Action because coverage
does not match: the Action includes proof production/checking infrastructure,
translation, sandboxing, package/image work, and complete report generation,
while this measurement verifies fixed exact-scope receipts.

## Negative tests

`results/clean-exact-negative-tests.json` and
`results/failing-exact-negative-tests.json` record passing benign negative tests
for both cases:

1. one flipped receipt byte fails typed cryptographic verification;
2. checking a receipt against the wrong case rejects the independent case,
   path, manifest, report, and verdict expectations;
3. a small dev-mode fake receipt fixture is explicitly rejected;
4. stale candidate source edits are rejected;
5. stale `proofci/Proofs.lean` edits are rejected;
6. stale `proofci.yaml` edits are rejected;
7. stale original report edits are rejected.

The harness credits a result only when the typed verifier reports the expected
cryptographic rejection, or when cryptographic verification succeeds and the
relevant semantic check fails. It classifies a missing verifier, malformed
output, or other infrastructure failure as `infrastructure-or-malformed-output`
and never credits that result as a detected stale edit. With
`PROOFCI_RECEIPT_VERIFIER=/missing/receipt-verifier`, all seven clean controls
fail closed and the harness exits nonzero.

The dev-mode fixtures are negative-test inputs only. They are not evidence of a
valid proof.

## Reproduction

From this directory:

```sh
# bootstrap the typed verifier; network is needed only for this build
cd verifier && cargo build --release --locked && cd ..

# offline after bootstrap: verify fixed receipts and exact current evidence
python3 tools/verify_receipt.py results/failing-exact-receipt.bin failing "$PWD"
python3 tools/verify_receipt.py results/clean-exact-receipt.bin clean "$PWD"
python3 tools/run_negative_tests.py "$PWD" failing
python3 tools/run_negative_tests.py "$PWD" clean
```

To check input generation, rebuild the inputs and configuration:

```sh
python3 tools/make_input.py "$PWD" clean
python3 tools/make_input.py "$PWD" failing
python3 tools/write_verifier_config.py "$PWD"
```

These commands must leave `verifier-config.json` and the input files unchanged.
If they do not, stop. The checked-in receipts no longer match the current
evidence inputs.

To reproduce the guest exactly, first fetch the locked dependencies with network
access:

```sh
cd guest && cargo +risc0 fetch --locked && cd ..
```

Then run the clean offline rebuild. The build writes the R0BF package and fails
closed unless the canonical crate, kernel, package bytes, and checked-in guest
image ID all match:

```sh
CARGO_NET_OFFLINE=true tools/build_guest.sh
python3 tools/test_guest_provenance.py "$PWD"
```

Do not edit `results/image-id.txt`, `verifier-config.json`, or the kernel
provenance manifest to force a match. If the rebuild ID differs, reproduction
failed and the checked-in receipts do not belong to that guest.

Reproving the receipts has a large local CPU and memory cost. It requires the
same rustup `risc0` toolchain and cargo-risczero/r0vm 3.1.0:

```sh
export PATH="$HOME/.cargo/bin:$PATH"
ELF="$PWD/guest/target/riscv32im-risc0-zkvm-elf/release/proofci-execution-receipt-guest.bin"
RAYON_NUM_THREADS=8 r0vm --elf "$ELF" \
  --receipt results/failing-exact-receipt.bin --receipt-kind composite \
  < results/failing-input.frame
RAYON_NUM_THREADS=8 r0vm --elf "$ELF" \
  --receipt results/clean-exact-receipt.bin --receipt-kind composite \
  < results/clean-input.frame
```

The measured receipts use guest image ID
`d140cdbe4f0c169eb65c9f6bec02f3356ccfc5d8a2185390fa3222c3c726e044`.

## Conclusion

RISC Zero receipts are cryptographically real and cheap to verify once a trusted
verifier exists. They are not cheap to produce locally, even for this very small
exact-evidence replay. Cold hosted verification is dominated by one-time
verifier toolchain download/build (about 30–41 seconds), not by cryptographic
verification (about 15–23 milliseconds). This does not imply CI savings: the
measured artifact is not a complete ProofCI verification and no production gate
integration is proposed. A production direction would need a much narrower
zkVM-native verifier redesign, not a port of the current verifier.
