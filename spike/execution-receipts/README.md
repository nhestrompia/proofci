# ProofCI execution-receipt feasibility spike

Experimental, non-production evidence for the real TypeScript pricing defect from
`proofci-demo` run `47890249449`.  This directory is deliberately isolated under
`spike/`; it does not change ProofCI's verifier.

## Result in one paragraph

A real RISC Zero **non-dev-mode composite receipt** was generated and verified for
the narrowest still meaningful slice of the actual benchmark: exact replay of the
first base-vs-candidate behavioral counterexamples, while hashing the real source
tree, extracting `AUCTION_TICK_DIVISOR` from the real `src/constants.ts`, checking
the real pricing arithmetic shape in `src/config/price.ts`, cross-checking the
reported first evidence, and committing source/report/verifier identity digests.
Even that tiny slice cost about **65–67 seconds wall**, **346–360 CPU-seconds**,
and **3.9–5.0 GiB peak memory** on an Apple M5 with 32 GiB RAM. Receipt
verification cost only **0.02–0.08 seconds** and receipts were **264 KiB**. The
receipts therefore do not fit the **27.5 second complete clean-verifier budget**;
full ProofCI verification inside this zkVM architecture is not feasible in a
small local spike.

## Exact benchmark evidence

- GitHub Actions run: `47890249449` (proofci-demo)
- base: `16887987c2becb9feac05025b982c7edf8230afb`
- head: `2ebaa3a4958822d829bc0ee096b4cc4a66f4b342`
- ProofCI action: `nhestrompia/proofci@c6820b0ea57ae553edd53a35c52b1ee18211a905`
- toolchain image: `ghcr.io/nhestrompia/proofci-toolchain@sha256:a9244188c54bcf9244c52e52c6ca6316f88e602d68a29a80e66fd79959d1bc77`
- clean report total: **27.5 s**, pass
- failing report total: **65.5 s**, fail
- defect: `benchmarks/ts-real-failing/src/constants.ts` changes
  `AUCTION_TICK_DIVISOR` from `100n` to `99n`

The real report corpus has 203 inputs per function. The exact ProofCI generator
was reproduced in `tools/gen_corpus.mjs`; it reproduces the report counts and
first evidence exactly:

- `deriveAuctionPricing`: 53 differences, first input `990n`
- `deriveAuctionTickSpacing`: 60 differences, first input `26166669n`

## What is inside the completed guest

The completed exact-replay guest (`guest/src/main.rs`):

1. reads the real base and candidate file payloads;
2. computes canonical manifest SHA-256 digests in-guest using RISC Zero's
   accelerated SHA-256 path;
3. extracts the divisor declaration from `src/constants.ts`;
4. requires the exact small arithmetic shape in `src/config/price.ts`;
5. replays the first counterexample input for pricing and tick spacing;
6. compares the recomputed outcomes with the first evidence distilled from the
   real report;
7. commits a public journal containing the verdict, digests, counts, evidence
   checks, action ref, report hash, and boundary statement.

Completed receipts:

- `results/failing-exact-receipt.bin` — valid, semantic pass, journal verdict
  `fail-behavior`, one pricing and one tick-spacing difference
- `results/clean-exact-receipt.bin` — valid, semantic pass, journal verdict
  `pass-prefix-only`, zero differences on the same evidence inputs

`pass-prefix-only` is intentionally not a clean full verification verdict. It
only covers the exact first-counterexample inputs. The clean journal's strict
`report_consistent` field is false because the full 203-case report comparison
was not proved; the semantic verifier accepts this explicitly scoped prefix
result rather than overstating it.

## Outside the guest / unconstrained or host-checked data

These parts of real ProofCI are outside the guest:

- TypeScript compilation and translation to Lean
- Node.js module loading and exact JavaScript runtime semantics generally
- deterministic corpus generation for all 203 cases (only exact evidence inputs
  are supplied in the completed receipts)
- Lean, Lake, kernel, nanoda and proof-script checking
- bridge proof generation/checking
- package installation, sandboxing, Docker image provenance and process isolation
- distillation of the original report into the small evidence input

The original reports are bound by SHA-256 in the journal, but the extraction
from report JSON into input evidence is host-side and must be trusted or
separately reproduced. Guarantee statuses are report evidence, not independently
proved in the guest. The fixture has no dependency lockfile, so “locked
dependency” binding is limited to `package.json` and the empty lock state rather
than a lockfile hash.

## Measurements

Local machine: MacBook Pro, Apple M5, 32 GiB RAM, macOS; `risc0-r0vm 3.1.0`,
`cargo-risczero 3.1.0`, RISC Zero Rust toolchain `risc0`. `RAYON_NUM_THREADS=8`.

| experiment | wall | CPU user | peak memory | receipt | verify wall |
|---|---:|---:|---:|---:|---:|
| trivial probe guest | 7.66 s | 19.95 s | 302 MiB peak footprint | 205 KiB | 0.06 s |
| exact failing evidence replay | 65.35 s | 360.10 s | 4.65 GiB peak footprint | 264 KiB | 0.07 s |
| exact clean evidence replay | 66.53 s | 345.78 s | 4.65 GiB peak footprint | 264 KiB | 0.02 s |

Exact `time -l` output is in `results/*-prove.time` and
`results/*-verify.time`. The fixed probe shows that even a near-empty composite
receipt costs several seconds locally; the real evidence guest is far above the
complete 27.5 s verifier budget before attempting translation or Lean checking.

Attempts at a six-case prefix did not complete within the small spike:
a binary-input six-case proof was stopped after about 187 s while still proving
(about 1.48 GiB RSS at that point). Full 203-case inputs are preserved as
`results/{clean,failing}-input.frame`, but no full proof was produced locally.

## Negative tests

`results/failing-exact-negative-tests.json` records four passing negative tests:

1. flipping one byte in the receipt makes `cargo risczero verify` fail
   cryptographically (`Receipt is invalid`);
2. editing candidate source makes semantic verification reject the stale
   candidate manifest digest;
3. editing `proofci/Proofs.lean` is detected the same way;
4. editing `proofci.yaml` is detected the same way.

This distinguishes cryptographic receipt failure from semantic staleness: a
valid receipt is still bound to the exact evidence manifest it was generated
against.

## Host/build obstacles encountered

- The in-process Rust prover (`risc0-zkvm` with `prove`) could not link on this
  Mac. Building kernels first hit the missing Apple Metal toolchain; using
  `RISC0_SKIP_BUILD_KERNELS=1` then removed required CPU kernel symbols
  (`_risc0_circuit_rv32im_cpu_*`, recursion and keccak symbols). Evidence:
  `results/in-process-rust-prover-link-failure.log`.
- `cargo risczero build` used a Docker build path here and was too slow for the
  spike; direct compilation with the installed `+risc0` toolchain plus the
  required encoded rustflags worked.
- `r0vm` expects the R0BF container, not the raw ELF. `tools/package_guest.py`
  reproduces the container using the extracted v1-compat kernel ELF in
  `evidence/risc0-zkos-v1compat.elf`.
- Using the unaccelerated RustCrypto `sha2` implementation in-guest was a major
  obstacle; the final guest uses `risc0_zkvm::sha::rust_crypto::Sha256`.

These are recorded in `results/proof-iteration-notes.txt`.

## Reproduction

From this directory:

```sh
# rebuild the guest (requires rustup toolchain `risc0` and cargo-risczero/r0vm 3.1.0)
tools/build_guest.sh

# rebuild exact evidence inputs
python3 tools/make_input.py "$PWD" clean -1
python3 tools/make_input.py "$PWD" failing -1

# prove (large local memory/CPU cost; do not run on a small hosted runner)
export PATH="$HOME/.cargo/bin:$PATH"
ELF="$PWD/guest/target/riscv32im-risc0-zkvm-elf/release/proofci-execution-receipt-guest.bin"
RAYON_NUM_THREADS=8 r0vm --elf "$ELF" \
  --receipt results/failing-exact-receipt.bin --receipt-kind composite \
  < results/failing--1-input.frame
RAYON_NUM_THREADS=8 r0vm --elf "$ELF" \
  --receipt results/clean-exact-receipt.bin --receipt-kind composite \
  < results/clean--1-input.frame

# verify cryptographically and semantically
ID=$(cat results/image-id.txt)
python3 tools/verify_receipt.py results/failing-exact-receipt.bin "$ID" evidence failing
python3 tools/verify_receipt.py results/clean-exact-receipt.bin "$ID" evidence clean
python3 tools/run_negative_tests.py "$PWD" failing
```

Note: the exact image ID is sensitive to guest source and compiler/toolchain.
The measured receipts in `results/` were produced with image ID
`9b5bddc0ecce15d1b7906a73da5dfe4b76693ff2ba9a2534e005a25a3f7b6a12`.

## Conclusion

RISC Zero receipts are cryptographically real and cheap to verify, but local
proving cost is dominated by zkVM execution/proving rather than by the small
amount of application arithmetic. Even exact first-counterexample replay with
source binding costs roughly twice the entire clean ProofCI budget and uses
gibibytes of memory. A full subprocess-heavy ProofCI chain (TypeScript compiler,
Node, Lean/Lake/kernel/nanoda, sandbox/package management) is not a plausible
small-spike guest. A production direction would need a much narrower verifier
redesign around zkVM-native arithmetic/state transition checks, not a port of
the current verifier.
