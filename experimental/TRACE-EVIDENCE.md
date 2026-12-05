# Experimental cold-transport trace evidence

This is evidence for the isolated `t3/trace-cold-consumer-ci` experiment. It is
not a production design document and does not change the release trust policy.

## Method

The pinned v0.3.1 verifier (`20a508963653ecd9027119b6bd82e2e2fff553ae`) was run
in Linux containers on the local arm64 host. `strace` recorded file reads and
`mmap`s; a pagemap monitor recorded resident 4 KiB pages actually touched. The
numbers distinguish:

- `read`: bytes returned by direct read-like syscalls;
- `mmap upper`: bytes in files that were mapped, counted as whole mapped files;
- `page touch`: exact resident pages observed for mapped files;
- `actual`: direct reads plus exact page touches, the best demand estimate.

`fetch` is the first container use and dependency-download preparation step.
`check` is the offline verifier container. The host is not a fresh GitHub-hosted
runner, so these are filesystem-demand measurements, not production wall-time
measurements.

## File and byte demand

| case | direct read MiB | mmap upper MiB | page-touch MiB | actual MiB | files | execs |
|---|---:|---:|---:|---:|---:|---:|
| Rust ledger clean, first `fetch` | 4.3 | 13.0 | 35.6 | 40.0 | 171 | 8 |
| Rust ledger clean, `check` | 63.7 | 3,776.2 | 2,749.8 | 2,806.6 | 27,793 | 354 |
| Rust ledger defective, `check` | 74.5 | 3,777.0 | 2,788.4 | 2,855.6 | 32,518 | 423 |
| TypeScript clean, first `fetch` | 2.5 | 11.4 | 12.7 | 15.2 | 132 | 1 |
| TypeScript clean, `check` | 20.2 | 3,406.2 | 2,616.6 | 2,635.1 | 21,650 | 107 |
| TypeScript defective, `check` | 29.7 | 3,462.8 | 2,666.4 | 2,693.4 | 27,627 | 128 |

The defective inputs were detected: Rust produced two `unproven` guarantees and
TypeScript produced two `unproven` guarantees. The local defective TypeScript
run took longer because proof search continued after the defect; its byte demand
was nevertheless close to the clean run.

## Compressed unique demand

The exact touched file ranges were expanded to independent uncompressed chunks
and compressed with zstd. At 256 KiB chunks, zstd level 9 demand was:

| case | unique raw MiB | unique compressed MiB | corresponding arm64 image compressed MiB | transport reduction |
|---|---:|---:|---:|---:|
| Rust ledger clean | 3,376.7 | 915.7 | 1,393.1 | 34.3% |
| TypeScript clean | 3,181.6 | 839.3 | 1,284.4 | 34.7% |

At 128 KiB chunks the compressed demand fell only to 862.9 MiB (Rust) and 792.5
MiB (TypeScript), at the cost of about 30-47 thousand possible chunk requests.
At 1 MiB chunks it rose to 985.6 MiB (Rust) and 892.7 MiB (TypeScript).

## Consequence for a 60% end-to-end target

The verifier genuinely touches multiple GiB of uncompressed toolchain content.
This is not an artifact of counting whole mapped files: exact resident-page
measurements still exceed 2.6 GiB for both languages. After compression and
chunk deduplication, the demand is about two-thirds of the compressed image.
Therefore byte reduction alone cannot produce a 60% end-to-end reduction.

A lazy design can only approach the target by overlapping authenticated chunk
transfer with verification. In the ideal CPU-bound limit, wall time becomes the
verifier's compute time plus metadata/bootstrap overhead. In the network-bound
limit, transferring about 0.84-0.92 GiB during the check remains the critical
path. Measurements must therefore include mount/bootstrap and must not claim a
60% improvement from byte-count reduction alone.

## Prototype fail-closed check

A small Linux FUSE integration test mounted the prototype filesystem, read a
file and symlink successfully, then zeroed the pack bytes. Subsequent reads
returned `EIO`; no unauthenticated bytes were served. The prototype has no
fixture-trained allowlist: the manifest describes the complete flattened root
filesystem, and every uncompressed chunk is SHA-256 authenticated before use.
