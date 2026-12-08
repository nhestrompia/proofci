#!/bin/sh
set -eu
SP=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$SP/guest"
export CARGO_ENCODED_RUSTFLAGS=$(printf -- '-C\037passes=lower-atomic\037-C\037link-arg=-Ttext=0x00200800\037-C\037link-arg=--fatal-warnings\037-C\037panic=abort\037--cfg\037getrandom_backend="custom"')
cargo +risc0 build --release --target riscv32im-risc0-zkvm-elf
python3 "$SP/tools/package_guest.py" \
  "$SP/guest/target/riscv32im-risc0-zkvm-elf/release/proofci-execution-receipt-guest" \
  "$SP/evidence/risc0-zkos-v1compat.elf" \
  "$SP/guest/target/riscv32im-risc0-zkvm-elf/release/proofci-execution-receipt-guest.bin"
