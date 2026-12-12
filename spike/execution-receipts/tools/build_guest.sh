#!/bin/sh
set -eu
SP=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
export PATH="$HOME/.cargo/bin:$PATH"
cd "$SP/guest"
export CARGO_ENCODED_RUSTFLAGS="$(printf -- '-C\037passes=lower-atomic\037-C\037link-arg=-Ttext=0x00200800\037-C\037link-arg=--fatal-warnings\037-C\037panic=abort\037--cfg\037getrandom_backend="custom"')"
cargo +risc0 build --release --locked --target riscv32im-risc0-zkvm-elf
USER_ELF="$SP/guest/target/riscv32im-risc0-zkvm-elf/release/proofci-execution-receipt-guest"
R0BF="$SP/guest/target/riscv32im-risc0-zkvm-elf/release/proofci-execution-receipt-guest.bin"
python3 "$SP/tools/package_guest.py" "$USER_ELF" "$R0BF"
python3 "$SP/tools/verify_guest_build.py" "$SP" "$USER_ELF" "$R0BF" "$SP/results/guest-rebuild-provenance.json"
