#!/usr/bin/env python3
# Packages a raw rv32 guest ELF in RISC Zero's R0BF container. The kernel ELF is
# copied from the locally installed risc0-zkos-v1compat artifact extracted during
# the spike; see README.md for the exact reproduction caveat.
import struct, sys
from pathlib import Path
user=Path(sys.argv[1]).read_bytes(); kernel=Path(sys.argv[2]).read_bytes(); out=Path(sys.argv[3])
# R0BF v1 header for AbiVersion(V1Compat, 1.0.0), postcard-encoded.
header=bytes.fromhex('0100000008000000000005312e302e30')
out.write_bytes(b'R0BF'+struct.pack('<I',1)+struct.pack('<I',len(header))+header+struct.pack('<I',len(user))+user+kernel)
print(out)
