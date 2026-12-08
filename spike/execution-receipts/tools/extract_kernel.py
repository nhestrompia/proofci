#!/usr/bin/env python3
import struct, sys
from pathlib import Path
ref=Path(sys.argv[1]).read_bytes(); pos=8
hlen,=struct.unpack_from('<I',ref,pos); pos+=4+hlen
ulen,=struct.unpack_from('<I',ref,pos); pos+=4+ulen
Path(sys.argv[2]).write_bytes(ref[pos:])
print(len(ref[pos:]))
