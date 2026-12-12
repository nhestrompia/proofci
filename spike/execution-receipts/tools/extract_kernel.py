#!/usr/bin/env python3
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from kernel_provenance import ProvenanceError, canonical_kernel


def main():
    if len(sys.argv) != 3:
        print('usage: extract_kernel.py SPIKE_ROOT OUT_ELF', file=sys.stderr)
        return 64
    spike_root = Path(sys.argv[1])
    out = Path(sys.argv[2])
    try:
        kernel, metadata = canonical_kernel(spike_root)
    except (OSError, ProvenanceError) as exc:
        print(f'kernel extraction failed: {exc}', file=sys.stderr)
        return 1
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(kernel)
    print(json.dumps({'output': str(out), 'kernel_sha256': metadata['kernel_sha256'], 'kernel_size_bytes': len(kernel), 'crate': metadata['crate'], 'version': metadata['version'], 'archive_sha256': metadata['archive_sha256'], 'archive_origin': metadata['archive_origin']}, indent=2))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
