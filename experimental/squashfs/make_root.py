#!/usr/bin/env python3
"""Create the small attested root description for the squashfs experiment."""

import argparse
import hashlib
import json
import os
from pathlib import Path


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for block in iter(lambda: handle.read(8 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--arch", required=True)
    parser.add_argument("--language", choices=("rust", "typescript"), required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--source-index", required=True)
    parser.add_argument("--source-image", required=True)
    parser.add_argument("--squashfs", type=Path, required=True)
    parser.add_argument("--runner-image", required=True)
    parser.add_argument("--runner-compressed-bytes", type=int, required=True)
    parser.add_argument("--runner-squashfs", type=Path, required=True)
    parser.add_argument("--split-stats", type=Path, required=True)
    parser.add_argument("--block-size", type=int, required=True)
    parser.add_argument("--compression-level", type=int, required=True)
    parser.add_argument("--compressor", choices=("zstd", "lz4"), required=True)
    args = parser.parse_args(argv)
    stats = json.loads(args.split_stats.read_text())
    root = {
        "schema": "proofci-squashfs-root-v2",
        "arch": args.arch,
        "language": args.language,
        "source_commit": args.source_commit,
        "source_index": args.source_index,
        "source_image": args.source_image,
        "squashfs_sha256": sha256_file(args.squashfs),
        "squashfs_bytes": os.path.getsize(args.squashfs),
        "squashfs_block_size": args.block_size,
        "squashfs_compressor": args.compressor,
        "squashfs_zstd_level": args.compression_level,
        "runner_image": args.runner_image,
        "runner_compressed_bytes": args.runner_compressed_bytes,
        "runner_squashfs_sha256": sha256_file(args.runner_squashfs),
        "runner_squashfs_bytes": os.path.getsize(args.runner_squashfs),
        "runner_squashfs_compressor": args.compressor,
        "payload_files": stats["files"],
        "payload_uncompressed_bytes": stats["bytes"],
        "payload_symlinks": stats["symlinks"],
        "payload_hardlinks": stats["hardlinks"],
    }
    args.out.write_text(json.dumps(root, indent=2, sort_keys=True) + "\n")
    print(json.dumps(root, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
