"""Measure the compressed layers in an OCI image tar exported by buildkit.

usage: measure_oci_image.py IMAGE-TAR OUT-JSON
"""

import json
import sys
import tarfile
from pathlib import Path

MANIFEST = "application/vnd.oci.image.manifest.v1+json"


def blob_name(digest):
    algorithm, separator, value = digest.partition(":")
    if separator != ":" or not algorithm or not value:
        raise ValueError(f"invalid digest: {digest}")
    return f"blobs/{algorithm}/{value}"


def read_json(tf, name):
    member = tf.extractfile(name)
    if member is None:
        raise ValueError(f"missing OCI tar member: {name}")
    return json.load(member)


def measure(path):
    with tarfile.open(path) as tf:
        index = read_json(tf, "index.json")
        manifests = [
            m for m in index.get("manifests", [])
            if m.get("mediaType") == MANIFEST
            and (m.get("platform") or {}).get("os") != "unknown"
            and (m.get("platform") or {}).get("architecture") != "unknown"
        ]
        if len(manifests) != 1:
            raise ValueError(f"expected exactly one image manifest, found {len(manifests)}")
        manifest = read_json(tf, blob_name(manifests[0]["digest"]))
    layers = [
        {"digest": layer["digest"], "bytes": layer["size"], "mib": round(layer["size"] / 1024 / 1024, 1)}
        for layer in manifest.get("layers", [])
    ]
    total = sum(layer["bytes"] for layer in layers)
    return {
        "schema": "proofci-image-size-v1",
        "compressed_layer_bytes": total,
        "compressed_layer_mib": round(total / 1024 / 1024, 1),
        "layer_count": len(layers),
        "largest_layers": sorted(layers, key=lambda layer: layer["bytes"], reverse=True)[:8],
    }


def main(argv):
    if len(argv) != 3:
        print(__doc__.strip(), file=sys.stderr)
        return 2
    report = measure(Path(argv[1]))
    out = Path(argv[2])
    out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"compressed layers: {report['compressed_layer_mib']} MiB in {report['layer_count']} layers")
    for layer in report["largest_layers"]:
        print(f"  {layer['mib']:8.1f} MiB  {layer['digest']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
