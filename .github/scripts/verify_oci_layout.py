"""Validate the single-platform OCI image layout handed between CI jobs."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

INDEX_MEDIA_TYPE = "application/vnd.oci.image.index.v1+json"
MANIFEST_MEDIA_TYPE = "application/vnd.oci.image.manifest.v1+json"


class LayoutError(ValueError):
    pass


def load_json(path):
    try:
        return json.loads(path.read_text())
    except (OSError, json.JSONDecodeError) as error:
        raise LayoutError(f"{path} is not valid JSON: {error}") from error


def blob_path(root, digest):
    algorithm, separator, encoded = digest.partition(":")
    if separator != ":" or algorithm != "sha256" or not encoded:
        raise LayoutError(f"unsupported blob digest {digest!r}")
    if len(encoded) != 64 or any(char not in "0123456789abcdef" for char in encoded):
        raise LayoutError(f"malformed sha256 blob digest {digest!r}")
    return root / "blobs" / algorithm / encoded


def sha256_file(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def verify_blob(root, digest, seen):
    if digest in seen:
        return
    path = blob_path(root, digest)
    if not path.is_file():
        raise LayoutError(f"missing blob {digest}")
    actual = sha256_file(path)
    if actual != digest.split(":", 1)[1]:
        raise LayoutError(f"blob {digest} hashes to sha256:{actual}")
    seen.add(digest)


def verify_layout(root, platform):
    root = Path(root)
    try:
        os_name, arch = platform.split("/", 1)
    except ValueError as error:
        raise LayoutError(f"platform must be os/architecture, got {platform!r}") from error

    layout = load_json(root / "oci-layout")
    if layout.get("imageLayoutVersion") != "1.0.0":
        raise LayoutError("oci-layout does not declare imageLayoutVersion 1.0.0")

    index = load_json(root / "index.json")
    if index.get("mediaType") not in (None, INDEX_MEDIA_TYPE):
        raise LayoutError(f"unexpected OCI index media type {index.get('mediaType')!r}")
    manifests = index.get("manifests")
    if not isinstance(manifests, list) or len(manifests) != 1:
        raise LayoutError("OCI layout must contain exactly one image manifest")
    descriptor = manifests[0]
    if descriptor.get("mediaType") != MANIFEST_MEDIA_TYPE:
        raise LayoutError(f"unexpected image manifest media type {descriptor.get('mediaType')!r}")
    actual_platform = descriptor.get("platform") or {}
    if actual_platform.get("os") != os_name or actual_platform.get("architecture") != arch:
        raise LayoutError(f"OCI image platform is {actual_platform!r}, not {platform!r}")

    digest = descriptor.get("digest", "")
    seen = set()
    verify_blob(root, digest, seen)
    manifest = load_json(blob_path(root, digest))
    if manifest.get("mediaType") not in (None, MANIFEST_MEDIA_TYPE):
        raise LayoutError(f"unexpected manifest media type {manifest.get('mediaType')!r}")
    config = manifest.get("config") or {}
    config_digest = config.get("digest", "")
    verify_blob(root, config_digest, seen)
    config_json = load_json(blob_path(root, config_digest))
    if config_json.get("os") != os_name or config_json.get("architecture") != arch:
        raise LayoutError(f"image config platform is {config_json.get('os')}/{config_json.get('architecture')}, not {platform!r}")
    layers = manifest.get("layers")
    if not isinstance(layers, list) or not layers:
        raise LayoutError("image manifest has no layers")
    for layer in layers:
        verify_blob(root, layer.get("digest", ""), seen)

    blob_root = root / "blobs" / "sha256"
    files = sorted(path for path in blob_root.iterdir() if path.is_file()) if blob_root.is_dir() else []
    if len(files) != len(seen):
        extra = sorted(path.name for path in files if "sha256:" + path.name not in seen)
        raise LayoutError("unreferenced or missing OCI blobs: " + ", ".join(extra or ["<count mismatch>"]))
    return digest


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("root")
    parser.add_argument("platform")
    args = parser.parse_args(argv)
    try:
        digest = verify_layout(args.root, args.platform)
    except LayoutError as error:
        print(f"PROOFCI_OCI_LAYOUT_FAILED {error}", file=sys.stderr)
        return 1
    print(digest)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
