"""Integrity and ordering rules for action/fast_pull.py."""

import hashlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "action"))

import fast_pull  # noqa: E402


def digest(data):
    return hashlib.sha256(data).hexdigest()


class Response(io.BytesIO):
    def __init__(self, data, status=200):
        super().__init__(data)
        self.status = status

    def __enter__(self):
        return self

    def __exit__(self, *args):
        return False


class Registry:
    def __init__(self, corrupt=False):
        self.repo = "owner/proofci-toolchain"
        self.config = json.dumps({
            "architecture": "amd64", "os": "linux", "config": {},
            "rootfs": {"type": "layers", "diff_ids": []},
        }).encode()
        self.config_digest = digest(self.config)
        self.layers = [
            bytes((index * 31 + offset) % 251 for offset in range(size))
            for index, size in enumerate((97, 211, 53))
        ]
        self.layer_digests = [digest(data) for data in self.layers]
        self.manifest = json.dumps({
            "schemaVersion": 2,
            "mediaType": "application/vnd.oci.image.manifest.v1+json",
            "config": {
                "mediaType": "application/vnd.oci.image.config.v1+json",
                "digest": "sha256:" + self.config_digest,
                "size": len(self.config),
            },
            "layers": [
                {
                    "mediaType": "application/vnd.oci.image.layer.v1.tar+zstd",
                    "digest": "sha256:" + layer_digest,
                    "size": len(data),
                }
                for layer_digest, data in zip(self.layer_digests, self.layers)
            ],
        }, separators=(",", ":")).encode()
        self.manifest_digest = digest(self.manifest)
        self.index = json.dumps({
            "schemaVersion": 2,
            "mediaType": "application/vnd.oci.image.index.v1+json",
            "manifests": [{
                "mediaType": "application/vnd.oci.image.manifest.v1+json",
                "digest": "sha256:" + self.manifest_digest,
                "size": len(self.manifest),
                "platform": {"os": "linux", "architecture": "amd64"},
            }],
        }, separators=(",", ":")).encode()
        self.index_digest = digest(self.index)
        self.ranged = []

    def open(self, request, timeout=0):
        url = request.full_url
        if url.startswith("https://ghcr.io/token?"):
            return Response(json.dumps({"token": "anonymous"}).encode())
        if url == f"https://ghcr.io/v2/{self.repo}/manifests/sha256:{self.index_digest}":
            return Response(self.index)
        if url == f"https://ghcr.io/v2/{self.repo}/manifests/sha256:{self.manifest_digest}":
            return Response(self.manifest)
        if url == f"https://ghcr.io/v2/{self.repo}/blobs/sha256:{self.config_digest}":
            return Response(self.config)
        for layer_digest, data in zip(self.layer_digests, self.layers):
            if url == f"https://ghcr.io/v2/{self.repo}/blobs/sha256:{layer_digest}":
                range_header = request.headers.get("Range") or request.headers.get("range")
                self.assert_range(range_header)
                start, end = range_header.removeprefix("bytes=").split("-")
                start, end = int(start), int(end)
                self.ranged.append((layer_digest, start, end))
                return Response(data[start:end + 1], status=206)
        raise AssertionError("unexpected URL " + url)

    @staticmethod
    def assert_range(range_header):
        if not range_header or not range_header.startswith("bytes="):
            raise AssertionError("layer fetch was not a range request")


class FastPullTests(unittest.TestCase):
    def reference(self, registry):
        return f"ghcr.io/{registry.repo}@sha256:{registry.index_digest}"

    def fetch(self, registry):
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(fast_pull, "CHUNK_SIZE", 64), \
                mock.patch.object(fast_pull, "WORKERS", 5), \
                mock.patch("platform.machine", return_value="x86_64"), \
                mock.patch("urllib.request.urlopen", side_effect=registry.open):
            self.assertEqual(fast_pull.download(self.reference(registry), Path(tmp)), 0)
            return json.loads((Path(tmp) / "state.json").read_text()), registry

    def test_parallel_ranges_reassemble_and_verify_every_layer_in_manifest_order(self):
        state, registry = self.fetch(Registry())
        self.assertEqual([layer["digest"] for layer in state["layers"]], registry.layer_digests)
        self.assertEqual([layer["size"] for layer in state["layers"]], [97, 211, 53])
        self.assertEqual(state["config_digest"], registry.config_digest)
        self.assertEqual(state["manifest_digest"], registry.manifest_digest)
        self.assertEqual(state["metrics"]["downloaded_bytes"], sum(map(len, registry.layers)))
        self.assertGreater(state["metrics"]["range_requests"], len(registry.layers))
        covered = {}
        for layer_digest, start, end in registry.ranged:
            covered.setdefault(layer_digest, []).append((start, end))
        for layer_digest, data in zip(registry.layer_digests, registry.layers):
            positions = sorted(covered[layer_digest])
            self.assertEqual(positions[0][0], 0)
            self.assertEqual(positions[-1][1], len(data) - 1)
            for (_, previous_end), (start, end) in zip(positions, positions[1:]):
                self.assertEqual(start, previous_end + 1)
                self.assertLessEqual(start, end)

    def test_a_corrupt_range_is_rejected_by_the_content_digest(self):
        registry = Registry()
        registry.layers[1] = bytes([registry.layers[1][0] ^ 1]) + registry.layers[1][1:]
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(fast_pull, "CHUNK_SIZE", 64), \
                mock.patch.object(fast_pull, "WORKERS", 5), \
                mock.patch("platform.machine", return_value="x86_64"), \
                mock.patch("urllib.request.urlopen", side_effect=registry.open), \
                self.assertRaises(fast_pull.PullUnsupported):
            fast_pull.download(self.reference(registry), Path(tmp))
        self.assertFalse((Path(tmp) / "state.json").exists())

    def test_only_immutable_ghcr_references_are_eligible(self):
        for reference in (
            "ghcr.io/owner/proofci-toolchain:latest",
            "docker.io/library/alpine@sha256:" + "a" * 64,
            "ghcr.io/owner/proofci-toolchain@sha256:" + "A" * 64,
        ):
            with self.subTest(reference=reference), self.assertRaises(fast_pull.PullUnsupported):
                fast_pull.parse_reference(reference)
        host, repo, value = fast_pull.parse_reference(self.reference(Registry()))
        self.assertEqual((host, repo), ("ghcr.io", "owner/proofci-toolchain"))
        self.assertEqual(len(value), 64)


if __name__ == "__main__":
    unittest.main()
