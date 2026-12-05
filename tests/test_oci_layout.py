"""Identity validation for the immutable OCI toolchain artifact."""

import hashlib
import importlib.util
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def load_script(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / ".github" / "scripts" / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


verify_oci_layout = load_script("verify_oci_layout")


def write_blob(root, data):
    encoded = hashlib.sha256(data).hexdigest()
    directory = root / "blobs" / "sha256"
    directory.mkdir(parents=True, exist_ok=True)
    (directory / encoded).write_bytes(data)
    return "sha256:" + encoded


def write_layout(root):
    root = Path(root)
    root.mkdir(parents=True, exist_ok=True)
    (root / "oci-layout").write_text(json.dumps({"imageLayoutVersion": "1.0.0"}))
    layer = write_blob(root, b"compressed layer bytes")
    config_data = json.dumps({"os": "linux", "architecture": "amd64"}).encode()
    config = write_blob(root, config_data)
    manifest_data = json.dumps({
        "mediaType": verify_oci_layout.MANIFEST_MEDIA_TYPE,
        "config": {"mediaType": "application/vnd.oci.image.config.v1+json", "digest": config, "size": len(config_data)},
        "layers": [{"mediaType": "application/vnd.oci.image.layer.v1.tar+zstd", "digest": layer, "size": 22}],
    }).encode()
    manifest = write_blob(root, manifest_data)
    (root / "index.json").write_text(json.dumps({
        "mediaType": verify_oci_layout.INDEX_MEDIA_TYPE,
        "manifests": [{
            "mediaType": verify_oci_layout.MANIFEST_MEDIA_TYPE,
            "digest": manifest,
            "size": len(manifest_data),
            "platform": {"os": "linux", "architecture": "amd64"},
        }],
    }))
    return manifest


class VerifyOciLayoutTests(unittest.TestCase):
    def test_valid_layout_returns_the_verified_manifest_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            expected = write_layout(tmp)
            self.assertEqual(verify_oci_layout.verify_layout(tmp, "linux/amd64"), expected)

    def test_tampered_blob_wrong_platform_and_extra_blob_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            digest = write_layout(root)
            with self.assertRaises(verify_oci_layout.LayoutError):
                verify_oci_layout.verify_layout(root, "linux/arm64")

            manifest = json.loads((root / "blobs" / "sha256" / digest.removeprefix("sha256:")).read_text())
            layer_path = root / "blobs" / "sha256" / manifest["layers"][0]["digest"].removeprefix("sha256:")
            layer_path.write_bytes(b"tampered")
            with self.assertRaises(verify_oci_layout.LayoutError):
                verify_oci_layout.verify_layout(root, "linux/amd64")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_layout(root)
            write_blob(root, b"unreferenced")
            with self.assertRaises(verify_oci_layout.LayoutError):
                verify_oci_layout.verify_layout(root, "linux/amd64")

    def test_prepare_script_exports_the_verified_oci_context(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "artifact"
            digest = write_layout(root)
            env_file = Path(tmp) / "github-env"
            env_file.touch()
            done = subprocess.run(
                ["bash", str(ROOT / ".github" / "scripts" / "prepare_toolchain_base.sh"),
                 "false", "deadbeef", "amd64", str(root)],
                cwd=ROOT, env={**os.environ, "GITHUB_ENV": str(env_file)}, capture_output=True, text=True)
            self.assertEqual(done.returncode, 0, done.stderr)
            written = env_file.read_text()
            self.assertIn(f"BASE_CONTEXT=oci-layout://{root}@{digest}", written)
            self.assertIn(f"BASE_DIGEST={digest}", written)

    def test_prepare_script_uses_the_published_base_on_the_cached_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            env_file = Path(tmp) / "github-env"
            env_file.touch()
            bin_dir = Path(tmp) / "bin"
            bin_dir.mkdir()
            docker = bin_dir / "docker"
            docker.write_text("#!/bin/sh\nif [ \"$1\" != pull ]; then exit 9; fi\nexit 0\n")
            docker.chmod(0o755)
            done = subprocess.run(
                ["bash", str(ROOT / ".github" / "scripts" / "prepare_toolchain_base.sh"),
                 "true", "deadbeef", "arm64", str(Path(tmp) / "missing")],
                cwd=ROOT, env={**os.environ, "PATH": f"{bin_dir}:{os.environ['PATH']}", "GITHUB_ENV": str(env_file),
                               "REPO": "ghcr.io/example/proofci-toolchain"},
                capture_output=True, text=True)
            self.assertEqual(done.returncode, 0, done.stderr)
            written = env_file.read_text()
            self.assertIn("BASE_CONTEXT=docker-image://ghcr.io/example/proofci-toolchain:base-deadbeef-arm64", written)
            self.assertIn("BASE_REF=ghcr.io/example/proofci-toolchain:base-deadbeef-arm64", written)


if __name__ == "__main__":
    unittest.main()
