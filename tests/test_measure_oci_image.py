"""The CI size report reads buildkit's compressed OCI layout."""

import io
import json
import tarfile
import tempfile
import unittest
from pathlib import Path

import importlib.util

SCRIPT = Path(__file__).resolve().parent.parent / ".github" / "scripts" / "measure_oci_image.py"
SPEC = importlib.util.spec_from_file_location("measure_oci_image", SCRIPT)
measure_oci_image = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(measure_oci_image)


class MeasureOciImageTests(unittest.TestCase):
    def make_tar(self, root):
        manifest = {
            "mediaType": measure_oci_image.MANIFEST,
            "layers": [
                {"mediaType": "application/vnd.oci.image.layer.v1.tar+zstd", "digest": "sha256:aaa", "size": 1000},
                {"mediaType": "application/vnd.oci.image.layer.v1.tar+zstd", "digest": "sha256:bbb", "size": 2400},
            ],
        }
        manifest_bytes = json.dumps(manifest).encode()
        inner_index = {"manifests": [
            {"mediaType": measure_oci_image.MANIFEST, "digest": "sha256:ddd", "size": 10,
             "platform": {"os": "unknown", "architecture": "unknown"}},
            {"mediaType": measure_oci_image.MANIFEST, "digest": "sha256:ccc", "size": len(manifest_bytes),
             "platform": {"os": "linux", "architecture": "arm64"}},
        ]}
        inner_bytes = json.dumps(inner_index).encode()
        index = {"manifests": [
            {"mediaType": measure_oci_image.INDEX, "digest": "sha256:bbb", "size": len(inner_bytes)}
        ]}
        path = root / "image.tar"
        with tarfile.open(path, "w") as tf:
            for name, data in (
                ("index.json", json.dumps(index).encode()),
                ("blobs/sha256/bbb", inner_bytes),
                ("blobs/sha256/ccc", manifest_bytes),
            ):
                info = tarfile.TarInfo(name)
                info.size = len(data)
                tf.addfile(info, io.BytesIO(data))
        return path

    def test_reports_compressed_layer_sum_and_largest_layers(self):
        with tempfile.TemporaryDirectory() as temp:
            report = measure_oci_image.measure(self.make_tar(Path(temp)))
        self.assertEqual(report["compressed_layer_bytes"], 3400)
        self.assertEqual(report["layer_count"], 2)
        self.assertEqual(report["largest_layers"][0]["bytes"], 2400)


if __name__ == "__main__":
    unittest.main()
