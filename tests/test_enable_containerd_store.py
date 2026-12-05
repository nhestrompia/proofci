"""Runner-local Docker containerd image-store configuration."""

import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / ".github" / "scripts"))

import enable_containerd_store  # noqa: E402


class ContainerdStoreTest(unittest.TestCase):
    def test_empty_config_enables_snapshotter(self):
        self.assertEqual(
            json.loads(enable_containerd_store.merged_config("")),
            {"features": {"containerd-snapshotter": True}},
        )

    def test_existing_settings_are_preserved(self):
        merged = json.loads(enable_containerd_store.merged_config('{"dns":["1.1.1.1"],"features":{"buildkit":true}}'))
        self.assertEqual(merged["dns"], ["1.1.1.1"])
        self.assertEqual(merged["features"], {"buildkit": True, "containerd-snapshotter": True})

    def test_invalid_existing_config_fails_closed(self):
        with self.assertRaises(ValueError):
            enable_containerd_store.merged_config("not json")
        with self.assertRaises(ValueError):
            enable_containerd_store.merged_config('{"features": true}')


if __name__ == "__main__":
    unittest.main()
