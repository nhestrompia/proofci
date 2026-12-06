"""Runner-local Docker containerd image-store configuration."""

import json
import sys
import unittest
from unittest import mock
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

    def test_unreadable_config_aborts_before_write(self):
        with mock.patch.object(enable_containerd_store, "containerd_active", return_value=False), \
             mock.patch.object(Path, "read_text", side_effect=PermissionError), \
             mock.patch.object(enable_containerd_store, "run") as run:
            self.assertEqual(enable_containerd_store.enable(), 3)
            run.assert_not_called()

    def test_invalid_existing_config_fails_closed(self):
        with self.assertRaises(ValueError):
            enable_containerd_store.merged_config("not json")
        with self.assertRaises(ValueError):
            enable_containerd_store.merged_config('{"features": true}')


if __name__ == "__main__":
    unittest.main()
