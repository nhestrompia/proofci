"""Runtime pruning keeps Lake's artifact contract while removing unread bytes."""

import io
import tempfile
import unittest
from pathlib import Path
from contextlib import redirect_stdout

from toolchain import runtime_prune


class RuntimePruneTests(unittest.TestCase):
    def make_tree(self):
        root = Path(self.temp.name)
        ir = root / "pkg" / ".lake" / "build" / "ir" / "Mathlib" / "Data"
        lib = root / "pkg" / ".lake" / "build" / "lib" / "lean" / "Mathlib" / "Data"
        ir.mkdir(parents=True)
        lib.mkdir(parents=True)
        (ir / "List.c").write_text("generated c" * 100)
        (ir / "List.setup.json").write_text("{}")
        (lib / "List.ilean").write_bytes(b"editor metadata" * 100)
        (lib / "List.ilean.hash").write_text("trusted-hash")
        (lib / "List.olean").write_bytes(b"proof data")
        (root / "pkg" / "native.c").write_text("source or plugin c")
        (root / "cache").write_bytes(b"x" * 100)
        return root

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()

    def tearDown(self):
        self.temp.cleanup()

    def test_sentinels_keep_files_and_unread_build_data_is_removed(self):
        root = self.make_tree()
        with redirect_stdout(io.StringIO()):
            stats = runtime_prune.prepare(root, [Path("cache")])
        self.assertEqual((root / "pkg/.lake/build/ir/Mathlib/Data/List.c").read_bytes(), b"")
        self.assertEqual((root / "pkg/.lake/build/lib/lean/Mathlib/Data/List.ilean").read_bytes(), b"")
        self.assertFalse((root / "pkg/.lake/build/ir/Mathlib/Data/List.setup.json").exists())
        self.assertFalse((root / "cache").exists())
        self.assertEqual((root / "pkg/native.c").read_text(), "source or plugin c")
        self.assertEqual((root / "pkg/.lake/build/lib/lean/Mathlib/Data/List.olean").read_bytes(), b"proof data")
        self.assertEqual((root / "pkg/.lake/build/lib/lean/Mathlib/Data/List.ilean.hash").read_text(), "trusted-hash")
        self.assertEqual(stats["ilean_files"], 1)
        self.assertEqual(stats["c_files"], 1)
        self.assertEqual(stats["setup_files"], 1)
        self.assertGreater(stats["sentinel_bytes"], 0)
        self.assertGreater(stats["dropped_bytes"], 0)

    def test_drop_paths_cannot_escape_the_tree(self):
        root = self.make_tree()
        (root / "alias").symlink_to(root / "pkg", target_is_directory=True)
        for relative in (Path("."), Path("/tmp/x"), Path("../x"), Path("alias/native.c")):
            with self.assertRaises(ValueError):
                runtime_prune.prepare(root, [relative])

    def test_dangling_symlink_can_be_dropped(self):
        root = self.make_tree()
        link = root / "obsolete"
        link.symlink_to(root / "missing")
        with redirect_stdout(io.StringIO()):
            runtime_prune.prepare(root, [Path("obsolete")])
        self.assertFalse(link.is_symlink())

    def test_missing_drop_path_is_an_error(self):
        root = self.make_tree()
        with self.assertRaises(FileNotFoundError):
            runtime_prune.prepare(root, [Path("missing")])


if __name__ == "__main__":
    unittest.main()
