import os
import tempfile
import unittest
from pathlib import Path

from proofci import dev, lean


class FreshDirTest(unittest.TestCase):
    def test_a_directory_that_cannot_be_removed_is_renamed_aside(self):
        # The failure the pilots hit: a `lean/` dir a container left owned by
        # another uid can't be rmtree'd, and a plain mkdir then raised
        # FileExistsError.
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "lean"
            stuck = path / "stuck"
            stuck.mkdir(parents=True)
            (stuck / "file").write_text("x")
            stuck.chmod(0)
            dev._fresh_dir(path)
            self.assertEqual(list(path.iterdir()), [])
            stale = Path(tmp) / f"lean.stale-{os.getpid()}"
            self.assertTrue(stale.is_dir())
            (stale / "stuck").chmod(0o755)

    def test_a_missing_parent_is_created(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "a" / "b"
            dev._fresh_dir(path)
            self.assertTrue(path.is_dir())


class AssembleTest(unittest.TestCase):
    def test_assembling_over_an_existing_workspace_is_allowed(self):
        # `docker -w /tmp/proofci-dev/lean` (or a reused volume) makes the dir
        # before `dev` does — assembling must not fail on it.
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            aeneas = tmp / "aeneas"
            aeneas.mkdir()
            (aeneas / "lake-manifest.json").write_text('{"version": 1, "packages": []}\n')
            os.environ["PROOFCI_AENEAS_LEAN"] = str(aeneas)
            self.addCleanup(os.environ.pop, "PROOFCI_AENEAS_LEAN")
            contract = tmp / "contract"
            contract.mkdir()
            (contract / "Contract.lean").write_text("theorem x : True := trivial\n")
            view = tmp / "View.lean"
            view.write_text("def f : Nat := 1\n")
            (tmp / "lean").mkdir()   # exists, but empty
            lean.assemble(tmp / "lean", view, "M", contract, tmp / "proofs")
            self.assertTrue((tmp / "lean" / "M.lean").is_file())

    def test_assembling_over_leftovers_is_refused(self):
        # A non-empty root means stale Proofs/Contract/.lake would be compiled
        # alongside the new sources — fail loudly instead of mixing runs.
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            aeneas = tmp / "aeneas"
            aeneas.mkdir()
            (aeneas / "lake-manifest.json").write_text('{"version": 1, "packages": []}\n')
            os.environ["PROOFCI_AENEAS_LEAN"] = str(aeneas)
            self.addCleanup(os.environ.pop, "PROOFCI_AENEAS_LEAN")
            contract = tmp / "contract"
            contract.mkdir()
            (contract / "Contract.lean").write_text("theorem x : True := trivial\n")
            view = tmp / "View.lean"
            view.write_text("def f : Nat := 1\n")
            stale = tmp / "lean"
            stale.mkdir()
            (stale / "stale.txt").write_text("leftover\n")
            with self.assertRaises(FileExistsError):
                lean.assemble(stale, view, "M", contract, tmp / "proofs")


if __name__ == "__main__":
    unittest.main()
