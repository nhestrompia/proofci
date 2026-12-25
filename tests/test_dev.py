import os
import shutil
import tempfile
import unittest
import unittest.mock
from pathlib import Path

from proofci import check, dev, lean

ROOT = Path(__file__).resolve().parents[1]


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


class TranslationKeyTest(unittest.TestCase):
    """What invalidates `dev`'s translated workspace (and so the MCP server's
    warm path): the code, proofci.yaml and the toolchain, never the proofs."""

    def key_after(self, example, edit):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            shutil.copytree(ROOT / "examples" / example, repo)
            before = dev.translation_key(repo, check.load_manifest(repo))
            edit(repo)
            return before, dev.translation_key(repo, check.load_manifest(repo))

    @staticmethod
    def append(relative, text="\n-- edited\n"):
        def edit(repo):
            path = repo / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text((path.read_text() if path.exists() else "") + text)
        return edit

    def test_proof_and_contract_edits_keep_the_key(self):
        # ts-bank's package is the repository root, so its code digest covers proofci/ too.
        for example in ("ts-bank", "bank"):
            for relative in ("proofci/Proofs.lean", "proofci/Contract.lean", "proofci/views/Bank.lean",
                             "proofci/gaps.jsonl", "proofci/mutants/src/ledger.ts/f/m.ts"):
                before, after = self.key_after(example, self.append(relative))
                self.assertEqual(before, after, (example, relative))

    def test_code_manifest_and_toolchain_changes_change_the_key(self):
        before, after = self.key_after("ts-bank", self.append("src/ledger.ts", "\n// edited\n"))
        self.assertNotEqual(before, after)
        before, after = self.key_after("bank", self.append("src/lib.rs", "\n// edited\n"))
        self.assertNotEqual(before, after)
        before, after = self.key_after("ts-bank", self.append("proofci.yaml", "\n# edited\n"))
        self.assertNotEqual(before, after)
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            shutil.copytree(ROOT / "examples" / "ts-bank", repo)
            manifest = check.load_manifest(repo)
            before = dev.translation_key(repo, manifest)
            with unittest.mock.patch.object(dev, "toolchain_fingerprint", return_value="another toolchain"):
                self.assertNotEqual(dev.translation_key(repo, manifest), before)


if __name__ == "__main__":
    unittest.main()
