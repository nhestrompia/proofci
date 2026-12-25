"""`proofci skill`: the skill ships with the CLI, in every place the CLI is
installed, byte-for-byte equal to docs/skills/proofci/."""

import fnmatch
import importlib.util
import io
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
import zipfile
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import proofci  # noqa: E402
from proofci import cli, skill  # noqa: E402

try:
    import tomllib
except ImportError:  # Python 3.10
    import tomli as tomllib

SOURCE = ROOT / "docs" / "skills" / "proofci"


def source_files():
    return sorted(str(p.relative_to(SOURCE)) for p in SOURCE.rglob("*") if p.is_file())


def data_files_copy(prefix: Path):
    """Lay down pyproject's data-files exactly as setuptools does (each glob's
    matches flattened into its target directory) under `prefix`."""
    data = tomllib.loads((ROOT / "pyproject.toml").read_text())["tool"]["setuptools"]["data-files"]
    for target, patterns in data.items():
        for pattern in patterns:
            for match in sorted(ROOT.glob(pattern)):
                if match.is_file():
                    dest = prefix / target / match.name
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(match, dest)


def run_cli(*argv):
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        status = cli.main(list(argv))
    return status, out.getvalue(), err.getvalue()


class PackagingTests(unittest.TestCase):
    def test_version_matches_pyproject(self):
        project = tomllib.loads((ROOT / "pyproject.toml").read_text())["project"]
        self.assertEqual(proofci.__version__, project["version"])

    def test_installed_data_files_equal_the_docs_copy(self):
        with tempfile.TemporaryDirectory() as tmp:
            prefix = Path(tmp)
            data_files_copy(prefix)
            installed = prefix / "proofci-runtime" / "docs" / "skills" / "proofci"
            self.assertEqual(sorted(str(p.relative_to(installed)) for p in installed.rglob("*") if p.is_file()),
                             source_files())
            for relative in source_files():
                self.assertEqual((installed / relative).read_bytes(), (SOURCE / relative).read_bytes(), relative)
            # And the CLI finds that copy when the checkout copy is absent.
            with mock.patch.object(skill, "SKILL_CANDIDATES", (prefix / "missing", installed)):
                self.assertEqual(skill.skill_dir(), installed)
                self.assertEqual(skill.read()[1], (SOURCE / "SKILL.md").read_text())

    def test_toolchain_images_copy_the_whole_skill(self):
        for dockerfile in ("toolchain/Dockerfile", "toolchain/Release.Dockerfile"):
            text = (ROOT / dockerfile).read_text()
            self.assertIn("COPY docs/skills/proofci /opt/proofci/docs/skills/proofci", text, dockerfile)
        # .dockerignore is an allowlist: every skill file must survive it.
        rules = [line.strip() for line in (ROOT / ".dockerignore").read_text().splitlines()
                 if line.strip() and not line.startswith("#")]
        for relative in source_files():
            path = f"docs/skills/proofci/{relative}"
            included = False
            for rule in rules:
                negate = rule.startswith("!")
                pattern = rule[1:] if negate else rule
                parts = path.split("/")
                hit = any(fnmatch.fnmatchcase("/".join(parts[:n]), pattern) for n in range(1, len(parts) + 1))
                if hit:
                    included = negate
            self.assertTrue(included, f"{path} is excluded from the image build context")
        self.assertIn(Path("/opt/proofci/docs/skills/proofci"), skill.SKILL_CANDIDATES)

    @unittest.skipUnless(importlib.util.find_spec("setuptools"), "setuptools is not installed")
    def test_built_wheel_carries_the_skill(self):
        with tempfile.TemporaryDirectory() as tmp:
            done = subprocess.run([sys.executable, "-m", "pip", "wheel", str(ROOT), "--no-deps",
                                   "--no-build-isolation", "-w", tmp, "-q"], capture_output=True, text=True)
            self.assertEqual(done.returncode, 0, done.stderr)
            wheel = next(Path(tmp).glob("*.whl"))
            prefix = f"proofci-{proofci.__version__}.data/data/proofci-runtime/docs/skills/proofci/"
            with zipfile.ZipFile(wheel) as archive:
                packaged = {name[len(prefix):]: archive.read(name)
                            for name in archive.namelist() if name.startswith(prefix)}
            self.assertEqual(sorted(packaged), source_files())
            for relative, data in packaged.items():
                self.assertEqual(data, (SOURCE / relative).read_bytes(), relative)


class CommandTests(unittest.TestCase):
    def test_prints_skill_md(self):
        status, out, _ = run_cli("skill")
        self.assertEqual(status, 0)
        self.assertEqual(out, (SOURCE / "SKILL.md").read_text().rstrip("\n") + "\n")

    def test_prints_one_reference(self):
        for name in ("commands", "commands.md"):
            status, out, _ = run_cli("skill", "--reference", name)
            self.assertEqual(status, 0)
            self.assertEqual(out, (SOURCE / "reference" / "commands.md").read_text().rstrip("\n") + "\n")

    def test_unknown_reference_lists_the_names(self):
        status, _, err = run_cli("skill", "--reference", "../SKILL")
        self.assertEqual(status, 2)
        self.assertIn("available: commands", err)

    def test_json_document(self):
        status, out, _ = run_cli("skill", "--json")
        self.assertEqual(status, 0)
        data = json.loads(out)
        self.assertEqual(data["proofci_version"], proofci.__version__)
        self.assertEqual(data["name"], "SKILL.md")
        self.assertIn("commands", data["references"])

    def test_install_writes_then_reports_unchanged(self):
        with tempfile.TemporaryDirectory() as tmp:
            skills = Path(tmp) / ".claude" / "skills"
            status, out, _ = run_cli("skill", "--install", str(skills), "--json")
            self.assertEqual(status, 0)
            data = json.loads(out)
            target = skills / "proofci"
            self.assertEqual(data["target"], str(target))
            self.assertEqual({entry["action"] for entry in data["files"]}, {"written"})
            for relative in source_files():
                self.assertEqual((target / relative).read_bytes(), (SOURCE / relative).read_bytes())
            status, out, _ = run_cli("skill", "--install", str(target), "--json")
            self.assertEqual(status, 0)
            self.assertEqual({entry["action"] for entry in json.loads(out)["files"]}, {"unchanged"})

    def test_install_never_clobbers_without_force(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "proofci"
            (target / "reference").mkdir(parents=True)
            (target / "SKILL.md").write_text("my own notes\n")
            status, _, err = run_cli("skill", "--install", str(target))
            self.assertEqual(status, 1)
            self.assertIn("refused", err)
            self.assertIn("nothing was written", err)
            self.assertEqual((target / "SKILL.md").read_text(), "my own notes\n")
            self.assertEqual(list((target / "reference").iterdir()), [])  # all or nothing
            status, out, _ = run_cli("skill", "--install", str(target), "--force", "--json")
            self.assertEqual(status, 0)
            actions = {entry["path"]: entry["action"] for entry in json.loads(out)["files"]}
            self.assertEqual(actions[str(target / "SKILL.md")], "overwritten")
            self.assertEqual((target / "SKILL.md").read_bytes(), (SOURCE / "SKILL.md").read_bytes())

    def test_install_never_writes_through_a_symlink(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            elsewhere = tmp / "elsewhere"
            elsewhere.mkdir()
            target = tmp / "skills" / "proofci"
            target.mkdir(parents=True)
            (target / "reference").symlink_to(elsewhere)
            status, out, _ = run_cli("skill", "--install", str(target), "--force", "--json")
            self.assertEqual(status, 1)
            self.assertFalse(json.loads(out)["ok"])
            self.assertEqual(list(elsewhere.iterdir()), [])
            self.assertFalse((target / "SKILL.md").exists())


if __name__ == "__main__":
    unittest.main()
