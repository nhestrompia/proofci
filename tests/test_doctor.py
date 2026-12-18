"""`proofci doctor` is deterministic, machine-readable and strictly read-only."""

import ast
import io
import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import check as check_mod  # noqa: E402
from proofci import cli, doctor  # noqa: E402
from proofci import init as init_mod  # noqa: E402


def run_cli(*args):
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        status = cli.main(list(args))
    return status, out.getvalue(), err.getvalue()


def quiet_environment():
    return mock.patch.multiple(doctor,
                               _host_checks=mock.Mock(return_value=[]),
                               _toolchain_checks=mock.Mock(return_value=[]))


def workflow(ref=init_mod.ACTION_REF, trigger="pull_request_target"):
    return f"""name: ProofCI
on:
  {trigger}:
permissions:
  contents: read
jobs:
  proofci:
    runs-on: ubuntu-latest
    steps:
      - uses: {ref}
"""


def make_workflow(root, text=None):
    directory = root / ".github" / "workflows"
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "proofci.yml").write_text(text if text is not None else workflow())


def make_ts(root, adopted=True, lockfile=True):
    (root / "package.json").write_text('{"name":"acme","private":true}\n')
    if lockfile:
        (root / "package-lock.json").write_text('{"name":"acme","lockfileVersion":3}\n')
    if not adopted:
        return
    (root / "proofci.yaml").write_text(
        "version: 1\nlanguage: typescript\npackage: .\nlean: proofci\ntargets:\n"
        "  - id: fee\n    function: src/fee.ts::fee\n    guarantees: [{id: spec, theorem: fee_spec}]\n")
    (root / "proofci").mkdir()
    (root / "proofci" / "Contract.lean").write_text("theorem fee_spec : True := by sorry\n")
    (root / "proofci" / "Proofs.lean").write_text("-- proofs\n")
    make_workflow(root)


def make_rust(root, adopted=True, lockfile=True):
    (root / "Cargo.toml").write_text('[package]\nname = "acme"\n[lib]\npath = "src/lib.rs"\n')
    if lockfile:
        (root / "Cargo.lock").write_text("# lock\n")
    if not adopted:
        return
    (root / "proofci.yaml").write_text(
        "version: 1\ncrate: .\nlean: proofci\ntargets:\n"
        "  - id: fee\n    function: acme::fee\n    guarantees: [{id: spec, theorem: fee_spec}]\n")
    (root / "proofci").mkdir()
    (root / "proofci" / "Contract.lean").write_text("theorem fee_spec : True := by sorry\n")
    (root / "proofci" / "Proofs.lean").write_text("-- proofs\n")
    make_workflow(root)


class PythonFloorTests(unittest.TestCase):
    def test_the_package_stays_parseable_at_doctors_python_310_floor(self):
        root = Path(__file__).resolve().parents[1]
        for path in sorted((root / "proofci").glob("*.py")):
            try:
                ast.parse(path.read_text(), filename=str(path), feature_version=(3, 10))
            except SyntaxError as error:
                self.fail(f"{path.name} requires syntax newer than Python 3.10: {error}")
        pyproject = (root / "pyproject.toml").read_text()
        self.assertIn('requires-python = ">=3.10"', pyproject)
        self.assertIn("python_version < '3.11'", pyproject)


class DoctorRepoTests(unittest.TestCase):
    def doctor(self, root, *extra):
        with quiet_environment():
            return run_cli("doctor", "--repo", str(root), *extra)

    def document(self, root, *extra):
        status, out, err = self.doctor(root, "--json", *extra)
        return status, json.loads(out), err

    def test_clean_typescript_adoption_has_no_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_ts(root)
            status, data, err = self.document(root)
        self.assertEqual(status, 0, err)
        self.assertTrue(data["ok"])
        self.assertEqual(data["summary"]["error"], 0)
        by_id = {item["id"]: item for item in data["checks"]}
        for check_id in ("repo.manifest", "repo.contract", "repo.proofs", "repo.lockfile", "repo.workflow"):
            self.assertEqual(by_id[check_id]["status"], "ok", by_id[check_id])
        self.assertIn("typescript", by_id["repo.manifest"]["summary"])

    def test_clean_rust_adoption_has_no_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_rust(root)
            status, data, err = self.document(root)
        self.assertEqual(status, 0, err)
        self.assertTrue(data["ok"])
        by_id = {item["id"]: item for item in data["checks"]}
        self.assertEqual(by_id["repo.lockfile"]["status"], "ok")
        self.assertIn("rust", by_id["repo.manifest"]["summary"])

    def test_unadopted_typescript_repo_recommends_the_exact_init_command(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_ts(root, adopted=False)
            status, data, _ = self.document(root)
        self.assertEqual(status, 0)
        item = next(item for item in data["checks"] if item["id"] == "repo.manifest")
        self.assertEqual(item["status"], "warn")
        self.assertIn("unadopted", item["summary"])
        self.assertEqual(item["fix"], "proofci init --repo . --json")

    def test_unadopted_nested_typescript_package_recommends_its_package(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "pkg").mkdir()
            (root / "pkg" / "package.json").write_text('{"name":"acme"}\n')
            status, data, _ = self.document(root)
        self.assertEqual(status, 0)
        item = next(item for item in data["checks"] if item["id"] == "repo.manifest")
        self.assertEqual(item["fix"], "proofci init --repo . --package pkg --json")

    def test_unadopted_rust_repo_recommends_explicit_targets(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_rust(root, adopted=False)
            status, data, _ = self.document(root)
        self.assertEqual(status, 0)
        item = next(item for item in data["checks"] if item["id"] == "repo.manifest")
        self.assertEqual(item["status"], "warn")
        self.assertEqual(item["fix"], "proofci init --repo . --crate . --targets crate::function,... --json")

    def test_broken_manifest_is_an_error_without_a_traceback(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "proofci.yaml").write_text("version: 1\ntargets: nope\n")
            status, data, err = self.document(root)
            human_status, human, human_err = self.doctor(root)
        self.assertEqual(status, 1)
        item = next(item for item in data["checks"] if item["id"] == "repo.manifest")
        self.assertEqual(item["status"], "error")
        self.assertIn("invalid", item["summary"])
        self.assertNotIn("Traceback", err + human_err + human)
        self.assertEqual(human_status, 1)
        self.assertIn("[error] repo.manifest", human)

    def test_workspace_root_lockfile_counts_for_a_nested_package(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "pkg").mkdir()
            (root / "pkg" / "package.json").write_text('{"name":"acme"}\n')
            (root / "package-lock.json").write_text('{"lockfileVersion":3}\n')
            (root / "proofci.yaml").write_text(
                "version: 1\nlanguage: typescript\npackage: pkg\nlean: proofci\ntargets:\n"
                "  - id: fee\n    function: src/fee.ts::fee\n    guarantees: [{id: spec, theorem: fee_spec}]\n")
            (root / "proofci").mkdir()
            (root / "proofci" / "Contract.lean").write_text("theorem fee_spec : True := by sorry\n")
            (root / "proofci" / "Proofs.lean").write_text("-- proofs\n")
            make_workflow(root)
            status, data, _ = self.document(root)
        self.assertEqual(status, 0)
        item = next(item for item in data["checks"] if item["id"] == "repo.lockfile")
        self.assertEqual(item["status"], "ok")
        self.assertEqual(item["detail"], "package-lock.json")

    def test_missing_contract_and_proofs_are_required_errors(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_ts(root)
            (root / "proofci" / "Contract.lean").unlink()
            (root / "proofci" / "Proofs.lean").unlink()
            status, data, _ = self.document(root)
        self.assertEqual(status, 1)
        by_id = {item["id"]: item for item in data["checks"]}
        self.assertEqual(by_id["repo.contract"]["status"], "error")
        self.assertEqual(by_id["repo.proofs"]["status"], "error")

    def test_plain_pull_request_and_floating_action_ref_are_warnings(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_ts(root)
            make_workflow(root, workflow("nhestrompia/proofci@main", "pull_request"))
            status, data, _ = self.document(root)
        self.assertEqual(status, 0)
        item = next(item for item in data["checks"] if item["id"] == "repo.workflow")
        self.assertEqual(item["status"], "warn")
        self.assertIn("pull_request` rather than `pull_request_target", item["detail"])
        self.assertIn("floating ref `main`", item["detail"])

    def test_malformed_workflow_yaml_is_a_warning_not_a_traceback(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_ts(root)
            make_workflow(root, "on: [pull_request_target\n  bad: [yaml")
            status, data, err = self.document(root)
        self.assertEqual(status, 0)
        item = next(item for item in data["checks"] if item["id"] == "repo.workflow")
        self.assertEqual(item["status"], "warn")
        self.assertIn("could not be parsed", item["detail"])
        self.assertNotIn("Traceback", err)

    def test_nonexistent_repo_exits_two(self):
        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "missing"
            status, out, err = run_cli("doctor", "--repo", str(missing), "--json")
        self.assertEqual(status, 2)
        self.assertEqual(out, "")
        self.assertIn("is not a directory", err)
        self.assertNotIn("Traceback", err)

    def test_symlinked_contract_cannot_escape_the_repository(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            root.mkdir()
            make_ts(root)
            outside = Path(tmp) / "outside.lean"
            outside.write_text("-- precious\n")
            (root / "proofci" / "Contract.lean").unlink()
            (root / "proofci" / "Contract.lean").symlink_to(outside)
            status, data, _ = self.document(root)
            self.assertEqual(outside.read_text(), "-- precious\n")
        self.assertEqual(status, 1)
        item = next(item for item in data["checks"] if item["id"] == "repo.contract")
        self.assertEqual(item["status"], "error")
        self.assertIn("escapes the repository", item["detail"])

    def test_read_only_guarantee_preserves_repo_paths_contents_and_mtimes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_ts(root)

            def snapshot():
                result = {}
                for base, dirs, files in os.walk(root):
                    dirs[:] = sorted(d for d in dirs if not Path(base, d).is_symlink())
                    for name in sorted(files):
                        path = Path(base, name)
                        st = path.lstat()
                        result[str(path.relative_to(root))] = (
                            st.st_mtime_ns, st.st_size, stat.S_ISLNK(st.st_mode),
                            path.read_bytes() if stat.S_ISREG(st.st_mode) else b"")
                return result

            before = snapshot()
            status, data, _ = self.document(root)
            after = snapshot()
        self.assertEqual(status, 0)
        self.assertTrue(data["ok"])
        self.assertEqual(before, after)

    def test_json_schema_and_bounded_next_actions(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "proofci.yaml").write_text("version: 1\ntargets: nope\n")
            status, data, _ = self.document(root)
        self.assertEqual(status, 1)
        self.assertEqual(data["version"], 1)
        self.assertIs(data["ok"], False)
        self.assertEqual(set(data), {"version", "ok", "summary", "checks", "next_actions"})
        self.assertLessEqual(len(data["next_actions"]), 8)
        for item in data["checks"]:
            self.assertIn(item["status"], ("ok", "warn", "error"))
            self.assertIn("category", item)
            self.assertIn("summary", item)
        json.dumps(data)


class DoctorToolchainTests(unittest.TestCase):
    def test_missing_docker_binary_is_a_clean_error(self):
        with mock.patch.object(doctor, "_host_checks", return_value=[]), \
                mock.patch.object(doctor.shutil, "which", return_value=None):
            data = doctor.diagnose()
        by_id = {item["id"]: item for item in data["checks"]}
        self.assertEqual(by_id["toolchain.docker-binary"]["status"], "error")
        self.assertEqual(by_id["toolchain.docker-daemon"]["status"], "error")
        self.assertEqual(by_id["toolchain.image"]["status"], "error")
        self.assertFalse(data["ok"])

    def test_unreachable_docker_daemon_is_bounded_and_clean(self):
        expired = subprocess.TimeoutExpired(["docker"], 3)
        with mock.patch.object(doctor, "_host_checks", return_value=[]), \
                mock.patch.object(doctor.shutil, "which", return_value="/usr/bin/docker"), \
                mock.patch.object(doctor.subprocess, "run", side_effect=expired):
            data = doctor.diagnose()
        by_id = {item["id"]: item for item in data["checks"]}
        self.assertEqual(by_id["toolchain.docker-daemon"]["status"], "error")
        self.assertIn("did not answer", by_id["toolchain.docker-daemon"]["summary"])
        self.assertEqual(by_id["toolchain.image"]["status"], "error")

    def test_missing_seccomp_is_an_error(self):
        with mock.patch.object(doctor.local, "seccomp",
                               side_effect=check_mod.ConfigError("seccomp.json not found")), \
                mock.patch.object(doctor, "_toolchain_checks", return_value=[]):
            data = doctor.diagnose()
        item = next(item for item in data["checks"] if item["id"] == "host.seccomp")
        self.assertEqual(item["status"], "error")
        self.assertIn("seccomp.json", item["summary"])

    def test_an_option_like_image_reference_is_rejected_before_docker_runs(self):
        with mock.patch.object(doctor.subprocess, "run") as run:
            status, out, err = run_cli("doctor", "--image=--help", "--json")
        self.assertEqual(status, 2)
        self.assertEqual(out, "")
        self.assertIn("image reference", err)
        run.assert_not_called()

    def test_digest_pinned_local_image_reports_cleanly_without_pulling(self):
        digest = "example/proofci@sha256:" + "a" * 64

        def fake_run(command, **kwargs):
            if command[1:3] == ["version", "--format"]:
                return subprocess.CompletedProcess(command, 0, stdout=b"27.0\n", stderr=b"")
            self.assertEqual(command[1:3], ["image", "inspect"])
            self.assertIn(digest, command)
            return subprocess.CompletedProcess(command, 0, stdout=b"sha256:image\n", stderr=b"")

        with mock.patch.object(doctor, "_host_checks", return_value=[]), \
                mock.patch.object(doctor.shutil, "which", return_value="/usr/bin/docker"), \
                mock.patch.object(doctor.subprocess, "run", side_effect=fake_run) as run:
            data = doctor.diagnose(image=digest)
        item = next(item for item in data["checks"] if item["id"] == "toolchain.image")
        self.assertEqual(item["status"], "ok")
        self.assertIn("digest-pinned", item["summary"])
        self.assertFalse(any(call.args[0][1:2] == ["pull"] for call in run.call_args_list))

    def test_floating_local_image_is_a_warning_not_a_pull(self):
        def fake_run(command, **kwargs):
            if command[1:3] == ["version", "--format"]:
                return subprocess.CompletedProcess(command, 0, stdout=b"27.0\n", stderr=b"")
            return subprocess.CompletedProcess(command, 0, stdout=b"sha256:image\n", stderr=b"")

        with mock.patch.object(doctor, "_host_checks", return_value=[]), \
                mock.patch.object(doctor.shutil, "which", return_value="/usr/bin/docker"), \
                mock.patch.object(doctor.subprocess, "run", side_effect=fake_run) as run:
            data = doctor.diagnose(image="proofci-toolchain:dev")
        item = next(item for item in data["checks"] if item["id"] == "toolchain.image")
        self.assertEqual(item["status"], "warn")
        self.assertIn("floating tag", item["summary"])
        self.assertFalse(any(call.args[0][1:2] == ["pull"] for call in run.call_args_list))


if __name__ == "__main__":
    unittest.main()
