"""Prepared-proof bundle format, validation, CLI and action wiring."""

import gzip
import io
import json
import os
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "action"))

import run as action_run  # noqa: E402
from proofci import cli, prepared, prepare_host  # noqa: E402

META = {"exporter": {"name": "leanexport", "version": "3.1.0"},
        "format": {"version": "3.1.0"}, "lean": {"version": "4.35.0", "commit": "abc"}}
THEOREMS = ["fee_capped", "transfer_conserves"]
CONTEXT = {"language": "rust", "manifest_sha256": "a" * 64, "contract_sha256": "b" * 64,
           "candidate_manifest_sha256": "a" * 64, "candidate_contract_sha256": "b" * 64,
           "proofs_sha256": "c" * 64, "translation_sha256": "d" * 64,
           "theorems_sha256": prepared.json_digest(THEOREMS),
           "comparator_sha256": prepared.json_digest({"axioms": []})}


def export_bytes(payload=b"proof\n"):
    return json.dumps({"meta": META}, separators=(",", ":")).encode() + b"\n" + payload


class BundleTests(unittest.TestCase):
    def write(self, directory, export=None, context=None, challenge="c" * 64):
        path = Path(directory) / "prepared-proof.tar.gz"
        prepared.write_bundle(path, context=context or CONTEXT, input_sha256="input",
                              challenge_sha256=challenge, export=export or export_bytes(),
                              theorems=THEOREMS, export_meta=META)
        return path

    def test_write_is_deterministic_and_read_validates_the_round_trip(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = self.write(tmp)
            first = path.read_bytes()
            written = prepared.write_bundle(path, context=CONTEXT, input_sha256="input",
                                            challenge_sha256="c" * 64, export=export_bytes(),
                                            theorems=THEOREMS, export_meta=META)
            self.assertTrue(written["unchanged"])
            self.assertEqual(path.read_bytes(), first)
            bundle = prepared.read_bundle(path)
            self.assertEqual(bundle.manifest["format"], prepared.FORMAT)
            self.assertEqual(bundle.export, export_bytes())
            self.assertEqual(bundle.manifest["solution"]["sha256"], prepared.hashlib.sha256(export_bytes()).hexdigest())
            self.assertEqual(bundle.manifest["solution"]["export_meta"], META)

    def test_fresh_stale_and_unsupported_assessment_are_distinct(self):
        with tempfile.TemporaryDirectory() as tmp:
            bundle = prepared.read_bundle(self.write(tmp))
            state, reasons = prepared.assess_bundle(bundle, CONTEXT, "c" * 64, META, THEOREMS)
            self.assertEqual((state, reasons), ("fresh", []))

            changed = {**CONTEXT, "translation_sha256": "e" * 64}
            state, reasons = prepared.assess_bundle(bundle, changed, "c" * 64, META, THEOREMS)
            self.assertEqual(state, prepared.BUNDLE_STALE)
            self.assertIn("translation_sha256 changed", reasons)

            old_meta = {**META, "lean": {**META["lean"], "version": "4.34.0"}}
            state, reasons = prepared.assess_bundle(bundle, CONTEXT, "c" * 64, old_meta, THEOREMS)
            self.assertEqual(state, prepared.BUNDLE_UNSUPPORTED)
            self.assertIn("different Lean/exporter toolchain", reasons[0])

            state, reasons = prepared.assess_bundle(bundle, CONTEXT, "f" * 64, META, THEOREMS)
            self.assertEqual(state, prepared.BUNDLE_STALE)
            self.assertIn("challenge export changed", reasons[0])

    def test_corrupted_gzip_is_invalid_never_verification_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = self.write(tmp)
            data = bytearray(path.read_bytes())
            data[len(data) // 2] ^= 1
            path.write_bytes(data)
            with self.assertRaises(prepared.PreparedError) as caught:
                prepared.read_bundle(path)
            self.assertEqual(caught.exception.code, prepared.BUNDLE_INVALID)

    def test_manifest_solution_hash_mismatch_is_invalid(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = self.write(tmp)
            bundle = prepared.read_bundle(path)
            bad = bundle.export[:-1] + bytes([bundle.export[-1] ^ 1])
            prepared.write_bundle(path, context=CONTEXT, input_sha256="input",
                                  challenge_sha256="c" * 64, export=bad,
                                  theorems=THEOREMS, export_meta=META)
            # write_bundle itself keeps the hash truthful, so tamper with the manifest in-place.
            tar_data = gzip.decompress(path.read_bytes())
            with tarfile.open(fileobj=io.BytesIO(tar_data)) as tf:
                manifest = json.loads(tf.extractfile("manifest.json").read())
                export = tf.extractfile("solution.ndjson").read()
            manifest["solution"]["sha256"] = "0" * 64
            out = io.BytesIO()
            with tarfile.open(fileobj=out, mode="w") as tf:
                raw = json.dumps(manifest).encode()
                for name, data in (("manifest.json", raw), ("solution.ndjson", export)):
                    info = tarfile.TarInfo(name)
                    info.size = len(data)
                    tf.addfile(info, io.BytesIO(data))
            path.write_bytes(gzip.compress(out.getvalue(), mtime=0))
            with self.assertRaises(prepared.PreparedError) as caught:
                prepared.read_bundle(path)
            self.assertEqual(caught.exception.code, prepared.BUNDLE_INVALID)
            self.assertIn("hash", caught.exception.message)

    def test_compressed_and_expanded_sizes_are_bounded(self):
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(prepared, "MAX_BUNDLE_BYTES", 100), \
                mock.patch.object(prepared, "MAX_EXPORT_BYTES", 10):
            with self.assertRaises(prepared.PreparedError) as caught:
                self.write(tmp, export=export_bytes(b"x" * 100))
            self.assertEqual(caught.exception.code, prepared.BUNDLE_UNSUPPORTED)

    def test_missing_bundle_has_a_stable_actionable_diagnostic(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(prepared.PreparedError) as caught:
                prepared.read_bundle(Path(tmp) / "prepared-proof.tar.gz")
            error = caught.exception
            self.assertEqual(error.code, prepared.BUNDLE_MISSING)
            self.assertEqual(error.diagnostic()["category"], "bundle-fallback")
            self.assertIn("proofci prepare", error.diagnostic()["action"])


class DiagnosticTests(unittest.TestCase):
    def test_prepare_export_cli_returns_machine_readable_errors(self):
        error = prepared.PreparedError(
            prepared.PROOF_FAILED, "the proof does not build", action=prepared.DEV_ACTION, status=1,
            details={"file": "Proofs.lean", "line": 12, "column": 3, "goal": "⊢ x = x"})
        with mock.patch.object(prepared, "prepare_export", side_effect=error), \
                mock.patch("sys.stdout", new_callable=io.StringIO) as stdout, \
                mock.patch("sys.stderr", new_callable=io.StringIO):
            status = cli.main(["prepare-export", "--repo", ".", "--work-dir", "/tmp/work"])
        self.assertEqual(status, 1)
        data = json.loads(stdout.getvalue())
        self.assertFalse(data["ok"])
        first = data["diagnostics"][0]
        self.assertEqual(first["code"], "proof-failed")
        self.assertEqual(first["file"], "Proofs.lean")
        self.assertEqual(first["line"], 12)
        self.assertEqual(first["goal"], "⊢ x = x")
        self.assertIn("proofci dev", first["action"])

    def test_report_diagnostics_distinguish_fallback_from_rejection(self):
        fallback = prepared.diagnostic(prepared.BUNDLE_STALE, "bundle-fallback", "stale")
        rejection = prepared.diagnostic(prepared.BUNDLE_VERIFICATION_FAILED, "verification-advisory", "rejected")
        self.assertNotEqual(fallback["category"], rejection["category"])
        self.assertEqual(fallback["code"], "bundle-stale")
        self.assertEqual(rejection["code"], "bundle-verification-failed")

    def test_checker_infrastructure_is_distinct_from_semantic_rejection(self):
        infra = type("Verdict", (), {"reason": "the comparator did not start: no CPU lane became available",
                                     "output": "no CPU lane became available", "timed_out": True})()
        semantic = type("Verdict", (), {"reason": "the Lean kernel rejects the proof",
                                        "output": "kernel rejected the solution", "timed_out": False})()
        unknown = type("Verdict", (), {"reason": "the proof of `x` states something different from the contract",
                                       "output": "statements do not match", "timed_out": False})()
        self.assertTrue(prepared.verdict_infrastructure(infra))
        self.assertFalse(prepared.verdict_infrastructure(semantic))
        self.assertFalse(prepared.verdict_infrastructure(unknown))
        self.assertEqual(prepared.category_for(prepared.PREPARED_CHECKER_ERROR), "checker-infrastructure")
        self.assertEqual(prepared.category_for(prepared.BUNDLE_VERIFICATION_FAILED), "verification-advisory")


class HostSetupTests(unittest.TestCase):
    def _copy_repo(self, root):
        repo = Path(root) / "repo"
        import shutil
        shutil.copytree(Path(__file__).parents[1] / "examples" / "ledger", repo)
        return repo

    def _write_staged_bundle(self, command):
        mounts = [command[i + 1] for i, value in enumerate(command) if value == "-v"]
        artifact_mount = next(m for m in mounts if m.endswith(":/artifact"))
        artifact_dir = Path(artifact_mount.rsplit(":", 1)[0])
        artifact = artifact_dir / prepared.BUNDLE_NAME
        prepared.write_bundle(artifact, context=CONTEXT, input_sha256="input",
                              challenge_sha256="c" * 64, export=export_bytes(),
                              theorems=THEOREMS, export_meta=META)
        data = artifact.read_bytes()
        result = {"schema": "proofci-prepare-v1", "ok": True,
                  "bundle": {"path": f"/artifact/{prepared.BUNDLE_NAME}", "bytes": len(data),
                             "sha256": prepared.hashlib.sha256(data).hexdigest(), "unchanged": False},
                  "seconds": 0.1, "diagnostics": []}
        return result, artifact_dir

    def _fake_docker(self, commands, artifacts=None):
        def docker(command, **kwargs):
            commands.append(command)
            if command[:2] == ["docker", "run"] and "prepare-export" in command:
                result, artifact_dir = self._write_staged_bundle(command)
                if artifacts is not None:
                    artifacts.append(artifact_dir)
                return mock.Mock(returncode=0, stdout=json.dumps(result), stderr="")
            return mock.Mock(returncode=0, stdout="", stderr="")
        return docker

    def test_setup_none_requires_the_explicit_image(self):
        missing = mock.Mock(returncode=1)
        with mock.patch.object(prepare_host.subprocess, "run", return_value=missing):
            with self.assertRaises(prepare_host.SetupError) as caught:
                prepare_host.ensure_toolchain("missing-image", "none", lambda _text: None)
        self.assertIn("not installed", str(caught.exception))

    def test_pull_verifies_provenance_before_pulling_the_resolved_digest(self):
        calls = []

        def run(command, **kwargs):
            calls.append(command)
            if command[:3] == ["git", "-C", "/root"]:
                return mock.Mock(returncode=0, stdout="")
            return mock.Mock(returncode=0, stdout="", stderr="")

        root = Path("/root")
        with mock.patch.object(prepare_host, "_toolkit_root", return_value=root),                 mock.patch.object(prepare_host, "published_image",
                                  return_value=(["ghcr.io/o/proofci-toolchain:abc-rust"],
                                                ("a" * 40, "o/proofci"))),                 mock.patch.object(prepare_host, "verify_published",
                                  return_value="ghcr.io/o/proofci-toolchain@sha256:abc") as verify,                 mock.patch.object(prepare_host.subprocess, "run", side_effect=run):
            image, state = prepare_host.ensure_toolchain(None, "pull", lambda _text: None, variant="rust")
        self.assertEqual((image, state), ("ghcr.io/o/proofci-toolchain@sha256:abc", "pulled"))
        self.assertEqual(verify.call_args.args[1:], ("a" * 40, "o/proofci"))
        self.assertIn(["docker", "pull", "ghcr.io/o/proofci-toolchain@sha256:abc"], calls)

    def test_auto_without_a_dockerfile_never_reuses_unverified_dev(self):
        with tempfile.TemporaryDirectory() as tmp:
            def run(command, **kwargs):
                if command[:2] == ["docker", "image"]:
                    raise AssertionError("auto setup inspected the unverified local image")
                return mock.Mock(returncode=1, stdout="", stderr="")

            with mock.patch.object(prepare_host, "_toolkit_root", return_value=Path(tmp)),                     mock.patch.object(prepare_host, "published_image", return_value=([], None)),                     mock.patch.object(prepare_host.subprocess, "run", side_effect=run):
                with self.assertRaises(prepare_host.SetupError) as caught:
                    prepare_host.ensure_toolchain(None, "auto", lambda _text: None)
        self.assertIn("Dockerfile is not available", str(caught.exception))
        self.assertIn("--setup none", caught.exception.action)
        self.assertIn("explicitly unverified", caught.exception.action)

    def test_prepare_isolates_staging_preserves_vendor_and_installs_the_artifact(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            repo = self._copy_repo(tmp)
            vendor = tmp / "vendor with spaces"
            vendor.mkdir()
            sentinel = vendor / "keep me.txt"
            sentinel.write_text("do not delete")
            work = tmp / "work"
            work.mkdir()
            work_sentinel = work / "unrelated.txt"
            work_sentinel.write_text("do not delete")
            vendor_mode = vendor.stat().st_mode & 0o777
            work_mode = work.stat().st_mode & 0o777
            commands = []
            with mock.patch.object(prepare_host, "ensure_toolchain", return_value=("image", "present")),                     mock.patch.object(prepare_host.subprocess, "run", side_effect=self._fake_docker(commands)):
                status = prepare_host.run(repo, "image", setup="none", work_dir=work, vendor=vendor,
                                          fetch_deps=True, as_json=False, err=lambda _text: None)
            self.assertEqual(status, 0)
            self.assertEqual(sentinel.read_text(), "do not delete")
            self.assertEqual(work_sentinel.read_text(), "do not delete")
            self.assertEqual(vendor.stat().st_mode & 0o777, vendor_mode)
            self.assertEqual(work.stat().st_mode & 0o777, work_mode)
            self.assertEqual([p.name for p in work.iterdir()], ["unrelated.txt"])
            out = repo / "proofci" / prepared.BUNDLE_NAME
            self.assertTrue(out.is_file())
            prepared.read_bundle(out)

            prepare_command = next(c for c in commands if "prepare-export" in c)
            mounts = [prepare_command[i + 1] for i, value in enumerate(prepare_command) if value == "-v"]
            self.assertIn(f"{repo.resolve()}:/repo:ro", mounts)
            self.assertNotIn(f"{repo}:/repo", mounts)
            self.assertTrue(any(m.endswith(":/vendor:ro") for m in mounts))
            self.assertTrue(any(m.endswith(":/artifact") for m in mounts))
            self.assertTrue(any(m.endswith(":/work") for m in mounts))
            self.assertTrue(any(m.endswith(":/proofci-host:ro") for m in mounts))
            self.assertIn("--network", prepare_command)
            self.assertIn("none", prepare_command)
            self.assertIn("PYTHONPATH=/proofci-host", prepare_command)
            self.assertIn("--allow-external-out", prepare_command)

            fetch_command = next(c for c in commands if "fetch" in c and "prepare-export" not in c)
            fetch_mounts = [fetch_command[i + 1] for i, value in enumerate(fetch_command) if value == "-v"]
            self.assertFalse(any(m.startswith(f"{vendor}:") and not m.endswith(":ro") for m in fetch_mounts))

    def test_repeated_prepare_reports_unchanged_without_rewriting_identical_artifact(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            repo = self._copy_repo(tmp)
            commands = []
            with mock.patch.object(prepare_host, "ensure_toolchain", return_value=("image", "present")),                     mock.patch.object(prepare_host.subprocess, "run", side_effect=self._fake_docker(commands)):
                first = prepare_host.run(repo, "image", setup="none", work_dir=tmp / "work",
                                         as_json=True, err=lambda _text: None)
                out = repo / "proofci" / prepared.BUNDLE_NAME
                before = out.stat().st_mtime_ns
                with mock.patch("sys.stdout", new_callable=io.StringIO) as stdout:
                    second = prepare_host.run(repo, "image", setup="none", work_dir=tmp / "work",
                                              as_json=True, err=lambda _text: None)
            self.assertEqual((first, second), (0, 0))
            result = json.loads(stdout.getvalue())
            self.assertTrue(result["bundle"]["unchanged"])
            self.assertEqual(out.stat().st_mtime_ns, before)

    def test_concurrent_invocations_use_independent_staging(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            repo = self._copy_repo(tmp)
            commands = []
            artifact_dirs = []
            with mock.patch.object(prepare_host, "ensure_toolchain", return_value=("image", "present")),                     mock.patch.object(prepare_host.subprocess, "run",
                                      side_effect=self._fake_docker(commands, artifact_dirs)):
                from concurrent.futures import ThreadPoolExecutor
                with ThreadPoolExecutor(max_workers=2) as pool:
                    statuses = list(pool.map(
                        lambda _index: prepare_host.run(repo, "image", setup="none", work_dir=tmp / "work",
                                                        as_json=False, err=lambda _text: None), range(2)))
            self.assertEqual(statuses, [0, 0])
            self.assertEqual(len(set(artifact_dirs)), 2)
            prepared.read_bundle(repo / "proofci" / prepared.BUNDLE_NAME)

    def test_container_result_digest_is_verified_before_installing(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            repo = self._copy_repo(tmp)

            def docker(command, **kwargs):
                if command[:2] == ["docker", "run"] and "prepare-export" in command:
                    result, _artifact_dir = self._write_staged_bundle(command)
                    result["bundle"]["sha256"] = "0" * 64
                    return mock.Mock(returncode=0, stdout=json.dumps(result), stderr="")
                return mock.Mock(returncode=0, stdout="", stderr="")

            with mock.patch.object(prepare_host, "ensure_toolchain", return_value=("image", "present")),                     mock.patch.object(prepare_host.subprocess, "run", side_effect=docker):
                with self.assertRaises(prepare_host.SetupError) as caught:
                    prepare_host.run(repo, "image", setup="none", work_dir=tmp / "work", err=lambda _text: None)
            self.assertIn("digest", str(caught.exception))
            self.assertFalse((repo / "proofci" / prepared.BUNDLE_NAME).exists())

    def test_symlinked_output_is_rejected_before_any_container_run(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            repo = self._copy_repo(tmp)
            outside = tmp / "outside.tar.gz"
            outside.write_bytes(b"keep")
            out = repo / "proofci" / prepared.BUNDLE_NAME
            out.symlink_to(outside)
            with mock.patch.object(prepare_host, "ensure_toolchain", return_value=("image", "present")),                     mock.patch.object(prepare_host.subprocess, "run") as run:
                with self.assertRaises(Exception) as caught:
                    prepare_host.run(repo, "image", setup="none", out=out, err=lambda _text: None)
            self.assertIn("symbolic link", str(caught.exception))
            run.assert_not_called()
            self.assertEqual(outside.read_bytes(), b"keep")


class ActionWiringTests(unittest.TestCase):
    def test_prepared_proofs_is_opt_in_and_reaches_the_checker(self):
        import yaml
        action = yaml.safe_load(Path(__file__).parents[1].joinpath("action.yml").read_text())
        self.assertEqual(action["inputs"]["prepared-proofs"]["default"], "false")
        envs = [step.get("env", {}) for step in action["runs"]["steps"] if step.get("run") == 'python3 "$GITHUB_ACTION_PATH/action/run.py"']
        self.assertTrue(envs)
        self.assertTrue(all(env.get("PROOFCI_PREPARED") == "${{ inputs.prepared-proofs }}" for env in envs))

        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            commands = []

            def docker(command):
                commands.append(command)
                return mock.Mock(returncode=0)

            with mock.patch.object(action_run, "WORK", tmp / ".proofci"), \
                    mock.patch.dict(os.environ, {"IMAGE": "img", "PROOFCI_PREPARED": "true"}, clear=True), \
                    mock.patch.object(action_run.subprocess, "run", side_effect=docker):
                action_run.run_image(tmp / "base", tmp / "head", "base", tmp / "out")
        self.assertIn("--prepared", commands[-1])

    def test_prepared_proofs_default_leaves_the_checker_command_unchanged(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            commands = []
            with mock.patch.object(action_run, "WORK", tmp / ".proofci"), \
                    mock.patch.dict(os.environ, {"IMAGE": "img"}, clear=True), \
                    mock.patch.object(action_run.subprocess, "run",
                                      side_effect=lambda command: commands.append(command) or mock.Mock(returncode=0)):
                action_run.run_image(tmp / "base", tmp / "head", "base", tmp / "out")
        self.assertNotIn("--prepared", commands[-1])


if __name__ == "__main__":
    unittest.main()
