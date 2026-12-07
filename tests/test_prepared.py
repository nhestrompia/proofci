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
        rejection = prepared.diagnostic(prepared.BUNDLE_VERIFICATION_FAILED, "verification-failure", "rejected")
        self.assertNotEqual(fallback["category"], rejection["category"])
        self.assertEqual(fallback["code"], "bundle-stale")
        self.assertEqual(rejection["code"], "bundle-verification-failed")


class HostSetupTests(unittest.TestCase):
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
        with mock.patch.object(prepare_host, "_toolkit_root", return_value=root), \
                mock.patch.object(prepare_host, "published_image",
                                  return_value=(["ghcr.io/o/proofci-toolchain:abc-rust"],
                                                ("a" * 40, "o/proofci"))), \
                mock.patch.object(prepare_host, "verify_published",
                                  return_value="ghcr.io/o/proofci-toolchain@sha256:abc") as verify, \
                mock.patch.object(prepare_host.subprocess, "run", side_effect=run):
            image, state = prepare_host.ensure_toolchain(None, "pull", lambda _text: None, variant="rust")
        self.assertEqual((image, state), ("ghcr.io/o/proofci-toolchain@sha256:abc", "pulled"))
        self.assertEqual(verify.call_args.args[1:], ("a" * 40, "o/proofci"))
        self.assertIn(["docker", "pull", "ghcr.io/o/proofci-toolchain@sha256:abc"], calls)

    def test_prepare_container_mounts_the_current_checker_and_has_no_network(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            shutil_copy = Path(__file__).parents[1] / "examples" / "ledger"
            import shutil
            shutil.copytree(shutil_copy, repo)
            commands = []

            def docker(command, **kwargs):
                commands.append(command)
                if command[:2] == ["docker", "run"] and "prepare-export" in command:
                    return mock.Mock(returncode=0, stdout=json.dumps({"schema": "proofci-prepare-v1", "ok": True, "bundle": {"path": "x", "bytes": 1}}), stderr="")
                return mock.Mock(returncode=0, stdout="", stderr="")

            with mock.patch.object(prepare_host, "ensure_toolchain", return_value=("image", "present")), \
                    mock.patch.object(prepare_host.subprocess, "run", side_effect=docker):
                status = prepare_host.run(repo, "image", setup="none", as_json=False, err=lambda _text: None)
            self.assertEqual(status, 0)
            prepare_command = next(c for c in commands if "prepare-export" in c)
            mounts = [prepare_command[i + 1] for i, value in enumerate(prepare_command) if value == "-v"]
            self.assertTrue(any(m.endswith(":/proofci-host:ro") for m in mounts))
            self.assertIn("--network", prepare_command)
            self.assertIn("none", prepare_command)
            self.assertIn("PYTHONPATH=/proofci-host", prepare_command)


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
