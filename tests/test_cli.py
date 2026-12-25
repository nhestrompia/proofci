"""`proofci check` keeps its verdict even when the report can't be written,
and `check --json` / `fetch --json` print machine-readable documents."""

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import cli  # noqa: E402


class FakeReport:
    passed = True
    outcomes = []

    def to_json(self):
        return {"passed": True}


class ReportWriteTests(unittest.TestCase):
    def run_check(self, *extra):
        out, err = io.StringIO(), io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(cli.check_mod, "check", return_value=FakeReport()), \
                mock.patch.object(cli, "markdown", return_value="## ProofCI\n"), \
                redirect_stdout(out), redirect_stderr(err):
            status = cli.main(["check", "--base", tmp, "--head", tmp, *extra])
        return status, out.getvalue(), err.getvalue()

    def test_a_report_that_cannot_be_written_is_explained(self):
        status, out, err = self.run_check("--report", "/nonexistent-host-path/report.json")
        self.assertEqual(status, 2)
        self.assertIn("## ProofCI", out)  # the verdict is still printed
        self.assertIn("could not write /nonexistent-host-path/report.json", err)
        self.assertIn("mounted directory", err)

    def test_a_writable_report_is_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            status, _, _ = self.run_check("--report", str(Path(tmp) / "r.json"))
            self.assertEqual(status, 0)
            self.assertTrue((Path(tmp) / "r.json").is_file())

    def test_json_prints_the_report_document_and_moves_the_summary_to_stderr(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / "r.json"
            status, out, err = self.run_check("--json", "--report", str(report))
            self.assertEqual(status, 0)
            data = json.loads(out)
            self.assertEqual(data, json.loads(report.read_text()))  # same document as --report
            self.assertTrue(data["passed"])
            self.assertFalse(data["policy_approved"])
            self.assertIn("## ProofCI", err)

    def test_json_keeps_the_verdict_exit_code(self):
        class Failing(FakeReport):
            passed = False
        out, err = io.StringIO(), io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(cli.check_mod, "check", return_value=Failing()), \
                mock.patch.object(cli, "markdown", return_value="## ProofCI\n"), \
                redirect_stdout(out), redirect_stderr(err):
            status = cli.main(["check", "--base", tmp, "--head", tmp, "--json"])
        self.assertEqual(status, 1)
        self.assertIn("passed", json.loads(out.getvalue()))


class FetchJsonTests(unittest.TestCase):
    def run_fetch(self, effect=None):
        out, err = io.StringIO(), io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(cli.check_mod, "fetch", side_effect=effect), \
                redirect_stdout(out), redirect_stderr(err):
            status = cli.main(["fetch", "--base", tmp, "--head", tmp, "--out", tmp, "--json"])
        return status, json.loads(out.getvalue())

    def test_statuses(self):
        status, data = self.run_fetch()
        self.assertEqual((status, data["status"]), (0, "fetched"))
        status, data = self.run_fetch(cli.check_mod.extract.FetchError("registry unreachable"))
        self.assertEqual((status, data["status"], data["reason"]), (3, "download-failed", "registry unreachable"))
        status, data = self.run_fetch(cli.check_mod.extract.Unsupported("no Cargo.lock"))
        self.assertEqual((status, data["status"]), (0, "unsupported"))
        status, data = self.run_fetch(cli.check_mod.ConfigError("no proofci.yaml"))
        self.assertEqual((status, data["status"]), (2, "error"))


if __name__ == "__main__":
    unittest.main()
