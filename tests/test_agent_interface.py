"""The agent-facing interface: `proofci scan`, `proofci local` and the fields
the JSON report carries for tools (fix-it hints, Lean errors with file/line,
Node disagreements)."""

import io
import json
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import check, cli, lean, local, sandbox, typescript  # noqa: E402


class StructuredErrorTests(unittest.TestCase):
    def test_lake_and_plain_shapes(self):
        text = ("error: Proofs.lean:12:4: unsolved goals\n"
                "Model.lean:9:0: error: unknown constant `x`\n"
                "warning: something else\n")
        self.assertEqual(lean.structured_errors(text), [
            {"file": "Proofs.lean", "line": 12, "column": 4, "message": "unsolved goals"},
            {"file": "Model.lean", "line": 9, "column": 0, "message": "unknown constant `x`"}])

    def test_messages_keep_their_continuation_lines(self):
        # `dev --json` used to truncate each error at its first line while
        # `dev --show` printed the goal and details Lean indents under it.
        text = ("error: Proofs.lean:12:4: unsolved goals\n"
                "  case h\n"
                "  ⊢ withdraw balance amount = ok none\n"
                "\n"
                "error: Proofs.lean:20:1: error: type mismatch\n"
                "  amount\n"
                "warning: something else\n")
        self.assertEqual(lean.structured_errors(text), [
            {"file": "Proofs.lean", "line": 12, "column": 4,
             "message": "unsolved goals\n  case h\n  ⊢ withdraw balance amount = ok none"},
            {"file": "Proofs.lean", "line": 20, "column": 1,
             "message": "type mismatch\n  amount"}])

    def test_report_json_carries_errors_and_disagreements(self):
        o = check.Outcome("t", "g", "a.ts::f", "g", True, check.UNPROVEN,
                          reason="the proof does not check:\nerror: Proofs.lean:4:2: type mismatch")
        report = check.Report(outcomes=[o], language="typescript")
        report.disagreements = ["a.ts::f [1, 2]"]
        data = report.to_json()
        self.assertEqual(data["guarantees"][0]["errors"],
                         [{"file": "Proofs.lean", "line": 4, "column": 2, "message": "type mismatch"}])
        self.assertEqual(data["disagreements"], ["a.ts::f [1, 2]"])


class ScanTests(unittest.TestCase):
    OUTCOME = {"module": "Bank", "functions": [
        {"function": "src/a.ts::ok", "translated": True},
        {"function": "src/a.ts::nope", "translated": False,
         "reason": "src/a.ts:3: `any` is not supported yet\nHow to fix: write the real type"}]}

    def test_probe_splits_hints(self):
        with tempfile.TemporaryDirectory() as tmp:
            done = sandbox.Result(0, "logs\n" + json.dumps(self.OUTCOME))
            with mock.patch.object(typescript.sandbox, "run", return_value=done) as run:
                outcome = typescript.probe(Path(tmp), ".", Path(tmp) / "w")
        self.assertEqual(run.call_args.args[0][:2], ["node", str(typescript.support_dir() / "probe.mjs")])
        nope = outcome["functions"][1]
        self.assertEqual((nope["reason"], nope["hint"]),
                         ("src/a.ts:3: `any` is not supported yet", "write the real type"))

    def test_probe_failure_is_an_error_not_an_empty_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            done = sandbox.Result(1, "node crashed")
            with mock.patch.object(typescript.sandbox, "run", return_value=done), \
                    self.assertRaises(typescript.Unsupported):
                typescript.probe(Path(tmp), ".", Path(tmp) / "w")

    def test_probe_answers_with_the_last_checkpoint_when_node_dies(self):
        # A ~4,000-file package can exceed Node's heap: the probe checkpoints
        # after every batch, so the scan still answers with files it never
        # reached marked skipped.
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "w"
            progress = work / "probe" / "progress.json"
            progress.parent.mkdir(parents=True)
            progress.write_text(json.dumps(self.OUTCOME))
            done = sandbox.Result(1, "node crashed")
            with mock.patch.object(typescript.sandbox, "run", return_value=done):
                outcome = typescript.probe(Path(tmp), ".", work)
        self.assertTrue(outcome["functions"][0]["translated"])
        nope = outcome["functions"][1]
        self.assertEqual((nope["reason"], nope["hint"]),
                         ("src/a.ts:3: `any` is not supported yet", "write the real type"))

    def _manifest(self, root):
        (root / "proofci.yaml").write_text(
            "version: 1\nlanguage: typescript\ntargets:\n"
            "  - id: t\n    function: src/a.ts::ok\n    guarantees: [{id: g, theorem: g}]\n")

    def test_scan_prints_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._manifest(root)
            out, err = io.StringIO(), io.StringIO()
            with mock.patch.object(cli.typescript, "probe", return_value=self.OUTCOME), \
                    redirect_stdout(out), redirect_stderr(err):
                status = cli.main(["scan", "--repo", str(root)])
            self.assertEqual(status, 0)
            self.assertEqual(json.loads(out.getvalue())["functions"], self.OUTCOME["functions"])

    def test_scan_accepts_the_documented_json_flag(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._manifest(root)
            out = io.StringIO()
            with mock.patch.object(cli.typescript, "probe", return_value=self.OUTCOME), \
                    redirect_stdout(out):
                status = cli.main(["scan", "--repo", str(root), "--json"])
            self.assertEqual(status, 0)
            self.assertEqual(json.loads(out.getvalue())["module"], "Bank")

    def test_scan_without_a_manifest_uses_package(self):
        with tempfile.TemporaryDirectory() as tmp:
            with mock.patch.object(cli.typescript, "probe", return_value=self.OUTCOME) as probe:
                status = cli.main(["scan", "--repo", tmp, "--package", "pkg"])
            self.assertEqual(status, 0)
            self.assertEqual(probe.call_args.args[1], "pkg")

    def test_dev_json_flag_passes_through(self):
        with tempfile.TemporaryDirectory() as tmp:
            with mock.patch("proofci.dev.run", return_value=0) as run:
                cli.main(["dev", "--repo", tmp, "--json"])
            self.assertTrue(run.call_args.args[5])

    def test_local_scan_flags_pass_through(self):
        with tempfile.TemporaryDirectory() as tmp:
            with mock.patch("proofci.local.run", return_value=0) as run:
                status = cli.main(["local", "--repo", tmp, "--scan", "--package", "pkg", "--json"])
            self.assertEqual(status, 0)
            self.assertEqual(run.call_args.kwargs["package"], "pkg")

    def test_forall_on_result_rejection_shows_the_accepted_shapes(self):
        o = check.Outcome("t", "g", "a.ts::f", "g", True, check.CONTRACT_STALE)
        reason = check._no_conclusion_reason(o)
        self.assertIn("∀ r, a.ts::f x = ok r → P r", reason)
        for shape in ("⦃ r => P r ⦄", "a.ts::f x = ok <expr>", "¬∃ r", "≠ ok"):
            self.assertIn(shape, reason)

    def test_scan_on_a_rust_repo_is_an_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "proofci.yaml").write_text(
                "version: 1\ncrate: .\ntargets:\n"
                "  - id: t\n    function: crate::f\n    guarantees: [{id: g, theorem: g}]\n")
            err = io.StringIO()
            with redirect_stderr(err):
                status = cli.main(["scan", "--repo", str(root)])
            self.assertEqual(status, 2)
            self.assertIn("TypeScript", err.getvalue())


class DevJsonTests(unittest.TestCase):
    """`dev --json` must report unsupported functions on every run, cached or not."""

    def _repo(self, root):
        (root / "proofci").mkdir()
        (root / "proofci" / "Contract.lean").write_text(
            "/-- The fee stays capped. -/\ntheorem g (n : Int) (h : n ≤ 10) : True := by sorry\n")
        (root / "proofci" / "Proofs.lean").write_text("theorem g : True := by sorry\n")
        (root / "proofci.yaml").write_text(
            "version: 1\nlanguage: typescript\npackage: .\nlean: proofci\ntargets:\n"
            "  - id: t\n    function: src/a.ts::ok\n    guarantees: [{id: g, theorem: g}]\n"
            "  - id: u\n    function: src/a.ts::broken\n    guarantees: [{id: h, theorem: h}]\n")
        (root / "src").mkdir()
        (root / "src" / "a.ts").write_text(
            "export function ok() { return 1 }\nexport function broken() { return 2 }\n")

    def test_cached_run_keeps_unsupported(self):
        from proofci import dev, extract
        with tempfile.TemporaryDirectory() as tmp:
            root, work = Path(tmp) / "repo", Path(tmp) / "work"
            root.mkdir()
            self._repo(root)
            failure = {"src/a.ts::broken": "src/a.ts:2: `any` is not supported yet\nHow to fix: write the real type"}
            extraction = mock.Mock(failures=failure, lean_file=root / "proofci" / "Contract.lean",
                                   module="Repo", modelled=[], names={})
            built = mock.Mock(status=0, output="")

            def fake_assemble(ws_root, *args):
                ws_root.mkdir(parents=True, exist_ok=True)
                (ws_root / "lakefile.lean").write_text("x")
                (ws_root / "Repo.lean").write_text("def Repo.ok := 1\n")
                (ws_root / "Proofs.lean").write_text("theorem g : True := by sorry\n")

            with mock.patch.object(dev.typescript, "extract", return_value=extraction), \
                    mock.patch.object(dev.lean, "assemble", side_effect=fake_assemble), \
                    mock.patch.object(dev.lean, "_copy_lean_tree"), \
                    mock.patch.object(dev.lean, "_lake", return_value=built):
                captured = []
                status = dev.run(root, work, out=captured.append, as_json=True)
            self.assertEqual(status, 0)
            first = json.loads(captured[-1])["unsupported"]["src/a.ts::broken"]
            self.assertEqual(first["hint"], "write the real type")
            # The emitted view is copied next to the contract for the author.
            self.assertTrue((root / "proofci" / "views" / "Repo.lean").is_file())
            # Second run reuses the translation but must not lose the entry.
            with mock.patch.object(dev.lean, "_copy_lean_tree"), \
                    mock.patch.object(dev.lean, "_lake", return_value=built):
                captured = []
                status = dev.run(root, work, out=captured.append, as_json=True)
            self.assertEqual(json.loads(captured[-1])["unsupported"]["src/a.ts::broken"], first)

    def test_emptied_workspace_is_no_cache_hit(self):
        """A run whose translation failed after the work dirs were reset leaves
        an empty lean/ next to a matching state key; the next run retranslates."""
        from proofci import dev
        with tempfile.TemporaryDirectory() as tmp:
            root, work = Path(tmp) / "repo", Path(tmp) / "work"
            root.mkdir()
            self._repo(root)
            extraction = mock.Mock(failures={}, lean_file=root / "proofci" / "Contract.lean",
                                   module="Repo", modelled=[], names={})
            built = mock.Mock(status=0, output="")

            def fake_assemble(ws_root, *args):
                ws_root.mkdir(parents=True, exist_ok=True)
                (ws_root / "lakefile.lean").write_text("x")
                (ws_root / "Repo.lean").write_text("def Repo.ok := 1\n")
                (ws_root / "Proofs.lean").write_text("theorem g : True := by sorry\n")

            with mock.patch.object(dev.typescript, "extract", return_value=extraction), \
                    mock.patch.object(dev.lean, "assemble", side_effect=fake_assemble), \
                    mock.patch.object(dev.lean, "_copy_lean_tree"), \
                    mock.patch.object(dev.lean, "_lake", return_value=built):
                dev.run(root, work, out=lambda *a: None, as_json=True)
            # The leftovers a failed run leaves after _fresh_dir.
            for item in (work / "lean").iterdir():
                shutil.rmtree(item) if item.is_dir() else item.unlink()
            with mock.patch.object(dev.typescript, "extract", return_value=extraction) as ex, \
                    mock.patch.object(dev.lean, "assemble", side_effect=fake_assemble), \
                    mock.patch.object(dev.lean, "_copy_lean_tree"), \
                    mock.patch.object(dev.lean, "_lake", return_value=built):
                status = dev.run(root, work, out=lambda *a: None, as_json=True)
            self.assertEqual(status, 0)
            ex.assert_called_once()

    def test_export_view_never_clobbers_or_follows_links(self):
        from proofci import dev, manifest
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._repo(root)
            mf = manifest.parse((root / "proofci.yaml").read_bytes())
            ws_root = root / "work" / "lean"
            ws_root.mkdir(parents=True)
            (ws_root / "Repo.lean").write_text("def Repo.ok := 1\n")
            views = root / "proofci" / "views"
            # A file ProofCI didn't write is left alone.
            views.mkdir()
            (views / "Repo.lean").write_text("-- hand-edited\n")
            said = []
            dev._export_view(root, mf, ws_root, "Repo", said.append)
            self.assertEqual((views / "Repo.lean").read_text(), "-- hand-edited\n")
            # And a symlink is never followed.
            (views / "Repo.lean").unlink()
            outside = root / "elsewhere.lean"
            outside.write_text("-- precious\n")
            (views / "Repo.lean").symlink_to(outside)
            dev._export_view(root, mf, ws_root, "Repo", said.append)
            self.assertEqual(outside.read_text(), "-- precious\n")
            # A normal export writes the generated marker above the view.
            (views / "Repo.lean").unlink()
            dev._export_view(root, mf, ws_root, "Repo", said.append)
            self.assertTrue((views / "Repo.lean").read_text().startswith(dev.VIEW_MARKER))
            # Repo files keep normal permissions even though `dev` umask-0s the
            # shared work dir.
            self.assertEqual(views.stat().st_mode & 0o777, 0o755)
            self.assertEqual((views / "Repo.lean").stat().st_mode & 0o777, 0o644)

    def test_guarantee_entries_carry_claim_and_hypotheses(self):
        from proofci import dev
        with tempfile.TemporaryDirectory() as tmp:
            root, work = Path(tmp) / "repo", Path(tmp) / "work"
            root.mkdir()
            self._repo(root)
            extraction = mock.Mock(failures={}, lean_file=root / "proofci" / "Contract.lean",
                                   module="Repo", modelled=[], names={})
            built = mock.Mock(status=0, output="")

            def fake_assemble(ws_root, *args):
                ws_root.mkdir(parents=True, exist_ok=True)
                (ws_root / "lakefile.lean").write_text("x")
                (ws_root / "Proofs.lean").write_text("x")

            with mock.patch.object(dev.typescript, "extract", return_value=extraction), \
                    mock.patch.object(dev.lean, "assemble", side_effect=fake_assemble), \
                    mock.patch.object(dev.lean, "_copy_lean_tree"), \
                    mock.patch.object(dev.lean, "_lake", return_value=built), \
                    mock.patch.object(dev.lean, "clone"), \
                    mock.patch.object(dev.lean, "comparator",
                                      return_value=mock.Mock(accepted=True, reason=None)):
                captured = []
                dev.run(root, work, judge=True, out=captured.append, as_json=True)
            g = json.loads(captured[-1])["guarantees"][0]
            self.assertEqual(g["claim"], "The fee stays capped.")
            self.assertEqual(g["hypotheses"], ["h : n ≤ 10"])


class LocalTests(unittest.TestCase):
    """`proofci local` must wrap the check in the same sandboxed container CI uses."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name) / "repo"
        self.repo.mkdir()
        self.calls = []

        def fake_run(command, **kwargs):
            self.calls.append((command, kwargs))
            if "merge-base" in command:
                return mock.Mock(returncode=0, stdout="dddddddddddddddddddddddddddddddddddddddd\n")
            if command[:2] == ["git", "-C"] and "rev-parse" in command:
                if "--abbrev-ref" in command:
                    return mock.Mock(returncode=0, stdout="origin/main\n")
                merged = "d" * 40
                resolved = merged if command[-1].startswith(merged) else "c" * 40
                return mock.Mock(returncode=0, stdout=resolved + "\n")
            mounted = [arg.split(":")[0] for arg in command if isinstance(arg, str) and arg.endswith(":/out")]
            if mounted and ("check" in command or "scan" in command):
                (Path(mounted[0]) / "report.json").write_text('{"passed": true}\n')
            return mock.Mock(returncode=0, stdout="logs", stderr="")

        self.fake = fake_run
        patches = [mock.patch.object(local.subprocess, "run", side_effect=self.fake)]
        for p in patches:
            p.start()
            self.addCleanup(p.stop)

    def _report_dir(self, command):
        for arg in command:
            if arg.endswith(":/out"):
                return Path(arg.split(":")[0])
        return None

    def test_check_command_and_flags(self):
        status = local.run(self.repo, "HEAD", "base", "image:x")
        self.assertEqual(status, 0)
        check_call = next(c for c, _ in self.calls if "check" in c)
        self.assertIn("git", self.calls[0][0])
        self.assertEqual(check_call[:3], ["docker", "run", "--rm"])
        self.assertIn("--user", check_call)   # files in /out stay owned by the caller
        self.assertIn("none", check_call)
        for flag in ("--cap-drop", "--read-only", "--pids-limit"):
            self.assertIn(flag, check_call)
        self.assertIn("--report", check_call)

    def test_scan_runs_scan_inside(self):
        status = local.run(self.repo, "HEAD", "base", "image:x", scan=True)
        self.assertEqual(status, 0)
        inner = next(c for c, _ in self.calls if "scan" in c)
        self.assertIn("scan", inner)
        self.assertNotIn("check", inner)
        self.assertFalse(any(c[0] == "git" for c, _ in self.calls))  # no base checkout needed

    def test_scan_package_is_passed_inside(self):
        status = local.run(self.repo, "HEAD", "base", "image:x", scan=True, package="packages/lib")
        self.assertEqual(status, 0)
        inner = next(c for c, _ in self.calls if "scan" in c)
        at = inner.index("--package")
        self.assertEqual(inner[at + 1], "packages/lib")

    def test_fetch_first(self):
        local.run(self.repo, "HEAD", "base", "image:x", fetch_deps=True)
        fetch = next(c for c, _ in self.calls if "fetch" in c)
        self.assertNotIn("--network", fetch)  # only the fetch step keeps the network
        self.assertIn("/vendor", fetch)

    def test_no_report_is_an_error(self):
        def no_report(command, **kwargs):
            self.calls.append((command, kwargs))
            if command[:2] == ["git", "-C"]:
                stdout = ("c" * 40 + "\n") if "rev-parse" in command and "--abbrev-ref" not in command else ""
                return mock.Mock(returncode=0, stdout=stdout, stderr="")
            status = 0 if command[:2] == ["tar", "-x"] else 1
            return mock.Mock(returncode=status, stdout="", stderr="")
        with mock.patch.object(local.subprocess, "run", side_effect=no_report):
            status = local.run(self.repo, "HEAD", "base", "image:x")
        self.assertEqual(status, 2)

    def test_default_base_is_the_merge_base(self):
        out, errs = io.StringIO(), []
        with redirect_stdout(out):
            status = local.run(self.repo, None, "base", "image:x", err=errs.append)
        self.assertEqual(status, 0)
        merge = next(c for c, _ in self.calls if "merge-base" in c)
        self.assertEqual(merge[-2:], ["HEAD", "origin/main"])
        self.assertIn("d" * 40, "\n".join(errs))            # printed to stderr
        self.assertEqual(json.loads(out.getvalue())["base"], "d" * 40)

    def test_json_flag_stdout_parses_as_json(self):
        out, errs = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(errs):
            status = cli.main(["local", "--repo", str(self.repo), "--json"])
        self.assertEqual(status, 0)
        self.assertTrue(json.loads(out.getvalue())["passed"])

    def test_policy_head_says_it_is_not_ci(self):
        errs = []
        with redirect_stdout(io.StringIO()):
            local.run(self.repo, "HEAD", "head", "image:x", err=errs.append)
        self.assertTrue(any("not the result CI reports" in e for e in errs))

    def test_scan_fetch_without_a_manifest_is_an_error(self):
        with self.assertRaises(check.ConfigError):
            local.run(self.repo, "HEAD", "base", "image:x", scan=True, fetch_deps=True)
        self.assertFalse(any("fetch" in c for c, _ in self.calls))

    def test_base_ref_failure_is_an_error(self):
        def git_fails(command, **kwargs):
            if command[:2] == ["git", "-C"]:
                return mock.Mock(returncode=1, stderr=b"bad revision")
            return mock.Mock(returncode=0, stdout="", stderr="")
        with mock.patch.object(local.subprocess, "run", side_effect=git_fails), \
                self.assertRaises(check.ConfigError):
            local.run(self.repo, "HEAD", "base", "image:x")


if __name__ == "__main__":
    unittest.main()


class ProofFailureDiagnosticsTests(unittest.TestCase):
    def outcomes(self):
        return [
            check.Outcome("pricing", "on-a-tick", "price.ts::deriveAuctionPricing", "floor_on_tick", True,
                          check.UNPROVEN, reason="the proof does not check"),
            check.Outcome("pricing", "bounded-drift", "price.ts::deriveAuctionPricing", "floor_drift_bounded", True,
                          check.UNPROVEN, reason="the proof does not check"),
        ]

    def entries(self):
        return [
            {"name": "pricing_spec", "kind": "theorem", "file": "Proofs.lean", "line": 25, "column": 1,
             "round": 1, "message": "unsolved goals\n  ⊢ pricing goal\nUnknown identifier `tickSpacing`", "goal": "⊢ pricing goal",
             "errors": [{"line": 25, "message": "unsolved goals"}]},
            {"name": "floor_on_tick", "kind": "theorem", "file": "Proofs.lean", "line": 38, "column": 1,
             "round": 2, "message": "Unknown identifier `pricing_spec`",
             "errors": [{"line": 39, "message": "Unknown identifier `pricing_spec`"}]},
            {"name": "floor_drift_bounded", "kind": "theorem", "file": "Proofs.lean", "line": 51, "column": 1,
             "round": 2, "message": "Unknown identifier `pricing_spec`",
             "errors": [{"line": 52, "message": "Unknown identifier `pricing_spec`"}]},
        ]

    def test_exact_helper_attribution_lists_affected_guarantees(self):
        outcomes = self.outcomes()
        diagnostics = check.proof_failure_diagnostics(self.entries(), outcomes)
        first = diagnostics["first_failure"]
        self.assertEqual(first["name"], "pricing_spec")
        self.assertEqual(first["file"], "Proofs.lean")
        self.assertEqual(first["line"], 25)
        self.assertEqual(first["goal"], "⊢ pricing goal")
        self.assertEqual(first["affected_guarantees"], ["pricing/on-a-tick", "pricing/bounded-drift"])
        self.assertEqual(first["attribution"], "exact")
        for outcome in outcomes:
            self.assertEqual(outcome.proof_cause["kind"], "helper-failure")
            self.assertEqual(outcome.proof_cause["name"], "pricing_spec")
            self.assertEqual(outcome.proof_cause["attribution"], "exact")

    def test_successful_path_has_no_diagnostics(self):
        self.assertIsNone(check.proof_failure_diagnostics([], []))

    def test_unreferenced_helper_is_only_file_level(self):
        entries = [self.entries()[0]]
        outcomes = self.outcomes()
        diagnostics = check.proof_failure_diagnostics(entries, outcomes)
        first = diagnostics["first_failure"]
        self.assertEqual(first["affected_guarantees"], [])
        self.assertEqual(first["attribution"], "file-level")
        self.assertIsNone(outcomes[0].proof_cause)

    def test_markdown_renders_first_helper_goal_and_affected_guarantees(self):
        from proofci import summary
        outcomes = self.outcomes()
        diagnostics = check.proof_failure_diagnostics(self.entries(), outcomes)
        report = check.Report(outcomes=outcomes, language="typescript")
        report.proof_diagnostics = diagnostics
        text = summary.markdown(report.to_json())
        self.assertIn("first failing proof helper", text)
        self.assertIn("`pricing_spec` at `Proofs.lean:25`", text)
        self.assertIn("`floor_drift_bounded`", text)
        self.assertIn("⊢ pricing goal", text)
        self.assertIn("exact — the affected proof reports an unknown identifier", text)
        self.assertIn("### Proof maintenance", text)

    def test_pr_comment_preserves_goal_but_stays_bounded(self):
        from proofci import summary
        outcomes = self.outcomes()
        entries = self.entries()
        entries[0] = dict(entries[0], goal=("⊢ " + "x" * 5000))
        report = check.Report(outcomes=outcomes, language="typescript")
        report.proof_diagnostics = check.proof_failure_diagnostics(entries, outcomes)
        text = summary.comment(report.to_json(), {})
        self.assertIn("### Proof maintenance", text)
        self.assertIn("⊢ xxx", text)
        self.assertLess(len(text), 8000)

class StructuredErrorLeanGoalTests(unittest.TestCase):
    def test_unsolved_goal_context_is_not_indented_in_lean4(self):
        text = ("error: Proofs.lean:18:88: unsolved goals\n"
                "case isTrue\n"
                "raw : ℤ\n"
                "h : 0 ≤ raw\n"
                "⊢ raw / 100 ≤ 0 → raw / 100 = 1\n"
                "\n"
                "case isFalse\n"
                "⊢ 0 < raw / 100 → 1 = raw / 100\n"
                "\n"
                "1 error(s), 2 warning(s)\n")
        errors = lean.structured_errors(text)
        self.assertEqual(len(errors), 1)
        self.assertIn("case isTrue", errors[0]["message"])
        self.assertNotIn("1 error(s)", errors[0]["message"])
        self.assertEqual(lean.proof_goal(errors[0]["message"]), "⊢ raw / 100 ≤ 0 → raw / 100 = 1")
