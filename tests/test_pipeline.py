"""Independent verifier stages overlap without changing their results."""
import json
import shutil
import stat
import subprocess
import tempfile
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from proofci import bridge  # noqa: E402
from proofci import check as check_mod  # noqa: E402
from proofci import lean as lean_mod  # noqa: E402
from proofci import lean_warmup as warmup_mod  # noqa: E402
from proofci import typescript as ts_mod  # noqa: E402

MANIFEST = """
version: 1
language: typescript
package: .
lean: proofci
targets:
  - id: t
    function: src/a.ts::f
    guarantees:
      - id: g
        theorem: some_theorem
"""
FUNCTION = "src/a.ts::f"


class PipelineOverlap(unittest.TestCase):
    def test_independent_typescript_stages_overlap(self):
        with tempfile.TemporaryDirectory() as tmp:
            base, head = Path(tmp) / "base", Path(tmp) / "head"
            for directory in (base, head):
                directory.mkdir()
                (directory / "proofci.yaml").write_text(MANIFEST)
            ws_root = Path(tmp) / "leanws"
            ws_root.mkdir()
            (ws_root / "Proofs.lean").touch()
            workspace = lean_mod.Workspace(ws_root, "Model")
            extraction = SimpleNamespace(
                failures={}, signatures={FUNCTION: {}}, checkout=head, lean_file="def model : Unit := ()",
                module="Model", binds=(), files={}, imports={}, effect_list=(),
                service_list=[], crate_name="Model", modelled=[], names={}, assumed={},
                assumptions={}, effects=None, effect_text={}, arguments_relied={}, constants_relied={})
            bridge_status = bridge.FunctionStatus(FUNCTION, bridge.PROVED)
            audit_entry = {"function_found": False, "kind": "theorem", "conclusion_mentions_function": True,
                           "function_axioms": [], "models": []}
            delay = 0.25

            def slept(result):
                def run(*args, **kwargs):
                    time.sleep(delay)
                    return result
                return run

            def differential_with_inputs(*args, **kwargs):
                time.sleep(delay)
                differential = Path(args[2]) / "differential"
                differential.mkdir(parents=True, exist_ok=True)
                (differential / "inputs.json").write_text(json.dumps({FUNCTION: [1]}))
                (differential / "inputs-ts.json").write_text(json.dumps({FUNCTION: ["1"]}))
                return [], [], None

            def equivalence_slow(*args, **kwargs):
                time.sleep(delay * 3)
                return [], []

            events = []

            def build_contract_tracked(*args, **kwargs):
                events.append("contract-start")
                time.sleep(delay)
                events.append("contract-end")

            def comparator_tracked(*args, **kwargs):
                events.append("proof-judge-lazy" if kwargs.get("challenge_export") is not None else "proof-judge")
                return lean_mod.Verdict(True, "", "")

            started = time.monotonic()
            with mock.patch.object(ts_mod, "extract", return_value=extraction), \
                    mock.patch.object(lean_mod, "assemble", return_value=workspace), \
                    mock.patch.object(lean_mod, "build_translation", side_effect=slept(None)), \
                    mock.patch.object(lean_mod, "build_contract", side_effect=build_contract_tracked), \
                    mock.patch.object(lean_mod, "audit", return_value={"some_theorem": audit_entry}), \
                    mock.patch.object(lean_mod, "vacuity", side_effect=slept(({"some_theorem": []}, {}))), \
                    mock.patch.object(lean_mod, "comparator", side_effect=comparator_tracked), \
                    mock.patch.object(ts_mod, "differential", side_effect=differential_with_inputs), \
                    mock.patch.object(ts_mod, "equivalence", side_effect=equivalence_slow), \
                    mock.patch.object(bridge, "run", side_effect=slept({FUNCTION: bridge_status})):
                report = check_mod.check(base, head)
            elapsed = time.monotonic() - started

            self.assertGreaterEqual(report.timings["equivalence"], delay * 3)
            self.assertLess(report.timings["equivalence"], delay * 4)
            for stage in ("bridge", "contract", "vacuity"):
                self.assertGreaterEqual(report.timings[stage], delay)
                self.assertLess(report.timings[stage], delay * 3)
            self.assertLess(events.index("proof-judge-lazy"), events.index("contract-end"))
            self.assertLess(elapsed, delay * 3.6)

    def test_runtime_cache_restores_only_exact_source_matches(self):
        from proofci import lean as lean_mod
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ws"
            root.mkdir()
            for name in lean_mod.RUNTIME_SOURCES:
                (root / name).write_text(f"-- {name}\n")
            cache = Path(tmp) / "cache"
            (cache / "build" / "lib").mkdir(parents=True)
            (cache / "build" / "lib" / "lean").mkdir(parents=True)
            (cache / "build" / "lib" / "lean" / "ProofciSpecs.olean").write_text("olean")
            (cache / "build" / "lib" / "lean" / "ProofciWarmup.olean").write_text("warmup")
            (cache / "build" / "ir").mkdir(parents=True, exist_ok=True)
            (cache / "build" / "ir" / "ProofciSpecs.setup.json").write_text("setup")
            cache.joinpath("manifest.json").write_text(json.dumps(
                {"sources": lean_mod.runtime_source_hashes(root)}))
            original = lean_mod.RUNTIME_CACHE
            lean_mod.RUNTIME_CACHE = cache
            try:
                self.assertTrue(lean_mod.restore_runtime_cache(root))
                self.assertEqual((root / ".lake" / "build" / "lib" / "lean" / "ProofciSpecs.olean").read_text(), "olean")
                self.assertFalse((root / ".lake" / "build" / "lib" / "lean" / "ProofciWarmup.olean").exists())
                self.assertFalse((root / ".lake" / "build" / "ir" / "ProofciSpecs.setup.json").exists())
                (root / "ProofciSpecs.lean").write_text("-- changed\n")
                root2 = Path(tmp) / "ws2"
                shutil.copytree(root, root2)
                shutil.rmtree(root2 / ".lake")
                self.assertFalse(lean_mod.restore_runtime_cache(root2))
                self.assertFalse((root2 / ".lake" / "build" / "lib" / "lean" / "ProofciSpecs.olean").exists())
            finally:
                lean_mod.RUNTIME_CACHE = original

    def test_bridge_uses_already_completed_results(self):
        function = "src/a.ts::f"
        status = bridge.FunctionStatus(function, bridge.PROVED)
        extraction = SimpleNamespace(assumed={}, assumptions={}, effects={}, effect_text={}, service_list=[])
        active = SimpleNamespace(bridge_required=lambda f: False)
        report = check_mod.Report()
        with mock.patch.object(bridge, "run", side_effect=AssertionError("bridge ran again")):
            ordered = check_mod._bridge(report, extraction, active, Path("/unused"), [function],
                                        None, None, results={function: status})
        self.assertEqual(ordered, [status])
        self.assertEqual(report.functions, [status])



class DirectModuleBuildTests(unittest.TestCase):
    def workspace(self, tmp, text="def model : Unit := ()"):
        root = Path(tmp) / "ws"
        root.mkdir()
        (root / "Model.lean").write_text(text)
        return lean_mod.Workspace(root, "Model")

    def test_direct_build_uses_the_flat_module_compiler_input(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            calls = []
            def fake_run(command, **kwargs):
                calls.append((command, kwargs))
                return lean_mod.sandbox.Result(0, "")
            with mock.patch.object(lean_mod.shutil, "which", return_value="/opt/lean/bin/lean"),                     mock.patch.object(lean_mod, "_export_lean_path", return_value="/deps"),                     mock.patch.object(lean_mod.sandbox, "run", side_effect=fake_run):
                result = lean_mod.build_module_direct(ws, "Model")
            self.assertIsNotNone(result)
            command, kwargs = calls[0]
            self.assertIn("--setup", command)
            self.assertEqual(kwargs["writable"], [ws.root / ".lake"])
            setup = json.loads((ws.root / ".lake" / "build" / "ir" / "Model.setup.json").read_text())
            self.assertEqual(setup["name"], "Model")
            self.assertEqual(setup["package"], "proofci_check")

    def test_image_builds_can_supply_a_trusted_runner_and_lean_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            calls = []

            def trusted_runner(command, **kwargs):
                calls.append((command, kwargs))
                return lean_mod.sandbox.Result(0, "")

            with mock.patch.object(lean_mod.shutil, "which", return_value="/opt/lean/bin/lean"), \
                    mock.patch.object(lean_mod, "_export_lean_path",
                                      side_effect=AssertionError("sandboxed Lake startup ran")), \
                    mock.patch.object(lean_mod.sandbox, "run",
                                      side_effect=AssertionError("sandbox ran during image warmup")):
                result = lean_mod.build_module_direct(ws, "Model", lean_path="/deps",
                                                      runner=trusted_runner)
            self.assertEqual(result.status, 0)
            self.assertEqual(len(calls), 1)

    def test_the_image_build_runner_does_not_invoke_bubblewrap(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = warmup_mod.trusted_build_runner(
                [sys.executable, "-c", "print('ok')"], readable=[], writable=[],
                cwd=tmp, env={}, timeout=30)
            self.assertEqual((result.status, result.output.strip()), (0, "ok"))

    def test_a_missing_imported_artifact_falls_back_to_lake(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp, "import Missing.Library\n")
            with mock.patch.object(lean_mod.shutil, "which", return_value="/opt/lean/bin/lean"),                     mock.patch.object(lean_mod, "_export_lean_path", return_value="/deps"),                     mock.patch.object(lean_mod.sandbox, "run", side_effect=AssertionError("direct compile ran")):
                self.assertIsNone(lean_mod.build_module_direct(ws, "Model"))

    def test_a_module_tree_falls_back_to_lake(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            (ws.root / "Model").mkdir()
            with mock.patch.object(lean_mod.sandbox, "run", side_effect=AssertionError("direct compile ran")):
                self.assertIsNone(lean_mod.build_module_direct(ws, "Model"))

    def test_an_unreadable_header_snapshot_falls_back_to_plain_direct_compilation(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            snapshot = Path(tmp) / "header.snap"
            calls = []

            def fake_run(command, **kwargs):
                calls.append(command)
                if "--incr-load" in command:
                    return lean_mod.sandbox.Result(1, f"failed to read '{snapshot}': missing dependency sidecar")
                return lean_mod.sandbox.Result(0, "")

            with mock.patch.object(lean_mod.shutil, "which", return_value="/opt/lean/bin/lean"),                     mock.patch.object(lean_mod, "_export_lean_path", return_value="/deps"),                     mock.patch.object(lean_mod, "prepare_header_snapshot", return_value=snapshot),                     mock.patch.object(lean_mod.sandbox, "run", side_effect=fake_run):
                result = lean_mod.build_module_direct(ws, "Model")
            self.assertEqual(result.status, 0)
            self.assertEqual(len(calls), 2)
            self.assertNotIn("--incr-load", calls[1])

    def test_header_snapshots_require_matching_runtime_sources_and_use_only_a_prefix(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            for name in lean_mod.RUNTIME_SOURCES:
                (ws.root / name).write_text(f"-- {name}\n")
            cache = Path(tmp) / "cache"
            snapshot = cache / "build" / "headers" / "typescript.snap"
            snapshot.parent.mkdir(parents=True)
            snapshot.write_text("snapshot")
            snapshot.with_name("typescript.snap.deps").write_text(json.dumps(["{build_lib}/ProofciJs.olean"]))
            cache.joinpath("manifest.json").write_text(json.dumps({
                "sources": lean_mod.runtime_source_hashes(ws.root),
                "header_snapshots": {
                    "typescript": {"imports": ["Aeneas", "ProofciJs"], "file": "build/headers/typescript.snap"},
                },
            }))
            original = lean_mod.RUNTIME_CACHE
            lean_mod.RUNTIME_CACHE = cache
            try:
                prepared = lean_mod.prepare_header_snapshot(ws, ["Aeneas", "ProofciJs", "ProofciAsync"])
                self.assertIsNotNone(prepared)
                self.assertTrue(prepared.is_symlink())
                deps = prepared.with_name(prepared.name + ".deps").read_text()
                self.assertIn(str(ws.root / ".lake" / "build" / "lib" / "lean"), deps)
                self.assertIsNone(lean_mod.prepare_header_snapshot(ws, ["ProofciJs", "Aeneas"]))
                (ws.root / "ProofciJs.lean").write_text("-- changed\n")
                self.assertIsNone(lean_mod.prepare_header_snapshot(ws, ["Aeneas", "ProofciJs"]))
            finally:
                lean_mod.RUNTIME_CACHE = original

class ComparatorExportTests(unittest.TestCase):
    def workspace(self, tmp):
        root = Path(tmp) / "judge-1"
        root.mkdir()
        return lean_mod.Workspace(root, "Model")

    def test_comparator_never_starts_with_an_expired_deadline(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            with mock.patch.object(subprocess, "run") as run:
                result = lean_mod._comparator_run(ws, 5, deadline=time.monotonic() - 0.01)
            run.assert_not_called()
            self.assertEqual(result.status, 124)
            self.assertTrue(result.timed_out)
            self.assertTrue(result.queued)
            self.assertTrue(result.deadline_exceeded)
            self.assertIn("wall deadline", result.output)

    def test_export_mode_builds_proofs_before_waiting_for_the_challenge_export(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            events = []

            def fake_lake(workspace, args, timeout=900, **kwargs):
                events.append(("build", tuple(args)))
                return lean_mod.sandbox.Result(0, "")

            def fake_export(workspace, module, theorems, destination, timeout=900, **kwargs):
                events.append(("solution-export", module))
                destination.write_text("solution")
                return destination

            challenge_path = Path(tmp) / "contract.export"
            challenge_path.write_text("challenge")

            def challenge():
                events.append(("challenge-export",))
                return challenge_path

            calls = []

            def fake_run(workspace, timeout, challenge_export=None, solution_export=None, **kwargs):
                calls.append((challenge_export, solution_export))
                events.append(("comparator",))
                return lean_mod.sandbox.Result(0, "Your solution is okay!")

            with mock.patch.object(lean_mod, "_lake", side_effect=fake_lake), \
                    mock.patch.object(lean_mod, "export_module", side_effect=fake_export), \
                    mock.patch.object(lean_mod, "nanoda_kernel", return_value=lean_mod.sandbox.Result(0, "")), \
                    mock.patch.object(lean_mod, "_comparator_run", side_effect=fake_run):
                verdict = lean_mod.comparator(ws, ["thm"], challenge_export=challenge)
            self.assertTrue(verdict.accepted)
            self.assertEqual(events[0], ("build", ("build", "Proofs")))
            self.assertLess(events.index(("solution-export", "Proofs")), events.index(("challenge-export",)))
            self.assertEqual(events[-1], ("comparator",))
            self.assertEqual(calls[0][0], Path(tmp) / "contract.export")
            self.assertEqual(calls[0][1], ws.root.parent / f"{ws.root.name}-solution.export")

    def test_nanoda_still_rejects_when_the_comparator_accepts(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            def fake_export(workspace, module, theorems, destination, timeout=900, **kwargs):
                destination.write_text("solution")
                return destination
            with mock.patch.object(lean_mod, "_lake", return_value=lean_mod.sandbox.Result(0, "")), \
                    mock.patch.object(lean_mod, "export_module", side_effect=fake_export), \
                    mock.patch.object(lean_mod, "nanoda_kernel", return_value=lean_mod.sandbox.Result(1, "bad")), \
                    mock.patch.object(lean_mod, "_comparator_run", return_value=lean_mod.sandbox.Result(0, "Your solution is okay!")):
                challenge_path = Path(tmp) / "contract.export"
                challenge_path.write_text("challenge")
                verdict = lean_mod.comparator(ws, ["thm"], challenge_export=lambda: challenge_path)
            self.assertFalse(verdict.accepted)
            self.assertIn("nanoda kernel", verdict.reason)

    def test_export_mode_leaves_nanoda_to_the_parallel_lane(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            def fake_export(workspace, module, theorems, destination, timeout=900, **kwargs):
                destination.write_text("solution")
                return destination
            with mock.patch.object(lean_mod, "_lake", return_value=lean_mod.sandbox.Result(0, "")), \
                    mock.patch.object(lean_mod, "export_module", side_effect=fake_export), \
                    mock.patch.object(lean_mod, "nanoda_kernel", return_value=lean_mod.sandbox.Result(0, "")), \
                    mock.patch.object(lean_mod, "_comparator_run", return_value=lean_mod.sandbox.Result(0, "Your solution is okay!")):
                challenge_path = Path(tmp) / "contract.export"
                challenge_path.write_text("challenge")
                verdict = lean_mod.comparator(ws, ["thm"], challenge_export=lambda: challenge_path)
            self.assertTrue(verdict.accepted)
            config = json.loads((ws.root.parent / f"{ws.root.name}-comparator.json").read_text())
            self.assertNotIn("external_kernels", config)

    def test_candidate_compilation_is_isolated_from_the_comparator_workspace(self):
        with tempfile.TemporaryDirectory() as tmp:
            controller_root = Path(tmp) / "pristine"
            solution_root = Path(tmp) / "judge-1"
            for root in (controller_root, solution_root):
                (root / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
                (root / "Proofs.lean").write_text("theorem thm : True := trivial\n")
            (controller_root / ".lake" / "build" / "lib" / "lean" / "Model.olean").write_text("trusted")
            controller = lean_mod.Workspace(controller_root, "Model")
            solution = lean_mod.Workspace(solution_root, "Model")
            challenge_path = Path(tmp) / "contract.export"
            challenge_path.write_text("challenge")
            build_workspaces = []
            export_workspaces = []
            run_evidence = []
            nanoda_paths = []

            def fake_lake(workspace, args, timeout=900, **kwargs):
                build_workspaces.append(workspace)
                return lean_mod.sandbox.Result(0, "")

            def fake_export(workspace, module, theorems, destination, timeout=900, **kwargs):
                export_workspaces.append(workspace)
                destination.write_text("solution")
                return destination

            def fake_nanoda(export_path, timeout=900, **kwargs):
                nanoda_paths.append(Path(export_path))
                return lean_mod.sandbox.Result(0, "")

            def fake_run(workspace, timeout, challenge_export=None, solution_export=None, **kwargs):
                run_evidence.append({
                    "workspace": workspace,
                    "has_build_artifacts": (workspace.root / ".lake" / "build").exists(),
                    "challenge": challenge_export,
                    "solution": solution_export,
                    "config_path": kwargs.get("config_path"),
                })
                return lean_mod.sandbox.Result(0, "Your solution is okay!")

            with mock.patch.object(lean_mod, "build_module_direct", return_value=None), \
                    mock.patch.object(lean_mod, "_lake", side_effect=fake_lake), \
                    mock.patch.object(lean_mod, "export_module", side_effect=fake_export), \
                    mock.patch.object(lean_mod, "nanoda_kernel", side_effect=fake_nanoda), \
                    mock.patch.object(lean_mod, "_comparator_run", side_effect=fake_run):
                verdict = lean_mod.comparator(
                    solution, ["thm"], challenge_export=lambda: challenge_path, controller_ws=controller)

            self.assertTrue(verdict.accepted)
            self.assertEqual(build_workspaces, [solution])
            self.assertEqual(export_workspaces, [solution])
            self.assertEqual(len(run_evidence), 1)
            comparator_ws = run_evidence[0]["workspace"]
            self.assertNotEqual(comparator_ws.root, solution.root)
            self.assertNotEqual(comparator_ws.root, controller.root)
            self.assertFalse(run_evidence[0]["has_build_artifacts"])
            self.assertEqual(nanoda_paths, [run_evidence[0]["solution"]])
            config_path = Path(run_evidence[0]["config_path"])
            self.assertFalse(config_path.is_relative_to(solution.root))
            self.assertFalse(Path(run_evidence[0]["solution"]).is_relative_to(solution.root))
            self.assertFalse(Path(run_evidence[0]["challenge"]).is_relative_to(solution.root))

    def test_fast_path_fallback_uses_a_fresh_controller_with_the_same_proof_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            controller_root = Path(tmp) / "pristine"
            solution_root = Path(tmp) / "judge-1"
            for root in (controller_root, solution_root):
                (root / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
            (controller_root / "Proofs.lean").write_text("original proof\n")
            (solution_root / "Proofs.lean").write_text("repaired proof\n")
            (controller_root / ".lake" / "build" / "lib" / "lean" / "Model.olean").write_text("trusted")
            (solution_root / ".lake" / "build" / "lib" / "lean" / "Proofs.olean").write_text("proof-built")
            controller = lean_mod.Workspace(controller_root, "Model")
            solution = lean_mod.Workspace(solution_root, "Model")
            evidence = []

            def fake_run(workspace, timeout, challenge_export=None, solution_export=None, **kwargs):
                config_path = Path(kwargs["config_path"])
                evidence.append({
                    "workspace": workspace,
                    "proofs": (workspace.root / "Proofs.lean").read_text(),
                    "trusted_artifact": (workspace.root / ".lake" / "build" / "lib" / "lean" / "Model.olean").is_file(),
                    "proof_artifact": (workspace.root / ".lake" / "build" / "lib" / "lean" / "Proofs.olean").exists(),
                    "config": json.loads(config_path.read_text()),
                    "config_path": config_path,
                })
                return lean_mod.sandbox.Result(0, "Your solution is okay!")

            with mock.patch.object(lean_mod, "build_module_direct", return_value=None), \
                    mock.patch.object(lean_mod, "_lake", return_value=lean_mod.sandbox.Result(0, "")), \
                    mock.patch.object(lean_mod, "export_module", return_value=None), \
                    mock.patch.object(lean_mod, "_comparator_run", side_effect=fake_run):
                verdict = lean_mod.comparator(
                    solution, ["thm"], challenge_export=lambda: None, controller_ws=controller)

            self.assertTrue(verdict.accepted)
            self.assertEqual(len(evidence), 1)
            fallback_ws = evidence[0]["workspace"]
            self.assertNotEqual(fallback_ws.root, solution.root)
            self.assertNotEqual(fallback_ws.root, controller.root)
            self.assertEqual(evidence[0]["proofs"], "repaired proof\n")
            self.assertTrue(evidence[0]["trusted_artifact"])
            self.assertFalse(evidence[0]["proof_artifact"])
            self.assertIn("external_kernels", evidence[0]["config"])
            self.assertFalse(evidence[0]["config_path"].is_relative_to(solution.root))

    def test_an_export_that_changes_during_comparison_is_fail_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            challenge_path = Path(tmp) / "contract.export"
            challenge_path.write_text("challenge")

            def fake_export(workspace, module, theorems, destination, timeout=900, **kwargs):
                destination.write_text("solution")
                return destination

            def tampering_run(workspace, timeout, challenge_export=None, solution_export=None, **kwargs):
                Path(solution_export).write_text("changed")
                return lean_mod.sandbox.Result(0, "Your solution is okay!")

            with mock.patch.object(lean_mod, "_lake", return_value=lean_mod.sandbox.Result(0, "")), \
                    mock.patch.object(lean_mod, "export_module", side_effect=fake_export), \
                    mock.patch.object(lean_mod, "nanoda_kernel", return_value=lean_mod.sandbox.Result(0, "")), \
                    mock.patch.object(lean_mod, "_comparator_run", side_effect=tampering_run):
                verdict = lean_mod.comparator(ws, ["thm"], challenge_export=lambda: challenge_path)

            self.assertFalse(verdict.accepted)
            self.assertIn("changed during comparison", verdict.output)

    def test_export_module_streams_outside_writable_space_and_seals_the_result(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            calls = []

            def fake_run(command, **kwargs):
                calls.append((command, kwargs))
                Path(kwargs["stdout_path"]).write_text("solution")
                return lean_mod.sandbox.Result(0, "")

            destination = Path(tmp) / "solution.export"
            with mock.patch.object(lean_mod.shutil, "which", return_value="/opt/lean/bin/leanexport"), \
                    mock.patch.object(lean_mod, "_export_lean_path", return_value="/deps"), \
                    mock.patch.object(lean_mod.sandbox, "run", side_effect=fake_run):
                exported = lean_mod.export_module(ws, "Proofs", ["thm"], destination)

            self.assertEqual(exported, destination)
            self.assertEqual(calls[0][1]["writable"], [])
            self.assertEqual(calls[0][1]["cwd"], ws.root)
            self.assertEqual(stat.S_IMODE(destination.stat().st_mode), 0o444)

    def test_export_infrastructure_falls_back_to_the_standard_comparator(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            calls = []

            run_workspaces = []

            def fake_run(workspace, timeout, challenge_export=None, solution_export=None, **kwargs):
                calls.append((challenge_export, solution_export))
                run_workspaces.append(workspace)
                return lean_mod.sandbox.Result(0, "Your solution is okay!")

            with mock.patch.object(lean_mod, "_lake", return_value=lean_mod.sandbox.Result(0, "")), \
                    mock.patch.object(lean_mod, "export_module", return_value=None), \
                    mock.patch.object(lean_mod, "_comparator_run", side_effect=fake_run):
                verdict = lean_mod.comparator(ws, ["thm"], challenge_export=lambda: Path(tmp) / "contract.export")
            self.assertTrue(verdict.accepted)
            self.assertEqual(calls, [(None, None)])
            self.assertEqual(run_workspaces, [ws])

    def test_a_proof_build_failure_keeps_the_comparator_reason(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            output = "error: Proofs.lean:3:0: unsolved goals\n"
            with mock.patch.object(lean_mod, "_lake", return_value=lean_mod.sandbox.Result(1, output)), \
                    mock.patch.object(lean_mod, "export_module", side_effect=AssertionError("export ran")):
                verdict = lean_mod.comparator(ws, ["thm"], challenge_export=lambda: Path(tmp) / "contract.export")
            self.assertFalse(verdict.accepted)
            self.assertIn("the proofs do not build", verdict.reason)
            self.assertIn("unsolved goals", verdict.reason)


class SeededProofPruningTests(unittest.TestCase):
    SOURCE = ("import X\n"
              "\n"
              "theorem clean : True := by\n"
              "  trivial\n"
              "\n"
              "theorem bad (x : Nat) : True := by\n"
              "  trivial\n")

    def workspace(self, tmp):
        root = Path(tmp)
        (root / "Proofs.lean").write_text(self.SOURCE)
        return SimpleNamespace(root=root)

    def test_first_comparator_output_replaces_the_duplicate_first_build(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            calls = []

            def fake_lake(_ws, _args, **kwargs):
                calls.append(1)
                return lean_mod.sandbox.Result(0, "")

            entries = []
            seed = ("Building Proofs\n"
                    "error: Proofs.lean:7:2: type mismatch\n"
                    "Some required targets logged failures:\n- Proofs\n")
            with mock.patch.object(lean_mod, "_lake", side_effect=fake_lake):
                removed = lean_mod.build_proofs(ws, diagnostics=entries, initial_output=seed)
            self.assertEqual(list(removed), ["bad"])
            self.assertEqual(len(calls), 1)
            self.assertEqual(entries[0]["round"], 0)

    def test_unusable_seed_falls_back_without_losing_a_fixpoint_round(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            outputs = ["error: Proofs.lean:7:2: type mismatch\n", None]
            calls = []

            def fake_lake(_ws, _args, **kwargs):
                calls.append(1)
                output = outputs.pop(0)
                return (lean_mod.sandbox.Result(1, output) if output is not None
                        else lean_mod.sandbox.Result(0, ""))

            entries = []
            with mock.patch.object(lean_mod, "_lake", side_effect=fake_lake):
                removed = lean_mod.build_proofs(ws, diagnostics=entries,
                                                initial_output="comparator rejected without compiler lines")
            self.assertEqual(list(removed), ["bad"])
            self.assertEqual(len(calls), 2)
            self.assertEqual(entries[0]["round"], 0)


class PrebuiltProofReuseTests(unittest.TestCase):
    def workspace(self, tmp):
        root = Path(tmp) / "judge-1"
        (root / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
        (root / "Model.lean").write_text("def model : Unit := ()\n")
        (root / "Contract.lean").write_text("theorem contract : True := trivial\n")
        (root / "Proofs.lean").write_text("theorem thm : True := trivial\n")
        (root / ".lake" / "build" / "lib" / "lean" / "Proofs.olean").write_text("proof artifact")
        return lean_mod.Workspace(root, "Model")

    def export_patches(self, tmp):
        challenge_path = Path(tmp) / "contract.export"
        challenge_path.write_text("challenge")

        def fake_export(workspace, module, theorems, destination, timeout=900, **kwargs):
            destination.write_text("solution")
            return destination

        return challenge_path, fake_export

    def test_matching_input_digest_reuses_the_observed_proof_build(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            digest = lean_mod.proof_input_digest(ws)
            challenge_path, fake_export = self.export_patches(tmp)
            with mock.patch.object(lean_mod, "build_module_direct",
                                   side_effect=AssertionError("proof compilation ran")), \
                    mock.patch.object(lean_mod, "_lake",
                                      side_effect=AssertionError("Lake proof compilation ran")), \
                    mock.patch.object(lean_mod, "export_module", side_effect=fake_export), \
                    mock.patch.object(lean_mod, "nanoda_kernel",
                                      return_value=lean_mod.sandbox.Result(0, "")), \
                    mock.patch.object(lean_mod, "_comparator_run",
                                      return_value=lean_mod.sandbox.Result(0, "Your solution is okay!")):
                verdict = lean_mod.comparator(ws, ["thm"], challenge_export=challenge_path,
                                              prebuilt_input_digest=digest)
            self.assertTrue(verdict.accepted)

    def test_changed_inputs_recompile_instead_of_reusing_an_artifact(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            digest = lean_mod.proof_input_digest(ws)
            (ws.root / "Contract.lean").write_text("theorem changed : True := trivial\n")
            helper = ws.root / ".lake" / "build" / "lib" / "lean" / "Proofs" / "Helper.olean"
            helper.parent.mkdir(parents=True, exist_ok=True)
            helper.write_text("stale helper")
            challenge_path, fake_export = self.export_patches(tmp)
            builds = []

            def direct_build(*args, **kwargs):
                builds.append(1)
                return lean_mod.sandbox.Result(0, "")

            with mock.patch.object(lean_mod, "build_module_direct", side_effect=direct_build), \
                    mock.patch.object(lean_mod, "export_module", side_effect=fake_export), \
                    mock.patch.object(lean_mod, "nanoda_kernel",
                                      return_value=lean_mod.sandbox.Result(0, "")), \
                    mock.patch.object(lean_mod, "_comparator_run",
                                      return_value=lean_mod.sandbox.Result(0, "Your solution is okay!")):
                verdict = lean_mod.comparator(ws, ["thm"], challenge_export=challenge_path,
                                              controller_ws=ws, prebuilt_input_digest=digest)
            self.assertTrue(verdict.accepted)
            self.assertEqual(builds, [1])
            self.assertFalse(helper.exists())

    def test_a_partial_artifact_copy_is_removed_before_recompilation(self):
        with tempfile.TemporaryDirectory() as tmp:
            source_root = Path(tmp) / "source"
            dest_root = Path(tmp) / "dest"
            for root in (source_root, dest_root):
                (root / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
            artifact = source_root / ".lake" / "build" / "lib" / "lean" / "Proofs.olean"
            artifact.write_text("artifact")
            source = lean_mod.Workspace(source_root, "Model")
            dest = lean_mod.Workspace(dest_root, "Model")
            with mock.patch.object(lean_mod.shutil, "copy2", side_effect=PermissionError("denied")):
                copied = lean_mod.copy_proof_build_artifacts(source, dest)
            self.assertFalse(copied)
            self.assertFalse((dest_root / ".lake" / "build" / "lib" / "lean" / "Proofs.olean").exists())

    def test_artifact_copying_excludes_symlinks(self):
        with tempfile.TemporaryDirectory() as tmp:
            source_root = Path(tmp) / "source"
            dest_root = Path(tmp) / "dest"
            for root in (source_root, dest_root):
                (root / ".lake" / "build" / "lib" / "lean" / "Proofs").mkdir(parents=True)
            source = lean_mod.Workspace(source_root, "Model")
            dest = lean_mod.Workspace(dest_root, "Model")
            artifact = source_root / ".lake" / "build" / "lib" / "lean" / "Proofs" / "Helper.olean"
            artifact.write_text("helper")
            outside = Path(tmp) / "outside"
            outside.write_text("outside")
            link = source_root / ".lake" / "build" / "lib" / "lean" / "Proofs.ilean"
            try:
                link.symlink_to(outside)
            except (OSError, NotImplementedError):
                pass
            lean_mod.copy_proof_build_artifacts(source, dest)
            copied = dest_root / ".lake" / "build" / "lib" / "lean" / "Proofs" / "Helper.olean"
            self.assertEqual(copied.read_text(), "helper")
            self.assertFalse((dest_root / ".lake" / "build" / "lib" / "lean" / "Proofs.ilean").exists())


if __name__ == "__main__":
    unittest.main()
