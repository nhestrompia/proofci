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


def rust_manifest(rows):
    lines = ["version: 1", "crate: .", "lean: proofci", "targets:"]
    for target, function, guarantee, theorem in rows:
        lines += [f"  - id: {target}", f"    function: {function}", "    guarantees:",
                  f"      - id: {guarantee}", f"        theorem: {theorem}"]
    return "\n".join(lines) + "\n"


def run_rust_pipeline(tmp, rows, proofs=True, build_contract=None, export_module=None,
                      audit=None, comparator=None, build_proofs=None, build_translation=None,
                      pipeline_workers=1, parallel_judges=1):
    base, head = Path(tmp) / "base", Path(tmp) / "head"
    for directory in (base, head):
        directory.mkdir()
        (directory / "proofci.yaml").write_text(rust_manifest(rows))
    ws_root = Path(tmp) / "leanws"
    ws_root.mkdir()
    if proofs:
        (ws_root / "Proofs.lean").write_text("-- proofs\n")
    workspace = lean_mod.Workspace(ws_root, "Ledger")
    functions = sorted({function for _target, function, _guarantee, _theorem in rows})
    extraction = SimpleNamespace(
        failures={}, signatures={function: {} for function in functions}, checkout=head,
        lean_file="def model : Unit := ()", module="Ledger", crate_name="ledger", modelled=[], names={},
        assumed={}, assumptions={}, effects=None, effect_text={}, arguments_relied={}, constants_relied={})
    audit_entries = {theorem: {"function_found": True, "kind": "theorem", "conclusion_mentions_function": True,
                               "function_axioms": [], "models": []}
                     for _target, _function, _guarantee, theorem in rows}
    events = []
    calls = {"comparator": [], "clone": [], "export": [], "audit": []}
    original_clone = lean_mod.clone

    def build_contract_tracked(*args, **kwargs):
        events.append("contract-start")
        try:
            if build_contract is not None:
                return build_contract(*args, **kwargs)
        finally:
            events.append("contract-end")

    def export_tracked(*args, **kwargs):
        calls["export"].append((args, kwargs))
        if export_module is not None:
            return export_module(*args, **kwargs)
        return None

    def audit_tracked(*args, **kwargs):
        calls["audit"].append((args, kwargs))
        if audit is not None:
            return audit(*args, **kwargs)
        return audit_entries

    def comparator_tracked(*args, **kwargs):
        calls["comparator"].append((args, kwargs))
        if comparator is not None:
            return comparator(*args, **kwargs)
        return lean_mod.Verdict(True, "", "")

    def clone_tracked(*args, **kwargs):
        calls["clone"].append((args, kwargs))
        return original_clone(*args, **kwargs)

    def build_proofs_tracked(*args, **kwargs):
        if build_proofs is not None:
            return build_proofs(*args, **kwargs)
        return {}

    def translation_tracked(*args, **kwargs):
        if build_translation is not None:
            return build_translation(*args, **kwargs)
        return None

    with mock.patch.object(check_mod, "PIPELINE_WORKERS", pipeline_workers), \
            mock.patch.object(check_mod, "PARALLEL_JUDGES", parallel_judges), \
            mock.patch.object(check_mod.extract, "extract", return_value=extraction), \
            mock.patch.object(lean_mod, "assemble", return_value=workspace), \
            mock.patch.object(lean_mod, "build_translation", side_effect=translation_tracked), \
            mock.patch.object(lean_mod, "clone", side_effect=clone_tracked), \
            mock.patch.object(lean_mod, "build_contract", side_effect=build_contract_tracked), \
            mock.patch.object(lean_mod, "export_module", side_effect=export_tracked), \
            mock.patch.object(lean_mod, "audit", side_effect=audit_tracked), \
            mock.patch.object(lean_mod, "build_proofs", side_effect=build_proofs_tracked), \
            mock.patch.object(lean_mod, "comparator", side_effect=comparator_tracked):
        report = check_mod.check(base, head)
    return report, events, calls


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

    def test_rust_contract_and_first_proof_compile_in_parallel(self):
        manifest = """
version: 1
crate: .
lean: proofci
targets:
  - id: t
    function: ledger::calculate_fee
    guarantees:
      - id: g
        theorem: fee_capped
"""
        function = "ledger::calculate_fee"
        with tempfile.TemporaryDirectory() as tmp:
            base, head = Path(tmp) / "base", Path(tmp) / "head"
            for directory in (base, head):
                directory.mkdir()
                (directory / "proofci.yaml").write_text(manifest)
            ws_root = Path(tmp) / "leanws"
            ws_root.mkdir()
            (ws_root / "Proofs.lean").touch()
            workspace = lean_mod.Workspace(ws_root, "Ledger")
            extraction = SimpleNamespace(
                failures={}, signatures={function: {}}, checkout=head, lean_file="def model : Unit := ()",
                module="Ledger", crate_name="ledger", modelled=[], names={}, assumed={}, assumptions={},
                effects=None, effect_text={}, arguments_relied={}, constants_relied={})
            audit_entry = {"function_found": True, "kind": "theorem", "conclusion_mentions_function": True,
                           "function_axioms": [], "models": []}
            delay = 0.25
            events = []

            def build_contract_tracked(*args, **kwargs):
                events.append("contract-start")
                time.sleep(delay)
                events.append("contract-end")

            def comparator_tracked(*args, **kwargs):
                events.append("proof-judge-lazy" if kwargs.get("challenge_export") is not None else "proof-judge")
                return lean_mod.Verdict(True, "", "")

            started = time.monotonic()
            with mock.patch.object(check_mod.extract, "extract", return_value=extraction), \
                    mock.patch.object(lean_mod, "assemble", return_value=workspace), \
                    mock.patch.object(lean_mod, "build_translation", return_value=None), \
                    mock.patch.object(lean_mod, "build_contract", side_effect=build_contract_tracked), \
                    mock.patch.object(lean_mod, "export_module", return_value=None), \
                    mock.patch.object(lean_mod, "audit", return_value={"fee_capped": audit_entry}), \
                    mock.patch.object(lean_mod, "comparator", side_effect=comparator_tracked):
                report = check_mod.check(base, head)
            elapsed = time.monotonic() - started

            self.assertEqual([(o.theorem, o.status) for o in report.outcomes], [("fee_capped", check_mod.VERIFIED)])
            self.assertIn("proof-judge-lazy", events)
            self.assertLess(events.index("proof-judge-lazy"), events.index("contract-end"))
            self.assertLess(elapsed, delay * 2)

    def test_rust_missing_proofs_fail_closed_under_one_worker(self):
        rows = [("fees", "ledger::calculate_fee", "fee-capped", "fee_capped")]
        with tempfile.TemporaryDirectory() as tmp:
            report, events, calls = run_rust_pipeline(tmp, rows, proofs=False)
            self.assertEqual([(o.theorem, o.status) for o in report.outcomes],
                             [("fee_capped", check_mod.UNPROVEN)])
            self.assertTrue(report.outcomes[0].reason.startswith("no proofs found at `proofci/Proofs.lean`"))
            self.assertEqual(calls["comparator"], [])
            self.assertEqual(events, ["contract-start", "contract-end"])
            self.assertEqual(len(calls["audit"]), 1)

    def test_rust_contract_failure_unblocks_the_speculative_proof_under_one_worker(self):
        rows = [("fees", "ledger::calculate_fee", "fee-capped", "fee_capped")]
        challenge_results = []

        def broken_contract(*args, **kwargs):
            raise lean_mod.ContractError("contract broken")

        def comparator_using_challenge(*args, **kwargs):
            challenge_results.append(kwargs["challenge_export"]())
            return lean_mod.Verdict(True, "", "")

        with tempfile.TemporaryDirectory() as tmp:
            report, _events, calls = run_rust_pipeline(
                tmp, rows, build_contract=broken_contract, comparator=comparator_using_challenge)
            self.assertEqual([(o.theorem, o.status) for o in report.outcomes],
                             [("fee_capped", check_mod.CONTRACT_STALE)])
            self.assertIn("the protected contract no longer elaborates", report.outcomes[0].reason)
            self.assertEqual(challenge_results, [None])
            self.assertEqual(calls["export"], [])
            self.assertEqual(calls["audit"], [])

    def test_rust_missing_challenge_export_uses_the_comparator_fallback_under_one_worker(self):
        rows = [("fees", "ledger::calculate_fee", "fee-capped", "fee_capped")]
        challenge_results = []

        def comparator_using_challenge(*args, **kwargs):
            challenge_results.append(kwargs["challenge_export"]())
            return lean_mod.Verdict(True, "", "")

        with tempfile.TemporaryDirectory() as tmp:
            report, _events, calls = run_rust_pipeline(tmp, rows, comparator=comparator_using_challenge)
            self.assertEqual([(o.theorem, o.status) for o in report.outcomes],
                             [("fee_capped", check_mod.VERIFIED)])
            self.assertEqual(challenge_results, [None])
            self.assertEqual(len(calls["export"]), 1)
            self.assertEqual(len(calls["audit"]), 1)

    def test_rust_export_infrastructure_errors_never_become_a_pass(self):
        rows = [("fees", "ledger::calculate_fee", "fee-capped", "fee_capped")]

        def broken_export(*args, **kwargs):
            raise RuntimeError("exporter broke")

        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(RuntimeError, "exporter broke"):
                run_rust_pipeline(tmp, rows, export_module=broken_export)

    def test_rust_audit_failure_is_contract_stale_under_one_worker(self):
        rows = [("fees", "ledger::calculate_fee", "fee-capped", "fee_capped")]

        def broken_audit(*args, **kwargs):
            raise lean_mod.ContractError("audit broken")

        with tempfile.TemporaryDirectory() as tmp:
            report, _events, _calls = run_rust_pipeline(tmp, rows, audit=broken_audit)
            self.assertEqual([(o.theorem, o.status) for o in report.outcomes],
                             [("fee_capped", check_mod.CONTRACT_STALE)])
            self.assertIn("audit broken", report.outcomes[0].reason)

    def test_rust_mixed_proof_failure_keeps_exact_attribution_under_one_worker(self):
        rows = [
            ("fees", "ledger::calculate_fee", "fee-capped", "theorem_one"),
            ("transfer", "ledger::transfer", "conservation", "theorem_two"),
        ]
        judgments = []

        def mixed_comparator(*args, **kwargs):
            judgments.append((list(args[1]), kwargs))
            if len(judgments) == 1:
                return lean_mod.Verdict(False, "the proof set was rejected", "")
            return lean_mod.Verdict(True, "", "")

        with tempfile.TemporaryDirectory() as tmp:
            report, _events, _calls = run_rust_pipeline(
                tmp, rows, comparator=mixed_comparator,
                build_proofs=lambda *args, **kwargs: {"theorem_one": "bad proof"})
            outcomes = {o.theorem: o for o in report.outcomes}
            self.assertEqual(outcomes["theorem_one"].status, check_mod.UNPROVEN)
            self.assertEqual(outcomes["theorem_one"].reason, "the proof does not check:\nbad proof")
            self.assertEqual(outcomes["theorem_two"].status, check_mod.VERIFIED)
            self.assertEqual([theorems for theorems, _kwargs in judgments],
                             [["theorem_one", "theorem_two"], ["theorem_two"]])
            self.assertIsNone(judgments[0][1]["prebuilt_input_digest"])
            self.assertIsNotNone(judgments[1][1]["prebuilt_input_digest"])
            self.assertTrue(judgments[1][1]["read_only_solution_cache"])

    def test_rust_contract_artifacts_do_not_enter_the_model_only_proof_base(self):
        rows = [("fees", "ledger::calculate_fee", "fee-capped", "fee_capped")]
        contract_workspaces = []
        proof_workspaces = []

        def write_contract_artifact(ws):
            contract_workspaces.append(ws)
            artifact = ws.root / ".lake" / "contract-written"
            artifact.parent.mkdir(parents=True, exist_ok=True)
            artifact.write_text("contract build artifact")

        def comparator_recording(*args, **kwargs):
            proof_workspaces.append((args[0], kwargs["controller_ws"]))
            return lean_mod.Verdict(True, "", "")

        with tempfile.TemporaryDirectory() as tmp:
            report, _events, _calls = run_rust_pipeline(
                tmp, rows, build_contract=write_contract_artifact, comparator=comparator_recording)
            self.assertEqual(report.outcomes[0].status, check_mod.VERIFIED)
            contract_ws = contract_workspaces[0] if contract_workspaces else None
            solution_ws, controller_ws = proof_workspaces[0]
            self.assertIsNotNone(contract_ws)
            self.assertTrue((contract_ws.root / ".lake" / "contract-written").is_file())
            self.assertFalse((solution_ws.root / ".lake" / "contract-written").exists())
            self.assertFalse((controller_ws.root / ".lake" / "contract-written").exists())
            self.assertNotEqual(solution_ws.root, controller_ws.root)

    def test_rust_translation_failure_returns_before_contract_scheduling(self):
        rows = [("fees", "ledger::calculate_fee", "fee-capped", "fee_capped")]
        with tempfile.TemporaryDirectory() as tmp:
            report, events, calls = run_rust_pipeline(
                tmp, rows, build_translation=lambda *args, **kwargs: "translation broke")
            self.assertEqual([(o.theorem, o.status) for o in report.outcomes],
                             [("fee_capped", check_mod.UNSUPPORTED)])
            self.assertIn("translation broke", report.outcomes[0].reason)
            self.assertEqual(events, [])
            self.assertEqual(calls["clone"], [])
            self.assertEqual(calls["comparator"], [])

    def test_followup_judges_share_the_observed_read_only_proof_cache(self):
        manifest = """
version: 1
language: typescript
package: .
lean: proofci
targets:
  - id: t1
    function: src/a.ts::f
    guarantees:
      - id: g1
        theorem: theorem_one
  - id: t2
    function: src/b.ts::g
    guarantees:
      - id: g2
        theorem: theorem_two
"""
        functions = ["src/a.ts::f", "src/b.ts::g"]
        theorems = ["theorem_one", "theorem_two"]
        with tempfile.TemporaryDirectory() as tmp:
            base, head = Path(tmp) / "base", Path(tmp) / "head"
            for directory in (base, head):
                directory.mkdir()
                (directory / "proofci.yaml").write_text(manifest)
            ws_root = Path(tmp) / "leanws"
            (ws_root / ".lake").mkdir(parents=True)
            (ws_root / "Proofs.lean").write_text("theorem theorem_one : True := trivial\n")
            workspace = lean_mod.Workspace(ws_root, "Model")
            extraction = SimpleNamespace(
                failures={}, signatures={function: {} for function in functions}, checkout=head,
                lean_file="def model : Unit := ()", module="Model", binds=(), files={}, imports={},
                effect_list=(), service_list=[], crate_name="Model", modelled=[], names={}, assumed={},
                assumptions={}, effects=None, effect_text={}, arguments_relied={}, constants_relied={})
            bridge_statuses = {function: bridge.FunctionStatus(function, bridge.PROVED) for function in functions}
            audit_entries = {theorem: {"function_found": True, "kind": "theorem",
                                       "conclusion_mentions_function": True,
                                       "function_axioms": [], "models": []}
                             for theorem in theorems}

            def differential_with_inputs(*args, **kwargs):
                differential = Path(args[2]) / "differential"
                differential.mkdir(parents=True, exist_ok=True)
                (differential / "inputs.json").write_text(json.dumps({function: [1] for function in functions}))
                (differential / "inputs-ts.json").write_text(json.dumps({function: ["1"] for function in functions}))
                return [], [], None

            comparator_calls = []

            def comparator_tracked(*args, **kwargs):
                comparator_calls.append((args, kwargs))
                if len(comparator_calls) == 1:
                    return lean_mod.Verdict(False, "the proofs do not build", "wrong-phase comparator output")
                return lean_mod.Verdict(False, "still unproven", "")

            with mock.patch.object(ts_mod, "extract", return_value=extraction), \
                    mock.patch.object(lean_mod, "assemble", return_value=workspace), \
                    mock.patch.object(lean_mod, "build_translation", return_value=None), \
                    mock.patch.object(lean_mod, "build_contract"), \
                    mock.patch.object(lean_mod, "export_module", return_value=None), \
                    mock.patch.object(lean_mod, "audit", return_value=audit_entries), \
                    mock.patch.object(lean_mod, "vacuity", return_value=({theorem: [] for theorem in theorems}, {})), \
                    mock.patch.object(lean_mod, "comparator", side_effect=comparator_tracked), \
                    mock.patch.object(lean_mod, "build_proofs", return_value={}), \
\
                    mock.patch.object(ts_mod, "differential", side_effect=differential_with_inputs), \
                    mock.patch.object(ts_mod, "equivalence", return_value=([], [])), \
                    mock.patch.object(bridge, "run", return_value=bridge_statuses):
                report = check_mod.check(base, head)

            digests = [kwargs.get("prebuilt_input_digest") for _args, kwargs in comparator_calls]
            read_only = [kwargs.get("read_only_solution_cache") for _args, kwargs in comparator_calls]
            solutions = [args[0] if args else None for args, _kwargs in comparator_calls]
            self.assertGreaterEqual(len(comparator_calls), 3,
                                    f"outcomes={[(o.theorem, o.status, o.reason) for o in report.outcomes]}")
            self.assertIsNone(digests[0])
            self.assertFalse(read_only[0])
            self.assertTrue(all(digest is not None for digest in digests[1:]))
            self.assertEqual(read_only[1:], [True] * (len(read_only) - 1))
            self.assertTrue(all(solution is solutions[1] for solution in solutions[1:]))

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
            self.assertEqual(calls[0][1].parent, ws.root.parent)
            self.assertRegex(calls[0][1].name, rf"^{ws.root.name}-comparator-.+-solution\.export$")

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
            configs = list(ws.root.parent.glob(f"{ws.root.name}-comparator-*.json"))
            self.assertEqual(len(configs), 1)
            config = json.loads(configs[0].read_text())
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
            with mock.patch.object(lean_mod, "build_module_direct", return_value=None), \
                    mock.patch.object(lean_mod, "_lake", return_value=lean_mod.sandbox.Result(1, output)), \
                    mock.patch.object(lean_mod, "export_module", side_effect=AssertionError("export ran")):
                verdict = lean_mod.comparator(ws, ["thm"], challenge_export=lambda: Path(tmp) / "contract.export")
            self.assertFalse(verdict.accepted)
            self.assertIn("the proofs do not build", verdict.reason)
            self.assertIn("unsolved goals", verdict.reason)
            evidence = verdict.proof_build_evidence
            self.assertIsNotNone(evidence)
            self.assertEqual(evidence.input_digest, lean_mod.proof_input_digest(ws))
            self.assertEqual(evidence.compile_kind, "lake")
            self.assertTrue(evidence.complete)
            self.assertIn("unsolved goals", evidence.output)

    def test_a_direct_proof_build_failure_marks_direct_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            output = "Proofs.lean:3:0: error: unsolved goals\n"
            with mock.patch.object(lean_mod, "build_module_direct",
                                   return_value=lean_mod.sandbox.Result(1, output)), \
                    mock.patch.object(lean_mod, "_lake", side_effect=AssertionError("Lake fallback ran")), \
                    mock.patch.object(lean_mod, "export_module", side_effect=AssertionError("export ran")):
                verdict = lean_mod.comparator(ws, ["thm"], challenge_export=lambda: Path(tmp) / "contract.export")
            self.assertFalse(verdict.accepted)
            evidence = verdict.proof_build_evidence
            self.assertIsNotNone(evidence)
            self.assertEqual(evidence.compile_kind, "direct")
            self.assertTrue(evidence.complete)

    def test_truncated_proof_build_output_is_marked_incomplete(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            truncated = lean_mod.sandbox.Result(1, "error: Proofs.lean:3:0: unsolved goals\n",
                                                output_complete=False)
            with mock.patch.object(lean_mod, "build_module_direct", return_value=truncated), \
                    mock.patch.object(lean_mod, "export_module", side_effect=AssertionError("export ran")):
                verdict = lean_mod.comparator(ws, ["thm"], challenge_export=lambda: Path(tmp) / "contract.export")
            self.assertFalse(verdict.accepted)
            self.assertIsNotNone(verdict.proof_build_evidence)
            self.assertFalse(verdict.proof_build_evidence.complete)

    def test_generic_comparator_output_carries_no_pruning_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            output = ("comparator rejected the solution\n"
                      "error: Proofs.lean:3:0: unsolved goals\n")
            with mock.patch.object(lean_mod, "_comparator_run",
                                   return_value=lean_mod.sandbox.Result(1, output)):
                verdict = lean_mod.comparator(ws, ["thm"])
            self.assertFalse(verdict.accepted)
            self.assertIsNone(verdict.proof_build_evidence)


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
        return SimpleNamespace(root=root, crate_module="Model")

    def evidence(self, ws, output, complete=True, digest=None, compile_kind="direct"):
        return lean_mod.ProofBuildEvidence(
            output, digest or lean_mod.proof_input_digest(ws), compile_kind, complete)

    def test_attributed_first_build_output_replaces_the_duplicate_first_build(self):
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
                removed = lean_mod.build_proofs(ws, diagnostics=entries,
                                                initial_evidence=self.evidence(ws, seed))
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
            evidence = self.evidence(ws, "comparator rejected without compiler lines")
            with mock.patch.object(lean_mod, "_lake", side_effect=fake_lake):
                removed = lean_mod.build_proofs(ws, diagnostics=entries, initial_evidence=evidence)
            self.assertEqual(list(removed), ["bad"])
            self.assertEqual(len(calls), 2)
            self.assertEqual(entries[0]["round"], 0)

    def test_incomplete_seed_output_is_not_attributed_to_round_zero(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            outputs = ["error: Proofs.lean:7:2: type mismatch\n", None]
            calls = []

            def fake_lake(_ws, _args, **kwargs):
                calls.append(1)
                output = outputs.pop(0)
                return (lean_mod.sandbox.Result(1, output) if output is not None
                        else lean_mod.sandbox.Result(0, ""))

            seed = "error: Proofs.lean:7:2: type mismatch\n"
            evidence = self.evidence(ws, seed, complete=False)
            with mock.patch.object(lean_mod, "_lake", side_effect=fake_lake):
                removed = lean_mod.build_proofs(ws, initial_evidence=evidence)
            self.assertEqual(list(removed), ["bad"])
            self.assertEqual(len(calls), 2)

    def test_a_seed_for_other_input_bytes_is_ignored(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            calls = []

            def fake_lake(_ws, _args, **kwargs):
                calls.append(1)
                return lean_mod.sandbox.Result(0, "")

            seed = "error: Proofs.lean:7:2: type mismatch\n"
            evidence = self.evidence(ws, seed, digest="different-input")
            with mock.patch.object(lean_mod, "_lake", side_effect=fake_lake):
                removed = lean_mod.build_proofs(ws, initial_evidence=evidence)
            self.assertEqual(removed, {})
            self.assertEqual(len(calls), 1)


class PrebuiltProofReuseTests(unittest.TestCase):
    def workspace(self, tmp, name="judge-1"):
        root = Path(tmp) / name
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

    def successful_reuse(self, ws, controller, digest, challenge_path, fake_export, read_only=True):
        with mock.patch.object(lean_mod, "build_module_direct",
                               side_effect=AssertionError("proof compilation ran")), \
                mock.patch.object(lean_mod, "_lake",
                                  side_effect=AssertionError("Lake proof compilation ran")), \
                mock.patch.object(lean_mod, "export_module", side_effect=fake_export), \
                mock.patch.object(lean_mod, "nanoda_kernel",
                                  return_value=lean_mod.sandbox.Result(0, "")), \
                mock.patch.object(lean_mod, "_comparator_run",
                                  return_value=lean_mod.sandbox.Result(0, "Your solution is okay!")):
            return lean_mod.comparator(
                ws, ["thm"], challenge_export=challenge_path, controller_ws=controller,
                prebuilt_input_digest=digest, read_only_solution_cache=read_only)

    def test_matching_input_digest_reuses_the_observed_proof_build(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            controller = self.workspace(tmp, "controller")
            digest = lean_mod.proof_input_digest(ws)
            challenge_path, fake_export = self.export_patches(tmp)
            verdict = self.successful_reuse(ws, controller, digest, challenge_path, fake_export)
            self.assertTrue(verdict.accepted)

    def test_an_unrelated_nested_proofs_filename_is_not_a_reuse_input(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            controller = self.workspace(tmp, "controller")
            unrelated = ws.root / ".lake" / "build" / "lib" / "lean" / "Other" / "Proofs.olean"
            unrelated.parent.mkdir(parents=True)
            unrelated.write_text("unrelated nested filename")
            digest = lean_mod.proof_input_digest(ws)
            challenge_path, fake_export = self.export_patches(tmp)
            verdict = self.successful_reuse(ws, controller, digest, challenge_path, fake_export)
            self.assertTrue(verdict.accepted)
            self.assertEqual(unrelated.read_text(), "unrelated nested filename")

    def test_a_symlinked_cache_directory_is_never_traversed_on_the_host(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            controller = self.workspace(tmp, "controller")
            cache = ws.root / ".lake" / "build" / "lib" / "lean"
            outside = Path(tmp) / "outside-helpers"
            outside.mkdir()
            (outside / "Helper.olean").write_text("outside helper")
            try:
                (cache / "Proofs").symlink_to(outside, target_is_directory=True)
            except (OSError, NotImplementedError) as error:
                self.skipTest(f"symlinks unavailable: {error}")
            digest = lean_mod.proof_input_digest(ws)
            challenge_path, fake_export = self.export_patches(tmp)
            verdict = self.successful_reuse(ws, controller, digest, challenge_path, fake_export)
            self.assertTrue(verdict.accepted)
            self.assertEqual((outside / "Helper.olean").read_text(), "outside helper")

    def test_changed_inputs_recompile_in_an_ordinary_disposable_workspace(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            controller = self.workspace(tmp, "controller")
            digest = lean_mod.proof_input_digest(ws)
            (ws.root / "Contract.lean").write_text("theorem changed : True := trivial\n")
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
                verdict = lean_mod.comparator(
                    ws, ["thm"], challenge_export=challenge_path, controller_ws=controller,
                    prebuilt_input_digest=digest)
            self.assertTrue(verdict.accepted)
            self.assertEqual(builds, [1])

    def fallback_run(self, tmp):
        runs = []

        def fake_run(workspace, timeout, challenge_export=None, solution_export=None, **kwargs):
            runs.append(workspace)
            return lean_mod.sandbox.Result(0, "Your solution is okay!")

        return runs, fake_run

    def assert_trusted_fallback(self, verdict, runs, ws, controller):
        self.assertTrue(verdict.accepted)
        self.assertEqual(len(runs), 1)
        self.assertNotEqual(runs[0].root, ws.root)
        self.assertNotEqual(runs[0].root, controller.root)
        self.assertEqual((controller.root / ".lake" / "build" / "lib" / "lean" / "Proofs.olean").read_text(),
                         "proof artifact")

    def test_changed_inputs_never_compile_in_the_shared_read_only_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            controller = self.workspace(tmp, "controller")
            digest = lean_mod.proof_input_digest(ws)
            (ws.root / "Contract.lean").write_text("theorem changed : True := trivial\n")
            challenge_path, fake_export = self.export_patches(tmp)
            runs, fake_run = self.fallback_run(tmp)
            with mock.patch.object(lean_mod, "build_module_direct",
                                   side_effect=AssertionError("compiled in the shared cache")), \
                    mock.patch.object(lean_mod, "export_module", side_effect=fake_export), \
                    mock.patch.object(lean_mod, "_comparator_run", side_effect=fake_run):
                verdict = lean_mod.comparator(
                    ws, ["thm"], challenge_export=challenge_path, controller_ws=controller,
                    prebuilt_input_digest=digest, read_only_solution_cache=True)
            self.assert_trusted_fallback(verdict, runs, ws, controller)

    def test_failed_reuse_falls_back_through_the_trusted_controller(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = self.workspace(tmp)
            controller = self.workspace(tmp, "controller")
            digest = lean_mod.proof_input_digest(ws)
            challenge_path, _fake_export = self.export_patches(tmp)
            runs, fake_run = self.fallback_run(tmp)
            with mock.patch.object(lean_mod, "build_module_direct",
                                   side_effect=AssertionError("proof compilation ran")), \
                    mock.patch.object(lean_mod, "export_module", return_value=None), \
                    mock.patch.object(lean_mod, "_comparator_run", side_effect=fake_run):
                verdict = lean_mod.comparator(
                    ws, ["thm"], challenge_export=challenge_path, controller_ws=controller,
                    prebuilt_input_digest=digest, read_only_solution_cache=True)
            self.assert_trusted_fallback(verdict, runs, ws, controller)

if __name__ == "__main__":
    unittest.main()
