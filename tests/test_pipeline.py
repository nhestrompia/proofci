"""Independent verifier stages overlap without changing their results."""
import json
import shutil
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

            started = time.monotonic()
            with mock.patch.object(ts_mod, "extract", return_value=extraction), \
                    mock.patch.object(lean_mod, "assemble", return_value=workspace), \
                    mock.patch.object(lean_mod, "build_translation", return_value=None), \
                    mock.patch.object(lean_mod, "build_contract", side_effect=slept(None)), \
                    mock.patch.object(lean_mod, "audit", return_value={"some_theorem": audit_entry}), \
                    mock.patch.object(lean_mod, "comparator", return_value=lean_mod.Verdict(True, "", "")), \
                    mock.patch.object(ts_mod, "differential", side_effect=slept(([], [], None))), \
                    mock.patch.object(ts_mod, "equivalence", side_effect=slept(([], []))), \
                    mock.patch.object(bridge, "run", side_effect=slept({FUNCTION: bridge_status})):
                report = check_mod.check(base, head)
            elapsed = time.monotonic() - started

            for stage in ("equivalence", "bridge", "contract"):
                self.assertGreaterEqual(report.timings[stage], delay)
                self.assertLess(report.timings[stage], delay * 2)
            self.assertLess(elapsed, delay * 2.6)

    def test_runtime_cache_restores_only_exact_source_matches(self):
        from proofci import lean as lean_mod
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ws"
            root.mkdir()
            for name in lean_mod.RUNTIME_SOURCES:
                (root / name).write_text(f"-- {name}\n")
            cache = Path(tmp) / "cache"
            (cache / "build" / "lib").mkdir(parents=True)
            (cache / "build" / "lib" / "artifact.olean").write_text("olean")
            cache.joinpath("manifest.json").write_text(json.dumps(
                {"sources": lean_mod.runtime_source_hashes(root)}))
            original = lean_mod.RUNTIME_CACHE
            lean_mod.RUNTIME_CACHE = cache
            try:
                self.assertTrue(lean_mod.restore_runtime_cache(root))
                self.assertEqual((root / ".lake" / "build" / "lib" / "artifact.olean").read_text(), "olean")
                (root / "ProofciSpecs.lean").write_text("-- changed\n")
                root2 = Path(tmp) / "ws2"
                shutil.copytree(root, root2)
                shutil.rmtree(root2 / ".lake")
                self.assertFalse(lean_mod.restore_runtime_cache(root2))
                self.assertFalse((root2 / ".lake" / "build" / "lib" / "artifact.olean").exists())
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


if __name__ == "__main__":
    unittest.main()
