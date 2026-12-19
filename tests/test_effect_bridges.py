"""Pinned Lean and Node regression coverage for Effect `pipe` chains.

Run inside the ProofCI image with:

    PROOFCI_TOOLCHAIN=1 python3 -m unittest tests.test_effect_bridges -v
"""
import json
import os
import shutil
import tempfile
import unittest
from pathlib import Path

from proofci import bridge, lean, mutation, typescript

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests" / "fixtures" / "effect-bridge" / "cases.ts"
EFFECT_TGZ = ROOT / "examples" / "ts-effect" / "effect-4.1.5.tgz"
TARGETS = ["src/cases.ts::simple", "src/cases.ts::flat", "src/cases.ts::caught", "src/uncaught.ts::uncaught"]
PACKAGE = {"name": "effect-bridge-fixture", "private": True, "type": "module",
           "dependencies": {"effect": "file:./effect-4.1.5.tgz"}}
LOCK = {"name": PACKAGE["name"], "lockfileVersion": 3, "requires": True, "packages": {
    "": {"name": PACKAGE["name"], "dependencies": PACKAGE["dependencies"]},
    "node_modules/effect": {
        "version": "4.1.5", "resolved": "file:effect-4.1.5.tgz", "license": "MIT",
        "integrity": "sha512-yUMWGknPZR9bHGtY+AskbG12KBDEBph2AvOTHiELt8U7hnvprLa1EyquPIbqCiXzJCRzAja0l22jdOHFLteUZw=="}}}
TSCONFIG = {"compilerOptions": {"strict": True, "target": "ES2022", "module": "ESNext",
                                  "moduleResolution": "Bundler"}}


@unittest.skipUnless(os.environ.get("PROOFCI_TOOLCHAIN"), "needs the ProofCI toolchain image")
class EffectBridgeCases(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.work = Path(self.tmp.name)
        self.package = self.work / "repo" / "package"
        (self.package / "src").mkdir(parents=True)
        shutil.copy(EFFECT_TGZ, self.package)
        (self.package / "package.json").write_text(json.dumps(PACKAGE))
        (self.package / "package-lock.json").write_text(json.dumps(LOCK))
        (self.package / "tsconfig.json").write_text(json.dumps(TSCONFIG))
        shutil.copy(FIXTURE, self.package / "src" / "cases.ts")
        shutil.copy(FIXTURE.parent / "uncaught.ts", self.package / "src" / "uncaught.ts")
        shutil.copy(FIXTURE.parent / "conditional.ts", self.package / "src" / "conditional.ts")
        self.checkout = self.package.parent
        self.vendor = self.work / "vendor"
        (self.work / "install").mkdir()
        self.assertEqual(typescript.install(self.checkout, "package", self.vendor, self.work / "install"),
                         ["package"])
        self.extractions = {}
        for index, target in enumerate(TARGETS):
            case_work = self.work / f"case-{index}"
            case_work.mkdir()
            extraction = typescript.extract(self.checkout, "package", case_work, [target],
                                            vendor_dir=self.vendor)
            self.assertEqual(extraction.failures, {}, target)
            self.extractions[target] = extraction

    def test_pipe_cases_bridge_and_match_the_pinned_effect_runtime(self):
        agree, differ = 0, 0
        positive_core = {}
        baseline_views = {target: extraction.lean_file.read_text()
                          for target, extraction in self.extractions.items()}
        for index, target in enumerate(TARGETS):
            extraction = self.extractions[target]
            case_work = self.work / f"case-{index}"
            lean_src = case_work / "lean-src"
            lean_src.mkdir()
            (lean_src / "Contract.lean").write_text(f"import {extraction.module}\n")
            ws = lean.assemble(case_work / "lean", extraction.lean_file, extraction.module,
                               lean_src, lean_src)
            self.assertIsNone(lean.build_translation(ws))

            details = {}
            (case_work / "node").mkdir()
            disagreed, notes, infra = typescript.differential(
                self.checkout, "package", case_work / "node", ws, extraction,
                cases=4, timeout=300, detail=details, priority=False)
            self.assertIsNone(infra, notes)
            self.assertEqual(disagreed, [])
            agree += sum(count.get("agree", 0) for count in details["cases"].values())
            differ += sum(count.get("differ", 0) for count in details["cases"].values())

            (case_work / "bridges").mkdir()
            bridged = bridge.run(extraction, case_work / "bridges", [target],
                                 timeout=900, budget=900, jobs=1)
            self.assertEqual(bridged[target].status, bridge.PROVED, bridged[target].reason)
            positive_file = case_work / "bridges" / "bridge" / "B0.lean"
            positive_core[target] = positive_file.read_text().split("namespace Gen", 1)[1]
        self.assertGreater(agree, 0)
        self.assertEqual(differ, 0)

        # A branch on a computed condition around a typed failure runs past the
        # bridge time limit; the generator refuses it up front, leaving it tested.
        stress = "src/conditional.ts::conditional"
        stress_work = self.work / "case-stress"
        stress_work.mkdir()
        stress_extraction = typescript.extract(self.checkout, "package", stress_work, [stress],
                                               vendor_dir=self.vendor)
        self.assertEqual(stress_extraction.failures, {})
        (stress_work / "bridges").mkdir()
        refused = bridge.run(stress_extraction, stress_work / "bridges", [stress],
                             timeout=120, budget=120, jobs=1)
        self.assertEqual(refused[stress].status, bridge.TESTED)
        self.assertIn("a branch in an Effect pipeline has no bridge yet", refused[stress].reason)

        # Mutate only the generated typed view. Core is regenerated from the
        # unchanged TypeScript source for each negative control.
        caught = "src/cases.ts::caught"
        uncaught = "src/uncaught.ts::uncaught"
        caught_extraction = self.extractions[caught]
        uncaught_extraction = self.extractions[uncaught]
        original = baseline_views[caught]
        view_marker = "Js.Eff.pure (Js.lit (9))"
        self.assertIn(view_marker, original)
        bad_value = original.replace(view_marker, "Js.Eff.pure (Js.lit (8))", 1)
        self.assertNotEqual(bad_value, original)
        caught_extraction.lean_file.write_text(bad_value)
        value_out = self.work / "negative-value"
        value_out.mkdir()
        files, reasons = bridge.generate(caught_extraction, [caught], value_out)
        self.assertNotIn(caught, reasons)
        status, reason, _ = bridge.check_one(value_out / files[caught], 900)
        self.assertEqual(status, bridge.TESTED)
        self.assertIn("unsolved goals", reason)

        original = baseline_views[uncaught]
        wrong_tag_marker = "| .LoadError tmp1 => some (do"
        # Use the union-error case so this edit remains well typed.
        self.assertIn(wrong_tag_marker, original)
        bad_tag_view = original.replace(wrong_tag_marker, "| .OtherError tmp1 => some (do", 1)
        self.assertNotEqual(bad_tag_view, original)
        uncaught_extraction.lean_file.write_text(bad_tag_view)
        tag_out = self.work / "negative-tag"
        tag_out.mkdir()
        files, reasons = bridge.generate(uncaught_extraction, [uncaught], tag_out)
        self.assertNotIn(uncaught, reasons)
        status, reason, _ = bridge.check_one(tag_out / files[uncaught], 900)
        self.assertEqual(status, bridge.TESTED)
        self.assertIn("did not check", reason)
        self.assertEqual((tag_out / files[uncaught]).read_text().split("namespace Gen", 1)[1],
                         positive_core[uncaught])

        # Also exercise the actual deterministic view mutants used by the
        # guarantee mutator. Both must fail the generated bridge theorem.
        for target, mutant_kind, dirname in (
                (uncaught, "catchTag-wrong-tag", "mutant-wrong-tag"),
                (caught, "drop-flatMap", "mutant-drop-flatmap")):
            name = target.split("::")[-1]
            lean_name = "src.uncaught.uncaught" if target.startswith("src/uncaught") else f"src.cases.{name}"
            extraction = self.extractions[target]
            original = baseline_views[target]
            candidates = mutation.plant(original, lean_name, limit=40)
            candidate = next((text for kind, _, _, text in candidates if kind == mutant_kind), None)
            self.assertIsNotNone(candidate, [kind for kind, _, _, _ in candidates])
            # The input to mutation.plant is the generated typed view. The
            # abridge generator lowers unchanged TypeScript into Core below.
            extraction.lean_file.write_text(candidate)
            out = self.work / dirname
            out.mkdir()
            files, reasons = bridge.generate(extraction, [target], out)
            self.assertNotIn(target, reasons)
            status, reason, _ = bridge.check_one(out / files[target], 900)
            self.assertEqual(status, bridge.TESTED, mutant_kind)
            self.assertIn("unsolved goals", reason, mutant_kind)
            self.assertEqual((out / files[target]).read_text().split("namespace Gen", 1)[1],
                             positive_core[target], mutant_kind)


if __name__ == "__main__":
    unittest.main()
