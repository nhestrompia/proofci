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

from proofci import bridge, lean, manifest, mutation, typescript

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests" / "fixtures" / "effect-bridge" / "cases.ts"
SIBLINGS = FIXTURE.parent / "siblings.ts"
EFFECT_TGZ = ROOT / "examples" / "ts-effect" / "effect-4.1.5.tgz"
TARGETS = ["src/cases.ts::simple", "src/cases.ts::flat", "src/cases.ts::caught", "src/uncaught.ts::uncaught",
           "src/conditional.ts::conditional", "src/narrowed.ts::narrowed"]
# t3code functions (examples/ts-effect) that branch on `!== undefined` around a typed failure.
T3_EXAMPLE = ROOT / "examples" / "ts-effect"
T3_TARGETS = ["src/threadAccess.ts::resolveProjectId", "src/threadAccess.ts::resolveThreadId"]
# Its test calls a function of the package, which the async bridge has no theorem for yet.
T3_REFUSED = "src/delegatedTaskModes.ts::resolveInteractionMode"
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
        shutil.copy(FIXTURE.parent / "narrowed.ts", self.package / "src" / "narrowed.ts")
        shutil.copy(SIBLINGS, self.package / "src" / "siblings.ts")
        self.checkout = self.package.parent
        self.vendor = self.work / "vendor"
        (self.work / "install").mkdir()
        self.assertEqual(typescript.install(self.checkout, "package", self.vendor, self.work / "install"),
                         ["package"])

    def extract_targets(self):
        self.extractions = {}
        for index, target in enumerate(TARGETS):
            case_work = self.work / f"case-{index}"
            case_work.mkdir()
            extraction = typescript.extract(self.checkout, "package", case_work, [target],
                                            vendor_dir=self.vendor)
            self.assertEqual(extraction.failures, {}, target)
            self.extractions[target] = extraction

    def test_pipe_cases_bridge_and_match_the_pinned_effect_runtime(self):
        self.extract_targets()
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

        # Mutate only the generated typed view of a branching pipeline: a wrong value in one
        # branch, and the branches swapped. Core, lowered again from the unchanged source,
        # is the same, and the bridge no longer checks.
        conditional = "src/conditional.ts::conditional"
        cond_view = baseline_views[conditional]
        self.negative(conditional, cond_view, "Js.Eff.pure (Js.lit (5))", "Js.Eff.pure (Js.lit (6))",
                      "negative-conditional-value", positive_core)
        self.negative(conditional, cond_view, "(if n.val > 0 then", "(if ¬(n.val > 0) then",
                      "negative-conditional-swap", positive_core)

        # The t3code functions, from a copy of the example package.
        t3_work = self.work / "t3"
        t3_package = t3_work / "repo" / "package"
        shutil.copytree(T3_EXAMPLE, t3_package, ignore=shutil.ignore_patterns("proofci", "node_modules"))
        (t3_work / "install").mkdir()
        t3_vendor = t3_work / "vendor"
        t3_effects = manifest.parse((T3_EXAMPLE / "proofci.yaml").read_bytes()).effects
        self.assertEqual(typescript.install(t3_package.parent, "package", t3_vendor, t3_work / "install"),
                         ["package"])
        # One extraction of every target of the example, with its `effects`, as `check` does:
        # the module then also holds `consumeProofJti`'s service methods, whose arguments
        # include the service handle.
        t3_all = T3_TARGETS + [T3_REFUSED, "src/replayStore.ts::consumeProofJti"]
        t3_case = t3_work / "case"
        t3_case.mkdir()
        t3_extraction = typescript.extract(t3_package.parent, "package", t3_case, t3_all,
                                           vendor_dir=t3_vendor, effects=t3_effects)
        self.assertEqual(t3_extraction.failures, {})
        (t3_case / "bridges").mkdir()
        bridged = bridge.run(t3_extraction, t3_case / "bridges", T3_TARGETS + [T3_REFUSED],
                             timeout=900, budget=900, jobs=1)
        self.assertEqual(bridged[T3_REFUSED].status, bridge.TESTED)
        self.assertIn("an Effect pipeline that calls a function of the package has no bridge yet",
                      bridged[T3_REFUSED].reason)
        for index, target in enumerate(T3_TARGETS):
            self.assertEqual(bridged[target].status, bridge.PROVED, bridged[target].reason)
            self.extractions[target] = t3_extraction
            baseline_views[target] = t3_extraction.lean_file.read_text()
            core_out = t3_work / f"core-{index}"
            core_out.mkdir()
            files, reasons = bridge.generate(t3_extraction, [target], core_out)
            self.assertNotIn(target, reasons)
            positive_core[target] = (core_out / files[target]).read_text().split("namespace Gen", 1)[1]
        project = T3_TARGETS[0]
        project_view = baseline_views[project]
        self.negative(project, project_view, "((Js.Eff.pure tmp1.projectId))", "((Js.Eff.pure tmp1.id))",
                      "negative-project-value", positive_core)
        # The two outcomes of the inner branch swapped: a missing caller succeeds, a present one fails.
        body = project_view[project_view.index("def src.threadAccess.resolveProjectId "):]
        failure = body[body.index("((Js.Eff.fail (Proofci.Effects.Failure"):]
        failure = failure[:failure.index("\n")]
        swapped = project_view.replace(failure, "((Js.Eff.pure (js!\"none\")))", 1).replace(
            "((Js.Eff.pure tmp1.projectId))))", failure + "))", 1)
        self.negative(project, project_view, project_view, swapped, "negative-project-swap", positive_core)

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

    def test_bridge_covers_failure_constructors_it_never_produces(self):
        # `found` sits in a module whose `Failure` also has `StoreError` and the package's
        # `NoSuchElementError` (from `required`): the bridge relates them to no value and proves.
        found, required = "src/siblings.ts::found", "src/siblings.ts::required"
        case_work = self.work / "siblings"
        case_work.mkdir()
        extraction = typescript.extract(self.checkout, "package", case_work, [found, required],
                                        vendor_dir=self.vendor)
        self.assertEqual(extraction.failures, {})
        view = extraction.lean_file.read_text()
        self.assertIn("| NoSuchElementError (v : _root_.Proofci.Package.effect.NoSuchElementError)", view)
        self.assertIn("| StoreError (v :", view)
        (case_work / "bridges").mkdir()
        bridged = bridge.run(extraction, case_work / "bridges", [found], timeout=900, budget=900, jobs=1)
        self.assertEqual(bridged[found].status, bridge.PROVED, bridged[found].reason)
        text = (case_work / "bridges" / "bridge" / "B0.lean").read_text()
        self.assertIn("| .NoSuchElementError _, _ => False", text)
        self.assertIn("| .StoreError _, _ => False", text)

    def negative(self, target, view, old, new, dirname, positive_core):
        """The bridge of `target` fails once its typed view has `old` replaced by `new`."""
        self.assertIn(old, view, dirname)
        mutated = view.replace(old, new, 1)
        self.assertNotEqual(mutated, view, dirname)
        extraction = self.extractions[target]
        extraction.lean_file.write_text(mutated)
        try:
            out = self.work / dirname
            out.mkdir()
            files, reasons = bridge.generate(extraction, [target], out)
            self.assertNotIn(target, reasons, dirname)
            status, reason, _ = bridge.check_one(out / files[target], 900)
            self.assertEqual(status, bridge.TESTED, dirname)
            self.assertRegex(reason, "unsolved goals|did not check", dirname)
            self.assertEqual((out / files[target]).read_text().split("namespace Gen", 1)[1],
                             positive_core[target], dirname)
        finally:
            extraction.lean_file.write_text(view)


if __name__ == "__main__":
    unittest.main()
