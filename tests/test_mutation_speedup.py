"""Direct-build mutation checking: batching, isolation, overlays and fallback."""

import tempfile
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from proofci import lean, mutation, sandbox

MODULE = """\
import Foo

def f (x : Js.Num) : Result Js.Num := do
  if x.val < 4 then
    Result.ok x
  else
    Result.ok x
"""


def mutant_with(body_line, marker):
    return MODULE.replace("if x.val < 4 then", body_line) + marker


KILL = mutant_with("if x.val ≤ 4 then", "")
SURVIVE = mutant_with("if x.val < 5 then", "")
EQUIVALENT = mutant_with("if x.val = 4 then", "")
BROKEN = MODULE.replace("if x.val < 4 then", "if x.val < true then")

MUTANTS = [
    ("lt-to-le", 4, "if x.val ≤ 4 then", KILL),
    ("num-literal", 4, "if x.val < 5 then", SURVIVE),
    ("eq-to-ne", 4, "if x.val = 4 then", EQUIVALENT),
    ("bad-type", 4, "if x.val < true then", BROKEN),
]


def result(status=0, output="", timed_out=False):
    return sandbox.Result(status, output, timed_out)


class Harness:
    def __init__(self, test, mutants=None, module=MODULE):
        self.test = test
        self.mutants = list(MUTANTS) if mutants is None else mutants
        self.module = module
        self.tmp = Path(tempfile.mkdtemp())
        test.addCleanup(self.cleanup)
        self.root = self.tmp / "ws"
        self.root.mkdir()
        (self.root / "Model.lean").write_text(self.module)
        (self.root / "Contract.lean").write_text("import Model\n")
        (self.root / "Proofs.lean").write_text("theorem t := by\n  skip\n")
        # A large artifact in the trusted workspace must never be copied into
        # a mutant overlay.
        artifact = self.root / ".lake" / "build" / "lib" / "lean"
        artifact.mkdir(parents=True)
        (artifact / "ProofciJs.olean").write_text("shared runtime artifact")
        self.ws = lean.Workspace(self.root, "Model")
        self.work = self.tmp / "work"
        self.work.mkdir()
        self.snapshot = self.tmp / "header.snap"
        self.snapshot.write_text("snapshot")
        self.proof_snapshot = self.tmp / "proof-header.snap"
        self.proof_snapshot.write_text("proof snapshot")
        self.eval_calls = []
        self.compiled = []
        self.rejected = []

        def build_direct(ws, module, **kwargs):
            self.compiled.append((module, ws, kwargs))
            source = ws.root / f"{module}.lean"
            text = source.read_text() if source.is_file() else ""
            if module == "Model" and "< true" in text:
                return result(1, f"{source}:4:9: error: type mismatch")
            return result(0, "")

        def direct_eval(ws, calls, text, timeout, deadline, base_lean_path,
                        header_snapshot, work=None):
            self.eval_calls.append((list(calls), text, header_snapshot, base_lean_path))
            if "< true then" in text:
                return None, result(1, "MutantCheck.lean:4:9: error: type mismatch")
            values = []
            for call in calls:
                if ("fProofciMutant0" in call or ".fProofciMutant0" in call
                        or "fProofciMutant1" in call):
                    values.append("changed")
                elif text != self.module and "ProofciMutant" not in call and ("≤ 4" in text or "< 5" in text):
                    values.append("changed")
                else:
                    values.append("same")
            return {i: value for i, value in enumerate(values)}, result(0, "")

        def legacy_eval(ws, calls, text, timeout, **kwargs):
            self.eval_calls.append((list(calls), text, "legacy", None))
            if text == self.module:
                return {i: "same" for i in range(len(calls))}
            if "≤ 4" in text:
                return {i: "changed" for i in range(len(calls))}
            if "< 5" in text:
                return {i: "changed" for i in range(len(calls))}
            if "< true" in text:
                return None
            return {i: "same" for i in range(len(calls))}

        def rejected(ws, build, theorems, judge_dir, timeout, **kwargs):
            text = (build.root / f"{build.crate_module}.lean").read_text()
            self.rejected.append((build, kwargs))
            return ["t"] if "≤ 4" in text else []

        patches = [
            mock.patch.object(mutation, "plant", return_value=list(self.mutants)),
            mock.patch.object(lean, "_export_lean_path", return_value="/base/lib"),
            mock.patch.object(lean, "prepare_header_snapshot",
                              side_effect=lambda _ws, imports: self.snapshot if imports == ["Foo"] else self.proof_snapshot),
            mock.patch.object(lean, "build_module_direct", side_effect=build_direct),
            mock.patch.object(mutation, "_direct_eval_outputs", side_effect=direct_eval),
            mock.patch.object(mutation, "_eval_outputs", side_effect=legacy_eval),
            mock.patch.object(mutation, "rejected_by", side_effect=rejected),
        ]
        for patcher in patches:
            patcher.start()
            test.addCleanup(patcher.stop)

    def cleanup(self):
        import shutil
        shutil.rmtree(self.tmp, ignore_errors=True)

    def check(self, **kwargs):
        outcome = SimpleNamespace(function="f", theorem="t")
        skipped = []
        deadline = kwargs.pop("deadline", time.monotonic() + 60)
        escaped, planted = mutation.check(
            self.ws, self.work, self.module, {"f": [["x"]]}, {"f": "f"}, 2, [outcome], [outcome],
            deadline=deadline, skipped=skipped, **kwargs)
        return escaped, planted, skipped


class DirectMutationSpeedupTest(unittest.TestCase):
    def test_batched_screening_isolates_a_poisoned_mutant_and_matches_legacy(self):
        harness = Harness(self)
        escaped, planted, skipped = harness.check(direct=True)
        self.assertEqual(planted, {"f": 4})
        self.assertEqual(skipped, [])
        # Only the surviving behavioural mutant is an escape: the killed one is
        # rejected, the equivalent one is never judged, and the broken sibling
        # does not poison the batch.
        self.assertEqual(set(escaped), {"t"})
        self.assertEqual([m["kind"] for m in escaped["t"]], ["num-literal"])
        self.assertEqual(len(harness.rejected), 2)
        self.assertEqual(len(harness.eval_calls), 6)
        composite = harness.eval_calls[1][1]
        self.assertIn("def fProofciMutant0", composite)
        self.assertIn("def fProofciMutant1", composite)
        self.assertIn("def fProofciMutant3", composite)
        self.assertTrue(any("< true then" in text and "def fProofciMutant" not in text
                            for _calls, text, _snapshot, _lean_path in harness.eval_calls[2:]))

        legacy_harness = Harness(self)
        legacy_escaped, legacy_planted, legacy_skipped = legacy_harness.check(direct=False)
        self.assertEqual(escaped, legacy_escaped)
        self.assertEqual(planted, legacy_planted)
        self.assertEqual(skipped, legacy_skipped)

    def test_details_match_between_fast_and_legacy_paths(self):
        fast_details = {}
        legacy_details = {}
        Harness(self).check(direct=True, details=fast_details)
        Harness(self).check(direct=False, details=legacy_details)
        self.assertEqual(fast_details, legacy_details)
        self.assertEqual(fast_details["f", "t"],
                         {"tested": 2, "killed": 1, "survived": 1})

    def test_unpoisoned_batch_uses_one_screening_evaluation(self):
        harness = Harness(self, MUTANTS[:3])
        escaped, planted, skipped = harness.check(direct=True)
        self.assertEqual(planted, {"f": 3})
        self.assertEqual(skipped, [])
        self.assertEqual([m["kind"] for m in escaped["t"]], ["num-literal"])
        self.assertEqual(len(harness.eval_calls), 2)
        composite = harness.eval_calls[1][1]
        self.assertIn("def fProofciMutant0", composite)
        self.assertIn("def fProofciMutant1", composite)
        self.assertIn("def fProofciMutant2", composite)

    def test_killed_mutants_have_exactly_the_same_empty_escape_verdict(self):
        strong = list(MUTANTS)
        strong[1] = ("num-literal", 4, "if x.val < 5 then", KILL)
        harness = Harness(self, strong)
        escaped, planted, _ = harness.check(direct=True)
        legacy = Harness(self, strong)
        legacy_escaped, legacy_planted, _ = legacy.check(direct=False)
        self.assertEqual((escaped, planted), (legacy_escaped, legacy_planted))
        self.assertEqual(escaped, {})

    def test_overlay_reuses_the_base_lean_path_without_copying_artifacts(self):
        harness = Harness(self)
        harness.check(direct=True)
        model_builds = [ws for module, ws, _kwargs in harness.compiled if module == "Model"]
        self.assertEqual(len(model_builds), 2)
        for overlay in model_builds:
            overlay_lib = overlay.root / ".lake" / "build" / "lib" / "lean"
            self.assertTrue(overlay.lean_path.startswith(str(overlay_lib)))
            self.assertIn("/base/lib", overlay.lean_path)
            self.assertFalse((overlay.root / ".lake" / "build" / "lib" / "lean" / "ProofciJs.olean").exists())
        self.assertTrue(all(kwargs["header_snapshot"] == harness.snapshot
                            for _module, _ws, kwargs in harness.compiled))
        self.assertTrue(all(call[2] == harness.snapshot for call in harness.eval_calls))

    def test_proof_judges_use_the_proof_header_not_the_translation_header(self):
        harness = Harness(self, MUTANTS[:2])
        harness.check(direct=True)
        self.assertTrue(harness.rejected)
        self.assertTrue(all(kwargs["header_snapshot"] == harness.proof_snapshot
                            for _build, kwargs in harness.rejected))
        self.assertTrue(all(kwargs["header_snapshot"] == harness.snapshot
                            for _module, _ws, kwargs in harness.compiled
                            if kwargs.get("header_snapshot") in (harness.snapshot, harness.proof_snapshot)))

    def test_direct_unavailability_uses_the_legacy_path(self):
        harness = Harness(self)
        with mock.patch.object(lean, "_export_lean_path", side_effect=RuntimeError("no lake env")), \
                mock.patch.object(mutation, "_legacy_check", return_value=({"legacy": []}, {"f": 4})) as legacy:
            escaped, planted = mutation.check(
                harness.ws, harness.work, MODULE, {"f": [["x"]]}, {"f": "f"}, 1,
                [SimpleNamespace(function="f", theorem="t")], [SimpleNamespace(function="f", theorem="t")],
                deadline=time.monotonic() + 60, direct=True)
        self.assertEqual((escaped, planted), ({"legacy": []}, {"f": 4}))
        self.assertEqual(legacy.call_count, 1)

    def test_environmental_compile_failure_uses_the_legacy_path(self):
        harness = Harness(self)
        with mock.patch.object(lean, "build_module_direct", return_value=None), \
                mock.patch.object(mutation, "_legacy_check", return_value=({}, {"f": 4})) as legacy:
            harness.check(direct=True)
        self.assertEqual(legacy.call_count, 1)

    def test_expired_budget_records_every_mutant_without_invoking_lean(self):
        harness = Harness(self)
        skipped = []
        with mock.patch.object(mutation, "_legacy_check", side_effect=AssertionError("legacy ran")), \
                mock.patch.object(mutation, "_fast_check", side_effect=AssertionError("fast ran")):
            escaped, planted = mutation.check(
                harness.ws, harness.work, MODULE, {"f": [["x"]]}, {"f": "f"}, 1,
                [SimpleNamespace(function="f", theorem="t")], [SimpleNamespace(function="f", theorem="t")],
                deadline=time.monotonic() - 1, skipped=skipped, direct=True)
        self.assertEqual((escaped, planted), ({}, {"f": 4}))
        self.assertEqual(skipped, ["f"] * 4)

    def test_budget_expiry_after_screening_still_marks_untried_mutants_skipped(self):
        harness = Harness(self)
        mocked_eval = mutation._direct_eval_outputs

        def slow_eval(*args, **kwargs):
            time.sleep(0.2)
            return mocked_eval(*args, **kwargs)

        with mock.patch.object(mutation, "_direct_eval_outputs", side_effect=slow_eval):
            escaped, planted, skipped = harness.check(direct=True, deadline=time.monotonic() + 0.1)
        self.assertEqual((escaped, planted), ({}, {"f": 4}))
        self.assertEqual(skipped, ["f"] * 4)
        self.assertEqual(harness.rejected, [])

    def test_recursive_variants_stay_isolated_but_keep_exact_verdicts(self):
        recursive = """\
import Foo

def f (x : Js.Num) : Result Js.Num := do
  let y ← f x
  if x.val < 4 then
    Result.ok y
  else
    Result.ok x
"""
        changed = recursive.replace("x.val < 4", "x.val < 5")
        mutants = [("num-literal", 5, "if x.val < 5 then", changed)]
        self.assertIsNone(mutation._batch_variant(recursive, changed, "f", 0))
        namespaced = recursive.replace("def f ", "def src.f ").replace("← f x", "← src.f x")
        namespaced_changed = namespaced.replace("x.val < 4", "x.val < 5")
        self.assertIsNone(mutation._batch_variant(namespaced, namespaced_changed, "src.f", 0))
        bare_namespaced = namespaced.replace("← src.f x", "← f x")
        bare_changed = bare_namespaced.replace("x.val < 4", "x.val < 5")
        self.assertIsNone(mutation._batch_variant(bare_namespaced, bare_changed, "src.f", 0))
        harness = Harness(self, mutants, recursive)
        escaped, planted, _ = harness.check(direct=True)
        self.assertEqual(planted, {"f": 1})
        self.assertEqual(set(escaped), {"t"})


class BatchVariantTest(unittest.TestCase):
    def test_variant_renames_only_the_target_def_and_requires_identical_context(self):
        variant = mutation._batch_variant(MODULE, KILL, "f", 7)
        self.assertIsNotNone(variant)
        renamed, block = variant
        self.assertEqual(renamed, "fProofciMutant7")
        self.assertIn("def fProofciMutant7", block)
        self.assertNotIn("def f (", block)
        outside = MODULE.replace("if x.val < 4 then", "if x.val ≤ 4 then") + "def other := 1\n"
        self.assertIsNone(mutation._batch_variant(MODULE, outside, "f", 0))


class RejectedByDirectTest(unittest.TestCase):
    def workspace(self):
        tmp = Path(tempfile.mkdtemp())
        self.addCleanup(lambda: __import__("shutil").rmtree(tmp, ignore_errors=True))
        (tmp / "Model.lean").write_text("def f := 1\n")
        (tmp / "Proofs.lean").write_text(
            "import Model\n\n"
            "theorem good : True := by\n"
            "  trivial\n\n"
            "theorem bad : True := by\n"
            "  trivial\n")
        return tmp, lean.Workspace(tmp, "Model")

    def test_direct_errors_are_normalized_and_attributed_without_lake(self):
        root, build = self.workspace()
        snapshot = root / "proof.snap"
        error = f"{root}/Proofs.lean:6:0: error: broken proof"
        with mock.patch.object(lean, "build_module_direct", return_value=result(1, error)) as direct, \
                mock.patch.object(lean, "_lake", side_effect=AssertionError("lake ran")), \
                mock.patch.object(lean, "comparator", side_effect=AssertionError("comparator ran")):
            rejected = mutation.rejected_by(build, build, ["bad", "good"], root / "judge", 30,
                                            direct=True, header_snapshot=snapshot)
        self.assertEqual(rejected, ["bad"])
        self.assertEqual(direct.call_args.kwargs["header_snapshot"], snapshot)

    def test_direct_unavailability_falls_back_to_lake_with_the_same_verdict(self):
        root, build = self.workspace()
        error = "error: Proofs.lean:6:0: broken proof"
        with mock.patch.object(lean, "build_module_direct", return_value=None), \
                mock.patch.object(lean, "_lake", return_value=result(1, error)) as lake:
            rejected = mutation.rejected_by(build, build, ["bad", "good"], root / "judge", 30,
                                            direct=True)
        self.assertEqual(rejected, ["bad"])
        self.assertEqual(lake.call_args.args[1], ["build", "Proofs"])

    def test_accepted_comparator_means_the_mutant_survives(self):
        root, build = self.workspace()
        verdict = lean.Verdict(True, "", "")
        with mock.patch.object(lean, "build_module_direct", return_value=result(0, "")), \
                mock.patch.object(lean, "clone", return_value=build), \
                mock.patch.object(lean, "comparator", return_value=verdict):
            rejected = mutation.rejected_by(build, build, ["bad"], root / "judge", 30,
                                            direct=True)
        self.assertEqual(rejected, [])


class DirectSandboxVisibilityTest(unittest.TestCase):
    def test_tmp_hidden_artifacts_snapshot_and_deps_are_read_binds(self):
        tmp = Path(tempfile.mkdtemp(dir="/tmp"))
        self.addCleanup(lambda: __import__("shutil").rmtree(tmp, ignore_errors=True))
        root = tmp / "ws"
        root.mkdir()
        (root / "Model.lean").write_text("import Foo\n\ndef f := 1\n")
        shared = tmp / "shared-lib"
        shared.mkdir()
        (shared / "Foo.olean").write_text("artifact")
        snapshot = tmp / "header.snap"
        snapshot.write_text("snapshot")
        deps = tmp / "header.snap.deps"
        deps.write_text("[]")
        calls = []

        def runner(*args, **kwargs):
            calls.append((args, kwargs))
            return result(0, "")

        ws = lean.Workspace(root, "Model", lean_path=str(shared))
        with mock.patch("shutil.which", return_value="/bin/sh"):
            built = lean.build_module_direct(ws, "Model", header_snapshot=snapshot, runner=runner)
        self.assertEqual(built.status, 0)
        readable = calls[0][1]["readable"]
        self.assertIn(shared, readable)
        self.assertIn(snapshot, readable)
        self.assertIn(deps, readable)


class FallbackWorkdirIsolationTest(unittest.TestCase):
    def test_late_fallback_uses_fresh_legacy_workdir_without_colliding(self):
        harness = Harness(self)
        seen_works = []
        original_legacy = mutation._legacy_check

        def spy_legacy(ws, work, *args, **kwargs):
            seen_works.append(work)
            return original_legacy(ws, work, *args, **kwargs)

        def fail_second_overlay(ws, module, *args, **kwargs):
            if ws.root.name == "mutant-1-overlay":
                return result(1, "error: unknown module prefix 'Missing'")
            return result(0, "")

        with mock.patch.object(mutation, "_legacy_check", side_effect=spy_legacy), \
                mock.patch.object(lean, "build_module_direct", side_effect=fail_second_overlay):
            escaped, planted, _ = harness.check(direct=True)
        self.assertEqual(planted, {"f": 4})
        self.assertEqual(set(escaped), {"t"})
        self.assertEqual(len(seen_works), 1)
        self.assertEqual(seen_works[0], harness.work / "legacy")

if __name__ == "__main__":
    unittest.main()
