"""The explicit, fail-closed runner for toolchain-image tests."""

import io
import json
import os
import subprocess
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

from tests import image_only


class ImageOnlyRunnerTests(unittest.TestCase):
    def test_regression_and_every_required_suite_are_named(self):
        required = set(image_only.REQUIRED_TESTS)
        self.assertIn("tests.test_effect_defects.EffectDefects.test_model_limit_before_a_node_defect_is_not_agreement", required)
        self.assertIn("tests.test_effect_promise_semantics.EffectPromiseSemantics.test_pinned_runtime_and_generated_lean_agree_on_scripted_worlds", required)
        self.assertIn("tests.test_effect_bridges.EffectBridgeCases.test_pipe_cases_bridge_and_match_the_pinned_effect_runtime", required)
        self.assertIn("tests.test_replay_effect_errors.EffectErrorReplayTests.test_rejection_error_data_and_a_synchronous_throw_replay_exactly", required)
        self.assertIn("tests.test_models.DifferentialTests.test_models_agree_with_rust", required)
        self.assertIn("tests.test_js_numbers.Numbers.test_model_agrees_with_node", required)
        self.assertIn("tests.test_js_numbers.Numbers.test_asserted_undefined_leaves_the_model", required)
        self.assertIn("tests.test_test262_conformance.Test262Conformance.test_pinned_rows_against_real_lowering_and_core", required)
        self.assertIn("tests.test_examples.ExamplesVerify.test_every_example_passes", required)
        self.assertEqual(len(required), len(image_only.REQUIRED_TESTS))

    def test_package_examples_install_from_committed_tarballs(self):
        root = Path(__file__).resolve().parents[1]
        for lock in sorted((root / "examples").glob("*/package-lock.json")):
            data = json.loads(lock.read_text())
            remote = sorted(entry["resolved"] for entry in data.get("packages", {}).values()
                            if isinstance(entry, dict) and str(entry.get("resolved", "")).startswith("http"))
            self.assertEqual(remote, [], f"{lock}: registry downloads would skip or fail in the offline image")

    def test_parallel_groups_partition_the_required_tests(self):
        models = image_only.grouped_tests("models")
        examples = image_only.grouped_tests("examples")
        bridges = image_only.grouped_tests("bridges")
        self.assertEqual(set(image_only.REQUIRED_TESTS), set(models) | set(examples) | set(bridges))
        self.assertFalse(set(models) & set(examples) or set(models) & set(bridges) or set(examples) & set(bridges))
        self.assertEqual(len(image_only.REQUIRED_TESTS), len(models) + len(examples) + len(bridges))
        self.assertTrue(models)
        self.assertTrue(examples)
        self.assertTrue(bridges)

    def test_conformance_membership_is_not_examples_by_position(self):
        conformance = "tests.test_test262_conformance.Test262Conformance.test_pinned_rows_against_real_lowering_and_core"
        self.assertIn(conformance, image_only.CONFORMANCE_TESTS)
        self.assertIn(conformance, image_only.GROUP_TESTS["models"])
        self.assertNotIn(conformance, image_only.GROUP_TESTS["examples"])

    def test_new_effect_tests_are_explicit_model_members_not_examples_by_position(self):
        promise = "tests.test_effect_promise_semantics.EffectPromiseSemantics.test_pinned_runtime_and_generated_lean_agree_on_scripted_worlds"
        bridges = "tests.test_effect_bridges.EffectBridgeCases.test_pipe_cases_bridge_and_match_the_pinned_effect_runtime"
        replay = "tests.test_replay_effect_errors.EffectErrorReplayTests.test_rejection_error_data_and_a_synchronous_throw_replay_exactly"
        boundary = "tests.test_effect_boundary.EffectBoundarySemantics.test_pinned_runtime_and_generated_lean_agree_on_the_boundary"
        self.assertEqual(image_only.GROUP_TESTS["bridges"], (bridges,))
        self.assertNotIn(bridges, image_only.GROUP_TESTS["models"])
        for name in (promise, replay, boundary):
            self.assertIn(name, image_only.MODEL_TESTS)
            self.assertIn(name, image_only.GROUP_TESTS["models"])
            self.assertNotIn(name, image_only.GROUP_TESTS["examples"])
        self.assertEqual(image_only.GROUP_TESTS["examples"], image_only.EXAMPLE_TESTS)

    def test_every_named_test_loads(self):
        found = {test.id() for test in image_only.flatten(image_only.required_suite())}
        self.assertEqual(set(image_only.REQUIRED_TESTS), found)

    def test_required_tests_must_pass_normally(self):
        class Required(unittest.TestCase):
            @unittest.expectedFailure
            def test_expected_failure(self):
                self.fail("regression")

            @unittest.expectedFailure
            def test_unexpected_success(self):
                pass

        for name in ("test_expected_failure", "test_unexpected_success"):
            case = Required(name)
            with self.subTest(name=name), mock.patch.dict(os.environ, PROOFCI_TOOLCHAIN="1"), \
                    mock.patch.object(image_only, "REQUIRED_TESTS", (case.id(),)), \
                    mock.patch.object(image_only, "required_suite", return_value=unittest.TestSuite([case])), \
                    redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()) as out:
                self.assertEqual(image_only.main([]), 1)
                self.assertNotIn("PROOFCI_IMAGE_TESTS_OK", out.getvalue())

    def test_models_group_runs_each_required_test_as_a_fail_closed_process(self):
        calls = []

        def fake_run(command, capture_output, text, env):
            calls.append(command)
            self.assertEqual(env["PROOFCI_CPU_ADMISSION_TIMEOUT"], str(image_only.ADMISSION_TIMEOUT))
            return subprocess.CompletedProcess(command, 0, "PROOFCI_IMAGE_TESTS_OK ran=1 skipped=0\n", "")

        with mock.patch.object(image_only.subprocess, "run", side_effect=fake_run), \
                mock.patch.dict(os.environ), redirect_stdout(io.StringIO()) as out:
            os.environ.pop("PROOFCI_CPU_ADMISSION_TIMEOUT", None)
            self.assertEqual(image_only.parallel_group(image_only.grouped_tests("models")), 0)
        self.assertEqual(len(calls), len(image_only.grouped_tests("models")))
        self.assertEqual({call[-1] for call in calls}, set(image_only.grouped_tests("models")))
        for call in calls:
            self.assertNotIn("--group", call)
        self.assertIn(f"PROOFCI_IMAGE_TESTS_OK ran={len(image_only.grouped_tests('models'))} skipped=0", out.getvalue())

    def test_parallel_group_bounds_nested_compiler_fanout(self):
        executors = []

        class Executor:
            def __init__(self, max_workers):
                executors.append(max_workers)

            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def map(self, fn, values):
                return [fn(value) for value in values]

        def fake_run(command, capture_output, text, env=None):
            return subprocess.CompletedProcess(command, 0, "PROOFCI_IMAGE_TESTS_OK ran=1 skipped=0\n", "")

        with mock.patch.object(image_only, "ThreadPoolExecutor", Executor), \
                mock.patch.object(image_only.subprocess, "run", side_effect=fake_run), redirect_stdout(io.StringIO()):
            self.assertEqual(image_only.parallel_group(image_only.grouped_tests("models")), 0)
        self.assertEqual(executors, [2])

    def test_single_test_verbose_output_and_marker_stay_on_stdout_in_order(self):
        class Required(unittest.TestCase):
            def test_required_passes(self):
                pass

        case = Required("test_required_passes")
        with mock.patch.dict(os.environ, PROOFCI_TOOLCHAIN="1"), \
                mock.patch.object(image_only, "REQUIRED_TESTS", (case.id(),)), \
                mock.patch.object(image_only, "required_suite", return_value=unittest.TestSuite([case])), \
                redirect_stderr(io.StringIO()) as err, redirect_stdout(io.StringIO()) as out:
            self.assertEqual(image_only.main([]), 0)
        self.assertNotIn("test_required_passes", err.getvalue())
        lines = out.getvalue().splitlines()
        self.assertTrue(any(line.startswith("test_required_passes") and line.endswith("ok") for line in lines), lines)
        self.assertEqual(lines[-1], "PROOFCI_IMAGE_TESTS_OK ran=1 skipped=0")

    def test_parallel_child_streams_are_replayed_before_the_parent_marker(self):
        def fake_run(command, capture_output, text, env=None):
            return subprocess.CompletedProcess(
                command, 0, "test_required_passes ... ok\nPROOFCI_IMAGE_TESTS_OK ran=1 skipped=0\n", "compiler warning\n")

        with mock.patch.object(image_only.subprocess, "run", side_effect=fake_run), \
                redirect_stderr(io.StringIO()) as err, redirect_stdout(io.StringIO()) as out:
            self.assertEqual(image_only.parallel_group(image_only.grouped_tests("models")[:1]), 0)
        self.assertEqual(err.getvalue(), "")
        lines = out.getvalue().splitlines()
        self.assertLess(lines.index("compiler warning"), len(lines) - 1)
        self.assertEqual(lines[-1], "PROOFCI_IMAGE_TESTS_OK ran=1 skipped=0")

    def test_models_group_rejects_a_missing_child_success_marker(self):
        def fake_run(command, capture_output, text, env=None):
            return subprocess.CompletedProcess(command, 0, "", "")

        with mock.patch.object(image_only.subprocess, "run", side_effect=fake_run), \
                redirect_stdout(io.StringIO()) as out:
            self.assertEqual(image_only.parallel_group(image_only.grouped_tests("models")), 1)
        self.assertIn("PROOFCI_IMAGE_TESTS_FAILED", out.getvalue())

    def test_success_marker_is_flushed_onto_its_own_log_line(self):
        class Required(unittest.TestCase):
            def test_required_passes(self):
                pass

        case = Required("test_required_passes")
        with mock.patch.dict(os.environ, PROOFCI_TOOLCHAIN="1"), \
                mock.patch.object(image_only, "REQUIRED_TESTS", (case.id(),)), \
                mock.patch.object(image_only, "required_suite", return_value=unittest.TestSuite([case])), \
                mock.patch("builtins.print") as mocked_print, \
                redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            self.assertEqual(image_only.main([]), 0)
        mocked_print.assert_any_call("PROOFCI_IMAGE_TESTS_OK ran=1 skipped=0", flush=True)

    def test_without_the_image_marker_it_fails_before_running_tests(self):
        out = io.StringIO()
        with mock.patch.dict(os.environ, {}, clear=True), redirect_stdout(out):
            self.assertEqual(image_only.main([]), 2)
        self.assertIn("PROOFCI_IMAGE_TESTS_FAILED", out.getvalue())
        self.assertIn("PROOFCI_TOOLCHAIN", out.getvalue())


if __name__ == "__main__":
    unittest.main()
