"""Run the tests that must execute inside the toolchain image.

`unittest discover` is fail-open for these tests on a plain runner: their
classes skip when `PROOFCI_TOOLCHAIN` is absent, and the run still exits zero.
This runner names the required tests explicitly and succeeds only when every
one of them ran without skipping.
"""

import argparse
import os
import subprocess
import sys
import unittest
from concurrent.futures import ThreadPoolExecutor

MODEL_TESTS = (
    "tests.test_models.DifferentialTests.test_models_agree_with_rust",
    "tests.test_js_numbers.Numbers.test_model_agrees_with_node",
    "tests.test_js_numbers.Numbers.test_asserted_undefined_leaves_the_model",
    "tests.test_effect_defects.EffectDefects.test_model_limit_before_a_node_defect_is_not_agreement",
    "tests.test_effect_promise_semantics.EffectPromiseSemantics.test_pinned_runtime_and_generated_lean_agree_on_scripted_worlds",
    "tests.test_effect_boundary.EffectBoundarySemantics.test_pinned_runtime_and_generated_lean_agree_on_the_boundary",
    "tests.test_replay_effect_errors.EffectErrorReplayTests.test_rejection_error_data_and_a_synchronous_throw_replay_exactly",
)

CONFORMANCE_TESTS = (
    "tests.test_test262_conformance.Test262Conformance.test_pinned_rows_against_real_lowering_and_core",
)

# Effect bridges compile several Lean workspaces for minutes. Beside the model
# tests they starve those tests' CPU lanes, so they get their own runner.
BRIDGE_TESTS = (
    "tests.test_effect_bridges.EffectBridgeCases.test_pipe_cases_bridge_and_match_the_pinned_effect_runtime",
)

EXAMPLE_TESTS = (
    "tests.test_examples.ExamplesVerify.test_every_example_passes",
    # `proofci mcp`'s warm `dev` path on a copy of an example.
    "tests.test_mcp.WarmDevInImage.test_second_dev_call_reuses_the_translation_and_agrees",
)

REQUIRED_TESTS = MODEL_TESTS + CONFORMANCE_TESTS + EXAMPLE_TESTS + BRIDGE_TESTS

GROUP_TESTS = {
    "models": MODEL_TESTS + CONFORMANCE_TESTS,
    "examples": EXAMPLE_TESTS,
    "bridges": BRIDGE_TESTS,
}
# Seconds a parallel image test may wait for a CPU lane.
ADMISSION_TIMEOUT = 900
TEST_GROUPS = ("all", *GROUP_TESTS)


def grouped_tests(group):
    if group == "all":
        return tuple(REQUIRED_TESTS)
    return tuple(GROUP_TESTS[group])


def flatten(suite):
    for test in suite:
        if isinstance(test, unittest.TestSuite):
            yield from flatten(test)
        else:
            yield test


def required_suite(names=None):
    loader = unittest.defaultTestLoader
    suite = unittest.TestSuite()
    for name in REQUIRED_TESTS if names is None else names:
        suite.addTest(loader.loadTestsFromName(name))
    return suite


def parallel_group(names):
    """Run independent required tests in separate processes inside this image.

    The tests use disjoint temporary directories, while ProofCI's container-wide
    CPU admission keeps their compiler lanes bounded. Each child reruns this
    fail-closed runner for exactly one named test so a skip or crash cannot be
    hidden by another test's pass.
    """
    command = [sys.executable, "-m", "tests.image_only", "--test"]
    # Two heavy tests share the container's CPU lanes by design, so one can wait
    # minutes for a lane while the other compiles. ProofCI's 60-second admission
    # default is a latency bound for real runs, not a property these tests check.
    env = dict(os.environ)
    env.setdefault("PROOFCI_CPU_ADMISSION_TIMEOUT", str(ADMISSION_TIMEOUT))

    def one(name):
        return name, subprocess.run(command + [name], capture_output=True, text=True, env=env)

    with ThreadPoolExecutor(max_workers=max(1, min(2, len(names)))) as pool:
        results = list(pool.map(one, names))
    failures = 0
    for name, done in results:
        for captured in (done.stdout, done.stderr):
            if captured:
                sys.stdout.write(captured)
                if not captured.endswith("\n"):
                    sys.stdout.write("\n")
        sys.stdout.flush()
        marker = "PROOFCI_IMAGE_TESTS_OK ran=1 skipped=0"
        if done.returncode != 0 or marker not in done.stdout.splitlines():
            failures += 1
    if failures:
        print(f"PROOFCI_IMAGE_TESTS_FAILED parallel_failures={failures}", flush=True)
        return 1
    print(f"PROOFCI_IMAGE_TESTS_OK ran={len(names)} skipped=0", flush=True)
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--group", choices=TEST_GROUPS, default="all")
    parser.add_argument("--test", choices=REQUIRED_TESTS)
    args = parser.parse_args(argv)
    if not os.environ.get("PROOFCI_TOOLCHAIN"):
        print("PROOFCI_IMAGE_TESTS_FAILED PROOFCI_TOOLCHAIN is not set; required image tests would skip", flush=True)
        return 2

    required = (args.test,) if args.test is not None else grouped_tests(args.group)
    if args.test is None and len(required) > 1:
        return parallel_group(required)
    suite = required_suite(required)
    cases = list(flatten(suite))
    found = {test.id() for test in cases}
    missing = sorted(set(required) - found)
    if missing:
        print("PROOFCI_IMAGE_TESTS_FAILED missing required tests: " + ", ".join(missing), flush=True)
        return 2

    result = unittest.TextTestRunner(stream=sys.stdout, verbosity=2).run(suite)
    skipped = sorted(test.id() for test, _ in result.skipped)
    failures = len(result.failures)
    errors = len(result.errors)
    wrong_count = result.testsRun != len(required)
    if skipped or not result.wasSuccessful() or result.expectedFailures or wrong_count:
        detail = f"ran={result.testsRun - len(skipped)} skipped={len(skipped)} failures={failures} errors={errors}"
        print(f"PROOFCI_IMAGE_TESTS_FAILED {detail}", flush=True)
        for test, _ in result.expectedFailures:
            print(f"required test failed as expected: {test.id()}")
        for test in result.unexpectedSuccesses:
            print(f"required test unexpectedly succeeded: {test.id()}")
        if wrong_count:
            print(f"expected {len(required)} required tests to run, unittest counted {result.testsRun}")
        if skipped:
            print("skipped required tests: " + ", ".join(skipped))
        return 1

    print(f"PROOFCI_IMAGE_TESTS_OK ran={result.testsRun} skipped=0", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
