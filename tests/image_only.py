"""Run the tests that must execute inside the toolchain image.

`unittest discover` is fail-open for these tests on a plain runner: their
classes skip when `PROOFCI_TOOLCHAIN` is absent, and the run still exits zero.
This runner names the required tests explicitly and succeeds only when every
one of them ran without skipping.
"""

import os
import unittest

REQUIRED_TESTS = (
    "tests.test_models.DifferentialTests.test_models_agree_with_rust",
    "tests.test_js_numbers.Numbers.test_model_agrees_with_node",
    "tests.test_js_numbers.Numbers.test_asserted_undefined_leaves_the_model",
    "tests.test_effect_defects.EffectDefects.test_model_limit_before_a_node_defect_is_not_agreement",
    "tests.test_examples.ExamplesVerify.test_every_example_passes",
)


def flatten(suite):
    for test in suite:
        if isinstance(test, unittest.TestSuite):
            yield from flatten(test)
        else:
            yield test


def required_suite():
    loader = unittest.defaultTestLoader
    suite = unittest.TestSuite()
    for name in REQUIRED_TESTS:
        suite.addTest(loader.loadTestsFromName(name))
    return suite


def main():
    if not os.environ.get("PROOFCI_TOOLCHAIN"):
        print("PROOFCI_IMAGE_TESTS_FAILED PROOFCI_TOOLCHAIN is not set; required image tests would skip")
        return 2

    suite = required_suite()
    cases = list(flatten(suite))
    found = {test.id() for test in cases}
    missing = sorted(set(REQUIRED_TESTS) - found)
    if missing:
        print("PROOFCI_IMAGE_TESTS_FAILED missing required tests: " + ", ".join(missing))
        return 2

    result = unittest.TextTestRunner(verbosity=2).run(suite)
    skipped = sorted(test.id() for test, _ in result.skipped)
    failures = len(result.failures)
    errors = len(result.errors)
    wrong_count = result.testsRun != len(REQUIRED_TESTS)
    if skipped or not result.wasSuccessful() or result.expectedFailures or wrong_count:
        detail = f"ran={result.testsRun - len(skipped)} skipped={len(skipped)} failures={failures} errors={errors}"
        print(f"PROOFCI_IMAGE_TESTS_FAILED {detail}")
        for test, _ in result.expectedFailures:
            print(f"required test failed as expected: {test.id()}")
        for test in result.unexpectedSuccesses:
            print(f"required test unexpectedly succeeded: {test.id()}")
        if wrong_count:
            print(f"expected {len(REQUIRED_TESTS)} required tests to run, unittest counted {result.testsRun}")
        if skipped:
            print("skipped required tests: " + ", ".join(skipped))
        return 1

    print(f"PROOFCI_IMAGE_TESTS_OK ran={result.testsRun} skipped=0")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
