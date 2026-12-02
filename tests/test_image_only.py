"""The explicit, fail-closed runner for toolchain-image tests."""

import io
import json
import os
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

from tests import image_only


class ImageOnlyRunnerTests(unittest.TestCase):
    def test_regression_and_every_required_suite_are_named(self):
        required = set(image_only.REQUIRED_TESTS)
        self.assertIn("tests.test_effect_defects.EffectDefects.test_model_limit_before_a_node_defect_is_not_agreement", required)
        self.assertIn("tests.test_models.DifferentialTests.test_models_agree_with_rust", required)
        self.assertIn("tests.test_js_numbers.Numbers.test_model_agrees_with_node", required)
        self.assertIn("tests.test_js_numbers.Numbers.test_asserted_undefined_leaves_the_model", required)
        self.assertIn("tests.test_examples.ExamplesVerify.test_every_example_passes", required)
        self.assertEqual(len(required), len(image_only.REQUIRED_TESTS))

    def test_package_examples_install_from_committed_tarballs(self):
        root = Path(__file__).resolve().parents[1]
        for lock in sorted((root / "examples").glob("*/package-lock.json")):
            data = json.loads(lock.read_text())
            remote = sorted(entry["resolved"] for entry in data.get("packages", {}).values()
                            if isinstance(entry, dict) and str(entry.get("resolved", "")).startswith("http"))
            self.assertEqual(remote, [], f"{lock}: registry downloads would skip or fail in the offline image")

    def test_every_named_test_loads(self):
        found = {test.id() for test in image_only.flatten(image_only.required_suite())}
        self.assertEqual(set(image_only.REQUIRED_TESTS), found)

    def test_without_the_image_marker_it_fails_before_running_tests(self):
        out = io.StringIO()
        with mock.patch.dict(os.environ, {}, clear=True), redirect_stdout(out):
            self.assertEqual(image_only.main(), 2)
        self.assertIn("PROOFCI_IMAGE_TESTS_FAILED", out.getvalue())
        self.assertIn("PROOFCI_TOOLCHAIN", out.getvalue())


if __name__ == "__main__":
    unittest.main()
