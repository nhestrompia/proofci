"""The CI workflow's aggregate status and required image-test wiring."""

import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]


def load_ci_gate():
    spec = importlib.util.spec_from_file_location("ci_gate", ROOT / ".github" / "scripts" / "ci_gate.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


ci_gate = load_ci_gate()

FAST_PASS = ("success", "success", "true", "success", "success", "skipped")
SLOW_PASS = ("success", "success", "false", "skipped", "skipped", "success")


class AggregateGateTests(unittest.TestCase):
    def test_fast_path_passes_only_when_its_jobs_pass_and_toolchain_skips(self):
        self.assertIsNone(ci_gate.problem(*FAST_PASS))
        env = {"UNIT": "success", "PLAN": "success", "CACHED": "true", "SCENARIOS": "success",
               "IMAGE_TESTS": "success", "TOOLCHAIN": "skipped"}
        with redirect_stdout(io.StringIO()):
            self.assertEqual(ci_gate.main(env), 0)

    def test_slow_path_passes_only_when_toolchain_passes_and_fast_jobs_skip(self):
        self.assertIsNone(ci_gate.problem(*SLOW_PASS))

    def test_every_dependency_failure_is_rejected(self):
        for values in (
            ("failure",) + FAST_PASS[1:],
            ("cancelled",) + FAST_PASS[1:],
            ("success", "failure") + FAST_PASS[2:],
            FAST_PASS[:3] + ("failure",) + FAST_PASS[4:],
            FAST_PASS[:3] + ("cancelled",) + FAST_PASS[4:],
            FAST_PASS[:4] + ("failure",) + FAST_PASS[5:],
            FAST_PASS[:4] + ("cancelled",) + FAST_PASS[5:],
            SLOW_PASS[:5] + ("failure",),
            SLOW_PASS[:5] + ("cancelled",),
        ):
            self.assertIsNotNone(ci_gate.problem(*values), values)

    def test_wrong_or_missing_architecture_path_is_rejected(self):
        for values in (
            ("success", "success", "", "success", "success", "skipped"),
            ("success", "success", "true", "success", "success", "success"),
            ("success", "success", "true", "success", "skipped", "skipped"),
            ("success", "success", "true", "skipped", "skipped", "skipped"),
            ("success", "success", "false", "success", "skipped", "success"),
            ("success", "success", "false", "skipped", "success", "success"),
            ("success", "success", "false", "skipped", "skipped", "skipped"),
        ):
            self.assertIsNotNone(ci_gate.problem(*values), values)

    def test_success_prints_positive_proof(self):
        out = io.StringIO()
        env = {"UNIT": "success", "PLAN": "success", "CACHED": "true", "SCENARIOS": "success",
               "IMAGE_TESTS": "success", "TOOLCHAIN": "skipped"}
        with redirect_stdout(out):
            self.assertEqual(ci_gate.main(env), 0)
        self.assertIn("PROOFCI_CI_AGGREGATE_OK path=scenarios", out.getvalue())


class WorkflowShapeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.workflow = yaml.safe_load((ROOT / ".github" / "workflows" / "ci.yml").read_text())

    def test_aggregate_is_always_evaluated_and_needs_the_whole_matrix(self):
        job = self.workflow["jobs"]["ci"]
        self.assertEqual(set(job["needs"]), {"unit", "plan", "scenarios", "image-tests", "toolchain"})
        self.assertEqual(job["if"], "always() && !startsWith(github.ref, 'refs/tags/')")
        run = next(step.get("run") for step in job["steps"] if step.get("run") == "python3 .github/scripts/ci_gate.py")
        self.assertEqual(run, "python3 .github/scripts/ci_gate.py")
        env = job["steps"][1]["env"]
        self.assertEqual(env["UNIT"], "${{ needs.unit.result }}")
        self.assertEqual(env["CACHED"], "${{ needs.plan.outputs.cached }}")
        self.assertEqual(env["SCENARIOS"], "${{ needs.scenarios.result }}")
        self.assertEqual(env["IMAGE_TESTS"], "${{ needs.image-tests.result }}")
        self.assertEqual(env["TOOLCHAIN"], "${{ needs.toolchain.result }}")

    def test_publish_is_gated_by_the_aggregate(self):
        job = self.workflow["jobs"]["publish"]
        self.assertIn("ci", job["needs"])
        self.assertIn("needs.ci.result == 'success'", job["if"])
        self.assertNotIn("needs.scenarios.result", job["if"])
        self.assertNotIn("needs.toolchain.result", job["if"])

    def test_both_architecture_paths_run_required_image_tests(self):
        for name in ("image-tests", "toolchain"):
            steps = self.workflow["jobs"][name]["steps"]
            matches = [step for step in steps if "tests.image_only" in step.get("run", "")]
            self.assertEqual(len(matches), 1, name)
            command = matches[0]["run"]
            self.assertIn("PROOFCI_TOOLCHAIN=1", command)
            self.assertIn("--network none", command)
            self.assertIn("set -o pipefail", command)
            self.assertIn("PROOFCI_IMAGE_TESTS_OK", command)
        scenario_steps = self.workflow["jobs"]["scenarios"]["steps"]
        self.assertFalse([step for step in scenario_steps if "tests.image_only" in step.get("run", "")])
        self.assertEqual(self.workflow["jobs"]["image-tests"]["if"], "needs.plan.outputs.cached == 'true'")

    def test_matrix_covers_both_architectures_and_all_scenario_shards(self):
        matrix = self.workflow["jobs"]["scenarios"]["strategy"]["matrix"]
        self.assertEqual(matrix["arch"], ["amd64", "arm64"])
        self.assertEqual(matrix["shard"], [1, 2, 3, 4, 5])
        for name in ("image-tests", "toolchain"):
            matrix = self.workflow["jobs"][name]["strategy"]["matrix"]
            self.assertEqual(matrix["arch"], ["amd64", "arm64"], name)

    def test_runtime_prune_is_pinned_in_the_base_hash_and_images_use_stronger_zstd(self):
        text = (ROOT / ".github" / "workflows" / "ci.yml").read_text()
        self.assertIn("toolchain/runtime_prune.py", text)
        self.assertIn("!toolchain/runtime_prune.py", (ROOT / ".dockerignore").read_text())
        self.assertIn("compression=zstd,compression-level=9,force-compression=true", text)
        self.assertIn("measure_oci_image.py", text)
        self.assertIn("type=oci,dest=", text)
        self.assertIn("push=true,compression=zstd,compression-level=9", text)

    def test_action_repeat_regression_uses_dependencies_and_a_later_defect(self):
        steps = self.workflow["jobs"]["scenarios"]["steps"]
        action_steps = [step for step in steps if step.get("uses") == "./"]
        self.assertEqual([step.get("id") for step in action_steps], ["action-first", "action-second", "action-failing"])
        first, second, failing = action_steps
        self.assertEqual(first["if"], "matrix.shard == 1")
        for step in (first, second):
            self.assertEqual(step["with"]["path"], "tests/fixtures/action-ledger-pass")
            self.assertNotIn("artifact-name", step["with"])
        self.assertEqual(failing["with"]["path"], "tests/fixtures/action-ledger-fail")
        self.assertTrue(failing["continue-on-error"])
        for step in (second, failing):
            self.assertEqual(step["if"], "matrix.shard == 1 && matrix.arch == 'amd64'")
        assertion = next(step for step in steps if step.get("name") == "Require fresh verdicts from repeated action invocations")
        self.assertIn('steps.action-first.outputs.passed', assertion["run"])
        self.assertIn('steps.action-second.outputs.passed', assertion["run"])
        self.assertIn('steps.action-failing.outputs.passed', assertion["run"])


if __name__ == "__main__":
    unittest.main()
