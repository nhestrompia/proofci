"""The CI workflow's aggregate status and required image-test wiring."""

import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]


def load_script(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / ".github" / "scripts" / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


ci_gate = load_script("ci_gate")
toolchain_gate = load_script("toolchain_gate")

FAST_PASS = ("success", "success", "true", "success", "success", "success", "skipped")
SLOW_PASS = ("success", "success", "false", "success", "success", "success", "success")


class AggregateGateTests(unittest.TestCase):
    def test_fast_path_passes_only_when_jobs_pass_and_toolchain_skips(self):
        self.assertIsNone(ci_gate.problem(*FAST_PASS))
        env = {"UNIT": "success", "PLAN": "success", "CACHED": "true", "SCENARIOS": "success", "SCENARIOS_TAIL": "success",
               "IMAGE_TESTS": "success", "TOOLCHAIN": "skipped"}
        with redirect_stdout(io.StringIO()):
            self.assertEqual(ci_gate.main(env), 0)

    def test_cold_path_passes_only_when_all_shared_jobs_and_aggregate_pass(self):
        self.assertIsNone(ci_gate.problem(*SLOW_PASS))

    def test_every_dependency_failure_is_rejected(self):
        for index in range(len(SLOW_PASS)):
            values = list(SLOW_PASS)
            values[index] = "failure"
            self.assertIsNotNone(ci_gate.problem(*values), values)

    def test_wrong_or_missing_toolchain_path_is_rejected(self):
        for values in (
            ("success", "success", "", "success", "success", "success", "skipped"),
            ("success", "success", "true", "success", "success", "success", "success"),
            ("success", "success", "false", "success", "success", "success", "skipped"),
        ):
            self.assertIsNotNone(ci_gate.problem(*values), values)

    def test_success_prints_positive_proof(self):
        out = io.StringIO()
        env = {"UNIT": "success", "PLAN": "success", "CACHED": "true", "SCENARIOS": "success", "SCENARIOS_TAIL": "success",
               "IMAGE_TESTS": "success", "TOOLCHAIN": "skipped"}
        with redirect_stdout(out):
            self.assertEqual(ci_gate.main(env), 0)
        self.assertIn("PROOFCI_CI_AGGREGATE_OK path=published-base", out.getvalue())

    def test_toolchain_aggregate_fails_closed(self):
        passing = ("success", "success", "success", "success", "success")
        self.assertIsNone(toolchain_gate.problem(*passing))
        for index in range(len(passing)):
            values = list(passing)
            values[index] = "cancelled"
            self.assertIsNotNone(toolchain_gate.problem(*values))


class WorkflowShapeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.workflow = yaml.safe_load((ROOT / ".github" / "workflows" / "ci.yml").read_text())

    def test_concurrent_pushes_do_not_queue_behind_one_another(self):
        concurrency = self.workflow["concurrency"]
        self.assertIn("github.sha", concurrency["group"])
        self.assertEqual(concurrency["cancel-in-progress"], "${{ github.event_name == 'pull_request' }}")

    def test_aggregate_is_always_evaluated_and_needs_the_whole_matrix(self):
        job = self.workflow["jobs"]["ci"]
        self.assertEqual(set(job["needs"]), {"unit", "plan", "scenarios", "scenarios-tail", "image-tests", "toolchain"})
        self.assertEqual(job["if"], "always() && !startsWith(github.ref, 'refs/tags/')")
        env = job["steps"][1]["env"]
        self.assertEqual(env["UNIT"], "${{ needs.unit.result }}")
        self.assertEqual(env["CACHED"], "${{ needs.plan.outputs.cached }}")
        self.assertEqual(env["SCENARIOS"], "${{ needs.scenarios.result }}")
        self.assertEqual(env["SCENARIOS_TAIL"], "${{ needs.scenarios-tail.result }}")
        self.assertEqual(env["IMAGE_TESTS"], "${{ needs.image-tests.result }}")
        self.assertEqual(env["TOOLCHAIN"], "${{ needs.toolchain.result }}")

    def test_cold_path_builds_once_then_runs_the_same_sharded_matrix(self):
        build = self.workflow["jobs"]["toolchain-build"]
        self.assertEqual(build["if"], "needs.plan.outputs.cached != 'true'")
        self.assertEqual(build["permissions"]["packages"], "write")
        push_step = next(step for step in build["steps"] if step.get("name") == "Build and stage the toolchain base")
        self.assertIn("name=${{ env.CI_REPO }}:run-${{ github.run_id }}", push_step["with"]["outputs"])
        self.assertIn("push=true", push_step["with"]["outputs"])
        self.assertNotIn("tests.run_scenarios", "\n".join(step.get("run", "") for step in build["steps"]))

        for name in ("scenarios", "image-tests"):
            job = self.workflow["jobs"][name]
            self.assertIn("toolchain-build", job["needs"])
            self.assertIn("needs.plan.outputs.cached == 'true'", job["if"])
            self.assertIn("needs.toolchain-build.result == 'success'", job["if"])
            pull = next(step for step in job["steps"] if step.get("name") == "Pull the toolchain base")["run"]
            self.assertIn("$CI_REPO:run-${{ github.run_id }}", pull)
            self.assertIn("$REPO:base-${{ needs.plan.outputs.hash }}", pull)

    def test_required_image_tests_stay_fail_closed(self):
        steps = self.workflow["jobs"]["image-tests"]["steps"]
        matches = [step for step in steps if "tests.image_only" in step.get("run", "")]
        self.assertEqual(len(matches), 1)
        command = matches[0]["run"]
        self.assertIn("PROOFCI_TOOLCHAIN=1", command)
        self.assertIn("--network none", command)
        self.assertIn("docker rm -f", command)
        self.assertIn("set -o pipefail", command)
        self.assertIn("PROOFCI_IMAGE_TESTS_OK", command)
        self.assertIn("--group ${{ matrix.suite }}", command)
        scenario_steps = self.workflow["jobs"]["scenarios"]["steps"]
        self.assertFalse([step for step in scenario_steps if "tests.image_only" in step.get("run", "")])

    def test_matrix_covers_both_architectures_and_all_scenario_shards(self):
        scenario_matrix = self.workflow["jobs"]["scenarios"]["strategy"]["matrix"]
        self.assertEqual(scenario_matrix["arch"], ["amd64", "arm64"])
        self.assertEqual(scenario_matrix["shard"], list(range(1, 8)))
        for name in ("image-tests", "toolchain-build"):
            matrix = self.workflow["jobs"][name]["strategy"]["matrix"]
            self.assertEqual(matrix["arch"], ["amd64", "arm64"], name)
        self.assertEqual(self.workflow["jobs"]["image-tests"]["strategy"]["matrix"]["suite"], ["models", "examples"])
        initial_slots = 2 + 2 * len(scenario_matrix["shard"]) + 2 * len(self.workflow["jobs"]["image-tests"]["strategy"]["matrix"]["suite"])
        sustained_long_slots = initial_slots - 2 + len(self.workflow["jobs"]["scenarios-tail"]["strategy"]["matrix"]["arch"])
        self.assertEqual(initial_slots, 20)
        self.assertEqual(sustained_long_slots, 20)
        tail = self.workflow["jobs"]["scenarios-tail"]
        self.assertNotIn("unit", tail["needs"])
        command = next(step for step in tail["steps"] if "tests.run_scenarios" in step.get("run", ""))["run"]
        self.assertIn("--shard 8/8", command)
        self.assertIn("1,1,1,1,1,1,1,0.65", command)

    def test_verification_image_cache_reuses_only_narrow_trusted_inputs(self):
        dockerfile = (ROOT / "toolchain" / "Release.Dockerfile").read_text()
        self.assertLess(dockerfile.index("AS runtime-build"), dockerfile.index("\nFROM ${BASE}\n"))
        runtime_stage = dockerfile.split("AS runtime-build", 1)[1].rsplit("FROM ${BASE}", 1)[0]
        self.assertIn("proofci/lean_warmup.py", runtime_stage)
        self.assertIn("spike/core/Spike/Tac.lean", runtime_stage)
        self.assertNotIn("COPY proofci /opt/proofci/proofci", runtime_stage)
        self.assertIn("COPY --from=runtime-build /opt/proofci/lean-runtime-cache", dockerfile)

        for name in ("scenarios", "scenarios-tail", "image-tests"):
            steps = self.workflow["jobs"][name]["steps"]
            self.assertTrue(any(step.get("uses", "").startswith("docker/setup-buildx-action") for step in steps), name)
            builds = [step["with"] for step in steps if step.get("uses", "").startswith("docker/build-push-action")]
            self.assertTrue(builds, name)
            for build in builds:
                self.assertIn("type=gha", build["cache-from"], name)
                self.assertIn("scope=release-", build["cache-from"], name)
        scenario_builds = [step for step in self.workflow["jobs"]["scenarios"]["steps"]
                           if step.get("uses", "").startswith("docker/build-push-action")]
        writer = next(step for step in scenario_builds if step.get("if") == "matrix.shard == 1")
        reader = next(step for step in scenario_builds if step.get("if") == "matrix.shard != 1")
        self.assertIn("type=gha", writer["with"]["cache-to"])
        self.assertIn("mode=max", writer["with"]["cache-to"])
        self.assertNotIn("cache-to", reader["with"])
        tail_builds = [step["with"] for step in self.workflow["jobs"]["scenarios-tail"]["steps"]
                       if step.get("uses", "").startswith("docker/build-push-action")]
        self.assertTrue(tail_builds)
        self.assertFalse(any("cache-to" in build for build in tail_builds))
        publish = next(step["with"] for step in self.workflow["jobs"]["publish"]["steps"]
                       if step.get("name") == "Publish ProofCI on top of the verified base")
        self.assertIn("scope=release-", publish["cache-from"])

    def test_cold_aggregate_and_base_promotion_are_ordered_after_tests(self):
        aggregate = self.workflow["jobs"]["toolchain"]
        self.assertEqual(set(aggregate["needs"]), {"plan", "toolchain-build", "toolchain-measure", "scenarios", "scenarios-tail", "image-tests"})
        self.assertIn("always()", aggregate["if"])
        self.assertIn("toolchain_gate.py", aggregate["steps"][1]["run"])

        promote = self.workflow["jobs"]["toolchain-base-publish"]
        self.assertIn("needs.toolchain.result == 'success'", promote["if"])
        command = promote["steps"][-1]["run"]
        self.assertIn("imagetools inspect", command)
        self.assertIn("imagetools create", command)
        self.assertIn("already exists; a concurrent verified run published it first", command)
        self.assertIn("$REPO:base-${{ needs.plan.outputs.hash }}", command)
        self.assertIn("$CI_REPO:run-${{ github.run_id }}", command)

    def test_publish_is_gated_by_the_aggregate_and_cold_base_promotion(self):
        job = self.workflow["jobs"]["publish"]
        self.assertIn("ci", job["needs"])
        self.assertIn("toolchain-base-publish", job["needs"])
        self.assertIn("needs.ci.result == 'success'", job["if"])
        self.assertIn("needs.toolchain-base-publish.result == 'success'", job["if"])
        release = next(step for step in job["steps"] if step.get("id") == "release")
        self.assertEqual(release["with"]["build-args"], "BASE=${{ steps.base.outputs.image }}")
        steps = {step.get("name"): step for step in job["steps"]}
        selector = steps["Select the exact verified toolchain base"]["run"]
        self.assertIn("$CI_REPO:run-${{ github.run_id }}", selector)
        self.assertIn("$REPO:base-$HASH", selector)
        self.assertNotIn("needs.scenarios.result", job["if"])
        self.assertNotIn("needs.toolchain.result", job["if"])

    def test_language_closures_are_built_from_the_exact_release_and_signed_per_variant(self):
        publish = self.workflow["jobs"]["publish"]
        steps = {step.get("name"): step for step in publish["steps"]}
        for name, variant in (("Publish the Rust toolchain closure", "rust"),
                              ("Publish the TypeScript toolchain closure", "typescript")):
            step = steps[name]
            self.assertEqual(step["with"]["file"], "toolchain/Language.Dockerfile")
            self.assertEqual(step["with"]["target"], variant)
            self.assertEqual(step["with"]["build-args"], "SOURCE=${{ env.REPO }}@${{ steps.release.outputs.digest }}")
            self.assertIn(f"${{{{ github.sha }}}}-{variant}-${{{{ matrix.arch }}}}", step["with"]["outputs"])
        release = self.workflow["jobs"]["release-image"]
        self.assertEqual(release["strategy"]["matrix"]["variant"], ["full", "rust", "typescript"])
        self.assertEqual(release["permissions"]["id-token"], "write")
        self.assertEqual(release["permissions"]["attestations"], "write")

    def test_action_repeat_regression_runs_in_the_examples_image_job(self):
        steps = self.workflow["jobs"]["image-tests"]["steps"]
        action_steps = [step for step in steps if step.get("uses") == "./"]
        self.assertEqual([step.get("id") for step in action_steps], ["action-first", "action-second", "action-failing"])
        first, second, failing = action_steps
        for step in (first, second):
            self.assertEqual(step["with"]["path"], "tests/fixtures/action-ledger-pass")
        self.assertEqual(failing["with"]["path"], "tests/fixtures/action-ledger-fail")
        self.assertTrue(failing["continue-on-error"])
        self.assertEqual(first["if"], "matrix.suite == 'examples'")
        self.assertIn("matrix.suite == 'examples'", second["if"])
        self.assertIn("matrix.arch == 'amd64'", second["if"])
        self.assertIn("matrix.arch == 'amd64'", failing["if"])
        assertion = next(step for step in steps if step.get("name") == "Require fresh verdicts from repeated action invocations")
        self.assertEqual(assertion["if"], "matrix.suite == 'examples'")
        self.assertIn('steps.action-first.outputs.passed', assertion["run"])
        self.assertIn('steps.action-second.outputs.passed', assertion["run"])
        self.assertIn('steps.action-failing.outputs.passed', assertion["run"])
        self.assertIn('test -s "$FIRST"', assertion["run"])


if __name__ == "__main__":
    unittest.main()
