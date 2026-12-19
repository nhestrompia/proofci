"""The CI workflow's aggregate status and required image-test wiring."""

import importlib.util
import io
import json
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

FAST_PASS = ("success", "success", "true", "success", "success", "success", "success", "success", "skipped")
SLOW_PASS = ("success", "success", "false", "success", "success", "success", "success", "success", "success")


class AggregateGateTests(unittest.TestCase):
    def test_fast_path_passes_only_when_jobs_pass_and_toolchain_skips(self):
        self.assertIsNone(ci_gate.problem(*FAST_PASS))
        env = {"UNIT": "success", "PLAN": "success", "CACHED": "true", "SCENARIOS": "success", "SCENARIOS_LIGHT": "success",
               "IMAGE_TESTS": "success", "IMAGE_EXAMPLE_TESTS": "success", "ACTION_TESTS": "success", "TOOLCHAIN": "skipped"}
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
            ("success", "success", "", "success", "success", "success", "success", "success", "skipped"),
            ("success", "success", "true", "success", "success", "success", "success", "success", "success"),
            ("success", "success", "false", "success", "success", "success", "success", "success", "skipped"),
        ):
            self.assertIsNotNone(ci_gate.problem(*values), values)

    def test_success_prints_positive_proof(self):
        out = io.StringIO()
        env = {"UNIT": "success", "PLAN": "success", "CACHED": "true", "SCENARIOS": "success", "SCENARIOS_LIGHT": "success",
               "IMAGE_TESTS": "success", "IMAGE_EXAMPLE_TESTS": "success", "ACTION_TESTS": "success", "TOOLCHAIN": "skipped"}
        with redirect_stdout(out):
            self.assertEqual(ci_gate.main(env), 0)
        self.assertIn("PROOFCI_CI_AGGREGATE_OK path=published-base", out.getvalue())

    def test_toolchain_aggregate_fails_closed(self):
        passing = ("success", "success", "success", "success", "success", "success", "success")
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
        self.assertEqual(set(job["needs"]), {"unit", "plan", "scenarios", "scenarios-light", "image-tests", "image-example-tests", "action-tests", "toolchain"})
        self.assertEqual(job["if"], "always() && !startsWith(github.ref, 'refs/tags/')")
        env = job["steps"][1]["env"]
        self.assertEqual(env["UNIT"], "${{ needs.unit.result }}")
        self.assertEqual(env["CACHED"], "${{ needs.plan.outputs.cached }}")
        self.assertEqual(env["SCENARIOS"], "${{ needs.scenarios.result }}")
        self.assertEqual(env["SCENARIOS_LIGHT"], "${{ needs.scenarios-light.result }}")
        self.assertEqual(env["IMAGE_TESTS"], "${{ needs.image-tests.result }}")
        self.assertEqual(env["IMAGE_EXAMPLE_TESTS"], "${{ needs.image-example-tests.result }}")
        self.assertEqual(env["ACTION_TESTS"], "${{ needs.action-tests.result }}")
        self.assertEqual(env["TOOLCHAIN"], "${{ needs.toolchain.result }}")

    def test_unit_installs_typescript_dependencies_before_python_discovery(self):
        steps = self.workflow["jobs"]["unit"]["steps"]
        commands = [step.get("run", "") for step in steps]
        npm_install = next(index for index, command in enumerate(commands) if "npm ci --ignore-scripts" in command)
        python_tests = next(index for index, command in enumerate(commands) if "python3 -m unittest discover -s tests -v" in command)
        node_tests = next(index for index, command in enumerate(commands) if command.strip() == "node --test")
        self.assertLess(npm_install, python_tests)
        self.assertLess(python_tests, node_tests)
        self.assertEqual(steps[npm_install].get("working-directory"), "typescript")
        self.assertEqual(steps[node_tests].get("working-directory"), "typescript")

    def test_cold_aggregate_trigger_excludes_tag_pushes_only(self):
        condition = self.workflow["jobs"]["toolchain"]["if"]
        self.assertIn("always()", condition)

        def runs(ref, cached):
            terms = {
                "always()": True,
                "!startsWith(github.ref, 'refs/tags/')": not ref.startswith("refs/tags/"),
                "needs.plan.outputs.cached != 'true'": cached != "true",
            }
            return all(terms[term.strip()] for term in condition.split("&&"))

        for cached in ("", "true", "false"):
            self.assertFalse(runs("refs/tags/v0.3.2", cached), cached)
        for ref in ("refs/heads/main", "refs/pull/123/merge"):
            self.assertFalse(runs(ref, "true"), ref)
            for cached in ("", "false"):
                self.assertTrue(runs(ref, cached), (ref, cached))

    def test_cold_path_builds_once_then_runs_the_same_sharded_matrix(self):
        build = self.workflow["jobs"]["toolchain-build"]
        self.assertEqual(build["if"], "needs.plan.outputs.cached != 'true'")
        self.assertNotIn("permissions", build, "the cold build must inherit read-only fork-safe permissions")
        export_step = next(step for step in build["steps"] if step.get("name") == "Build and export the toolchain base")
        self.assertIn("type=oci", export_step["with"]["outputs"])
        self.assertIn("name=${{ env.CI_REPO }}:run-${{ github.run_id }}", export_step["with"]["outputs"])
        self.assertNotIn("push=true", export_step["with"]["outputs"])
        self.assertNotIn("tests.run_scenarios", "\n".join(step.get("run", "") for step in build["steps"]))
        upload = next(step for step in build["steps"] if step.get("id") == "base-artifact")
        self.assertTrue(upload["uses"].startswith("actions/upload-artifact@"))
        self.assertEqual(upload["with"]["name"], "proofci-toolchain-base-${{ github.run_id }}-${{ matrix.arch }}")
        self.assertEqual(upload["with"]["compression-level"], 0)
        self.assertEqual(upload["with"]["retention-days"], 1)
        self.assertEqual(upload["with"]["if-no-files-found"], "error")
        receipt = next(step for step in build["steps"] if step.get("name") == "Require the immutable artifact receipt")
        self.assertIn("artifact-digest", receipt["run"])

        for name in ("scenarios", "scenarios-light", "image-tests", "image-example-tests"):
            job = self.workflow["jobs"][name]
            self.assertIn("toolchain-build", job["needs"])
            self.assertIn("needs.plan.outputs.cached == 'true'", job["if"])
            self.assertIn("needs.toolchain-build.result == 'success'", job["if"])
            download = next(step for step in job["steps"] if step.get("name") == "Download the run-scoped toolchain artifact")
            self.assertEqual(download["if"], "needs.plan.outputs.cached != 'true'")
            self.assertEqual(download["with"]["name"], "proofci-toolchain-base-${{ github.run_id }}-${{ matrix.arch }}")
            self.assertEqual(download["with"]["digest-mismatch"], "error")
            selector = next(step for step in job["steps"] if step.get("name") == "Select and verify the toolchain base")
            self.assertIn("prepare_toolchain_base.sh", selector["run"])
            builds = [step["with"] for step in job["steps"] if step.get("uses", "").startswith("docker/build-push-action")]
            self.assertTrue(builds, name)
            for built in builds:
                self.assertEqual(built["build-args"], "BASE=base")
                self.assertEqual(built["build-contexts"], "base=${{ env.BASE_CONTEXT }}")
            self.assertNotIn("$CI_REPO:run-${{ github.run_id }}", "\n".join(step.get("run", "") for step in job["steps"]))
    def test_required_image_tests_stay_fail_closed(self):
        for job_name, groups in (("image-tests", ["models"]), ("image-example-tests", ["examples", "bridges"])):
            job = self.workflow["jobs"][job_name]
            steps = job["steps"]
            matches = [step for step in steps if "tests.image_only" in step.get("run", "")]
            self.assertEqual(len(matches), 1)
            command = matches[0]["run"]
            self.assertIn("PROOFCI_TOOLCHAIN=1", command)
            self.assertIn("--network none", command)
            self.assertIn("docker rm -f", command)
            self.assertIn("set -o pipefail", command)
            self.assertIn("PROOFCI_IMAGE_TESTS_OK", command)
            self.assertIn("--group ${{ matrix.group }}", command)
            self.assertIn("image_inner=$((lanes / 2))", command)
            self.assertIn('-e PROOFCI_PARALLEL_JUDGES="$image_inner"', command)
            self.assertIn('-e PROOFCI_PIPELINE_WORKERS="$image_inner"', command)
            self.assertIn('-e PROOFCI_BRIDGE_JOBS="$image_inner"', command)
            self.assertEqual(job["strategy"]["matrix"]["group"], groups)
        self.assertNotIn("unit", self.workflow["jobs"]["image-tests"]["needs"])
        self.assertIn("unit", self.workflow["jobs"]["image-example-tests"]["needs"])
        scenario_steps = self.workflow["jobs"]["scenarios"]["steps"]
        self.assertFalse([step for step in scenario_steps if "tests.image_only" in step.get("run", "")])

    def test_long_matrix_jobs_do_not_ignore_cancellation(self):
        for name in ("toolchain-measure", "scenarios", "scenarios-light", "action-tests", "image-tests", "image-example-tests"):
            condition = self.workflow["jobs"][name]["if"]
            self.assertTrue(condition.startswith("!cancelled()"), (name, condition))
            self.assertNotIn("always()", condition, name)

    def test_matrix_covers_both_architectures_and_all_scenario_shards(self):
        immediate = self.workflow["jobs"]["scenarios"]["strategy"]["matrix"]["include"]
        light = self.workflow["jobs"]["scenarios-light"]["strategy"]["matrix"]["include"]
        rows = immediate + light
        self.assertEqual(len(immediate), 17)
        self.assertEqual(len(light), 2)
        self.assertEqual(len(rows), 19)
        self.assertEqual(len({(row["arch"], row["shard"]) for row in rows}), 19)
        amd64 = [row for row in rows if row["arch"] == "amd64"]
        arm64 = [row for row in rows if row["arch"] == "arm64"]
        self.assertEqual(sorted(row["shard"] for row in amd64), list(range(1, 12)))
        self.assertEqual(sorted(row["shard"] for row in arm64), list(range(1, 9)))
        self.assertTrue(all(row["count"] == 11 for row in amd64))
        self.assertTrue(all(row["count"] == 8 for row in arm64))
        self.assertTrue(all(row["capacities"] == "1,1,0.5,1,1,1,1,1,1,1,1" for row in amd64))
        self.assertTrue(all(row["capacities"] == "1,1,0.5,1,1,1,1,1" for row in arm64))
        self.assertEqual([row["shard"] for row in light], [3, 3])
        self.assertIn("unit", self.workflow["jobs"]["scenarios-light"]["needs"])
        self.assertNotIn("unit", self.workflow["jobs"]["scenarios"]["needs"])
        model_matrix = self.workflow["jobs"]["image-tests"]["strategy"]["matrix"]
        example_matrix = self.workflow["jobs"]["image-example-tests"]["strategy"]["matrix"]
        self.assertEqual(model_matrix["arch"], ["amd64", "arm64"])
        self.assertEqual(model_matrix["group"], ["models"])
        self.assertEqual(example_matrix["arch"], ["amd64", "arm64"])
        self.assertEqual(example_matrix["group"], ["examples", "bridges"])
        self.assertEqual(self.workflow["jobs"]["toolchain-build"]["strategy"]["matrix"]["arch"], ["amd64", "arm64"])
        initial_wave = len(immediate) + len(model_matrix["arch"]) + 1
        self.assertEqual(initial_wave, 20)
        for job_name in ("scenarios", "scenarios-light"):
            scenario_command = next(step for step in self.workflow["jobs"][job_name]["steps"] if "tests.run_scenarios" in step.get("run", ""))["run"]
            self.assertIn("workers=4", scenario_command)
            self.assertIn('--jobs "$workers"', scenario_command)
            self.assertIn('--shard ${{ matrix.shard }}/${{ matrix.count }}', scenario_command)
            self.assertIn('--arch ${{ matrix.arch }}', scenario_command)
            self.assertIn('--capacities "${{ matrix.capacities }}" --pin ts-weak-guarantees:3', scenario_command)
            self.assertIn('-e PROOFCI_PARALLEL_JUDGES="$judges"', scenario_command)
            self.assertIn('inner=$((lanes / 2))', scenario_command)
            self.assertIn('judges="$inner"', scenario_command)
            self.assertIn('bridge_jobs="$inner"', scenario_command)
            self.assertIn('pipeline=2', scenario_command)
            self.assertIn('-e PROOFCI_PIPELINE_WORKERS="$pipeline"', scenario_command)
            self.assertIn('-e PROOFCI_BRIDGE_JOBS="$bridge_jobs"', scenario_command)
            upload = next(step for step in self.workflow["jobs"][job_name]["steps"] if step.get("name") == "Scenario reports")
            self.assertEqual(upload["if"], "always()")
            self.assertEqual(upload["with"]["name"], "scenario-reports-${{ matrix.arch }}-${{ matrix.shard }}")
            self.assertEqual(upload["with"]["path"], "${{ runner.temp }}/scenarios/")

    def test_verification_image_cache_reuses_only_narrow_trusted_inputs(self):
        dockerfile = (ROOT / "toolchain" / "Release.Dockerfile").read_text()
        self.assertLess(dockerfile.index("AS runtime-build"), dockerfile.index("\nFROM ${BASE}\n"))
        runtime_stage = dockerfile.split("AS runtime-build", 1)[1].rsplit("FROM ${BASE}", 1)[0]
        self.assertIn("proofci/lean_warmup.py", runtime_stage)
        self.assertIn("spike/core/Spike/Tac.lean", runtime_stage)
        self.assertNotIn("COPY proofci /opt/proofci/proofci", runtime_stage)
        self.assertIn("COPY --from=runtime-build /opt/proofci/lean-runtime-cache", dockerfile)
        final_stage = dockerfile.rsplit("FROM ${BASE}", 1)[1]
        self.assertLess(final_stage.index("COPY --from=runtime-build"), final_stage.index("COPY proofci /opt/proofci/proofci"))

        for name in ("scenarios", "scenarios-light", "image-tests", "image-example-tests", "action-tests"):
            steps = self.workflow["jobs"][name]["steps"]
            self.assertFalse(any(step.get("uses", "").startswith("docker/setup-buildx-action") for step in steps), name)
            enable = next(step for step in steps if step.get("name") == "Enable Docker's containerd image store")
            self.assertIn("enable_containerd_store.py", enable["run"])
            builds = [step["with"] for step in steps if step.get("uses", "").startswith("docker/build-push-action")]
            self.assertTrue(builds, name)
            for build in builds:
                self.assertIn("type=local", build["cache-from"], name)
                self.assertIn("proofci-release-buildx-cache", build["cache-from"], name)
        writer = next(step for step in self.workflow["jobs"]["scenarios-light"]["steps"]
                      if step.get("uses", "").startswith("docker/build-push-action"))
        reader = next(step for step in self.workflow["jobs"]["scenarios"]["steps"]
                      if step.get("uses", "").startswith("docker/build-push-action"))
        self.assertIn("type=local", writer["with"]["cache-to"])
        self.assertIn("mode=max", writer["with"]["cache-to"])
        self.assertIn("proofci-release-buildx-cache-next", writer["with"]["cache-to"])
        self.assertNotIn("cache-to", reader["with"])
        for name in ("scenarios", "image-tests", "action-tests"):
            steps = self.workflow["jobs"][name]["steps"]
            restore = next(step for step in steps if step.get("name") == "Restore the atomic release-build cache")
            self.assertIn("actions/cache/restore@", restore["uses"])
            self.assertTrue(restore["continue-on-error"])
            self.assertEqual(restore["with"]["key"], "${{ steps.release-cache-key.outputs.key }}")
            key_step = next(step for step in steps if step.get("id") == "release-cache-key")
            self.assertIn("release_cache_key.py", key_step["run"])
        scenario_steps = self.workflow["jobs"]["scenarios-light"]["steps"]
        scenario_restore = next(step for step in scenario_steps
                                if step.get("name") == "Restore the atomic release-build cache")
        stage = next(step for step in scenario_steps
                     if step.get("name") == "Stage the atomic release-build cache")
        self.assertEqual(stage["id"], "stage-release-cache")
        self.assertIn("index.json", stage["run"])
        save = next(step for step in scenario_steps
                    if step.get("name") == "Save the atomic release-build cache")
        self.assertIn("actions/cache/save@", save["uses"])
        self.assertTrue(save["continue-on-error"])
        self.assertEqual(save["with"]["path"], scenario_restore["with"]["path"])
        self.assertNotEqual(writer["with"]["cache-to"], save["with"]["path"])
        self.assertIn("cache-hit != 'true'", save["if"])
        self.assertIn("steps.stage-release-cache.outputs.staged == 'true'", save["if"])
        publish = next(step["with"] for step in self.workflow["jobs"]["publish"]["steps"]
                       if step.get("name") == "Publish ProofCI on top of the verified base")
        self.assertIn("scope=release-", publish["cache-from"])

    def test_cold_aggregate_and_base_promotion_are_ordered_after_tests(self):
        aggregate = self.workflow["jobs"]["toolchain"]
        self.assertEqual(set(aggregate["needs"]), {"plan", "toolchain-build", "toolchain-measure", "scenarios", "scenarios-light", "image-tests", "image-example-tests", "action-tests"})
        self.assertIn("always()", aggregate["if"])
        self.assertIn("toolchain_gate.py", aggregate["steps"][1]["run"])

        promote = self.workflow["jobs"]["toolchain-base-publish"]
        self.assertIn("needs.toolchain.result == 'success'", promote["if"])
        self.assertEqual(promote["permissions"]["packages"], "write")
        download = next(step for step in promote["steps"] if step.get("name") == "Download the run-scoped toolchain artifact")
        self.assertEqual(download["with"]["digest-mismatch"], "error")
        verify = next(step for step in promote["steps"] if step.get("name") == "Verify the downloaded image identity")
        self.assertIn("prepare_toolchain_base.sh false", verify["run"])
        command = promote["steps"][-1]["run"]
        self.assertIn("promoted digest", command)
        self.assertIn("$BASE_DIGEST", command)
        self.assertIn("already exists; a concurrent verified run published it first", command)
        self.assertIn("$REPO:base-${{ needs.plan.outputs.hash }}", command)
        self.assertNotIn("$CI_REPO:run-${{ github.run_id }}", command)
    def test_publish_is_gated_by_the_aggregate_and_cold_base_promotion(self):
        job = self.workflow["jobs"]["publish"]
        self.assertIn("ci", job["needs"])
        self.assertIn("toolchain-base-publish", job["needs"])
        self.assertIn("needs.ci.result == 'success'", job["if"])
        self.assertIn("needs.toolchain-base-publish.result == 'success'", job["if"])
        release = next(step for step in job["steps"] if step.get("id") == "release")
        self.assertEqual(release["with"]["build-args"], "BASE=base")
        self.assertEqual(release["with"]["build-contexts"], "base=${{ env.BASE_CONTEXT }}")
        steps = {step.get("name"): step for step in job["steps"]}
        download = steps["Download the run-scoped toolchain artifact"]
        self.assertEqual(download["if"], "needs.plan.outputs.cached != 'true'")
        selector = steps["Select the exact verified toolchain base"]["run"]
        self.assertIn("prepare_toolchain_base.sh", selector)
        self.assertNotIn("$CI_REPO:run-${{ github.run_id }}", selector)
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

    def test_typescript_closure_copies_the_pinned_pnpm_and_yarn_closure(self):
        dockerfile = Path(__file__).parents[1].joinpath("toolchain/Language.Dockerfile").read_text()
        stage = dockerfile.split("FROM common AS typescript", 1)[1].split("\nFROM ", 1)[0]
        self.assertIn(
            "COPY --from=source /opt/proofci/tools/node_modules /opt/proofci/tools/node_modules", stage)
        lock = json.loads(Path(__file__).parents[1].joinpath(
            "toolchain/package-managers/package-lock.json").read_text())
        expected = {"pnpm": "bin/pnpm.cjs", "yarn": "bin/yarn.js"}
        for manager, binary in expected.items():
            package = lock["packages"][f"node_modules/{manager}"]
            self.assertIn(binary, package["bin"].values())

    def test_action_repeat_regression_reuses_released_capacity(self):
        job = self.workflow["jobs"]["action-tests"]
        self.assertIn("unit", job["needs"])
        steps = job["steps"]
        action_steps = [step for step in steps if step.get("uses") == "./"]
        self.assertEqual([step.get("id") for step in action_steps], ["action-first", "action-second", "action-failing"])
        first, second, failing = action_steps
        for step in (first, second):
            self.assertEqual(step["with"]["path"], "tests/fixtures/action-ledger-pass")
        self.assertEqual(failing["with"]["path"], "tests/fixtures/action-ledger-fail")
        self.assertTrue(failing["continue-on-error"])
        self.assertNotIn("if", first)
        self.assertIn("matrix.arch == 'amd64'", second["if"])
        self.assertIn("matrix.arch == 'amd64'", failing["if"])
        assertion = next(step for step in steps if step.get("name") == "Require fresh verdicts from repeated action invocations")
        self.assertNotIn("if", assertion)
        self.assertIn('steps.action-first.outputs.passed', assertion["run"])
        self.assertIn('steps.action-second.outputs.passed', assertion["run"])
        self.assertIn('steps.action-failing.outputs.passed', assertion["run"])
        self.assertIn('test -s "$FIRST"', assertion["run"])
        image_steps = self.workflow["jobs"]["image-tests"]["steps"]
        self.assertFalse([step for step in image_steps if step.get("uses") == "./"])

if __name__ == "__main__":
    unittest.main()
