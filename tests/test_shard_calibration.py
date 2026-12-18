"""Per-architecture shard weight calibration and audit tests."""

import io
import json
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory

import tests.test_scenarios as scenario_module
from tests import calibrate_shards
from tests.test_scenarios import SCENARIOS, choose_shard, load_scenario_weights, normalize_arch


def write_json(path, data):
    path.write_text(json.dumps(data, indent=1) + "\n")


def weight_document(seconds=None, by_arch=None):
    data = {"schema": "proofci-scenario-weights-v1", "seconds": seconds or {}, "source": "test fixture"}
    if by_arch is not None:
        data["by_arch"] = by_arch
    return data


def timing_file(scenarios, arch="amd64", shard=1, total=1, jobs=2, generated="2026-01-01T00:00:00Z"):
    data = {
        "schema": "proofci-scenario-timing-v1",
        "shard": shard,
        "total_shards": total,
        "jobs": jobs,
        "scenarios": scenarios,
    }
    if arch is not None:
        data["arch"] = arch
    if generated is not None:
        data["generated_at"] = generated
    return data


class ArchAndWeightResolutionTests(unittest.TestCase):
    def test_arch_normalization(self):
        self.assertEqual(normalize_arch("x86_64"), "amd64")
        self.assertEqual(normalize_arch("AMD64"), "amd64")
        self.assertEqual(normalize_arch("aarch64"), "arm64")
        self.assertEqual(normalize_arch("arm64"), "arm64")
        self.assertEqual(normalize_arch("riscv64"), "riscv64")
        self.assertEqual(normalize_arch(""), "unknown")

    def test_v1_weights_remain_backward_compatible(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "weights.json"
            write_json(path, weight_document({"alpha": 10, "beta": 20}))
            self.assertEqual(load_scenario_weights(path), {"alpha": 10, "beta": 20})
            self.assertEqual(load_scenario_weights(path, arch="arm64"), {"alpha": 10, "beta": 20})

    def test_by_arch_overlays_seconds_with_clean_fallback(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "weights.json"
            write_json(path, weight_document(
                {"alpha": 10, "beta": 20, "gamma": 30},
                {"amd64": {"alpha": 99}, "arm64": {"beta": 44}},
            ))
            self.assertEqual(load_scenario_weights(path, arch="x86_64"),
                             {"alpha": 99, "beta": 20, "gamma": 30})
            self.assertEqual(load_scenario_weights(path, arch="aarch64"),
                             {"alpha": 10, "beta": 44, "gamma": 30})
            self.assertEqual(load_scenario_weights(path, arch="riscv64"),
                             {"alpha": 10, "beta": 20, "gamma": 30})


class TimingIngestionTests(unittest.TestCase):
    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.weights = self.root / "weights.json"
        self.inputs = self.root / "timings"
        self.inputs.mkdir()
        write_json(self.weights, weight_document({"alpha": 1, "beta": 2, "gamma": 3, "kept": 7}))

    def tearDown(self):
        self.tmp.cleanup()

    def write_timing(self, name, data):
        path = self.inputs / name
        write_json(path, data)
        return path

    def test_multi_run_ingestion_uses_medians_and_excludes_bad_runs(self):
        first = self.write_timing("run1.json", timing_file({
            "alpha": {"seconds": 10, "status": "passed"},
            "beta": {"seconds": 500, "status": "failed"},
            "gamma": {"seconds": 30, "status": "passed"},
        }, shard=1, total=2))
        second = self.write_timing("run2.json", timing_file({
            "alpha": {"seconds": 12, "status": "passed"},
            "beta": {"seconds": 21, "status": "skipped"},
            "gamma": {"seconds": 32, "status": "passed"},
        }, shard=2, total=2, generated="2026-01-02T00:00:00Z"))
        third = self.write_timing("run3.json", timing_file({
            "alpha": {"seconds": 100, "status": "passed"},
            "gamma": {"seconds": 31, "status": "passed"},
        }, generated="2026-01-03T00:00:00Z"))
        data, summary = calibrate_shards.calibrate([str(first), str(second), str(self.inputs)], self.weights)
        self.assertEqual(data["by_arch"]["amd64"]["alpha"], 12)
        self.assertEqual(data["by_arch"]["amd64"]["gamma"], 31)
        self.assertNotIn("beta", data["by_arch"]["amd64"])
        self.assertEqual(data["seconds"]["kept"], 7)
        self.assertEqual(summary["excluded"], 2)
        self.assertEqual(data["provenance"]["amd64"]["calibrated_at"], "2026-01-03T00:00:00Z")

    def test_legacy_report_uses_arch_fallback_and_completed_total(self):
        report = self.root / "alpha.json"
        write_json(report, {"passed": False, "guarantees": [], "timings_seconds": {"total": 42.5}})
        rows = calibrate_shards.read_observations([str(report)], arch_fallback="x86_64")
        self.assertEqual(rows["observations"], {"amd64": {"alpha": [42.5]}})

    def test_malformed_timing_json_is_rejected_with_exit_two(self):
        bad = self.root / "bad.json"
        bad.write_text("{not json")
        err = io.StringIO()
        with redirect_stderr(err):
            status = calibrate_shards.main(["--inputs", str(bad), "--weights", str(self.weights)])
        self.assertEqual(status, 2)
        self.assertIn("malformed timing JSON", err.getvalue())

    def test_missing_timing_fields_are_rejected(self):
        bad = self.write_timing("bad.json", {"schema": "proofci-scenario-timing-v1", "arch": "amd64", "scenarios": {}})
        with self.assertRaises(calibrate_shards.InputError):
            calibrate_shards.read_observations([str(bad)])

    def test_unknown_status_is_strictly_rejected(self):
        bad = self.write_timing("bad.json", timing_file({"alpha": {"seconds": 1, "status": "mystery"}}))
        with self.assertRaises(calibrate_shards.InputError):
            calibrate_shards.read_observations([str(bad)])

    def test_directory_prefers_runner_summaries_over_legacy_reports(self):
        write_json(self.inputs / "alpha.json", {"guarantees": [], "timings_seconds": {"total": 1}})
        summary = self.write_timing("timing-amd64-1-of-1.json", timing_file({
            "alpha": {"seconds": 10, "status": "passed"},
        }))
        rows = calibrate_shards.read_observations([str(self.inputs)])
        self.assertEqual(rows["files"], [summary])
        self.assertEqual(rows["observations"], {"amd64": {"alpha": [10.0]}})

    def test_multi_arch_inputs_update_independent_profiles(self):
        amd = self.write_timing("amd.json", timing_file(
            {"alpha": {"seconds": 10, "status": "passed"}}, arch="x86_64"))
        arm = self.write_timing("arm.json", timing_file(
            {"alpha": {"seconds": 17, "status": "passed"}}, arch="aarch64", shard=2, total=2))
        data, summary = calibrate_shards.calibrate([str(amd), str(arm)], self.weights)
        self.assertEqual(data["by_arch"]["amd64"]["alpha"], 10)
        self.assertEqual(data["by_arch"]["arm64"]["alpha"], 17)
        self.assertEqual(data["seconds"]["alpha"], 13.5)
        self.assertEqual(summary["architectures"], ["amd64", "arm64"])

    def test_non_finite_and_non_string_arch_inputs_are_rejected(self):
        bad = self.write_timing("bad.json", timing_file({"alpha": {"seconds": float("nan"), "status": "passed"}}))
        with self.assertRaises(calibrate_shards.InputError):
            calibrate_shards.read_observations([str(bad)])
        bad = self.write_timing("bad-arch.json", timing_file({"alpha": {"seconds": 1, "status": "passed"}}, arch=7))
        with self.assertRaises(calibrate_shards.InputError):
            calibrate_shards.read_observations([str(bad)])

    def test_trimmed_mean_discards_one_sample_at_each_tail(self):
        self.assertEqual(calibrate_shards.aggregate([1, 2, 3, 4, 5, 100], "trimmed-mean"), 3.5)


class CalibrationWriteTests(unittest.TestCase):
    def test_dry_run_is_read_only_and_write_is_atomic_sorted_and_deterministic(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            weights = root / "weights.json"
            original = weight_document({"alpha": 1, "kept": 7}, {"amd64": {"alpha": 2}})
            write_json(weights, original)
            before = weights.read_text()
            timing = root / "timing.json"
            write_json(timing, timing_file({"alpha": {"seconds": 11.25, "status": "passed"}}))

            out = io.StringIO()
            with redirect_stdout(out):
                status = calibrate_shards.main(["--inputs", str(timing), "--weights", str(weights), "--dry-run"])
            self.assertEqual(status, 0)
            self.assertEqual(weights.read_text(), before)
            self.assertIn("dry run; weights not written", out.getvalue())
            self.assertIn('"alpha": 11.25', out.getvalue())

            with redirect_stdout(io.StringIO()):
                status = calibrate_shards.main(["--inputs", str(timing), "--weights", str(weights), "--write"])
            self.assertEqual(status, 0)
            written = weights.read_text()
            self.assertNotEqual(written, before)
            self.assertEqual(list(root.glob("weights.json.*")), [])
            data = json.loads(written)
            self.assertEqual(data["by_arch"]["amd64"]["alpha"], 11.25)
            self.assertEqual(data["seconds"]["kept"], 7)
            self.assertEqual(data["source"], calibrate_shards.CALIBRATED_SOURCE)
            self.assertEqual(data["provenance"]["seconds"]["legacy_source"], "test fixture")
            self.assertEqual(list(data["seconds"]), sorted(data["seconds"]))
            self.assertEqual(list(data["by_arch"]["amd64"]), sorted(data["by_arch"]["amd64"]))
            self.assertEqual(written, calibrate_shards.serialize_weights(data))
            self.assertEqual(json.loads(written), json.loads(calibrate_shards.serialize_weights(json.loads(written))))

    def test_unobserved_weights_survive_and_prune_unknown_drops_stale_names(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            weights = root / "weights.json"
            live_name = sorted(SCENARIOS)[0]
            write_json(weights, weight_document({live_name: 5, "removed-scenario": 9}))
            timing = root / "timing.json"
            write_json(timing, timing_file({live_name: {"seconds": 6, "status": "passed"}}))
            data, summary = calibrate_shards.calibrate([str(timing)], weights)
            self.assertEqual(data["seconds"]["removed-scenario"], 9)
            data, summary = calibrate_shards.calibrate([str(timing)], weights, prune_unknown=True)
            self.assertNotIn("removed-scenario", data["seconds"])
            self.assertEqual(summary["pruned"], ["removed-scenario"])


class AuditSimulationTests(unittest.TestCase):
    def test_audit_partition_exactly_matches_production_choose_shard(self):
        report = calibrate_shards.audit(calibrate_shards.DEFAULT_WEIGHTS, "amd64", 7, 3)
        expected = [choose_shard(list(SCENARIOS), index, 7, weights=load_scenario_weights(
            calibrate_shards.DEFAULT_WEIGHTS, arch="amd64")) for index in range(1, 8)]
        self.assertEqual([row["scenarios"] for row in report["shards"]], expected)
        self.assertEqual(sorted(name for row in report["shards"] for name in row["scenarios"]), sorted(SCENARIOS))

    def test_runner_simulation_uses_fifo_thread_pool_order(self):
        makespan, critical, schedule = calibrate_shards.simulate_runner(
            ["slow", "fast", "middle"], {"slow": 10, "fast": 1, "middle": 4}, 2)
        self.assertEqual([(row["scenario"], row["worker"], row["start"], row["finish"]) for row in schedule],
                         [("slow", 1, 0.0, 10.0), ("fast", 2, 0.0, 1.0), ("middle", 2, 1.0, 5.0)])
        self.assertEqual(makespan, 10.0)
        self.assertEqual(critical, "slow")

    def test_missing_and_stale_weights_are_reported(self):
        with TemporaryDirectory() as tmp:
            weights = Path(tmp) / "weights.json"
            write_json(weights, weight_document({"baseline": 54, "removed-scenario": 8},
                                                {"arm64": {"removed-arm-only": 6}}))
            report = calibrate_shards.audit(weights, "amd64", 2, 2)
            self.assertIn("removed-scenario", report["weights"]["stale"])
            self.assertIn("removed-arm-only", report["weights"]["stale"])
            self.assertIn("adds-dependency", report["weights"]["missing"])
            self.assertNotIn("baseline", report["weights"]["missing"])

    def test_audit_json_is_deterministic(self):
        one = calibrate_shards.audit(calibrate_shards.DEFAULT_WEIGHTS, "amd64", 5, 4)
        two = calibrate_shards.audit(calibrate_shards.DEFAULT_WEIGHTS, "amd64", 5, 4)
        self.assertEqual(json.dumps(one, sort_keys=True), json.dumps(two, sort_keys=True))
        self.assertIn("ratio", one["skew"])
        self.assertIn("max_minus_min", one["skew"])

    def run_cli(self, argv):
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            status = calibrate_shards.main(argv)
        return status, out.getvalue(), err.getvalue()

    def test_fail_gates_return_zero_one_and_two(self):
        report = calibrate_shards.audit(calibrate_shards.DEFAULT_WEIGHTS, "amd64", 5, 4)
        with TemporaryDirectory() as tmp:
            calibrated = Path(tmp) / "weights.json"
            document = json.loads(Path(calibrate_shards.DEFAULT_WEIGHTS).read_text())
            document["by_arch"] = {"amd64": dict(document["seconds"])}
            write_json(calibrated, document)
            healthy, _, _ = self.run_cli(["--audit", "--weights", str(calibrated), "--arch", "amd64", "--shards", "5", "--jobs", "4",
                                          "--fail-on-skew", str(report["skew"]["ratio"] + 0.01), "--fail-on-missing"])
        self.assertEqual(healthy, 0)
        unhealthy, _, err = self.run_cli(["--audit", "--shards", "5", "--jobs", "4",
                                          "--fail-on-skew", str(report["skew"]["ratio"] - 0.001)])
        self.assertEqual(unhealthy, 1)
        self.assertIn("gate failed: skew", err)
        unhealthy, _, err = self.run_cli(["--audit", "--shards", "5", "--jobs", "4",
                                          "--max-skew", str(report["skew"]["ratio"] - 0.001)])
        self.assertEqual(unhealthy, 1)
        self.assertIn("max-skew", err)
        invalid, _, err = self.run_cli(["--audit", "--weights", "/does/not/exist.json"])
        self.assertEqual(invalid, 2)
        self.assertIn("cannot read weights", err)

    def test_fail_on_missing_returns_one(self):
        with TemporaryDirectory() as tmp:
            weights = Path(tmp) / "weights.json"
            write_json(weights, weight_document({"baseline": 54}))
            status, _, err = self.run_cli(["--audit", "--weights", str(weights), "--fail-on-missing"])
            self.assertEqual(status, 1)
            self.assertIn("missing weights", err)
            status, _, err = self.run_cli(["--audit", "--weights", str(calibrate_shards.DEFAULT_WEIGHTS), "--fail-on-missing"])
            self.assertEqual(status, 0)
            status, _, err = self.run_cli(["--audit", "--weights", str(calibrate_shards.DEFAULT_WEIGHTS), "--fail-on-uncalibrated"])
            self.assertEqual(status, 1)
            self.assertIn("lack an arch-specific profile", err)

    def test_per_arch_calibration_reduces_simulated_arm64_skew(self):
        names = [f"scenario-{index}" for index in range(10)]
        amd64 = dict(zip(names, (100, 95, 80, 75, 60, 55, 40, 35, 20, 15)))
        factors = (2.5, 1.2, 0.9, 1.1, 1.3, 0.8, 1.1, 0.95, 1.2, 0.9)
        arm64 = {name: amd64[name] * factors[index] for index, name in enumerate(names)}

        def measured_skew(partition_weights, actual_weights):
            shards = [choose_shard(names, index, 2, weights=partition_weights) for index in (1, 2)]
            makespans = [calibrate_shards.simulate_runner(shard, actual_weights, 2)[0] for shard in shards]
            return max(makespans) / (sum(makespans) / len(makespans))

        wrong_arch_skew = measured_skew(amd64, arm64)
        calibrated_skew = measured_skew(arm64, arm64)
        self.assertGreater(wrong_arch_skew, 1.2)
        self.assertLess(calibrated_skew, 1.12)
        self.assertLess(calibrated_skew, wrong_arch_skew)
        self.assertGreaterEqual(wrong_arch_skew - calibrated_skew, 0.05)


class RunnerTimingOutputTests(unittest.TestCase):
    def test_parallel_runner_writes_arch_shard_jobs_and_scenario_statuses(self):
        with TemporaryDirectory() as tmp:
            original = scenario_module.run_scenario

            def fake_run(name, output=None, timings=None):
                if timings is not None:
                    timings["total"] = 1.0
                if name == "gamma":
                    raise RuntimeError("infrastructure exploded")
                return [] if name == "alpha" else ["boom"]

            scenario_module.run_scenario = fake_run
            try:
                with redirect_stdout(io.StringIO()):
                    status = scenario_module.main([
                        "--shard", "1/1", "--jobs", "2", "--output", tmp,
                        "--arch", "x86_64", "alpha", "beta", "gamma",
                    ])
            finally:
                scenario_module.run_scenario = original
            self.assertEqual(status, 1)
            path = Path(tmp) / "timing-amd64-1-of-1.json"
            data = json.loads(path.read_text())
            self.assertEqual(data["schema"], "proofci-scenario-timing-v1")
            self.assertEqual(data["arch"], "amd64")
            self.assertEqual(data["shard"], 1)
            self.assertEqual(data["total_shards"], 1)
            self.assertEqual(data["jobs"], 2)
            self.assertEqual(data["scenarios"]["alpha"]["status"], "passed")
            self.assertEqual(data["scenarios"]["beta"]["status"], "failed")
            self.assertEqual(data["scenarios"]["gamma"]["status"], "error")
            self.assertIsInstance(data["scenarios"]["alpha"]["seconds"], float)

    def test_incremental_single_arch_calibration_preserves_cross_arch_median(self):
        with TemporaryDirectory() as tmp:
            weights = Path(tmp) / "weights.json"
            weights.write_text(json.dumps({
                "schema": "proofci-scenario-weights-v1",
                "seconds": {"alpha": 100},
                "by_arch": {"amd64": {"alpha": 100}},
                "source": "seed",
            }))
            timing = Path(tmp) / "timing-arm64-1-of-1.json"
            timing.write_text(json.dumps({
                "schema": "proofci-scenario-timing-v1",
                "arch": "arm64",
                "shard": 1,
                "total_shards": 1,
                "jobs": 2,
                "scenarios": {"alpha": {"seconds": 40.0, "status": "passed"}},
            }))
            updated, _ = calibrate_shards.calibrate([timing], weights)
            self.assertEqual(updated["by_arch"]["amd64"]["alpha"], 100)
            self.assertEqual(updated["by_arch"]["arm64"]["alpha"], 40)
            self.assertEqual(updated["seconds"]["alpha"], 70)

    def test_non_positive_skew_or_capacity_exits_two(self):
        with redirect_stdout(io.StringIO()):
            self.assertEqual(calibrate_shards.main(["--audit", "--shards", "2", "--capacities", "1,0"]), 2)
            self.assertEqual(calibrate_shards.main(["--audit", "--shards", "2", "--fail-on-skew", "0"]), 2)


if __name__ == "__main__":
    unittest.main()
