"""Duration-balanced scenario sharding."""

import json
import unittest
from pathlib import Path

from tests.test_scenarios import SCENARIOS, choose_shard, load_scenario_weights


def hosted_capacities(count):
    return [1.0, 1.0, 0.5] + [1.0] * (count - 3)


class ScenarioShardingTests(unittest.TestCase):
    def test_shards_partition_the_full_workload_exactly_once(self):
        names = list(SCENARIOS)
        shards = [choose_shard(names, index, 10) for index in range(1, 11)]
        self.assertEqual(sorted(name for shard in shards for name in shard), sorted(names))
        self.assertEqual(sum(len(shard) for shard in shards), len(names))

    def test_weights_cover_the_current_workload(self):
        weights = load_scenario_weights()
        missing = sorted(set(SCENARIOS) - set(weights))
        self.assertEqual(missing, [])
        self.assertTrue(all(isinstance(value, (int, float)) and value > 0 for value in weights.values()))

    def test_measured_weights_balance_the_total_load(self):
        names = list(SCENARIOS)
        weights = load_scenario_weights()
        loads = []
        for index in range(1, 11):
            loads.append(sum(weights[name] for name in choose_shard(names, index, 10)))
        self.assertLessEqual(max(loads) / (sum(loads) / len(loads)), 1.08)

    def test_synthetic_weights_drive_deterministic_balanced_bins(self):
        weights = {"a": 10, "b": 9, "c": 8, "d": 7, "e": 1, "f": 1}
        one = choose_shard(weights, 1, 2, weights)
        two = choose_shard(weights, 2, 2, weights)
        self.assertEqual(sorted(one + two), sorted(weights))
        self.assertLessEqual(abs(sum(weights[name] for name in one) - sum(weights[name] for name in two)), 1)
        self.assertEqual(choose_shard(weights, 1, 2, weights), one)

    def test_unknown_work_is_still_distributed(self):
        names = [f"new-{index}" for index in range(8)]
        shards = [choose_shard(names, index, 4, weights={}) for index in range(1, 5)]
        self.assertEqual([len(shard) for shard in shards], [2, 2, 2, 2])

    def test_invalid_shard_is_rejected(self):
        with self.assertRaises(ValueError):
            choose_shard(["a"], 3, 2, weights={})

    def test_weight_file_is_versioned(self):
        data = json.loads((Path(__file__).parent / "scenario-weights.json").read_text())
        self.assertEqual(data["schema"], "proofci-scenario-weights-v1")
        self.assertIn("source", data)
        self.assertIsInstance(data.get("by_arch", {}), dict)

    def test_ten_equal_shards_are_partitioned_and_balanced(self):
        shards = [set(choose_shard(list(SCENARIOS), index, 10)) for index in range(1, 11)]
        self.assertEqual(len(set.union(*shards)), len(SCENARIOS))
        self.assertEqual(sum(len(shard) for shard in shards), len(SCENARIOS))
        self.assertTrue(all(shards))
        weights = load_scenario_weights()
        loads = [sum(float(weights.get(name, 60)) for name in shard) for shard in shards]
        self.assertLessEqual(max(loads) / (sum(loads) / len(loads)), 1.08)

    def test_architecture_specific_immediate_shards_are_partitioned_and_balanced(self):
        names = list(SCENARIOS)
        weights = load_scenario_weights()
        for count in (11, 8):
            with self.subTest(count=count):
                capacities = hosted_capacities(count)
                shards = [choose_shard(names, index, count, capacities=capacities,
                                       pins={"ts-weak-guarantees": 3}) for index in range(1, count + 1)]
                self.assertEqual(sorted(name for shard in shards for name in shard), sorted(names))
                self.assertTrue(all(shards))
                normalized = [sum(weights[name] for name in shard) / capacity
                              for shard, capacity in zip(shards, capacities)]
                self.assertLessEqual(max(normalized) / min(normalized), 1.05)

    def test_capacity_list_must_match_the_shard_count(self):
        with self.assertRaises(ValueError):
            choose_shard(list(SCENARIOS), 1, 11, capacities=[1.0])

    def test_mutation_heavy_scenarios_are_isolated_in_half_capacity_shard_three(self):
        weights = load_scenario_weights()
        names = sorted(weights)
        for count in (11, 8):
            with self.subTest(count=count):
                capacities = hosted_capacities(count)
                shards = [choose_shard(names, index, count, capacities=capacities,
                                       pins={"ts-weak-guarantees": 3}) for index in range(1, count + 1)]
                self.assertIn("ts-weak-guarantees", shards[2])
                load = sum(weights[name] for name in shards[2])
                heavy = [sum(weights[name] for name in shard)
                         for index, shard in enumerate(shards) if index != 2]
                self.assertLessEqual(load, max(heavy) * 0.56)
                self.assertLessEqual(len(shards[2]), 16)


if __name__ == "__main__":
    unittest.main()
