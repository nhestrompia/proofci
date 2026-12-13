"""Required TypeScript behaviour comparisons survive an optional sweep timeout."""

import json
import tempfile
import threading
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from proofci import sandbox, typescript


TARGET = "src/config/price.ts::deriveAuctionPricing"
HELPER = "src/config/price.ts::floorPriceToX96"
SLOW = "src/quickLaunch.ts::isQuickLaunch"
LATE = "src/quickLaunch.ts::isPermanentTimelock"


def signature(name="deriveAuctionPricing"):
    return {"file": "src/config/price.ts", "name": name,
            "params": [{"kind": "bigint"}], "async": False, "exported": True}


class DifferentialAdmissionTests(unittest.TestCase):
    def test_the_required_model_comparison_uses_priority_admission(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            checkout = root / "checkout"
            checkout.mkdir()
            work = root / "work"
            work.mkdir()
            extraction = SimpleNamespace(
                checkout=checkout, assumed={}, module="Generated", signatures={TARGET: signature()},
                files=[], imports={}, effect_list=[], service_list=[], effects={}, binds=[])
            calls = []

            def fake_run(argv, **kwargs):
                calls.append((argv, kwargs))
                return sandbox.Result(1, "node failed")

            with mock.patch.object(sandbox, "run", side_effect=fake_run):
                disagreements, notes, infra = typescript.differential(
                    checkout, ".", work, SimpleNamespace(root=root), extraction, cases=1)

            self.assertEqual(disagreements, [])
            self.assertIsNotNone(infra)
            self.assertEqual(len(calls), 1)
            self.assertTrue(calls[0][1].get("priority"))

    def test_image_only_batches_can_use_regular_admission(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            checkout = root / "checkout"
            checkout.mkdir()
            work = root / "work"
            work.mkdir()
            extraction = SimpleNamespace(
                checkout=checkout, assumed={}, module="Generated", signatures={TARGET: signature()},
                files=[], imports={}, effect_list=[], service_list=[], effects={}, binds=[])
            calls = []

            def fake_run(argv, **kwargs):
                calls.append(kwargs)
                return sandbox.Result(1, "node failed")

            with mock.patch.object(sandbox, "run", side_effect=fake_run):
                typescript.differential(checkout, ".", work, SimpleNamespace(root=root), extraction, cases=1, priority=False)
            self.assertFalse(calls[0].get("priority"))


class SplitEquivalenceTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.head = self.root / "head"
        self.base = self.root / "base"
        for side in (self.head, self.base):
            (side / "src/config").mkdir(parents=True)
            (side / "src/config/price.ts").write_text("export function deriveAuctionPricing(x: bigint): bigint { return x; }\n")
        self.extraction = SimpleNamespace(
            checkout=self.head, assumed={}, signatures={TARGET: signature()}, files=["src/config/price.ts"],
            imports={}, effect_list=[], service_list=[], effects={}, binds=[])

    def run_equivalence(self, responses, **kwargs):
        calls = []

        def fake_run(argv, **kwargs):
            config = json.loads(Path(argv[-1]).read_text())
            calls.append((config, kwargs))
            out = Path(config["out"])
            out.mkdir(parents=True, exist_ok=True)
            return responses(config, out)

        with mock.patch.object(sandbox, "run", side_effect=fake_run):
            return typescript.equivalence(
                self.base, ".", ".", self.root / "work", self.extraction, [TARGET], cases=5, **kwargs), calls

    def test_required_results_survive_an_optional_sweep_timeout(self):
        def responses(config, out):
            if not config.get("broadOnly"):
                states = {TARGET: {"state": "same"}}
                return sandbox.Result(0, json.dumps({"equivalence": states, "broad": {"exports": 0, "compared": 0, "skipped": 0}}))
            checkpoint = {
                "equivalence": {
                    TARGET: {"state": "uncomparable", "reason": "transient reservation"},
                    HELPER: {"state": "same", "broad": True},
                    SLOW: {"state": "same", "broad": True},
                },
                "broad": {"exports": 3, "compared": 1, "skipped": 0},
                "completed": [HELPER],
                "phase": "compare",
                "timings": {},
            }
            (out / "checkpoint.json").write_text(json.dumps(checkpoint))
            (out / "broad.json").write_text(json.dumps({"keys": [HELPER, SLOW, LATE]}))
            return sandbox.Result(124, "", timed_out=True)

        (self.root / "work").mkdir()
        (entries, notes), calls = self.run_equivalence(responses)

        self.assertEqual(len(calls), 2)
        admission = {bool(config.get("broadOnly")): kwargs for config, kwargs in calls}
        self.assertTrue(admission[False]["priority"])
        self.assertFalse(admission[True]["priority"])
        self.assertNotIn("admission_timeout", admission[False])
        self.assertNotIn("admission_timeout", admission[True])
        by_kind = {bool(config.get("broadOnly")): config for config, _ in calls}
        self.assertFalse(by_kind[False]["broad"])
        self.assertTrue(by_kind[True]["broadOnly"])
        self.assertNotIn(TARGET, [entry["function"] for entry in entries if not entry.get("skipped")])
        self.assertIn("behaviour compared with the base: 2 functions, 0 differ", notes[0])
        slow = next(entry for entry in entries if entry["function"] == SLOW)
        self.assertTrue(slow["skipped"])
        self.assertTrue(slow["broad"])
        self.assertNotIn("infrastructure", slow)
        self.assertIn("did not finish", slow["reason"])
        late = next(entry for entry in entries if entry["function"] == LATE)
        self.assertTrue(late["skipped"])
        self.assertIn("not examined", late["reason"])
        self.assertIn("compared 1 of 3 exports", "\n".join(notes))
        comparison = json.loads((self.root / "work" / "equivalence" / "result.json").read_text())["comparison"]
        self.assertEqual(comparison["required"], {
            "status": "complete", "compared": 1, "same": 1, "differ": 0,
            "not_compared": 0, "records": 1})
        self.assertEqual(comparison["broad"], {
            "status": "partial", "exports": 3, "compared": 1, "same": 1, "differ": 0,
            "skipped": 2, "not_compared": 2})
        self.assertEqual(comparison["total"], {"compared": 2, "same": 2, "differ": 0})

    def test_an_overlapping_checkpoint_counts_a_compared_function_once(self):
        # differential.mjs reserves required keys before the broad sweep. If a
        # recovered checkpoint ever violates that invariant, the aggregate is
        # still a count of distinct compared functions; the lane counts show
        # exactly what each checkpoint claimed.
        def responses(config, out):
            if not config.get("broadOnly"):
                return sandbox.Result(0, json.dumps({
                    "equivalence": {TARGET: {"state": "same"}},
                    "broad": {"exports": 0, "compared": 0, "skipped": 0}}))
            (out / "checkpoint.json").write_text(json.dumps({
                "equivalence": {TARGET: {"state": "same", "broad": True}},
                "broad": {"exports": 1, "compared": 1, "skipped": 0},
                "completed": [TARGET], "discoveryComplete": True, "phase": "compare", "timings": {},
            }))
            (out / "broad.json").write_text(json.dumps({"keys": [TARGET]}))
            return sandbox.Result(124, "", timed_out=True)

        (self.root / "work").mkdir()
        (_, _), _ = self.run_equivalence(responses)

        comparison = json.loads((self.root / "work" / "equivalence" / "result.json").read_text())["comparison"]
        self.assertEqual(comparison["required"]["compared"], 1)
        self.assertEqual(comparison["broad"]["compared"], 1)
        self.assertEqual(comparison["total"], {"compared": 1, "same": 1, "differ": 0})

    def test_a_conflicting_overlapping_checkpoint_counts_the_difference_conservatively(self):
        def responses(config, out):
            if not config.get("broadOnly"):
                return sandbox.Result(0, json.dumps({
                    "equivalence": {TARGET: {"state": "same"}},
                    "broad": {"exports": 0, "compared": 0, "skipped": 0}}))
            (out / "checkpoint.json").write_text(json.dumps({
                "equivalence": {TARGET: {"state": "differ", "broad": True, "count": 1,
                                          "differences": ["input 0 differs"]}},
                "broad": {"exports": 1, "compared": 1, "skipped": 0},
                "completed": [TARGET], "discoveryComplete": True, "phase": "compare", "timings": {},
            }))
            (out / "broad.json").write_text(json.dumps({"keys": [TARGET]}))
            return sandbox.Result(124, "", timed_out=True)

        (self.root / "work").mkdir()
        self.run_equivalence(responses)

        comparison = json.loads((self.root / "work" / "equivalence" / "result.json").read_text())["comparison"]
        self.assertEqual(comparison["required"]["same"], 1)
        self.assertEqual(comparison["broad"]["differ"], 1)
        self.assertEqual(comparison["total"], {"compared": 1, "same": 0, "differ": 1})

    def test_an_outer_wall_deadline_reaches_both_comparison_phases(self):
        def responses(config, out):
            states = {TARGET: {"state": "same"}} if not config.get("broadOnly") else {}
            return sandbox.Result(0, json.dumps({
                "equivalence": states, "broad": {"exports": 0, "compared": 0, "skipped": 0}}))

        (self.root / "work").mkdir()
        outer = time.monotonic() + 30
        _, calls = self.run_equivalence(responses, deadline=outer)

        self.assertEqual(len(calls), 2)
        self.assertTrue(all(kwargs.get("deadline") == outer for _, kwargs in calls))
        self.assertTrue(all(0 < kwargs.get("timeout") <= 30 for _, kwargs in calls))

    def test_required_and_broad_phases_run_concurrently(self):
        started = {False: threading.Event(), True: threading.Event()}
        both_started = threading.Event()

        def responses(config, out):
            kind = bool(config.get("broadOnly"))
            started[kind].set()
            if all(event.is_set() for event in started.values()):
                both_started.set()
            self.assertTrue(both_started.wait(0.5), "behaviour phases did not overlap")
            states = {TARGET: {"state": "same"}} if not kind else {}
            return sandbox.Result(0, json.dumps({
                "equivalence": states, "broad": {"exports": 0, "compared": 0, "skipped": 0}}))

        (self.root / "work").mkdir()
        (entries, _), calls = self.run_equivalence(responses)

        self.assertEqual(len(calls), 2)
        self.assertTrue(all(event.is_set() for event in started.values()))
        comparison = json.loads((self.root / "work" / "equivalence" / "result.json").read_text())["comparison"]
        self.assertEqual(comparison["required"]["status"], "complete")
        self.assertEqual(comparison["required"]["compared"], 1)
        self.assertEqual(comparison["broad"]["status"], "complete")
        self.assertEqual(comparison["total"], {"compared": 1, "same": 1, "differ": 0})

    def test_an_unfinished_required_comparison_still_fails_closed(self):
        def responses(config, out):
            if not config.get("broadOnly"):
                (out / "checkpoint.json").write_text(json.dumps({
                    "equivalence": {TARGET: {"state": "new"}}, "completed": [TARGET],
                }))
                return sandbox.Result(124, "", timed_out=True)
            return sandbox.Result(0, json.dumps({"equivalence": {}, "broad": {"exports": 0, "compared": 0, "skipped": 0}}))

        (self.root / "work").mkdir()
        (entries, _), _ = self.run_equivalence(responses)

        target = next(entry for entry in entries if entry["function"] == TARGET)
        self.assertFalse(target["compared"])
        self.assertFalse(target.get("skipped", False))
        self.assertTrue(target["infrastructure"])
        self.assertIn("did not finish", target["reason"])
        comparison = json.loads((self.root / "work" / "equivalence" / "result.json").read_text())["comparison"]
        self.assertEqual(comparison["required"], {
            "status": "partial", "compared": 0, "same": 0, "differ": 0,
            "not_compared": 1, "records": 1})
        self.assertEqual(comparison["broad"]["status"], "complete")
        self.assertEqual(comparison["total"], {"compared": 0, "same": 0, "differ": 0})


if __name__ == "__main__":
    unittest.main()
