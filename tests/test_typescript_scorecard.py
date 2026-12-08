import importlib.util
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SPEC = importlib.util.spec_from_file_location("proofci_typescript_scorecard", ROOT / "typescript" / "survey" / "scorecard.py")
scorecard = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(scorecard)


def row(function, translated="yes", compiled="skipped", bridge="skipped", node="skipped", protected="unadopted"):
    result = scorecard.initial_row(function)
    for stage, state in (("translated", translated), ("compiled", compiled),
                         ("bridge_proved", bridge), ("node_compared", node),
                         ("protected_required", protected)):
        result["stages"][stage] = scorecard.cell(state)
    return result


class ScorecardAccountingTest(unittest.TestCase):
    def test_overlapping_successes_count_independently(self):
        rows = [row("a.ts::same", bridge="yes", node="yes"),
                row("b.ts::same", bridge="yes", node="yes")]
        score = scorecard.score_rows(rows)
        self.assertEqual(score["stages"]["bridge_proved"]["yes"], 2)
        self.assertEqual(score["stages"]["node_compared"]["yes"], 2)
        self.assertEqual(score["stages"]["compiled"]["yes"], 0)
        self.assertEqual(score["denominator"], 2)

    def test_skips_and_timeouts_are_not_successes_or_unavailable(self):
        rows = [row("a.ts::skip", bridge="skipped"),
                row("b.ts::timeout", bridge="timeout"),
                row("c.ts::proved", bridge="yes")]
        states = scorecard.score_rows(rows)["stages"]["bridge_proved"]["states"]
        self.assertEqual(states["yes"], 1)
        self.assertEqual(states["skipped"], 1)
        self.assertEqual(states["timeout"], 1)
        self.assertEqual(states["unavailable"], 0)
        self.assertEqual(sum(states.values()), 3)

    def test_unavailable_and_unadopted_stay_explicit(self):
        rows = [row("a.ts::missing", translated="unavailable"),
                row("b.ts::foreign", protected="unadopted")]
        score = scorecard.score_rows(rows)
        self.assertEqual(score["stages"]["translated"]["states"]["unavailable"], 1)
        self.assertEqual(score["stages"]["protected_required"]["states"]["unadopted"], 2)

    def test_refusals_are_grouped_without_losing_the_construct(self):
        first = row("a.ts::x", translated="no")
        second = row("b.ts::y", translated="no")
        reason = "src/a.ts:12:4: `Proxy` is not supported yet\nHow to fix: remove it"
        first["stages"]["translated"]["reason"] = reason
        second["stages"]["translated"]["reason"] = reason.replace("12:4", "99:1")
        score = scorecard.score_rows([first, second])
        self.assertEqual(score["refusal_reasons"], [{"reason": "`_` is not supported yet", "count": 2}])


    def test_existing_lowercase_verified_required_guarantee_protects_function(self):
        rows = [scorecard.initial_row("src/a.ts::same")]
        protection = {"report": {"guarantees": [
            {"function": "src/a.ts::same", "required": True, "status": "verified"}
        ]}, "exit_code": 1, "seconds": 2}
        scorecard.apply_protection(rows, protection, "overlay-fixture")
        self.assertEqual(rows[0]["stages"]["protected_required"]["state"], "yes")

    def test_sample_selection_is_deterministic_and_preserves_denominator(self):
        targets = [f"src/f{i}.ts::f{i}" for i in range(50)]
        one = scorecard.select_sample(targets, 7, "seed")
        two = scorecard.select_sample(targets, 7, "seed")
        self.assertEqual(one, two)
        self.assertEqual(len(one), 7)
        self.assertEqual(len(set(one)), 7)
        self.assertTrue(set(one) <= set(targets))
        rows = [scorecard.initial_row(target) for target in one]
        self.assertEqual(scorecard.score_rows(rows)["denominator"], 7)

    def test_latency_reports_exact_sample_size(self):
        summary = scorecard.latency_summary([5, 1, 9, None, 3])
        self.assertEqual(summary["n"], 4)
        self.assertEqual(summary["median"], 4.0)
        self.assertEqual(summary["max"], 9.0)


class ScorecardCiCostTest(unittest.TestCase):
    def test_default_pr_ci_does_not_run_the_scorecard(self):
        workflow = (ROOT / ".github" / "workflows" / "ci.yml").read_text()
        forbidden = ("scorecard.py run", "scorecard.py freeze", "survey/run.mjs", "survey/blockers.mjs")
        for command in forbidden:
            self.assertNotIn(command, workflow)


if __name__ == "__main__":
    unittest.main()
