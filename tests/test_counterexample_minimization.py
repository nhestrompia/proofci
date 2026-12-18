import json
import subprocess
import tempfile
import types
import unittest
from pathlib import Path
from unittest import mock

import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from proofci import check, next_actions, replay, sandbox, summary, typescript  # noqa: E402


def minimized_evidence():
    return {
        "input": [10],
        "inputText": "[10]",
        "baseOutcome": "returned 10",
        "headOutcome": "returned 11",
        "signature": {"file": "src/a.ts", "name": "f", "params": [{"kind": "number"}],
                      "result": {"kind": "number"}, "exported": True, "async": False},
        "minimization": {
            "minimized": True,
            "shrink_steps": 9,
            "failure_class": "value-mismatch",
            "original_args": [50],
            "original_input_text": "[50]",
        },
    }


class CounterexampleMinimizationTests(unittest.TestCase):
    def extraction(self, root):
        return types.SimpleNamespace(
            checkout=root, files=["src/a.ts"], imports={"src/a.ts": {}},
            effect_list=[], service_list=[], effects={})

    def test_minimized_evidence_stays_replay_payload_compatible(self):
        with tempfile.TemporaryDirectory() as tmp:
            evidence = minimized_evidence()
            made = replay.payload_for("src/a.ts::f", evidence, self.extraction(Path(tmp).resolve()), ".")
            replay.validate(made)
            self.assertNotIn("minimization", made)
            self.assertEqual(replay.decode(replay.encode(made))["input"], [10])

    def test_replay_reproduces_the_minimized_input_verbatim(self):
        tools = Path(__file__).resolve().parent.parent / "typescript" / "node_modules" / "typescript"
        if not tools.exists():
            self.skipTest("the TypeScript support dependencies are not installed")
        body = "export function f(x: number): number {\n" \
            + "  if (x < 0) throw new Error('negative');\n" \
            + "  return x >= 10 ? x + %s : 0;\n}\n"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, head, work = root / "base", root / "head", root / "work"
            for side, offset in ((base, "0"), (head, "1")):
                (side / "src").mkdir(parents=True)
                (side / "src/a.ts").write_text(body % offset)
            made = replay.payload_for("src/a.ts::f", minimized_evidence(), self.extraction(head.resolve()), ".")

            def local_node(argv, **kwargs):
                done = subprocess.run([str(item) for item in argv], cwd=kwargs["cwd"],
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                      timeout=kwargs.get("timeout", 600))
                return sandbox.Result(done.returncode, done.stdout)

            with mock.patch("proofci.sandbox.run", side_effect=local_node):
                result = replay.run(base, head, None, work, made)
            self.assertEqual(result["status"], "reproduced")
            self.assertEqual(result["inputText"], "[10]")
            self.assertEqual(result["baseOutcome"], "returned 10")
            self.assertEqual(result["headOutcome"], "returned 11")
            self.assertTrue(result["outcomeMatchesRecord"])

    def test_report_next_actions_and_summary_carry_minimization_without_breaking_rendering(self):
        outcome = check.Outcome("t", "g", "src/a.ts::f", "g", True, check.UNPROVEN,
                                reason="the proof does not check")
        data = check.Report(outcomes=[outcome], language="typescript").to_json()
        data["behavior"] = [{"function": "src/a.ts::f", "compared": True, "count": 1,
                             "differences": ["src/a.ts::f(10) — base returned 10, pull request returned 11"],
                             "accepted": False}]
        evidence = minimized_evidence()
        token = replay.encode(replay.payload_for("src/a.ts::f", evidence, self.extraction(Path.cwd()), "."))
        data["reproductions"] = [{
            "function": "src/a.ts::f", "payload": token, "input": "[10]",
            "baseOutcome": "returned 10", "headOutcome": "returned 11",
            "minimization": evidence["minimization"],
        }]
        data = next_actions.attach(data)
        action = next(item for item in data["next_actions"] if item["code"] == "behavior-differs")
        self.assertEqual(action["replay"]["minimization"]["failure_class"], "value-mismatch")
        self.assertEqual(action["replay"]["minimization"]["shrink_steps"], 9)
        text = summary.comment(data, "https://example.test/job")
        self.assertIn("### Reproduce a concrete TypeScript difference", text)
        self.assertIn("the runner did not supply a complete trusted replay context", text)


    def minimize_model_case(self, inputs, params, verdict_for, label_for=None, steps=40):
        with tempfile.TemporaryDirectory() as tmp:
            def local_node(argv, **kwargs):
                done = subprocess.run([str(item) for item in argv], cwd=kwargs["cwd"],
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                      timeout=kwargs.get("timeout", 600))
                return sandbox.Result(done.returncode, done.stdout)

            def evaluate(_config, _checkout, _extraction, _node_args, _ws, target, entries, _out, _priority, _timeout):
                verdicts = []
                for entry in entries:
                    value = entry["inputs"][0]
                    differs, failure_class = verdict_for(value)
                    verdicts.append({
                        "kind": "differ" if differs else "agree",
                        "differs": differs,
                        "class": failure_class if differs else "same",
                        "label": label_for(value) if label_for else f"{target} {entry['inputs']}",
                    })
                return verdicts, None

            with mock.patch("proofci.sandbox.run", side_effect=local_node), \
                 mock.patch("proofci.typescript._evaluate_input_case_batch", side_effect=evaluate):
                return typescript._minimize_differential_case(
                    "src/a.ts::f", {"params": params}, f"src/a.ts::f {inputs}",
                    {"inputs": inputs}, "value-mismatch",
                    {"signatures": {"src/a.ts::f": {"params": params}}}, Path(tmp), types.SimpleNamespace(binds=()),
                    [], None, Path(tmp), True, 10,
                    {"maxSteps": steps, "timeoutMs": 5000, "waveSize": 8})

    def test_model_differential_minimizes_integer_without_crossing_failure_class(self):
        def verdict(x):
            if x < 0:
                return True, "throw-vs-return"
            return x >= 10, "value-mismatch" if x >= 10 else "same"

        made = self.minimize_model_case([50], [{"kind": "number"}], verdict,
                                        lambda x: f"src/a.ts::f [{x}]", steps=40)
        self.assertEqual(made["input"], [10])
        self.assertEqual(made["failure_class"], "value-mismatch")
        self.assertTrue(made["minimized"])
        self.assertEqual(made["original_args"], [50])
        self.assertLessEqual(made["shrink_steps"], 40)
        self.assertNotIn("evaluation_error", made)

    def test_model_differential_batches_array_structural_shrinks_to_one_element(self):
        def verdict(xs):
            hits = any(x > 35 for x in xs)
            return hits, "value-mismatch" if hits else "same"

        made = self.minimize_model_case([[10, 20, 30, 42, 50, 60]],
                                        [{"kind": "array", "item": {"kind": "number"}}], verdict,
                                        lambda xs: f"src/a.ts::f [{xs}]", steps=80)
        self.assertEqual(made["input"], [[36]])
        self.assertTrue(made["minimized"])
        self.assertLessEqual(made["shrink_steps"], 80)
        self.assertNotIn("evaluation_error", made)

    def test_model_differential_consumes_an_acceptance_exactly_at_the_step_cap(self):
        def verdict(xs):
            empty = len(xs) == 0
            return empty, "value-mismatch" if empty else "same"

        made = self.minimize_model_case([[7]], [{"kind": "array", "item": {"kind": "number"}}], verdict,
                                        lambda xs: f"src/a.ts::f [{xs}]", steps=1)
        self.assertEqual(made["input"], [[]])
        self.assertTrue(made["minimized"])
        self.assertEqual(made["shrink_steps"], 1)

    def test_model_differential_never_evaluates_past_the_step_cap_within_a_wave(self):
        evaluations = []

        def verdict(xs):
            evaluations.append(list(xs))
            hits = any(x > 35 for x in xs)
            return hits, "value-mismatch" if hits else "same"

        made = self.minimize_model_case([[10, 20, 30, 42, 50, 60]],
                                        [{"kind": "array", "item": {"kind": "number"}}], verdict,
                                        lambda xs: f"src/a.ts::f [{xs}]", steps=1)
        self.assertEqual(len(evaluations), 1)
        self.assertEqual(made["shrink_steps"], 1)
        self.assertIn("budget_exhausted", made)

    def test_classifier_lines_are_additive_to_legacy_replay_parsing(self):
        output = "PROOFCI_DIFF differ 0\nPROOFCI_DIFF_CLASS 0 value-mismatch\nPROOFCI_DIFF agree 1\n"
        events, error = typescript._replay_events(output, 2)
        self.assertIsNone(error)
        self.assertEqual(events, [(0, "differ"), (1, "agree")])
        self.assertEqual(typescript._replay_verdict_classes(output, 2), {0: "value-mismatch"})

    def test_model_disagreement_minimization_is_additive_report_metadata(self):
        report = check.Report(language="typescript")
        report.counterexample_minimization = {"src/a.ts::f": {"minimized": True, "shrink_steps": 3}}
        data = report.to_json()
        self.assertEqual(data["counterexample_minimization"]["src/a.ts::f"]["shrink_steps"], 3)
        self.assertNotIn("counterexample_minimization", check.Report(language="typescript").to_json())

    def test_shrink_configuration_is_bounded_and_reaches_the_node_config(self):
        with mock.patch.dict(typescript.os.environ, {"PROOFCI_SHRINK_STEPS": "999", "PROOFCI_SHRINK_MS": "-3", "PROOFCI_SHRINK_WAVE": "999"}, clear=False):
            self.assertEqual(typescript._shrink_options(), {"maxSteps": 200, "timeoutMs": 0, "waveSize": 64})
        self.assertEqual(typescript._shrink_options({"maxSteps": 3, "timeoutMs": 7, "waveSize": 99}),
                         {"maxSteps": 3, "timeoutMs": 7, "waveSize": 64})

    def test_toolchain_images_package_the_lightweight_shrink_controller(self):
        root = Path(__file__).resolve().parent.parent
        for relative in ("toolchain/Dockerfile", "toolchain/Release.Dockerfile"):
            text = (root / relative).read_text()
            self.assertIn("typescript/shrink-core.mjs", text, relative)
            self.assertIn("typescript/shrink-driver.mjs", text, relative)
        ignored = (root / ".dockerignore").read_text()
        self.assertIn("!typescript/shrink-core.mjs", ignored)
        self.assertIn("!typescript/shrink-driver.mjs", ignored)
        driver = (root / "typescript" / "shrink-driver.mjs").read_text()
        self.assertIn('"./shrink-core.mjs"', driver)
        self.assertNotIn('"./differential.mjs"', driver)


if __name__ == "__main__":
    unittest.main()
