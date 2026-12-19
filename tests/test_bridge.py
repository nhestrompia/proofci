"""Status of a TypeScript function's bridge: classification of Lean's verdict, the
`require_bridge` policy, and how the report words each status. No toolchain needed:
Lean and the sandbox are replaced with canned output."""

import json
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import bridge, check, manifest, summary  # noqa: E402

OK = "'src_ledger_transfer_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
NO_AXIOMS = "'src_ledger_transfer_bridge' does not depend on any axioms\n"
STUCK = "/work/B0.lean:97:2: error: STUCK\ncase hf.refine_2.he\nh : Heap\n"
TWO = ["src_a_f_bridge", "src_a_g_bridge"]


class ClassifyTests(unittest.TestCase):
    def classify(self, status, output, timed_out=False, theorems=("src_ledger_transfer_bridge",)):
        return bridge.classify(status, output, timed_out, list(theorems), 120)

    def test_proved_needs_a_clean_exit_and_standard_axioms(self):
        self.assertEqual(self.classify(0, OK), (bridge.PROVED, ""))
        self.assertEqual(self.classify(0, NO_AXIOMS), (bridge.PROVED, ""))
        # warnings about unused variables are not a problem
        self.assertEqual(self.classify(0, "B0.lean:65:60: warning: Variable name `s` is not explicitly referenced.\n" + OK)[0],
                         bridge.PROVED)

    def test_every_theorem_must_report(self):
        both = "'src_a_f_bridge' does not depend on any axioms\n'src_a_g_bridge' depends on axioms: [propext]\n"
        self.assertEqual(self.classify(0, both, theorems=TWO), (bridge.PROVED, ""))
        status, reason = self.classify(0, "'src_a_f_bridge' does not depend on any axioms\n", theorems=TWO)
        self.assertEqual(status, bridge.TESTED)
        self.assertIn("src_a_g_bridge", reason)

    def test_other_axioms_are_not_proved(self):
        for axiom in ("sorryAx", "Lean.ofReduceBool", "Classical.choice, myAxiom"):
            status, reason = self.classify(0, f"'src_ledger_transfer_bridge' depends on axioms: [propext, {axiom}]\n")
            self.assertEqual(status, bridge.TESTED, axiom)
            self.assertIn(axiom.split(", ")[-1], reason)

    def test_exit_zero_without_the_axiom_report_is_not_proved(self):
        self.assertEqual(self.classify(0, "")[0], bridge.TESTED)
        self.assertEqual(self.classify(0, OK, theorems=())[0], bridge.TESTED)

    def test_an_error_is_tested_even_if_a_report_follows(self):
        # `#print axioms` still prints for a theorem whose proof had an error.
        self.assertEqual(self.classify(1, STUCK + OK)[0], bridge.TESTED)

    def test_a_tactic_giving_up_and_a_wrong_view_look_the_same_and_are_never_proved_or_failed(self):
        stuck = self.classify(1, STUCK)
        shape = self.classify(1, "B0.lean:137:2: error: Tactic `introN` failed: There are no additional binders\n")
        for status, reason in (stuck, shape):
            self.assertEqual(status, bridge.TESTED)
            self.assertIn("did not check", reason)
        self.assertIn("STUCK", stuck[1])

    def test_timeouts_and_memory(self):
        self.assertEqual(self.classify(124, "", timed_out=True), (bridge.TESTED, "the bridge proof did not finish in 120 seconds"))
        self.assertIn("memory", self.classify(137, "")[1])

    def test_stuck_and_timeout_name_the_construct_the_proof_was_working_on(self):
        marked = "PROOFCI_STEP Core.Stmt.whileL Core.Stmt.whileL test (…) s\n" + STUCK
        status, reason = self.classify(1, marked)
        self.assertEqual(status, bridge.TESTED)
        self.assertIn("a `while` loop", reason)
        status, reason = self.classify(124, "PROOFCI_STEP Core.Stmt.forOf Core.Stmt.forOf\n", timed_out=True)
        self.assertEqual(status, bridge.TESTED)
        self.assertIn("did not finish", reason)
        self.assertIn("a `for` loop", reason)

    def test_nothing_is_ever_failed_from_lean_output(self):
        for status in (0, 1, 2, 124, 137):
            for output in ("", STUCK, OK, "error: unsolved goals\n⊢ False\n", "declaration uses 'sorry'"):
                self.assertNotEqual(self.classify(status, output)[0], bridge.FAILED)

    def test_reason_is_short_and_plain(self):
        _, reason = self.classify(1, "\x1b[31m/w/B0.lean:1:0: error: " + "x" * 2000 + "\x1b[0m\n")
        self.assertLess(len(reason), 600)
        self.assertNotIn("\x1b", reason)


class SettingsTests(unittest.TestCase):
    def test_defaults_and_overrides(self):
        with mock.patch.dict("os.environ", {}, clear=False) as env:
            for name in ("PROOFCI_BRIDGE_TIMEOUT", "PROOFCI_BRIDGE_BUDGET", "PROOFCI_BRIDGE_JOBS"):
                env.pop(name, None)
            timeout, budget, jobs = bridge.settings()
            self.assertEqual((timeout, budget), (120, 900))
            self.assertTrue(1 <= jobs <= 4)
            self.assertEqual(bridge.settings(timeout=30, budget=60, jobs=2), (30, 60, 2))
            self.assertEqual(bridge.settings(jobs=99)[2], 4, "never more than four Lean processes")
            env["PROOFCI_BRIDGE_TIMEOUT"] = "45"
            self.assertEqual(bridge.settings()[0], 45)
            env["PROOFCI_BRIDGE_TIMEOUT"] = "soon"
            self.assertEqual(bridge.settings()[0], 120)


def fake_extraction(effects=None, assumed=None):
    return SimpleNamespace(effects=effects or {}, assumed=assumed or {}, assumptions={}, effect_entries=[],
                           lean_file=Path("/x/Y.lean"), checkout=Path("/c"), policy=Path("/p"), root=Path("/c"), binds=[])


class RunTests(unittest.TestCase):
    """`bridge.run` with the generator and Lean replaced."""

    def run_with(self, functions, extraction=None, files=None, verdicts=None, **limits):
        files = files if files is not None else {f: f"B{i}.lean" for i, f in enumerate(functions)}
        verdicts = verdicts or {}
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(bridge, "available", return_value=True), \
                mock.patch.object(bridge, "generate", return_value=(files, {f: "no encoding" for f in functions if f not in files})), \
                mock.patch.object(bridge, "check_one", side_effect=lambda path, timeout, **kwargs: verdicts.get(path.name, (bridge.PROVED, "", 0.5))):
            return bridge.run(extraction or fake_extraction(), Path(tmp), functions, **limits)

    def test_each_function_gets_a_status(self):
        got = self.run_with(["a.ts::f", "a.ts::g", "a.ts::h"], verdicts={"B1.lean": (bridge.TESTED, "did not check", 1.0)},
                            files={"a.ts::f": "B0.lean", "a.ts::g": "B1.lean"})
        self.assertEqual({k: v.status for k, v in got.items()},
                         {"a.ts::f": bridge.PROVED, "a.ts::g": bridge.TESTED, "a.ts::h": bridge.TESTED})
        self.assertEqual(got["a.ts::h"].reason, "no encoding")

    def test_async_goes_to_the_generator(self):
        got = self.run_with(["a.ts::f"], extraction=fake_extraction(effects={"a.ts::f": ["getLink"]}))
        self.assertEqual(got["a.ts::f"].status, bridge.PROVED)

    def test_an_effect_the_generator_cannot_encode_stays_tested(self):
        got = self.run_with(["a.ts::f"], extraction=fake_extraction(effects={"a.ts::f": ["unsupported"]}),
                            files={})
        self.assertEqual(got["a.ts::f"].status, bridge.TESTED)
        self.assertEqual(got["a.ts::f"].reason, "no encoding")

    def test_assumed_call_has_no_bridge(self):
        got = self.run_with(["a.ts::f"], extraction=fake_extraction(assumed={"a.ts::f": ["slug::slug"]}))
        self.assertEqual(got["a.ts::f"].status, bridge.TESTED)
        self.assertIn("slug::slug", got["a.ts::f"].reason)

    def test_a_crash_while_checking_is_tested_not_proved(self):
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(bridge, "available", return_value=True), \
                mock.patch.object(bridge, "generate", return_value=({"a.ts::f": "B0.lean"}, {})), \
                mock.patch.object(bridge, "check_one", side_effect=OSError("disk full")):
            got = bridge.run(fake_extraction(), Path(tmp), ["a.ts::f"])
        self.assertEqual(got["a.ts::f"].status, bridge.TESTED)
        self.assertIn("disk full", got["a.ts::f"].reason)

    def test_missing_toolchain_is_tested_not_proved(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(bridge, "available", return_value=False):
            got = bridge.run(fake_extraction(), Path(tmp), ["a.ts::f"])
        self.assertEqual(got["a.ts::f"].status, bridge.TESTED)
        self.assertIn("not installed", got["a.ts::f"].reason)

    def test_the_total_budget_is_enforced(self):
        # With no time left, nothing is started and nothing is claimed.
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(bridge, "available", return_value=True), \
                mock.patch.object(bridge, "generate", return_value=({"a.ts::f": "B0.lean"}, {})), \
                mock.patch.object(bridge, "check_one") as check_one, \
                mock.patch.object(bridge.time, "monotonic", side_effect=[0] + [1000] * 20):
            got = bridge.run(fake_extraction(), Path(tmp), ["a.ts::f"], budget=5)
        check_one.assert_not_called()
        self.assertEqual(got["a.ts::f"].status, bridge.TESTED)
        self.assertIn("budget", got["a.ts::f"].reason)

    def test_the_per_function_limit_reaches_lean(self):
        seen = []
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(bridge, "available", return_value=True), \
                mock.patch.object(bridge, "generate", return_value=({"a.ts::f": "B0.lean"}, {})), \
                mock.patch.object(bridge, "check_one", side_effect=lambda p, t, **kwargs: seen.append((t, kwargs.get("deadline"))) or (bridge.PROVED, "", 0.1)):
            bridge.run(fake_extraction(), Path(tmp), ["a.ts::f"], timeout=17, budget=500)
        self.assertEqual([item[0] for item in seen], [17])
        self.assertIsNotNone(seen[0][1])


class CheckOneAdmissionTests(unittest.TestCase):
    def test_bridge_proofs_use_regular_cpu_admission(self):
        result = SimpleNamespace(status=0, output=NO_AXIOMS, timed_out=False, queued=False, deadline_exceeded=False)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "B0.lean"
            path.write_text("theorem src_ledger_transfer_bridge := by proofci\n#print axioms src_ledger_transfer_bridge\n")
            with mock.patch.object(bridge.sandbox, "run", return_value=result) as run:
                status, _, _ = bridge.check_one(path, 120)
        self.assertEqual(status, bridge.PROVED)
        self.assertNotIn("priority", run.call_args.kwargs)
        self.assertEqual(run.call_args.kwargs["timeout"], 120)


class EffectGeneratorRoutingTests(unittest.TestCase):
    def test_effect_targets_are_sent_to_the_abridge_generator(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            view = root / "View.lean"
            view.write_text("def view := 1\n")
            extraction = fake_extraction(effects={"src/effect.ts::f": ["anEffect"]})
            extraction.lean_file = view
            extraction.checkout = root
            extraction.root = root
            extraction.policy = root
            extraction.effect_entries = [{"id": "anEffect"}]
            seen = {}

            def invoke(argv, **kwargs):
                seen["argv"] = argv
                config = json.loads(Path(argv[-1]).read_text())
                seen["config"] = config
                return SimpleNamespace(status=0, output=json.dumps({"results": {
                    "src/effect.ts::f": {"file": "B0.lean"}}}), timed_out=False, queued=False)

            out = root / "out"
            out.mkdir()
            with mock.patch.object(bridge.sandbox, "run", side_effect=invoke):
                files, reasons = bridge.generate(extraction, ["src/effect.ts::f"], out)
            self.assertEqual(files, {"src/effect.ts::f": "B0.lean"})
            self.assertEqual(reasons, {})
            self.assertEqual(Path(seen["argv"][1]).name, "action_bridge.mjs")
            self.assertEqual(seen["config"]["async"], ["src/effect.ts::f"])


MANIFEST = b"""
version: 1
language: typescript
targets:
  - id: fees
    function: src/fees.ts::calculateFee
    guarantees:
      - id: capped
        theorem: fee_capped
  - id: totals
    function: src/fees.ts::sum
    guarantees:
      - id: exact
        theorem: sum_exact
"""


class PolicyTests(unittest.TestCase):
    def test_default_is_off(self):
        m = manifest.parse(MANIFEST)
        self.assertIs(m.require_bridge, False)
        self.assertFalse(m.bridge_required("src/fees.ts::sum"))

    def test_all_or_some_functions(self):
        everything = manifest.parse(MANIFEST + b"require_bridge: true\n")
        self.assertTrue(everything.bridge_required("src/fees.ts::sum"))
        some = manifest.parse(MANIFEST + b"require_bridge:\n  - src/fees.ts::sum\n")
        self.assertTrue(some.bridge_required("src/fees.ts::sum"))
        self.assertFalse(some.bridge_required("src/fees.ts::calculateFee"))

    def test_rejects_nonsense(self):
        for text in (b"require_bridge: sometimes\n", b"require_bridge: []\n", b"require_bridge: [3]\n",
                     b"require_bridge: [src/fees.ts::nothere]\n"):
            with self.assertRaises(manifest.ManifestError, msg=text):
                manifest.parse(MANIFEST + text)
        with self.assertRaises(manifest.ManifestError):
            manifest.parse(b"version: 1\nrequire_bridge: true\ntargets:\n  - id: a\n    function: m::f\n"
                           b"    guarantees:\n      - id: b\n        theorem: t\n")

    def test_changing_it_is_a_policy_change(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "proofci").mkdir()
            (root / "proofci" / "Contract.lean").write_text("")
            base = manifest.parse(MANIFEST + b"require_bridge: true\n")
            for text, expected in ((MANIFEST, True), (MANIFEST + b"require_bridge: [src/fees.ts::sum]\n", True),
                                   (MANIFEST + b"require_bridge: true\n", False)):
                changes = check.policy_changes(root, base, root, manifest.parse(text))
                self.assertEqual(any("require_bridge" in c for c in changes), expected, text)


def outcome(function, theorem):
    return check.Outcome("t", theorem, function, theorem, True, check.ERROR)


class BlockingTests(unittest.TestCase):
    """What `check._bridge` does with the statuses."""

    def blocked(self, statuses, required):
        report = check.Report(outcomes=[outcome("a.ts::f", "tf"), outcome("a.ts::g", "tg")])
        active = SimpleNamespace(bridge_required=lambda f: required is True or f in (required or ()))
        results = {f: bridge.FunctionStatus(f, s, r) for f, (s, r) in statuses.items()}
        with mock.patch.object(bridge, "run", return_value=results):
            check._bridge(report, fake_extraction(), active, Path("/w"), list(statuses), None, None)
        return report

    def test_tested_passes_by_default_and_says_so(self):
        report = self.blocked({"a.ts::f": (bridge.PROVED, ""), "a.ts::g": (bridge.TESTED, "no bridge for async code yet")}, False)
        self.assertEqual([o.status for o in report.outcomes], [check.ERROR, check.ERROR], "left for the proofs to judge")
        self.assertEqual([o.bridge for o in report.outcomes], [bridge.PROVED, bridge.TESTED])
        self.assertEqual(report.functions[1].guarantees, ["t/tg"])

    def test_require_bridge_blocks_tested(self):
        report = self.blocked({"a.ts::f": (bridge.PROVED, ""), "a.ts::g": (bridge.TESTED, "no bridge for async code yet")}, True)
        self.assertEqual([o.status for o in report.outcomes], [check.ERROR, check.UNSUPPORTED])
        self.assertIn("require_bridge", report.outcomes[1].reason)
        self.assertIn("no bridge for async code yet", report.outcomes[1].reason)

    def test_require_bridge_reason_never_calls_an_uncompared_function_tested(self):
        report = check.Report(outcomes=[outcome("a.ts::g", "tg")])
        active = SimpleNamespace(bridge_required=lambda f: True)
        results = {"a.ts::g": bridge.FunctionStatus("a.ts::g", bridge.TESTED, "no code to bridge")}
        detail = {"cases": {"a.ts::g": {"agree": 0, "differ": 0, "failed": 0, "skipped": 0}},
                  "skipped": {"a.ts::g": "it relies on an assumed outside call"}}
        with mock.patch.object(bridge, "run", return_value=results):
            check._bridge(report, fake_extraction(), active, Path("/w"), ["a.ts::g"], None, None, detail)
        self.assertEqual(report.outcomes[0].status, check.UNSUPPORTED)
        self.assertIn("was not compared with Node: it relies on an assumed outside call", report.outcomes[0].reason)
        self.assertNotIn("tested against Node", report.outcomes[0].reason)

    def test_require_bridge_for_listed_functions_only(self):
        report = self.blocked({"a.ts::f": (bridge.TESTED, "x"), "a.ts::g": (bridge.TESTED, "x")}, ["a.ts::f"])
        self.assertEqual([o.status for o in report.outcomes], [check.UNSUPPORTED, check.ERROR])

    def test_a_failed_function_blocks_whatever_the_policy(self):
        report = self.blocked({"a.ts::f": (bridge.FAILED, "disagrees with Node"), "a.ts::g": (bridge.PROVED, "")}, False)
        self.assertEqual([o.status for o in report.outcomes], [check.UNSUPPORTED, check.ERROR])

    def test_report_json_counts(self):
        report = self.blocked({"a.ts::f": (bridge.PROVED, ""), "a.ts::g": (bridge.TESTED, "x")}, False)
        data = report.to_json()
        self.assertEqual(data["bridge_summary"], {"proved": 1, "tested": 1, "failed": 0})
        self.assertEqual([f["function"] for f in data["functions"]], ["a.ts::f", "a.ts::g"])
        self.assertEqual(data["guarantees"][1]["bridge"], "tested")


class SummaryTests(unittest.TestCase):
    def render(self, functions):
        report = check.Report(outcomes=[outcome("a.ts::f", "tf")], language="typescript")
        report.functions = [bridge.FunctionStatus(f, s, r, 1.5) for f, s, r in functions]
        check._attach(report)
        return summary.markdown(report.to_json())

    def test_every_function_is_listed_with_status_reason_and_counts(self):
        text = self.render([("a.ts::f", bridge.PROVED, ""), ("a.ts::g", bridge.TESTED, "no bridge for async code yet"),
                            ("a.ts::h", bridge.FAILED, "disagrees with Node | really")])
        self.assertIn("1 proved, 1 tested but not proved, 1 failed, of 3 functions", text)
        self.assertIn("`a.ts::g` | tested, not proved | no bridge for async code yet", text)
        self.assertIn("`a.ts::f` | proved", text)
        self.assertIn("tested on generated inputs but not proved", text)
        self.assertIn("disagrees with Node \\| really", text, "a pipe must not break the table")

    def uncompared(self, require_bridge=False):
        """`a.ts::f` relies on an assumed outside call: Node never ran on it."""
        report = check.Report(outcomes=[outcome("a.ts::f", "tf")], language="typescript")
        extraction = SimpleNamespace(assumed={"a.ts::f": ["slug::slug"]}, assumptions={"slug::slug": "(t: string): string"},
                                     effects={}, effect_text={}, service_list=[])
        status = bridge.FunctionStatus("a.ts::f", bridge.TESTED, "it relies on the assumed outside call `slug::slug`")
        detail = {"cases": {"a.ts::f": {"agree": 0, "differ": 0, "failed": 0, "skipped": 0}},
                  "skipped": {"a.ts::f": "it relies on an assumed outside call"}}
        check._node_evidence([status], detail, extraction)
        report.functions = [status]
        check._attach(report)
        report.outcomes[0].status = check.VERIFIED
        return report.to_json()

    def test_a_function_with_zero_node_comparisons_is_never_called_tested(self):
        data = self.uncompared()
        entry = data["functions"][0]
        self.assertEqual(entry["node_cases"], 0)
        self.assertEqual(entry["not_compared"], "it relies on an assumed outside call")
        self.assertEqual(entry["assumptions"], ["assumed outside call `slug::slug`: (t: string): string"])
        self.assertEqual((data["guarantees"][0]["node_cases"], data["guarantees"][0]["not_compared"]),
                         (0, "it relies on an assumed outside call"))
        text = summary.markdown(data).replace("\\", "")
        self.assertIn("0 proved, 0 tested but not proved, 1 neither proved nor compared with Node, 0 failed, "
                      "of 1 function.", text)
        self.assertIn("`a.ts::f` | not proved; not compared with Node: it relies on an assumed outside call |", text)
        self.assertIn("| 0 — not compared |", text)
        self.assertIn("— **verified**, of the Lean view only — not compared with Node: it relies on an assumed "
                      "outside call:", text)
        self.assertIn("a Lean view neither proved to match JavaScript nor compared with Node", text)
        self.assertIn("`a.ts::f` relies on: assumed outside call `slug::slug`: (t: string): string", text)
        self.assertIn("**Not compared with Node**", text)
        self.assertNotIn("tested against Node", text)
        self.assertNotIn("**Tested, not proved**", text)
        self.assertNotIn("| tested, not proved |", text)

    def test_a_tested_function_shows_its_comparison_count(self):
        report = check.Report(outcomes=[outcome("a.ts::f", "tf")], language="typescript")
        status = bridge.FunctionStatus("a.ts::f", bridge.TESTED, "no bridge for async code yet",
                                       node={"agree": 42, "differ": 0, "failed": 3, "skipped": 0})
        report.functions = [status]
        check._attach(report)
        text = summary.markdown(report.to_json()).replace("\\", "")
        self.assertIn("`a.ts::f` | tested, not proved | no bridge for async code yet | 42 |", text)
        self.assertIn("a Lean view tested against Node on 42 agreeing cases but not proved", text)
        self.assertNotIn("not compared with Node:", text)

    def test_node_evidence_reasons_and_assumptions(self):
        extraction = SimpleNamespace(assumed={}, assumptions={}, effects={"a.ts::g": ["getLink", "Store"]},
                                     effect_text={"getLink": "read src/db.ts::getLink(id: string): Promise<L>"},
                                     service_list=[{"id": "Store"}])
        left = bridge.FunctionStatus("a.ts::f", bridge.TESTED, "x")
        compared = bridge.FunctionStatus("a.ts::g", bridge.TESTED, "x")
        uncounted = bridge.FunctionStatus("a.ts::h", bridge.PROVED, "")
        check._node_evidence([left, compared, uncounted], {
            "cases": {"a.ts::f": {"agree": 0, "differ": 0, "failed": 25, "skipped": 0},
                      "a.ts::g": {"agree": 7, "differ": 0, "failed": 0, "skipped": 0}},
            "skipped": {"a.ts::g": "3 of 10 cases produced an unmodelled Node outcome"}}, extraction)
        self.assertIn("none of its 25 generated inputs", left.not_compared)
        self.assertEqual((compared.node_cases, compared.not_compared), (7, ""), "a partial skip still compared")
        self.assertEqual(compared.assumptions, ["declared effect `getLink`: read src/db.ts::getLink(id: string): Promise<L>",
                                                "declared service `Store`"])
        self.assertEqual((uncounted.node_cases, uncounted.not_compared), (0, "no input was generated for it"),
                         "a function the comparison never saw counts 0, not unknown")

    def test_all_proved_has_no_caveat(self):
        text = self.render([("a.ts::f", bridge.PROVED, "")])
        self.assertIn("1 proved, 0 tested but not proved, 0 failed, of 1 function.", text)
        self.assertNotIn("**Tested, not proved**", text)

    def test_rust_reports_have_no_function_section(self):
        report = check.Report(outcomes=[outcome("m::f", "t")])
        self.assertNotIn("Does the Lean view", summary.markdown(report.to_json()))


if __name__ == "__main__":
    unittest.main()
