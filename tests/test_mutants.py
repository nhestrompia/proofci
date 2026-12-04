"""Committed mutants: discovery, the base/head ratchet, and each outcome of
the per-mutant pipeline with the translator, Node and Lean stubbed out."""

import tempfile
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from proofci import check, extract, mutants, summary

TAKE = "src/text.ts::take"
SOURCE = "export function take(s: string, n: number): string {\n  return s.slice(0, n);\n}\n"
BUGGY = SOURCE.replace("slice(0, n)", "slice(0, n + 1)")


def write(root, rel, text):
    path = Path(root) / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


def done(status=0, output="", timed_out=False):
    return SimpleNamespace(status=status, output=output, timed_out=timed_out)


class Pipeline(unittest.TestCase):
    """`mutants.run` with every external step stubbed: each test chooses what
    the translator, Node and the proof build answer."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp())
        for side in ("base", "head"):
            write(self.tmp / side, "src/text.ts", SOURCE)
        self.lean_root = self.tmp / "lean"
        self.lean_root.mkdir()
        view = self.tmp / "view.lean"
        view.write_text("-- mutant view")
        self.extraction = SimpleNamespace(failures={}, lean_file=view)
        self.head = SimpleNamespace(checkout=self.tmp / "head", binds=[])
        self.splice = {"ok": True, "source": BUGGY, "line": 2, "text": "return s.slice(0, n + 1);"}
        self.node = []          # equivalence entries
        self.lake = {"Contract": done(), "Proofs": done(1, "error: take_length")}
        self.failed = {"take_length"}
        patches = [
            mock.patch.object(mutants, "_splice", side_effect=lambda *a, **k: (self.splice, None)),
            mock.patch.object(mutants.typescript, "stage",
                              side_effect=lambda src, dest, exclude=None: self._stage(dest)),
            mock.patch.object(mutants.typescript, "extract", side_effect=self._extract),
            mock.patch.object(mutants.typescript, "equivalence", side_effect=lambda *a, **k: (self.node, [])),
            mock.patch.object(mutants.lean, "clone",
                              side_effect=lambda ws, dest, proofs_from=None: SimpleNamespace(
                                  root=self.lean_root, crate_module="TsText")),
            mock.patch.object(mutants.lean, "_lake", side_effect=lambda ws, args, timeout=0, **kwargs: self.lake[args[1]]),
            mock.patch.object(mutants.mutation, "_failed_declarations", side_effect=lambda *a: self.failed),
            mock.patch.object(mutants.lean, "comparator", side_effect=lambda *a, **k: self.verdict),
            mock.patch.object(mutants.lean, "build_proofs", side_effect=lambda ws, **kwargs: self.removed),
        ]
        self.verdict = mutants.lean.Verdict(True, "", "")
        self.removed = {}
        for p in patches:
            p.start()
            self.addCleanup(p.stop)

    def _stage(self, dest):
        write(dest, "src/text.ts", SOURCE)
        return dest

    def _extract(self, *args, **kwargs):
        if isinstance(self.extraction, Exception):
            raise self.extraction
        return self.extraction

    def ctx(self, **overrides):
        fields = dict(head_checkout=self.tmp / "head", base_checkout=self.tmp / "base", package_rel=".",
                      base_package_rel=".", work=Path(tempfile.mkdtemp(dir=self.tmp)), ws=object(), extraction=self.head,
                      functions=[TAKE], verified={TAKE: ["take_length"]}, policy_checkout=self.tmp / "base")
        return mutants.Context(**{**fields, **overrides})

    def run_one(self, origin="head", deadline=None, **ctx):
        m = mutants.Mutant(f"{TAKE}/off-by-one", TAKE, "off-by-one",
                           "proofci/mutants/src/text.ts/take/off-by-one.ts", BUGGY, origin=origin)
        self.node = self.node or [{"function": TAKE, "compared": True, "count": 3, "differences": []}]
        return mutants.run([m], self.ctx(**ctx), deadline or time.monotonic() + 600)[0]

    def test_killed(self):
        entry = self.run_one()
        self.assertEqual(entry["outcome"], mutants.KILLED)
        self.assertEqual(entry["killed_by"], ["take_length"])
        self.assertEqual(entry["ts"], "src/text.ts:2")
        self.assertFalse(entry["blocking"])
        self.assertEqual((self.lean_root / "TsText.lean").read_text(), "-- mutant view")

    def test_survived(self):
        self.lake["Proofs"] = done(0)
        entry = self.run_one()
        self.assertEqual(entry["outcome"], mutants.SURVIVED)
        self.assertFalse(entry["blocking"])  # a new mutant only adds evidence
        self.assertTrue(self.run_one(origin="base")["blocking"])
        # A failing lemma that is no guarantee of `take` (a canary) is no kill.
        self.lake["Proofs"], self.failed = done(1, "error: canary"), {"take_canary"}
        self.assertEqual(self.run_one()["outcome"], mutants.SURVIVED)
        self.assertEqual(mutants.plain(entry),
                         "were the committed mutant `off-by-one` — `return s.slice(0, n + 1);` "
                         "on src/text.ts line 2")

    def test_equivalent(self):
        self.node = [{"function": "src/text.ts::other", "compared": True}]
        entry = self.run_one()
        self.assertEqual(entry["outcome"], mutants.EQUIVALENT)
        self.assertNotIn("killed_by", entry)
        self.assertFalse(entry["blocking"])
        self.assertTrue(self.run_one(origin="base")["blocking"])

    def test_invalid_reasons(self):
        self.splice = {"ok": False, "reason": "the mutant changes code outside `take`; only that function may differ"}
        entry = self.run_one()
        self.assertEqual((entry["outcome"], entry["code"]), (mutants.INVALID, "mutant-invalid"))
        self.assertIn("outside `take`", entry["reason"])
        self.splice = {"ok": True, "source": BUGGY, "line": 2, "text": "x"}
        self.extraction = extract.Unsupported("src/text.ts:2: `any` is not supported yet")
        self.assertIn("translator refused", self.run_one()["reason"])
        self.extraction = SimpleNamespace(failures={TAKE: "src/text.ts:2: unsupported"}, lean_file=None)
        self.assertEqual(self.run_one()["outcome"], mutants.INVALID)
        self.extraction = SimpleNamespace(failures={}, lean_file=self.tmp / "view.lean")
        self.lake["Contract"] = done(1, "error: type mismatch")
        entry = self.run_one()
        self.assertEqual(entry["outcome"], mutants.INVALID)
        self.assertIn("contract does not elaborate", entry["reason"])
        unknown = mutants.Mutant("src/x.ts::f/a", "src/x.ts::f", "a", "p", "text")
        self.assertEqual(mutants.run([unknown], self.ctx(), time.monotonic() + 9)[0]["outcome"], mutants.INVALID)

    def test_budget_skip(self):
        entry = self.run_one(deadline=time.monotonic() - 1)
        self.assertEqual(entry["outcome"], mutants.SKIPPED)
        self.assertIn("PROOFCI_MUTATION_BUDGET", entry["reason"])
        self.assertFalse(entry["blocking"])
        # A protected base mutant left untried is unchecked: it blocks.
        base = self.run_one(origin="base", deadline=time.monotonic() - 1)
        self.assertEqual(base["outcome"], mutants.SKIPPED)
        self.assertTrue(base["budget"] and base["blocking"])
        # Skipping for want of a verified guarantee stays non-blocking: the
        # downgrade check covers that.
        unverified = self.run_one(origin="base", verified={})
        self.assertEqual(unverified["outcome"], mutants.SKIPPED)
        self.assertFalse(unverified["blocking"])

    def test_crash_is_infrastructure(self):
        with mock.patch.object(mutants, "_splice", side_effect=OSError("disk full")):
            entry = self.run_one(origin="head")
        self.assertEqual(entry["outcome"], mutants.ERROR)
        self.assertTrue(entry["infrastructure"] and entry["blocking"])
        self.lake["Proofs"] = done(1, "timeout", timed_out=True)
        self.assertEqual(self.run_one()["outcome"], mutants.ERROR)
        self.lake["Proofs"], self.failed = done(1, "lake: sandbox error"), set()
        self.assertEqual(self.run_one()["outcome"], mutants.ERROR)
        self.node = [{"function": TAKE, "compared": False,
                      "reason": "the behaviour comparison could not run: node exited 1"}]
        self.assertEqual(self.run_one()["outcome"], mutants.ERROR)
        self.extraction = extract.InfrastructureFailure(
            "the TypeScript translator did not start: no CPU lane became available; the command was not started")
        entry = self.run_one()
        self.assertEqual(entry["outcome"], mutants.ERROR)
        self.assertTrue(entry["infrastructure"])
        self.assertIn("did not start", entry["reason"])


class Ratchet(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp())
        for side in ("base", "head"):
            write(self.tmp / side, "proofci/mutants/src/text.ts/take/off-by-one.ts", BUGGY)
            write(self.tmp / side, "proofci/mutants/src/text.ts/take/empty.ts", SOURCE)

    def sides(self):
        return (mutants.discover(self.tmp / "base", "proofci"), mutants.discover(self.tmp / "head", "proofci"))

    def test_discover(self):
        found = mutants.discover(self.tmp / "head", "proofci")
        self.assertEqual(sorted(found), [f"{TAKE}/empty", f"{TAKE}/off-by-one"])
        self.assertEqual(found[f"{TAKE}/off-by-one"].function, TAKE)
        write(self.tmp / "head", "proofci/mutants/stray.ts", "x")
        self.assertIn("not a mutant", mutants.discover(self.tmp / "head", "proofci")["proofci/mutants/stray.ts"].problem)
        self.assertEqual(mutants.discover(self.tmp / "none", "proofci"), {})

    def test_unchanged_and_added_are_not_policy_changes(self):
        write(self.tmp / "head", "proofci/mutants/src/text.ts/take/new.ts", BUGGY + "\n")
        base, head = self.sides()
        self.assertEqual(mutants.policy_changes(base, head), [])
        chosen = mutants.active(base, head)
        self.assertEqual([(m.name, m.origin) for m in chosen],
                         [("empty", "base"), ("off-by-one", "base"), ("new", "head")])

    def test_deleted_base_mutant(self):
        (self.tmp / "head/proofci/mutants/src/text.ts/take/off-by-one.ts").unlink()
        base, head = self.sides()
        self.assertEqual(mutants.policy_changes(base, head), [f"committed mutant `{TAKE}/off-by-one` was removed"])
        # Under the protected policy the removed mutant still runs, as the base has it.
        self.assertIn(f"{TAKE}/off-by-one", [m.key for m in mutants.active(base, head)])
        self.assertNotIn(f"{TAKE}/off-by-one", [m.key for m in mutants.active(base, head, "head")])

    def test_edited_base_mutant(self):
        write(self.tmp / "head", "proofci/mutants/src/text.ts/take/off-by-one.ts", SOURCE)
        base, head = self.sides()
        self.assertEqual(mutants.policy_changes(base, head), [f"committed mutant `{TAKE}/off-by-one` changed"])
        protected = {m.key: m for m in mutants.active(base, head)}
        self.assertEqual(protected[f"{TAKE}/off-by-one"].text, BUGGY)
        approved = {m.key: m for m in mutants.active(base, head, "head")}
        self.assertEqual(approved[f"{TAKE}/off-by-one"].origin, "head")
        self.assertEqual(approved[f"{TAKE}/empty"].origin, "base")


class ReportShape(unittest.TestCase):
    def report(self, entries, escapes=(), strength=False):
        r = check.Report(policy_source="base")
        r.language = "typescript"
        r.outcomes = [check.Outcome("take", "length", TAKE, "take_length", True, check.VERIFIED)]
        r.mutants, r.escapes, r.strength_required = list(entries), list(escapes), strength
        return r

    def entry(self, outcome, origin="head"):
        m = mutants.Mutant(f"{TAKE}/a", TAKE, "a", "proofci/mutants/src/text.ts/take/a.ts", "", origin=origin)
        return mutants._entry(m, outcome, "why", ts="src/text.ts:2", src="return s;")

    def test_counts_and_blocking(self):
        r = self.report([self.entry(mutants.KILLED), self.entry(mutants.EQUIVALENT)])
        data = r.to_json()
        self.assertTrue(data["passed"])
        self.assertEqual(data["mutant_counts"]["killed"], 1)
        self.assertEqual(data["mutant_counts"]["equivalent"], 1)
        self.assertFalse(self.report([self.entry(mutants.ERROR)]).passed)
        self.assertFalse(self.report([self.entry(mutants.SURVIVED, "base")]).passed)
        m = mutants.Mutant(f"{TAKE}/a", TAKE, "a", "proofci/mutants/src/text.ts/take/a.ts", "", origin="base")
        untried = self.report([mutants._entry(m, mutants.SKIPPED, "budget", budget=True)])
        self.assertFalse(untried.passed)
        self.assertIn("raise `PROOFCI_MUTATION_BUDGET`", summary.markdown(untried.to_json()))

    def test_summary_is_source_like(self):
        text = summary.markdown(self.report([self.entry(mutants.KILLED), self.entry(mutants.INVALID),
                                             self.entry(mutants.EQUIVALENT)]).to_json())
        self.assertIn("Committed mutants", text)
        self.assertIn("src/text.ts:2", text)
        self.assertIn("equivalent, ignored", text)
        self.assertIn("mutant-invalid", text)
        self.assertNotIn(".lean", text)


if __name__ == "__main__":
    unittest.main()
