"""`proofci init` scaffolds a TypeScript adoption and fails closed."""

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import cli  # noqa: E402
from proofci import manifest as manifest_mod  # noqa: E402

PACKAGE_JSON = '{ "name": "acme-app", "private": true, "type": "module" }\n'

CALLER = """\
import { fee } from "./pricing";

export function total(amount: number): number {
  return fee(amount) + 10;
}
"""

HELPER = """\
export function fee(amount: number): number {
  return Math.min(amount, 500);
}
"""

DEAD = """\
export function orphan(x: number): number {
  return x * 2;
}
"""

EFFECTFUL = """\
export function describe(amount: number): string {
  return "fee:" + amount;
}
"""


def probe_outcome(*functions):
    return {"module": "AcmeApp",
            "functions": [{"function": f, "translated": t, **({"reason": r} if r else {})}
                          for f, t, *r in functions],
            "summary": {}}


def package(root, files):
    (root / "package.json").write_text(PACKAGE_JSON)
    for name, text in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


class Init(unittest.TestCase):
    def run_init(self, repo, *extra):
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            status = cli.main(["init", "--repo", str(repo), *extra])
        return status, out.getvalue(), err.getvalue()

    def init(self, outcome, *extra, files=None):
        files = files or {"src/checkout.ts": CALLER, "src/pricing.ts": HELPER}
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo, files)
        with mock.patch("proofci.init.typescript.probe", return_value=probe_outcome(*outcome)):
            status, out, err = self.run_init(repo, *extra)
        return status, out, err, repo

    def test_scaffolds_manifest_contract_proofs_and_workflow(self):
        status, out, err, repo = self.init([("src/pricing.ts::fee", True)])
        self.assertEqual(status, 0, err)
        parsed = manifest_mod.parse((repo / "proofci.yaml").read_bytes())
        self.assertEqual(parsed.language, "typescript")
        self.assertEqual([t.function for t in parsed.targets], ["src/pricing.ts::fee"])
        self.assertEqual(parsed.targets[0].guarantees[0].theorem, "fee_spec")
        contract = (repo / "proofci" / "Contract.lean").read_text()
        self.assertIn("import AcmeApp", contract)
        self.assertIn("/-- TODO", contract)
        self.assertIn("theorem fee_spec : False := by sorry", contract)
        self.assertIn("import AcmeApp", (repo / "proofci" / "Proofs.lean").read_text())
        workflow = (repo / ".github" / "workflows" / "proofci.yml").read_text()
        self.assertIn("pull_request_target", workflow)
        self.assertIn("proofci.yaml", err)

    def test_default_picks_translated_called_decision_functions_first(self):
        status, out, err, repo = self.init(
            [("src/orphan.ts::orphan", True),
             ("src/pricing.ts::fee", True),
             ("src/checkout.ts::describe", True)],
            files={"src/checkout.ts": CALLER + "\n" + EFFECTFUL,
                   "src/pricing.ts": HELPER,
                   "src/orphan.ts": DEAD})
        self.assertEqual(status, 0, err)
        parsed = manifest_mod.parse((repo / "proofci.yaml").read_bytes())
        chosen = [t.function for t in parsed.targets]
        self.assertNotIn("src/orphan.ts::orphan", chosen)  # nothing calls it
        self.assertIn("src/pricing.ts::fee", chosen)       # called, returns number

    def test_limit_bounds_the_default_pick(self):
        status, out, err, repo = self.init(
            [("src/pricing.ts::fee", True), ("src/checkout.ts::total", True)],
            "--limit", "1")
        self.assertEqual(status, 0, err)
        parsed = manifest_mod.parse((repo / "proofci.yaml").read_bytes())
        self.assertEqual(len(parsed.targets), 1)

    def test_targets_names_functions(self):
        status, out, err, repo = self.init(
            [("src/pricing.ts::fee", True), ("src/checkout.ts::total", True)],
            "--targets", "src/checkout.ts::total")
        self.assertEqual(status, 0, err)
        parsed = manifest_mod.parse((repo / "proofci.yaml").read_bytes())
        self.assertEqual([t.function for t in parsed.targets], ["src/checkout.ts::total"])

    def test_a_refused_target_is_an_error(self):
        status, out, err, repo = self.init(
            [("src/pricing.ts::fee", False, "src/pricing.ts:2: `any` is not supported yet")],
            "--targets", "src/pricing.ts::fee")
        self.assertEqual(status, 2)
        self.assertIn("does not translate", err)
        self.assertFalse((repo / "proofci.yaml").exists())

    def test_an_unknown_target_lists_the_exports(self):
        status, out, err, repo = self.init(
            [("src/pricing.ts::fee", True)],
            "--targets", "src/pricing.ts::missing")
        self.assertEqual(status, 2)
        self.assertIn("not an exported function", err)

    def test_refuses_to_overwrite(self):
        status, out, err, repo = self.init([("src/pricing.ts::fee", True)])
        self.assertEqual(status, 0, err)
        status, out, err = self.run_init(repo)
        self.assertEqual(status, 2)
        self.assertIn("refusing to overwrite", err)

    def test_rust_package_is_refused(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        (repo / "Cargo.toml").write_text("[package]\nname = \"bank\"\n")
        status, out, err = self.run_init(repo)
        self.assertEqual(status, 2)
        self.assertIn("TypeScript-only", err)

    def test_a_rust_manifest_is_refused(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        (repo / "proofci.yaml").write_text(
            "version: 1\ncrate: .\ntargets:\n  - id: t\n    function: bank::f\n"
            "    guarantees:\n      - id: g\n        theorem: t_g\n")
        status, out, err = self.run_init(repo)
        self.assertEqual(status, 2)

    def test_no_package_json(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        status, out, err = self.run_init(Path(tmp.name))
        self.assertEqual(status, 2)
        self.assertIn("package.json", err)

    def test_no_candidates(self):
        status, out, err, repo = self.init(
            [("src/pricing.ts::fee", False, "src/pricing.ts:2: `any` is not supported yet")])
        self.assertEqual(status, 2)
        self.assertIn("no translatable", err)

    def test_json_goes_to_stdout_summary_to_stderr(self):
        status, out, err, repo = self.init([("src/pricing.ts::fee", True)], "--json")
        self.assertEqual(status, 0, err)
        document = json.loads(out)
        self.assertEqual(document["module"], "AcmeApp")
        self.assertEqual(document["targets"][0]["function"], "src/pricing.ts::fee")
        self.assertIn("proofci.yaml", document["files"])
        self.assertIn("placeholder", err)


if __name__ == "__main__":
    unittest.main()
