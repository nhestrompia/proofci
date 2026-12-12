"""`proofci init` scaffolds TypeScript and Rust adoptions and fails closed."""

import io
import json
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import cli  # noqa: E402
from proofci import init as init_mod  # noqa: E402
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
        # The scaffold opts into the bridge; the manifest default stays false.
        self.assertIs(parsed.require_bridge, True)
        self.assertTrue(parsed.bridge_required("src/pricing.ts::fee"))
        self.assertIn("# Block a guarantee unless its function's Lean view is proved",
                      (repo / "proofci.yaml").read_text())
        without = (repo / "proofci.yaml").read_bytes().replace(b"require_bridge: true\n", b"")
        self.assertIs(manifest_mod.parse(without).require_bridge, False)
        contract = (repo / "proofci" / "Contract.lean").read_text()
        self.assertIn("import AcmeApp", contract)
        self.assertIn("/-- TODO", contract)
        self.assertIn("theorem fee_spec : False := by sorry", contract)
        self.assertIn("import AcmeApp", (repo / "proofci" / "Proofs.lean").read_text())
        workflow = (repo / ".github" / "workflows" / "proofci.yml").read_text()
        self.assertIn("pull_request_target", workflow)
        self.assertIn(f"uses: {init_mod.ACTION_REF}", workflow)
        self.assertIn("proofci.yaml", err)
        self.assertIn(init_mod.ACTION_REF, err)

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

    def test_a_cargo_package_without_a_library_is_refused(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        (repo / "Cargo.toml").write_text("[package]\nname = \"bank\"\n")
        status, out, err = self.run_init(repo)
        self.assertEqual(status, 2)
        self.assertIn("no supported Rust library crate", err)
        self.assertIn("no library source", err)
        self.assertFalse((repo / "proofci.yaml").exists())

    def test_a_rust_manifest_is_refused(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        (repo / "proofci.yaml").write_text(
            "version: 1\ncrate: .\ntargets:\n  - id: t\n    function: bank::f\n"
            "    guarantees:\n      - id: g\n        theorem: t_g\n")
        status, out, err = self.run_init(repo)
        self.assertEqual(status, 2)

    def test_an_unsafe_package_path_is_refused(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name) / "repo"
        repo.mkdir()
        package(repo, {"src/a.ts": "export function f(): number {\n  return 1;\n}\n"})
        for bad in ("../outside", "/tmp", "packages\\one"):
            with self.subTest(bad=bad):
                status, out, err = self.run_init(repo, "--package", bad)
                self.assertEqual(status, 2)
                self.assertIn("must stay inside the repository", err)
                self.assertFalse((repo / "proofci.yaml").exists())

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
        self.assertEqual(document["action"], init_mod.ACTION_REF)
        self.assertEqual(document["targets"][0]["function"], "src/pricing.ts::fee")
        self.assertIn("proofci.yaml", document["files"])
        self.assertIn("placeholder", err)

    def test_unnamed_root_package_is_refused(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo, {"src/a.ts": "export function f(): number {\n  return 1;\\n}\n"})
        (repo / "package.json").write_text('{ "private": true }\n')
        status, out, err = self.run_init(repo)
        self.assertEqual(status, 2)
        self.assertIn("`name`", err)

    def test_a_symlinked_parent_outside_the_checkout_is_refused(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name) / "repo"
        outside = Path(tmp.name) / "outside"
        outside.mkdir(parents=True)
        repo.mkdir()
        package(repo, {"src/a.ts": "export function f(): number {\n  return 1;\n}\n"})
        (repo / ".github").symlink_to(outside, target_is_directory=True)
        outcome = probe_outcome(("src/a.ts::f", True))
        with mock.patch("proofci.init.typescript.probe", return_value=outcome):
            for extra in ((), ("--preview",)):
                with self.subTest(extra=extra):
                    status, out, err = self.run_init(repo, "--targets", "src/a.ts::f", *extra)
                    self.assertEqual(status, 2)
                    self.assertIn("outside the checkout", err)
                    self.assertFalse((outside / "workflows" / "proofci.yml").exists())
                    self.assertFalse((outside / "workflows").exists())

    def test_an_existing_staging_sibling_is_refused(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo, {"src/a.ts": "export function f(): number {\n  return 1;\n}\n"})
        sibling = repo / "proofci.yaml.proofci-tmp"
        sibling.write_text("keep me\n")
        outcome = probe_outcome(("src/a.ts::f", True))
        with mock.patch("proofci.init.typescript.probe", return_value=outcome):
            status, out, err = self.run_init(repo, "--targets", "src/a.ts::f")
        self.assertEqual(status, 2)
        self.assertIn("already exists", err)
        self.assertEqual(sibling.read_text(), "keep me\n")

    def test_a_staging_sibling_is_refused_before_any_temp_is_written(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo, {"src/a.ts": "export function f(): number {\n  return 1;\n}\n"})
        (repo / "proofci").mkdir()
        (repo / "proofci" / "Contract.lean.proofci-tmp").write_text("keep me\n")
        outcome = probe_outcome(("src/a.ts::f", True))
        with mock.patch("proofci.init.typescript.probe", return_value=outcome):
            status, out, err = self.run_init(repo, "--targets", "src/a.ts::f")
        self.assertEqual(status, 2)
        self.assertIn("already exists", err)
        self.assertFalse((repo / "proofci.yaml.proofci-tmp").exists())
        self.assertFalse((repo / ".github").exists())
        self.assertEqual((repo / "proofci" / "Contract.lean.proofci-tmp").read_text(), "keep me\n")

    def test_target_ids_stay_within_the_manifest_limit(self):
        taken = set()
        long_name = "src/a.ts::" + "aVeryLongExportedFunctionName" * 4
        first = init_mod._target_id(long_name, taken)
        second = init_mod._target_id(long_name, taken)
        for identifier in (first, second):
            self.assertRegex(identifier, r"^[a-z][a-z0-9_-]{0,63}$")

    def test_manifest_values_are_yaml_quoted(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo, {"src/a.ts": "export function f(): number {\n  return 1;\n}\n"})
        outcome = probe_outcome(("src/a.ts::f", True))
        with mock.patch("proofci.init.typescript.probe", return_value=outcome):
            status, out, err = self.run_init(repo, "--package", "pkg dir")
        # The package dir has no package.json, so init refuses -- quoting is
        # checked on the emitter directly instead.
        self.assertEqual(status, 2)
        text = init_mod._manifest("pkg#dir", [{"id": "f", "function": "src/a:weird.ts::f",
                                              "theorem": "f_spec"}])
        loaded = yaml.safe_load(text)
        self.assertEqual(loaded["package"], "pkg#dir")
        self.assertEqual(loaded["targets"][0]["function"], "src/a:weird.ts::f")
        self.assertIn('"pkg#dir"', text)


def rust_package(root, name="cap-rules", source=None):
    (root / "src").mkdir(parents=True)
    (root / "Cargo.toml").write_text(
        f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2021"\n')
    (root / "src" / "lib.rs").write_text(source or """/// Applies an inclusive upper bound.
pub fn apply_cap(amount: u64, cap: u64) -> u64 {
    if amount > cap { cap } else { amount }
}
""")


class RustInit(unittest.TestCase):
    def run_init(self, repo, *extra):
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            status = cli.main(["init", "--repo", str(repo), *extra])
        return status, out.getvalue(), err.getvalue()

    def repo(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name) / "repo"
        shutil.copytree(Path(__file__).parent / "fixtures" / "rust-init", root)
        return root

    def test_empty_rust_selection_never_produces_an_empty_manifest(self):
        repo = self.repo()
        for value in (" ", " , , "):
            status, _, error = self.run_init(repo, "--targets", value)
            self.assertEqual(status, 2)
            self.assertIn("does not guess targets", error)
            self.assertFalse((repo / "proofci.yaml").exists())

    def test_invalid_crate_type_returns_a_configuration_error(self):
        repo = self.repo()
        with (repo / "Cargo.toml").open("a") as cargo:
            cargo.write('\n[lib]\ncrate-type = [["lib"]]\n')
        status, _, error = self.run_init(repo, "--crate", ".", "--targets", "cap_rules::fee_within_cap")
        self.assertEqual(status, 2)
        self.assertIn("crate type", error)

    def test_late_collision_preserves_the_other_writer_and_rolls_back(self):
        for suffix in ("", ".proofci-tmp"):
            repo = self.repo().resolve()
            first, second = repo / "proofci.yaml", repo / "Proofs.lean"
            files = {first: "manifest", second: "proofs"}
            plan = init_mod._plan_writes(repo, files)
            collision = repo / (second.name + suffix)
            collision.write_text("other writer")
            with self.assertRaises(init_mod.check_mod.ConfigError):
                init_mod._write_files(repo, files, plan)
            self.assertEqual(collision.read_text(), "other writer")
            self.assertFalse(first.exists())
            self.assertFalse((repo / "proofci.yaml.proofci-tmp").exists())
            self.assertFalse((repo / (second.name if suffix else second.name + ".proofci-tmp")).exists())

    def test_rollback_leaves_a_concurrent_replacement_intact(self):
        repo = self.repo().resolve()
        first, second = repo / "proofci.yaml", repo / "Proofs.lean"
        files = {first: "manifest", second: "proofs"}
        plan = init_mod._plan_writes(repo, files)
        link = Path.hardlink_to

        def publish(path, temp):
            if path == second:
                first.unlink()
                first.write_text("replacement")
                raise OSError("second publish failed")
            link(path, temp)

        with mock.patch.object(Path, "hardlink_to", publish):
            with self.assertRaises(init_mod.check_mod.ConfigError):
                init_mod._write_files(repo, files, plan)
        self.assertEqual(first.read_text(), "replacement")
        self.assertFalse(second.exists())
        self.assertEqual(list(repo.glob("*.proofci-tmp")), [])

    def test_scaffolds_one_explicit_rust_library_target(self):
        repo = self.repo()
        status, out, err = self.run_init(repo, "--targets", "cap_rules::fee_within_cap", "--json")
        self.assertEqual(status, 0, err)
        parsed = manifest_mod.parse((repo / "proofci.yaml").read_bytes())
        self.assertEqual(parsed.language, "rust")
        self.assertEqual(parsed.crate, ".")
        self.assertEqual([t.function for t in parsed.targets], ["cap_rules::fee_within_cap"])
        contract = (repo / "proofci" / "Contract.lean").read_text()
        self.assertIn("import CapRules", contract)
        self.assertIn("theorem fee_within_cap_spec : False := by sorry", contract)
        self.assertIn("placeholder proves nothing", contract)
        document = json.loads(out)
        self.assertEqual(document["language"], "rust")
        self.assertEqual(document["crate_name"], "cap_rules")
        self.assertEqual(document["discovery"]["translation"], "not-run")
        self.assertEqual(document["discovery"]["target_resolution"], "path-form-only")
        self.assertIn("did not parse Rust source", " ".join(document["limits"]))
        self.assertIn("prove nothing", " ".join(document["limits"]))
        self.assertIn("placeholder itself proves nothing", err)

    def test_rust_requires_explicit_targets_without_guessing(self):
        repo = self.repo()
        status, out, err = self.run_init(repo)
        self.assertEqual(status, 2)
        self.assertIn("does not guess targets", err)
        self.assertIn("--targets cap_rules::function", err)
        self.assertIn("does not parse Rust source", err)
        self.assertIn("or run Charon/Aeneas", err)
        self.assertFalse((repo / "proofci.yaml").exists())
        self.assertFalse((repo / "proofci").exists())

    def test_rust_target_existence_is_deferred_to_the_toolchain(self):
        repo = self.repo()
        status, out, err = self.run_init(
            repo, "--targets", "cap_rules::missing", "--preview", "--json")
        self.assertEqual(status, 0, err)
        document = json.loads(out)
        self.assertEqual(document["targets"][0]["function"], "cap_rules::missing")
        self.assertEqual(document["discovery"]["target_resolution"], "path-form-only")
        self.assertEqual(document["discovery"]["translation"], "not-run")

    def test_preview_writes_nothing_and_includes_the_planned_files(self):
        repo = self.repo()
        status, out, err = self.run_init(
            repo, "--targets", "cap_rules::fee_within_cap", "--preview", "--json")
        self.assertEqual(status, 0, err)
        document = json.loads(out)
        self.assertTrue(document["preview"])
        self.assertIn("proofci.yaml", document["file_contents"])
        self.assertIn("theorem fee_within_cap_spec : False", document["file_contents"]["proofci/Contract.lean"])
        self.assertIn("nothing written", err)
        self.assertFalse((repo / "proofci.yaml").exists())
        self.assertFalse((repo / "proofci").exists())
        self.assertFalse((repo / ".github").exists())

    def test_typescript_preview_also_writes_nothing(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        package(repo, {"src/a.ts": "export function f(): number {\n  return 1;\n}\n"})
        outcome = probe_outcome(("src/a.ts::f", True))
        with mock.patch("proofci.init.typescript.probe", return_value=outcome):
            status, out, err = self.run_init(repo, "--targets", "src/a.ts::f", "--preview", "--json")
        self.assertEqual(status, 0, err)
        self.assertTrue(json.loads(out)["preview"])
        self.assertFalse((repo / "proofci.yaml").exists())

    def test_rerun_is_non_destructive(self):
        repo = self.repo()
        args = ("--targets", "cap_rules::fee_within_cap")
        status, out, err = self.run_init(repo, *args)
        self.assertEqual(status, 0, err)
        before = {str(p.relative_to(repo)): p.read_bytes() for p in repo.rglob("*") if p.is_file()}
        status, out, err = self.run_init(repo, *args)
        self.assertEqual(status, 2)
        self.assertIn("refusing to overwrite", err)
        after = {str(p.relative_to(repo)): p.read_bytes() for p in repo.rglob("*") if p.is_file()}
        self.assertEqual(after, before)

    def test_ambiguous_crates_are_refused_until_one_is_explicit(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        (repo / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["crates/one", "crates/two"]\n')
        for name in ("one", "two"):
            member = repo / "crates" / name
            rust_package(member, name, "pub fn f(x: u64) -> u64 { x }\n")
        status, out, err = self.run_init(repo, "--targets", "one::f")
        self.assertEqual(status, 2)
        self.assertIn("pass --crate explicitly", err)
        self.assertFalse((repo / "proofci.yaml").exists())
        status, out, err = self.run_init(repo, "--crate", "crates/one", "--targets", "one::f")
        self.assertEqual(status, 0, err)
        parsed = manifest_mod.parse((repo / "proofci.yaml").read_bytes())
        self.assertEqual(parsed.crate, "crates/one")

    def test_binary_only_workspace_and_proc_macro_crates_are_unsupported(self):
        for name, cargo, extra in (
                ("binary", '[package]\nname = "app"\n', "main"),
                ("proc-macro", '[package]\nname = "macros"\n\n[lib]\nproc-macro = true\n', "lib")):
            with self.subTest(name):
                tmp = tempfile.TemporaryDirectory()
                self.addCleanup(tmp.cleanup)
                repo = Path(tmp.name)
                (repo / "src").mkdir()
                (repo / "Cargo.toml").write_text(cargo)
                if extra == "main":
                    (repo / "src" / "main.rs").write_text("fn main() {}\n")
                else:
                    (repo / "src" / "lib.rs").write_text("pub fn f(x: u64) -> u64 { x }\n")
                status, out, err = self.run_init(repo, "--targets", "app::f")
                self.assertEqual(status, 2)
                self.assertIn("not supported", err)
                self.assertFalse((repo / "proofci.yaml").exists())

    def test_unsafe_crate_paths_are_refused(self):
        repo = self.repo()
        for bad in ("../outside", "/tmp", "crates\\one"):
            with self.subTest(bad=bad):
                status, out, err = self.run_init(
                    repo, "--crate", bad, "--targets", "cap_rules::fee_within_cap")
                self.assertEqual(status, 2)
                self.assertIn("must stay inside the repository", err)
                self.assertFalse((repo / "proofci.yaml").exists())

    def test_a_symlinked_crate_path_is_refused(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name) / "repo"
        real = Path(tmp.name) / "real"
        repo.mkdir()
        rust_package(real)
        (repo / "linked").symlink_to(real, target_is_directory=True)
        status, out, err = self.run_init(repo, "--crate", "linked", "--targets", "cap_rules::fee_within_cap")
        self.assertEqual(status, 2)
        self.assertIn("symbolic link", err)
        self.assertFalse((repo / "proofci.yaml").exists())

    def test_rust_target_paths_are_validated_conservatively(self):
        repo = self.repo()
        cases = (
            (("fee_within_cap",), "not a Rust target path"),
            (("other::fee_within_cap",), "not in crate `cap_rules`"),
            (("cap_rules::fee_within_cap,cap_rules::fee_within_cap",), "listed twice"),
        )
        for targets, expected in cases:
            with self.subTest(targets=targets):
                status, out, err = self.run_init(repo, "--targets", *targets)
                self.assertEqual(status, 2)
                self.assertIn(expected, err)
                self.assertFalse((repo / "proofci.yaml").exists())

    def test_a_single_nested_crate_still_requires_an_explicit_crate(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo = Path(tmp.name)
        rust_package(repo / "crates" / "one", "one", "pub fn f(x: u64) -> u64 { x }\n")
        status, out, err = self.run_init(repo, "--targets", "one::f")
        self.assertEqual(status, 2)
        self.assertIn("pass `--crate crates/one` explicitly", err)
        self.assertFalse((repo / "proofci.yaml").exists())
        status, out, err = self.run_init(repo, "--crate", "crates/one", "--targets", "one::f")
        self.assertEqual(status, 0, err)

    def test_a_mixed_root_requires_an_explicit_language(self):
        repo = self.repo()
        (repo / "package.json").write_text(PACKAGE_JSON)
        status, out, err = self.run_init(repo, "--targets", "cap_rules::fee_within_cap")
        self.assertEqual(status, 2)
        self.assertIn("both package.json and Cargo.toml", err)
        status, out, err = self.run_init(
            repo, "--crate", ".", "--package", ".", "--targets", "cap_rules::fee_within_cap")
        self.assertEqual(status, 2)
        self.assertIn("not both", err)
        status, out, err = self.run_init(repo, "--crate", ".", "--targets", "cap_rules::fee_within_cap")
        self.assertEqual(status, 0, err)


if __name__ == "__main__":
    unittest.main()
