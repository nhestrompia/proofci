"""`proofci capabilities` exposes the authoritative agent-discovery surface."""

import io
import json
import os
import shutil
import site
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proofci import capabilities, cli  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]


def run_cli(*args):
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        status = cli.main(list(args))
    return status, out.getvalue(), err.getvalue()


def document(*args):
    status, out, err = run_cli("capabilities", *args, "--json")
    return status, json.loads(out), err


class CapabilityCliTests(unittest.TestCase):
    def test_json_schema_languages_and_live_commands(self):
        status, data, err = document()
        self.assertEqual(status, 0, err)
        self.assertEqual(data["version"], 1)
        self.assertEqual(data["languages"], ["typescript", "rust"])
        self.assertEqual(data["sources"]["typescript_constructs"], "docs/skills/proofci/constructs.json")
        self.assertEqual(data["sources"]["typescript_effect"], "typescript/effect.mjs")
        commands = {command["name"]: command for command in data["commands"]}
        for name in ("check", "fetch", "dev", "scan", "replay", "local", "init", "gaps", "doctor", "capabilities"):
            self.assertIn(name, commands)
            self.assertTrue(commands[name]["purpose"])
        self.assertTrue(commands["doctor"]["json"])
        self.assertTrue(commands["capabilities"]["json"])
        self.assertTrue(commands["scan"]["json"])
        self.assertTrue(commands["check"]["json"])
        self.assertIn("typescript", data)
        self.assertIn("rust", data)

    def test_language_filter_selects_typescript_or_rust(self):
        status, ts, _ = document("--language", "typescript")
        self.assertEqual(status, 0)
        self.assertIn("typescript", ts)
        self.assertNotIn("rust", ts)
        status, rust, _ = document("--language", "rust")
        self.assertEqual(status, 0)
        self.assertIn("rust", rust)
        self.assertNotIn("typescript", rust)
        self.assertEqual(rust["rust"]["targeting"]["selection"], "explicit")

    def test_category_filters(self):
        status, supported, _ = document("--category", "supported")
        self.assertEqual(status, 0)
        self.assertIn("supported", supported["typescript"])
        self.assertNotIn("refused", supported["typescript"])
        self.assertNotIn("effect", supported["typescript"])
        self.assertNotIn("commands", supported)

        status, refused, _ = document("--category", "refused")
        self.assertEqual(status, 0)
        self.assertIn("refused", refused["typescript"])
        self.assertNotIn("supported", refused["typescript"])
        self.assertNotIn("effect", refused["typescript"])

        status, effect, _ = document("--category", "effect", "--language", "typescript")
        self.assertEqual(status, 0)
        self.assertEqual(list(effect["typescript"]), ["effect"])

        status, commands, _ = document("--category", "commands")
        self.assertEqual(status, 0)
        self.assertIn("commands", commands)
        self.assertNotIn("typescript", commands)

    def test_query_is_case_insensitive_across_constructs_codes_reasons_and_examples(self):
        status, bigint, _ = document("--query", "BIGINT")
        self.assertEqual(status, 0)
        supported = bigint["typescript"]["supported"]
        # BigInt semantic bridges and readonly BigInt tuples are both in the
        # combined construct catalog and both match this case-insensitive query;
        # so does an entry whose helper files mention `bigint`. Every match must
        # really contain the word.
        self.assertGreaterEqual(len(supported), 2)
        self.assertTrue(all("bigint" in json.dumps(entry).lower() for entry in supported))
        self.assertTrue(any("BigInt(a)" in entry["construct"] for entry in supported))
        self.assertTrue(any(entry["construct"] == "bigint tuple return" for entry in supported))
        self.assertEqual(bigint["typescript"]["refused"], [])
        self.assertEqual(bigint["commands"], [])
        self.assertEqual(bigint["typescript"]["effect"], {
            "supported": {"producers": [], "combinators": []},
            "refused": {},
        })

        status, catch_tag, _ = document("--query", "catchtag")
        self.assertEqual(status, 0)
        self.assertIn("catchTag", catch_tag["typescript"]["effect"]["supported"]["combinators"])
        self.assertEqual(catch_tag["typescript"]["effect"]["supported"]["producers"], [])

        status, doc_cmd, _ = document("--query", "doctor")
        self.assertEqual(status, 0)
        self.assertEqual([c["name"] for c in doc_cmd["commands"]], ["doctor"])

        status, undefined, _ = document("--query", "undefined")
        self.assertEqual(status, 0)
        constructs = [entry["construct"] for entry in undefined["typescript"]["supported"]]
        self.assertIn("undefined check on T | undefined", constructs)
        self.assertTrue(undefined["typescript"]["refused"])
        self.assertEqual(undefined["query"], "undefined")

    def test_query_can_match_a_stable_refusal_code_or_reason(self):
        status, data, _ = document("--query", "TYPE-ANY")
        self.assertEqual(status, 0)
        refused = data["typescript"]["refused"]
        self.assertEqual([entry["code"] for entry in refused], ["type-any"])
        self.assertIn("`any`", refused[0]["reason"])

        status, data, _ = document("--query", "not supported")
        self.assertEqual(status, 0)
        self.assertTrue(data["typescript"]["refused"])

    def test_human_output_is_concise_and_does_not_require_json(self):
        status, out, err = run_cli("capabilities", "--query", "bigint")
        self.assertEqual(status, 0, err)
        self.assertIn("proofci capabilities", out)
        self.assertIn("BigInt(a)", out)
        self.assertIn("commands:", out)

    def test_query_path_does_not_import_the_proof_pipeline_or_yaml(self):
        code = r"""
import contextlib, io, json, sys
from proofci import cli
out = io.StringIO()
with contextlib.redirect_stdout(out):
    status = cli.main(["capabilities", "--query", "bigint", "--json"])
print(json.dumps({"status": status, "check": "proofci.check" in sys.modules,
                  "yaml": "yaml" in sys.modules}))
"""
        env = {**os.environ, "PYTHONPATH": str(ROOT)}
        done = subprocess.run([sys.executable, "-P", "-c", code], cwd=ROOT, env=env,
                              capture_output=True, text=True, timeout=10)
        self.assertEqual(done.returncode, 0, done.stderr)
        result = json.loads(done.stdout)
        self.assertEqual(result, {"status": 0, "check": False, "yaml": False})

    def test_missing_constructs_fails_closed_with_exit_two(self):
        with tempfile.TemporaryDirectory() as tmp:
            missing = (Path(tmp) / "missing.json",)
            with mock.patch.object(capabilities, "CONSTRUCTS_CANDIDATES", missing):
                status, out, err = run_cli("capabilities", "--json")
        self.assertEqual(status, 2)
        self.assertEqual(out, "")
        self.assertIn("constructs.json", err)
        self.assertNotIn("Traceback", err)

    def test_corrupt_constructs_fails_closed_with_exit_two(self):
        with tempfile.TemporaryDirectory() as tmp:
            corrupt = Path(tmp) / "constructs.json"
            corrupt.write_text('{"version": 1, "supported": "not a list"}')
            with mock.patch.object(capabilities, "CONSTRUCTS_CANDIDATES", (corrupt,)):
                status, out, err = run_cli("capabilities", "--json")
        self.assertEqual(status, 2)
        self.assertEqual(out, "")
        self.assertIn("malformed", err)
        self.assertNotIn("Traceback", err)

    def test_missing_effect_data_fails_closed_instead_of_inventing_capabilities(self):
        with tempfile.TemporaryDirectory() as tmp:
            missing = (Path(tmp) / "effect.mjs",)
            with mock.patch.object(capabilities, "EFFECT_CANDIDATES", missing):
                status, out, err = run_cli("capabilities", "--category", "effect", "--json")
        self.assertEqual(status, 2)
        self.assertEqual(out, "")
        self.assertIn("effect.mjs", err)


class CapabilitySyncTests(unittest.TestCase):
    def test_capability_rows_match_the_checked_in_constructs_json_exactly(self):
        raw = json.loads((ROOT / "docs" / "skills" / "proofci" / "constructs.json").read_text())
        loaded = capabilities.load_constructs()
        self.assertEqual(loaded["supported"], raw["supported"])
        self.assertEqual(loaded["refused"], raw["refused"])

    def test_effect_surface_matches_the_translator_exports(self):
        if not shutil.which("node"):
            self.skipTest("node is not available for the translator sync check")
        script = """
import('./typescript/effect.mjs').then((m) => {
  const refused = {};
  for (const [member, kind] of Object.entries(m.REFUSED)) {
    (refused[kind] ??= []).push(member);
  }
  for (const members of Object.values(refused)) members.sort();
  console.log(JSON.stringify({
    supported: { producers: [...m.PRODUCERS].sort(), combinators: [...m.COMBINATORS].sort() },
    refused: Object.fromEntries(Object.entries(refused).sort()),
  }));
});
"""
        done = subprocess.run(["node", "--input-type=module", "-e", script],
                              cwd=ROOT, capture_output=True, text=True, timeout=10)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(capabilities.load_effect(), json.loads(done.stdout))

    def test_runtime_images_and_python_package_carry_constructs_json(self):
        for relative in ("toolchain/Dockerfile", "toolchain/Release.Dockerfile"):
            text = (ROOT / relative).read_text()
            # The whole skill directory (tests/test_skill.py checks the rest of it).
            self.assertIn("COPY docs/skills/proofci /opt/proofci/docs/skills/proofci", text, relative)
        language = (ROOT / "toolchain" / "Language.Dockerfile").read_text()
        self.assertIn("COPY --from=source /opt/proofci/docs /opt/proofci/docs", language)
        dockerignore = (ROOT / ".dockerignore").read_text()
        self.assertIn("!docs/skills/proofci/constructs.json", dockerignore)
        pyproject = (ROOT / "pyproject.toml").read_text()
        self.assertIn('"proofci-runtime/docs/skills/proofci" = ["docs/skills/proofci/constructs.json", ', pyproject)
        userbase = Path(site.getuserbase())
        self.assertIn(userbase / "proofci-runtime" / "docs" / "skills" / "proofci" / "constructs.json",
                      capabilities.CONSTRUCTS_CANDIDATES)
        self.assertIn(userbase / "proofci-runtime" / "typescript" / "effect.mjs",
                      capabilities.EFFECT_CANDIDATES)

    def test_effect_surface_names_expected_supported_and_refused_families(self):
        effect = capabilities.load_effect()
        for member in ("gen", "all", "forEach", "promise", "tryPromise"):
            self.assertIn(member, effect["supported"]["producers"])
        for member in ("map", "flatMap", "catchTag", "orElseSucceed"):
            self.assertIn(member, effect["supported"]["combinators"])
        for kind in ("services", "resources", "concurrency", "cause", "run", "promise"):
            self.assertIn(kind, effect["refused"])
        self.assertIn("runSync", effect["refused"]["run"])
        self.assertIn("fork", effect["refused"]["concurrency"])


if __name__ == "__main__":
    unittest.main()
