import io
import json
import sys
import tempfile
import types
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from proofci import check, cli, replay, summary  # noqa: E402


def payload():
    return {
        "version": 1,
        "target": "src/a.ts::f",
        "package": ".",
        "input": [0],
        "inputText": "[0]",
        "baseOutcome": "returned 0",
        "headOutcome": "returned 1",
        "signature": {"file": "src/a.ts", "name": "f", "params": [{"kind": "number"}],
                      "result": {"kind": "number"}, "exported": True, "async": False},
        "baseTrace": [],
        "headTrace": [],
        "files": ["src/a.ts"],
        "imports": {"src/a.ts": {"./b": "src/b.ts"}},
        "effects": [],
        "services": [],
        "effectsUsed": {},
    }


class PayloadTests(unittest.TestCase):
    def test_round_trip_and_tamper_rejection(self):
        token = replay.encode(payload())
        self.assertTrue(token.startswith(replay.PREFIX))
        self.assertNotIn(" ", token)
        self.assertEqual(replay.decode(token)["input"], [0])
        bad = payload() | {"imports": {"src/a.ts": {"../x": "../outside.ts"}}}
        with self.assertRaises(replay.ReplayError):
            replay.validate(bad)
        with self.assertRaises(replay.ReplayError):
            replay.decode(token[:-2] + "AA")

    def test_payload_for_rewrites_host_absolute_imports(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            evidence = {"input": [0], "inputText": "[0]", "baseOutcome": "returned 0",
                        "headOutcome": "returned 1", "signature": payload()["signature"]}
            extraction = types.SimpleNamespace(
                checkout=root, files=["src/a.ts"], imports={"src/a.ts": {"./b": str(root / "src/b.ts")}},
                effect_list=[], service_list=[], effects={})
            made = replay.payload_for("src/a.ts::f", evidence, extraction, ".")
            self.assertEqual(made["imports"], {"src/a.ts": {"./b": "src/b.ts"}})
            replay.validate(made)

    def test_runner_passes_the_exact_replay_script_and_reads_the_verdict(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, head, work = root / "base", root / "head", root / "work"
            base.mkdir(); head.mkdir()
            seen = {}

            def fake_equivalence(*args, **kwargs):
                seen.update(kwargs)
                out = work / "equivalence"
                out.mkdir()
                (out / "result.json").write_text(json.dumps({"replay": {
                    "reproduced": True, "outcomeMatchesRecord": True,
                    "baseOutcome": "returned 0", "headOutcome": "returned 1"}}))
                return [{"function": "src/a.ts::f", "compared": True}], ["note"]

            with mock.patch("proofci.replay.typescript.equivalence", side_effect=fake_equivalence):
                result = replay.run(base, head, None, work, payload())
            self.assertEqual(result["status"], "reproduced")
            self.assertEqual(seen["replay"]["input"], [0])
            self.assertEqual(seen["replay"]["expected"], {"base": "returned 0", "head": "returned 1"})
            self.assertFalse(seen["broad"])


class ReportAndCliTests(unittest.TestCase):
    def report(self):
        outcome = check.Outcome("t", "g", "src/a.ts::f", "g", True, check.UNPROVEN,
                                reason="the proof does not check")
        data = check.Report(outcomes=[outcome], language="typescript").to_json()
        data["behavior"] = [{"function": "src/a.ts::f", "compared": True, "count": 1,
                             "differences": ["src/a.ts::f(0) — base returned 0, pull request returned 1"],
                             "accepted": False}]
        data["reproductions"] = [{"function": "src/a.ts::f", "payload": replay.encode(payload()),
                                  "input": "[0]", "baseOutcome": "returned 0", "headOutcome": "returned 1"}]
        return data

    def test_copyable_command_is_attached_only_with_all_pins(self):
        data = self.report()
        env = {"PROOFCI_REPLAY_BASE": "a" * 40, "PROOFCI_REPLAY_HEAD": "b" * 40,
               "PROOFCI_REPLAY_IMAGE": "ghcr.io/example/toolchain@sha256:" + "c" * 64}
        with mock.patch.dict(cli.os.environ, env, clear=False):
            data = cli.attach_replay_commands(data)
        command = data["reproductions"][0]["command"]
        self.assertIn("--base " + "a" * 40, command)
        self.assertIn("--head " + "b" * 40, command)
        self.assertIn("--image ghcr.io/example/toolchain@sha256:" + "c" * 64, command)
        self.assertIn("--fetch", command)
        self.assertEqual(data["replay_context"]["base"], "a" * 40)
        without = self.report()
        with mock.patch.dict(cli.os.environ, {}, clear=True):
            cli.attach_replay_commands(without)
        self.assertNotIn("command", without["reproductions"][0])

    def test_comment_shows_reviewer_summary_and_one_copyable_command(self):
        data = self.report()
        env = {"PROOFCI_REPLAY_BASE": "a" * 40, "PROOFCI_REPLAY_HEAD": "b" * 40,
               "PROOFCI_REPLAY_IMAGE": "image@sha256:" + "c" * 64}
        with mock.patch.dict(cli.os.environ, env, clear=False):
            data = cli.attach_replay_commands(data)
        text = summary.comment(data, "https://example.test/job")
        self.assertLess(text.index("### Reviewer summary"), text.index("| | Guarantee |"))
        self.assertIn("**Protected rule:** 1 required guarantee", text)
        self.assertIn("**Blocking reason:**", text)
        self.assertIn("### Reproduce a concrete TypeScript difference", text)
        self.assertIn("```sh\nproofci local --repo . --replay 'pcr1.", text)
        self.assertIn("--base " + "a" * 40, text)
        self.assertNotIn("\\:", text.split("```sh", 1)[1].split("```", 1)[0])

    def test_reports_without_replay_fields_render_as_before(self):
        data = check.Report(outcomes=[check.Outcome("t", "g", "m::f", "g", True, check.VERIFIED)]).to_json()
        text = summary.markdown(data)
        self.assertIn("### Reviewer summary", text)
        self.assertNotIn("Reproduce a concrete TypeScript difference", text)

    def test_local_replay_flags_reach_the_container_runner(self):
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch("proofci.local.run", return_value=0) as run, redirect_stdout(out):
            status = cli.main(["local", "--repo", tmp, "--replay", "pcr1.x", "--base", "a" * 40,
                               "--head", "b" * 40, "--fetch"])
        self.assertEqual(status, 0)
        self.assertEqual(run.call_args.kwargs["replay"], "pcr1.x")
        self.assertEqual(run.call_args.kwargs["head_ref"], "b" * 40)


if __name__ == "__main__":
    unittest.main()
