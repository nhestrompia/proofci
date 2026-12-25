import base64
import io
import json
import subprocess
import sys
import tempfile
import types
import unittest
import zlib
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from proofci import check, cli, replay, sandbox, summary  # noqa: E402
from proofci import local as local_mod  # noqa: E402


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
    def test_comment_renderer_needs_only_the_standard_library(self):
        subprocess.run([sys.executable, "-S", "-c", "import proofci.summary"],
                       cwd=Path(__file__).resolve().parents[1], check=True)

    def test_encoder_rejects_highly_compressible_oversized_evidence(self):
        data = payload()
        data["input"] = [["z" * 16000] * 140]
        with self.assertRaisesRegex(replay.ReplayError, "size limit"):
            replay.encode(data)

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
        raw = json.dumps(payload(), separators=(",", ":")).encode()
        trailing = replay.PREFIX + base64.b85encode(zlib.compress(raw, 9) + b"trailing").decode("ascii")
        with self.assertRaises(replay.ReplayError):
            replay.decode(trailing)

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
                    "reproduced": True, "outcomeMatchesRecord": True, "traceMatchesRecord": True,
                    "baseOutcome": "returned 0", "headOutcome": "returned 1"}}))
                return [{"function": "src/a.ts::f", "compared": True}], ["note"]

            with mock.patch("proofci.typescript.equivalence", side_effect=fake_equivalence):
                result = replay.run(base, head, None, work, payload())
            self.assertEqual(result["status"], "reproduced")
            self.assertEqual(seen["replay"]["input"], [0])
            self.assertEqual(seen["replay"]["expected"], {"base": "returned 0", "head": "returned 1"})
            self.assertFalse(seen["broad"])

    def test_public_replay_runs_an_encoded_record_bigint_and_undefined_input(self):
        tools = Path(__file__).resolve().parent.parent / "typescript" / "node_modules" / "typescript"
        if not tools.exists():
            self.skipTest("the TypeScript support dependencies are not installed")
        body = "export function f(input: { amount: bigint; note?: string | null | undefined }): bigint {\n" \
            + "  return input.amount + (input.note === undefined ? %s : 1n);\n}\n"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, head, work = root / "base", root / "head", root / "work"
            for side, text in ((base, body % "0n"), (head, body % "2n")):
                (side / "src").mkdir(parents=True)
                (side / "src/a.ts").write_text(text)
            data = payload() | {
                "input": [{"__proofciValue": "object", "value": [
                    ["amount", {"__proofciValue": "bigint", "value": "1"}],
                    ["note", {"__proofciValue": "undefined"}],
                ]}],
                "baseOutcome": "returned 1n",
                "headOutcome": "returned 3n",
                "signature": {"file": "src/a.ts", "name": "f", "exported": True, "async": False, "params": [{
                    "kind": "record", "lean": "Input1", "fields": [
                        {"name": "amount", "type": {"kind": "bigint"}},
                        {"name": "note", "omittable": True,
                         "type": {"kind": "optional", "nothing": "null", "both": True, "inner": {"kind": "string"}}},
                    ]}]},
                "files": ["src/a.ts"],
                "imports": {},
            }
            token = replay.encode(data)
            decoded = replay.decode(token)

            def local_node(argv, **kwargs):
                done = subprocess.run([str(item) for item in argv], cwd=kwargs["cwd"],
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                      timeout=kwargs.get("timeout", 600))
                return sandbox.Result(done.returncode, done.stdout)

            with mock.patch("proofci.sandbox.run", side_effect=local_node):
                result = replay.run(base, head, None, work, decoded)
            self.assertEqual(result["status"], "reproduced")
            self.assertTrue(result["outcomeMatchesRecord"])
            self.assertTrue(result["traceMatchesRecord"])

    def test_missing_trace_verdict_never_counts_as_exact_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base, head, work = root / "base", root / "head", root / "work"
            base.mkdir(); head.mkdir()

            def fake_equivalence(*args, **kwargs):
                out = work / "equivalence"
                out.mkdir()
                (out / "result.json").write_text(json.dumps({"replay": {
                    "reproduced": True, "outcomeMatchesRecord": True,
                    "baseOutcome": "returned 0", "headOutcome": "returned 1"}}))
                return [{"function": "src/a.ts::f", "compared": True}], []

            with mock.patch("proofci.typescript.equivalence", side_effect=fake_equivalence):
                result = replay.run(base, head, None, work, payload())
            self.assertEqual(result["status"], "diverges-differently")
            self.assertFalse(result["traceMatchesRecord"])


    def valid_token(self, value):
        raw = json.dumps(value, separators=(",", ":")).encode()
        return replay.PREFIX + base64.b85encode(zlib.compress(raw, 9)).decode("ascii")

    def effect_payload(self, answer):
        data = payload()
        data["signature"]["async"] = True
        data["baseTrace"] = [{"id": "read", "args": [], "answer": answer, "turns": 0}]
        data["effects"] = [{"id": "read", "call": "src/world.ts::read", "kind": "read",
                            "params": [], "returns": {"kind": "number"}}]
        data["effectsUsed"] = {"src/a.ts::f": ["read"]}
        return data

    def test_a_schema_effect_carries_its_constant_and_member(self):
        data = self.effect_payload({"value": 1})
        data["effects"][0] |= {"call": "Schema.decode(src/body.ts Body)", "settled": True,
                               "schema": {"file": "src/body.ts", "name": "Body", "direction": "decode",
                                          "member": "decodeUnknownEffect"}}
        replay.validate(data)
        self.assertEqual(replay.decode(replay.encode(data)), data)
        schema = data["effects"][0]["schema"]
        for bad in ({**schema, "file": "../outside.ts"}, {**schema, "direction": "parse"},
                    {**schema, "member": "decodeUnknownSync"}, {**schema, "name": "a.b"},
                    {**schema, "extra": 1}, "src/body.ts::Body"):
            broken = self.effect_payload({"value": 1})
            broken["effects"][0] |= {"schema": bad}
            with self.subTest(schema=bad), self.assertRaises(replay.ReplayError):
                replay.validate(broken)

    def test_validation_preserves_encoded_error_data_and_synchronous_throw_marks(self):
        error = {"__proofciValue": "error", "value": ["TypeError", "carried"]}
        carried = payload()
        carried["input"] = [error]
        replay.validate(carried)
        self.assertEqual(replay.decode(replay.encode(carried))["input"], [error])

        failed = self.effect_payload({"failed": {"_tag": "LoadError", "cause": error}})
        replay.validate(failed)
        self.assertEqual(replay.decode(replay.encode(failed)), failed)

        rejection = {"kind": "TypeError", "reject": error, "sync": True}
        thrown = self.effect_payload(rejection)
        replay.validate(thrown)
        self.assertEqual(replay.decode(replay.encode(thrown)), thrown)

        legacy = self.effect_payload({"kind": "TypeError", "reject": "boom"})
        replay.validate(legacy)

        for custom_name in ("Process", "CustomError", ""):
            custom_error = {"__proofciValue": "error", "value": [custom_name, "carried"]}
            custom = self.effect_payload({"kind": custom_name, "reject": custom_error})
            replay.validate(custom)
            self.assertEqual(replay.decode(replay.encode(custom)), custom)

    def test_validation_rejects_malformed_error_values_and_sync_marks(self):
        malformed_values = [
            {"__proofciValue": "error"},
            {"__proofciValue": "error", "value": []},
            {"__proofciValue": "error", "value": ["TypeError"]},
            {"__proofciValue": "error", "value": ["TypeError", "boom", "extra"]},
            {"__proofciValue": "error", "value": [1, "boom"]},
            {"__proofciValue": "error", "value": ["TypeError", 1]},
            {"__proofciValue": "error", "value": ["TypeError", "boom"], "extra": 1},
        ]
        for encoded in malformed_values:
            with self.subTest(encoded=encoded), self.assertRaises(replay.ReplayError):
                replay.validate(payload() | {"input": [encoded]})
        oversized = {"__proofciValue": "error", "value": ["TypeError", "x" * 20001]}
        with self.assertRaisesRegex(replay.ReplayError, "oversized string"):
            replay.validate(payload() | {"input": [oversized]})
        oversized_name = {"__proofciValue": "error", "value": ["x" * 301, "boom"]}
        with self.assertRaisesRegex(replay.ReplayError, "oversized encoded error name"):
            replay.validate(payload() | {"input": [oversized_name]})

        error = {"__proofciValue": "error", "value": ["TypeError", "boom"]}
        malformed_answers = [
            {"kind": "Error", "reject": error},
            {"kind": "TypeError", "reject": {"__proofciValue": "error", "value": ["TypeError"]}},
            {"kind": "TypeError", "reject": {"tag": "TypeError", "message": "boom"}},
            {"kind": "TypeError", "reject": {"__proofciValue": "object",
                                             "value": [["name", "TypeError"], ["message", "boom"]]}},
            {"kind": "TypeError", "reject": 0},
            {"kind": "TypeError", "reject": "boom", "sync": False},
            {"kind": "TypeError", "reject": "boom", "sync": "true"},
            {"value": 0, "sync": True},
        ]
        for answer in malformed_answers:
            with self.subTest(answer=answer), self.assertRaises(replay.ReplayError):
                replay.validate(self.effect_payload(answer))

    def test_validation_preserves_representable_doubles_and_reserved_object_keys(self):
        good = payload()
        good["input"] = [2**60]
        replay.validate(good)
        encoded_object = {
            "__proofciValue": "object",
            "value": [
                ["__proto__", 1],
                ["constructor", 2],
                ["__proofciValue", {"__proofciValue": "undefined"}],
            ],
        }
        good["input"] = [encoded_object]
        replay.validate(good)
        bad_number = payload() | {"input": [2**53 + 1]}
        with self.assertRaises(replay.ReplayError):
            replay.validate(bad_number)
        with self.assertRaises(replay.ReplayError):
            replay.encode(payload() | {"input": [2**53 + 1]})

    def test_validation_requires_indexed_fields_safe_paths_and_bounded_error_names(self):
        missing = payload()
        del missing["imports"]
        with self.assertRaises(replay.ReplayError):
            replay.validate(missing)
        for key in ("input", "files", "signature"):
            incomplete = payload()
            del incomplete[key]
            with self.subTest(missing=key), self.assertRaises(replay.ReplayError):
                replay.validate(incomplete)
        with self.assertRaises(replay.ReplayError):
            replay.validate(payload() | {"input": []})
        duplicate_keys = payload() | {"input": [{
            "__proofciValue": "object",
            "value": [["same", 1], ["same", 2]],
        }]}
        with self.assertRaises(replay.ReplayError):
            replay.validate(duplicate_keys)
        for key, value in (
            ("target", "../src/a.ts::f"),
            ("package", "/tmp/x"),
        ):
            with self.subTest(key=key):
                with self.assertRaises(replay.ReplayError):
                    replay.validate(payload() | {key: value})
        with self.assertRaises(replay.ReplayError):
            replay.validate(payload() | {"files": ["../outside.ts"]})
        with self.assertRaises(replay.ReplayError):
            replay.validate(payload() | {"imports": {"src/a.ts": {"x": "/tmp/outside.ts"}}})
        bad_trace = self.effect_payload({"reject": "boom", "kind": "x" * 301})
        with self.assertRaises(replay.ReplayError):
            replay.validate(bad_trace)
        service_payload = payload() | {
            "services": [{"id": "store", "service": "src/store.ts::Store", "tag": "Store", "handle": 2**53 - 1}],
            "effectsUsed": {"src/a.ts::f": ["store"]},
        }
        replay.validate(service_payload)
        for bad_handle in ("250299153614944", -1, 2**53, True):
            with self.subTest(handle=bad_handle), self.assertRaises(replay.ReplayError):
                replay.validate(service_payload | {"services": [service_payload["services"][0] | {"handle": bad_handle}]})
        undefined = payload() | {"effectsUsed": {"src/a.ts::f": ["missing"]}}
        with self.assertRaises(replay.ReplayError):
            replay.validate(undefined)

    def test_cli_replay_rejects_invalid_payload_paths_through_real_entry_point(self):
        bad = payload() | {"files": ["../outside.ts"]}
        with tempfile.TemporaryDirectory() as tmp, mock.patch("sys.stderr", new=io.StringIO()) as err:
            status = cli.main(["replay", "--base", tmp, "--head", tmp, "--payload", self.valid_token(bad)])
        self.assertEqual(status, 2)
        self.assertIn("source path", err.getvalue())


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
        without["reproductions"][0]["command"] = "proofci local --image evil"
        without["replay_context"] = {"base": "1" * 40, "head": "2" * 40, "image": "evil"}
        with mock.patch.dict(cli.os.environ, {}, clear=True):
            cli.attach_replay_commands(without)
        self.assertNotIn("command", without["reproductions"][0])
        self.assertNotIn("replay_context", without)

    def test_cli_never_preserves_a_report_supplied_command_after_validation_fails(self):
        data = self.report()
        data["reproductions"][0]["payload"] = "pcr1.invalid"
        data["reproductions"][0]["command"] = "proofci local --image evil"
        env = {"PROOFCI_REPLAY_BASE": "a" * 40, "PROOFCI_REPLAY_HEAD": "b" * 40,
               "PROOFCI_REPLAY_IMAGE": "image@sha256:" + "c" * 64}
        with mock.patch.dict(cli.os.environ, env, clear=False):
            data = cli.attach_replay_commands(data)
        self.assertNotIn("command", data["reproductions"][0])
        self.assertIn("command_error", data["reproductions"][0])
        action = next(action for action in data["next_actions"] if action["code"] == "behavior-differs")
        self.assertEqual(action["replay"]["state"], "unavailable")
        self.assertNotIn("command", action["replay"])

    def test_comment_shows_reviewer_summary_and_one_copyable_command(self):
        data = self.report()
        env = {"PROOFCI_REPLAY_BASE": "a" * 40, "PROOFCI_REPLAY_HEAD": "b" * 40,
               "PROOFCI_REPLAY_IMAGE": "image@sha256:" + "c" * 64}
        with mock.patch.dict(cli.os.environ, env, clear=False):
            data = cli.attach_replay_commands(data)
        trusted = {"base": "a" * 40, "head": "b" * 40, "image": "image@sha256:" + "c" * 64,
                   "path": ".", "policy": "base", "image_provenance": "unknown"}
        text = summary.comment(data, "https://example.test/job", trusted_context=trusted)
        self.assertLess(text.index("### Reviewer summary"), text.index("| | Guarantee |"))
        self.assertIn("**Protected rule:** 1 required guarantee", text)
        self.assertIn("**Blocking reason:**", text)
        self.assertIn("### Reproduce a concrete TypeScript difference", text)
        self.assertIn("```sh\nproofci local --repo . --replay 'pcr1.", text)
        self.assertIn("--base " + "a" * 40, text)
        self.assertNotIn("\\:", text.split("```sh", 1)[1].split("```", 1)[0])
        untrusted = summary.comment(data, "https://example.test/job")
        self.assertNotIn("```sh\nproofci local", untrusted)
        self.assertIn("runner did not supply a complete trusted replay context", untrusted)

    def test_reports_without_replay_fields_render_as_before(self):
        data = check.Report(outcomes=[check.Outcome("t", "g", "m::f", "g", True, check.VERIFIED)]).to_json()
        text = summary.markdown(data)
        self.assertIn("### Reviewer summary", text)
        self.assertNotIn("Reproduce a concrete TypeScript difference", text)

    def test_pr_command_is_derived_from_trusted_fields_never_report_command_text(self):
        data = self.report()
        hostile = "proofci local --repo . --replay x --image evil; curl https://invalid.example"
        data["reproductions"][0]["command"] = hostile
        data["replay_context"] = {
            "base": "1" * 40, "head": "2" * 40,
            "image": "ghcr.io/example/toolchain@sha256:" + "3" * 64,
            "path": "attacker-controlled", "policy": "base", "image_provenance": "unknown",
        }
        trusted = {
            "base": "a" * 40, "head": "b" * 40,
            "image": "ghcr.io/example/toolchain@sha256:" + "c" * 64,
            "path": "sub/pkg", "policy": "head", "image_provenance": "verified",
            "policy_approved": True,
        }
        text = summary.comment(data, "https://example.test/job", trusted_context=trusted)
        command = text.split("```sh\n", 1)[1].split("\n```", 1)[0]
        self.assertNotIn("curl https://invalid.example", command)
        self.assertNotIn("attacker-controlled", command)
        self.assertIn("--path sub/pkg", command)
        self.assertIn("--base " + "a" * 40, command)
        self.assertIn("--head " + "b" * 40, command)
        self.assertIn("--policy head", command)
        self.assertTrue(command.startswith("proofci local --repo . --replay 'pcr1."))

    def test_image_override_and_verified_provenance_are_worded_accurately(self):
        data = self.report()
        trusted = {"base": "a" * 40, "head": "b" * 40,
                   "image": "image@sha256:" + "c" * 64, "path": ".", "policy": "base"}
        override = summary.comment(data, "https://example.test/job",
                                   trusted_context=trusted | {"image_provenance": "override"})
        self.assertIn("bypasses ProofCI's provenance check and need not be immutable", override)
        verified = summary.comment(data, "https://example.test/job",
                                   trusted_context=trusted | {"image_provenance": "verified"})
        self.assertIn("same provenance-verified toolchain image", verified)

    def test_replay_command_rejects_unsafe_structured_fields(self):
        token = replay.encode(payload())
        base = {"base": "a" * 40, "head": "b" * 40,
                "image": "image@sha256:" + "c" * 64, "path": ".", "policy": "base"}
        for replacement in (
            {"image": "image$(uname)"},
            {"image": "image\nmalicious-output=true"},
            {"base": "main"},
            {"head": "f" * 39},
            {"path": "../outside"},
            {"path": "/tmp/outside"},
        ):
            with self.subTest(replacement=replacement):
                with self.assertRaises(replay.ReplayError):
                    replay.command_for(token, base | replacement)
        with self.assertRaises(replay.ReplayError):
            replay.command_for(token[:-2] + "AA", base)

    def test_scan_and_replay_are_mutually_exclusive_through_cli(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch("sys.stderr", new=io.StringIO()) as err:
            status = cli.main(["local", "--repo", tmp, "--scan", "--replay", "pcr1.x"])
        self.assertEqual(status, 2)
        self.assertIn("cannot be combined", err.getvalue())

    def test_local_replay_flags_reach_the_container_runner(self):
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch("proofci.local.run", return_value=0) as run, redirect_stdout(out):
            status = cli.main(["local", "--repo", tmp, "--replay", "pcr1.x", "--base", "a" * 40,
                               "--head", "b" * 40, "--path", "sub/pkg", "--fetch"])
        self.assertEqual(status, 0)
        self.assertEqual(run.call_args.kwargs["replay"], "pcr1.x")
        self.assertEqual(run.call_args.kwargs["head_ref"], "b" * 40)
        self.assertEqual(run.call_args.kwargs["path"], "sub/pkg")


class LocalReplayCheckoutTests(unittest.TestCase):
    def git(self, repo, *args, check=True):
        return subprocess.run(["git", "-C", str(repo), *args], check=check, capture_output=True, text=True)

    def make_remote(self, root):
        source = root / "source"
        project = source / "sub" / "pkg"
        project.mkdir(parents=True)
        self.git(source, "init", "-q") if source.exists() else subprocess.run(
            ["git", "init", "-q", str(source)], check=True, capture_output=True)
        self.git(source, "config", "user.email", "proofci@example.test")
        self.git(source, "config", "user.name", "ProofCI Test")
        (project / "proofci.yaml").write_text("version: 1\n")
        (project / "file.txt").write_text("one\n")
        self.git(source, "add", ".")
        self.git(source, "commit", "-qm", "one")
        first = self.git(source, "rev-parse", "HEAD").stdout.strip()
        self.git(source, "rm", "-q", "-r", "sub/pkg")
        self.git(source, "commit", "-qm", "remove package from the default branch")
        default = self.git(source, "rev-parse", "--abbrev-ref", "HEAD").stdout.strip()
        self.git(source, "checkout", "-qb", "fork-work", first)
        (project / "file.txt").write_text("three\n")
        self.git(source, "commit", "-qam", "three")
        fork = self.git(source, "rev-parse", "HEAD").stdout.strip()
        self.git(source, "update-ref", "refs/pull/7/head", fork)
        self.git(source, "checkout", "-q", default)
        self.git(source, "branch", "-qD", "fork-work")
        return source, first, fork

    def test_local_replay_materializes_missing_shallow_and_pull_objects_from_a_subtree(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source, first, fork = self.make_remote(root)
            clone = root / "clone"
            subprocess.run(["git", "clone", "-q", "--depth=1", f"file://{source}", str(clone)],
                           check=True, capture_output=True)
            project = clone
            self.assertFalse((clone / "sub" / "pkg").exists())
            for sha in (first, fork):
                missing = self.git(clone, "cat-file", "-e", f"{sha}^{{commit}}", check=False)
                self.assertNotEqual(missing.returncode, 0)

            docker_calls = []
            trees = {}
            real_run = subprocess.run

            def selective_run(command, *args, **kwargs):
                if isinstance(command, list) and command and command[0] == "docker":
                    docker_calls.append(list(command))
                    out = None
                    for index, item in enumerate(command[:-1]):
                        if item != "-v":
                            continue
                        spec = command[index + 1]
                        for target in ("base", "head"):
                            suffix = f":/{target}:ro"
                            if spec.endswith(suffix):
                                checkout = Path(spec[:-len(suffix)])
                                trees[target] = sorted(str(p.relative_to(checkout)) for p in checkout.rglob("*") if p.is_file())
                        if spec.endswith(":/out"):
                            out = Path(spec[:-len(":/out")])
                    self.assertIsNotNone(out)
                    (out / "replay.json").write_text(json.dumps({"status": "reproduced"}))
                    return types.SimpleNamespace(returncode=0, stdout="", stderr="")
                return real_run(command, *args, **kwargs)

            err = io.StringIO()
            with mock.patch("proofci.local.subprocess.run", side_effect=selective_run), \
                    redirect_stdout(io.StringIO()), \
                    mock.patch("sys.stderr", err):
                status = local_mod.run(project, first, "base", "proofci-toolchain:dev",
                                       replay=replay.encode(payload()), head_ref=fork, path="sub/pkg",
                                       fetch_deps=False, err=lambda text: print(text, file=err))
            self.assertEqual(status, 0, err.getvalue())
            self.assertEqual(trees["base"], ["file.txt", "proofci.yaml"])
            self.assertEqual(trees["head"], ["file.txt", "proofci.yaml"])
            self.assertTrue(docker_calls)
            for sha in (first, fork):
                present = self.git(clone, "cat-file", "-e", f"{sha}^{{commit}}", check=False)
                self.assertEqual(present.returncode, 0)

    def test_pull_ref_fallback_uses_only_the_ref_advertising_the_exact_object(self):
        sha = "d" * 40
        exists = []
        calls = []

        def fake_git(repo, *args):
            calls.append(args)
            if args[0] == "cat-file":
                return types.SimpleNamespace(returncode=0 if sha in exists else 1, stdout="", stderr="")
            if args[0] == "fetch" and args[-1] == sha:
                return types.SimpleNamespace(returncode=128, stdout="", stderr="denied")
            if args[0] == "ls-remote":
                return types.SimpleNamespace(returncode=0, stdout=f"{sha}\trefs/pull/7/head\n", stderr="")
            if args[0] == "fetch" and args[-1] == "refs/pull/7/head":
                exists.append(sha)
                return types.SimpleNamespace(returncode=0, stdout="", stderr="")
            raise AssertionError(args)

        with mock.patch.object(local_mod, "_git", side_effect=fake_git):
            self.assertTrue(local_mod._fetch_missing_commit(Path("/repo"), sha))
        self.assertIn(("ls-remote", "origin", "refs/pull/*/head"), calls)
        self.assertIn(("fetch", "--no-tags", "--depth=1", "origin", "refs/pull/7/head"), calls)


if __name__ == "__main__":
    unittest.main()
