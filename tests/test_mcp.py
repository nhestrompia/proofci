"""`proofci mcp`: the MCP stdio protocol, the tools' safety rules, the warm
`dev` workspace, and (image-only) two `dev` calls on an example where the
second reuses the translation and returns the same result."""

import json
import os
import queue
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import proofci  # noqa: E402
from proofci import cli, mcp  # noqa: E402

FIXTURE_REPORT = ROOT / "tests" / "fixtures" / "mcp-report.json"
EXPECTED_TOOLS = {"capabilities", "doctor", "skill", "init", "scan", "suggest", "dev", "check", "local",
                  "replay", "explain", "gaps"}
TIMEOUT = 60


class Client:
    """Drives a server over a pair of pipes, one JSON message per line."""

    def __init__(self, write, read):
        self.write_file, self.read_file = write, read
        self.messages = queue.Queue()
        self.done = threading.Event()
        self.next_id = 0
        threading.Thread(target=self._pump, daemon=True).start()

    def _pump(self):
        for line in self.read_file:
            self.messages.put(json.loads(line))
        self.messages.put(None)
        self.done.set()

    def send_raw(self, data: bytes):
        self.write_file.write(data)
        self.write_file.flush()

    def send(self, message):
        self.send_raw(json.dumps(message).encode() + b"\n")

    def notify(self, method, params=None):
        message = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            message["params"] = params
        self.send(message)

    def start(self, method, params=None):
        self.next_id += 1
        message = {"jsonrpc": "2.0", "id": self.next_id, "method": method}
        if params is not None:
            message["params"] = params
        self.send(message)
        return self.next_id

    def receive(self, timeout=TIMEOUT):
        return self.messages.get(timeout=timeout)

    def wait_for(self, request_id, timeout=TIMEOUT):
        deadline = time.monotonic() + timeout
        while True:
            message = self.receive(max(0.1, deadline - time.monotonic()))
            if message is None:
                raise AssertionError("the server closed its output")
            if message.get("id") == request_id:
                return message

    def request(self, method, params=None, timeout=TIMEOUT):
        return self.wait_for(self.start(method, params), timeout)

    def call(self, name, arguments=None, timeout=TIMEOUT):
        return self.request("tools/call", {"name": name, "arguments": arguments or {}}, timeout)

    def initialize(self, version="2025-06-18"):
        response = self.request("initialize", {"protocolVersion": version, "capabilities": {},
                                               "clientInfo": {"name": "test", "version": "0"}})
        self.notify("notifications/initialized")
        return response


class InProcess:
    """A Server running in a thread, connected by real OS pipes."""

    def __init__(self, test, roots, cache_dir, server_class=mcp.Server, **kwargs):
        to_server_r, to_server_w = os.pipe()
        from_server_r, from_server_w = os.pipe()
        self.server = server_class(os.fdopen(to_server_r, "rb"), os.fdopen(from_server_w, "wb", buffering=0),
                                   roots=roots, cache_dir=cache_dir, log=lambda text: None, **kwargs)
        self.thread = threading.Thread(target=self._serve, daemon=True)
        self.thread.start()
        self.client = Client(os.fdopen(to_server_w, "wb"), os.fdopen(from_server_r, "rb"))
        test.addCleanup(self.close)

    def _serve(self):
        try:
            self.server.serve()
        finally:
            self.server.writer.close()

    def close(self):
        try:
            self.client.write_file.close()
        except OSError:
            pass
        self.thread.join(TIMEOUT)
        self.server.reader.close()
        self.client.done.wait(TIMEOUT)
        self.client.read_file.close()


def fake_python(directory: Path, body: str):
    """An executable standing in for the child interpreter; it ignores the
    bootstrap arguments and runs `body` as a shell script."""
    path = directory / "fake-python"
    path.write_text("#!/bin/sh\n" + body)
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return str(path)


def alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    try:  # a zombie is dead for our purposes
        done = subprocess.run(["ps", "-o", "stat=", "-p", str(pid)], capture_output=True, text=True)
        return bool(done.stdout.strip()) and not done.stdout.strip().startswith("Z")
    except OSError:
        return True


class ProtocolBase(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="proofci-mcp-test-")).resolve()
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.root = self.tmp / "root"
        self.root.mkdir()
        self.cache = self.tmp / "cache"

    def serve(self, **kwargs):
        harness = InProcess(self, [self.root], self.cache, **kwargs)
        return harness.server, harness.client


class HandshakeTests(ProtocolBase):
    def test_initialize_negotiates_the_protocol_version(self):
        _server, client = self.serve()
        response = client.initialize("2025-06-18")
        result = response["result"]
        self.assertEqual(response["jsonrpc"], "2.0")
        self.assertEqual(result["protocolVersion"], "2025-06-18")
        self.assertEqual(result["capabilities"], {"tools": {"listChanged": False}})
        self.assertEqual(result["serverInfo"]["name"], "proofci")
        self.assertEqual(result["serverInfo"]["version"], proofci.__version__)
        self.assertIn("base branch", result["instructions"])
        # An unknown version gets the newest the server speaks.
        other = client.request("initialize", {"protocolVersion": "1999-01-01", "capabilities": {}})
        self.assertEqual(other["result"]["protocolVersion"], mcp.PROTOCOL_VERSIONS[0])

    def test_notifications_get_no_response_and_ping_answers(self):
        _server, client = self.serve()
        client.notify("notifications/initialized")
        client.notify("notifications/unknown", {})
        client.notify("notifications/cancelled", {"requestId": 999})
        ping_id = client.start("ping")
        message = client.receive()
        self.assertEqual(message, {"jsonrpc": "2.0", "id": ping_id, "result": {}})


class ErrorShapeTests(ProtocolBase):
    def test_unknown_method(self):
        _server, client = self.serve()
        response = client.request("resources/list")
        self.assertEqual(response["error"]["code"], -32601)
        self.assertNotIn("result", response)

    def test_malformed_json_and_invalid_messages(self):
        _server, client = self.serve()
        client.send_raw(b"{not json\n")
        self.assertEqual(client.receive()["error"]["code"], -32700)
        client.send_raw(b"\xff\xfe\n")
        message = client.receive()
        self.assertEqual((message["id"], message["error"]["code"]), (None, -32700))
        client.send({"jsonrpc": "1.0", "id": 5, "method": "ping"})
        self.assertEqual(client.receive()["error"]["code"], -32600)
        client.send([{"jsonrpc": "2.0", "id": 6, "method": "ping"}])
        self.assertEqual(client.receive()["error"]["code"], -32600)
        client.send({"jsonrpc": "2.0", "id": 7, "method": "ping", "params": [1]})
        self.assertEqual(client.receive(), {"jsonrpc": "2.0", "id": 7,
                                            "error": {"code": -32602, "message": "params must be an object"}})
        client.send_raw(b"\n   \n")  # blank lines are ignored
        self.assertEqual(client.request("ping")["result"], {})

    def test_unknown_tool_is_a_protocol_error(self):
        _server, client = self.serve()
        response = client.call("no-such-tool")
        self.assertEqual(response["error"]["code"], -32602)
        self.assertIn("dev", response["error"]["data"]["tools"])

    def test_invalid_arguments_are_a_tool_error_the_model_can_read(self):
        _server, client = self.serve()
        for arguments, message in (({"bogus": 1}, "arguments.bogus is not a known argument"),
                                   ({"category": "nope"}, "arguments.category must be one of"),
                                   ({"query": 3}, "arguments.query must be string")):
            result = client.call("capabilities", arguments)["result"]
            self.assertTrue(result["isError"])
            self.assertIn(message, result["structuredContent"]["error"])
            self.assertEqual(json.loads(result["content"][0]["text"]), result["structuredContent"])
        result = client.call("check", {"head": "."})["result"]
        self.assertTrue(result["isError"])
        self.assertIn("arguments.base is required", result["structuredContent"]["error"])


class ToolListTests(ProtocolBase):
    def check_schema(self, schema, where):
        self.assertIsInstance(schema, dict, where)
        kinds = schema.get("type")
        kinds = kinds if isinstance(kinds, list) else [kinds] if kinds else []
        for kind in kinds:
            self.assertIn(kind, ("object", "array", "string", "boolean", "integer", "number", "null"), where)
        if "object" in kinds and "properties" in schema:
            for name in schema.get("required", ()):
                self.assertIn(name, schema["properties"], where)
            for name, item in schema["properties"].items():
                self.check_schema(item, f"{where}.{name}")
        if "items" in schema:
            self.check_schema(schema["items"], f"{where}[]")
        if "enum" in schema:
            self.assertTrue(schema["enum"], where)
        json.dumps(schema)

    def test_every_tool_has_a_valid_schema(self):
        _server, client = self.serve()
        client.initialize()
        tools = client.request("tools/list")["result"]["tools"]
        self.assertEqual({tool["name"] for tool in tools}, EXPECTED_TOOLS)
        for tool in tools:
            self.assertTrue(tool["description"], tool["name"])
            self.assertEqual(tool["inputSchema"]["type"], "object", tool["name"])
            self.assertIs(tool["inputSchema"]["additionalProperties"], False, tool["name"])
            self.check_schema(tool["inputSchema"], tool["name"])
            self.check_schema(tool["outputSchema"], tool["name"] + " output")
            self.assertEqual(set(tool["annotations"]) >= {"readOnlyHint", "destructiveHint"}, True)
        try:
            import jsonschema
        except ImportError:
            return
        for tool in tools:
            jsonschema.Draft202012Validator.check_schema(tool["inputSchema"])
            jsonschema.Draft202012Validator.check_schema(tool["outputSchema"])

    def test_tools_wrap_cli_commands_that_exist(self):
        commands = set(cli.build_parser()._subparsers._group_actions[0].choices)
        self.assertLessEqual(EXPECTED_TOOLS, commands)


class ToolCallTests(ProtocolBase):
    def test_success_carries_the_document_and_its_text(self):
        _server, client = self.serve()
        client.initialize()
        result = client.call("capabilities", {"category": "commands"})["result"]
        self.assertFalse(result["isError"])
        structured = result["structuredContent"]
        self.assertEqual(structured["exit_code"], 0)
        self.assertEqual(structured["command"], ["capabilities", "--json", "--category=commands"])
        names = {command["name"] for command in structured["document"]["commands"]}
        self.assertIn("mcp", names)
        self.assertEqual(result["content"][0]["type"], "text")
        self.assertEqual(json.loads(result["content"][0]["text"]), structured)

    def test_skill_is_served_in_process(self):
        _server, client = self.serve()
        result = client.call("skill")["result"]
        self.assertFalse(result["isError"])
        self.assertEqual(result["structuredContent"]["text"],
                         (ROOT / "docs" / "skills" / "proofci" / "SKILL.md").read_text())
        result = client.call("skill", {"reference": "proving"})["result"]
        self.assertEqual(result["structuredContent"]["name"], "reference/proving.md")
        result = client.call("skill", {"reference": "../../etc/passwd"})["result"]
        self.assertTrue(result["isError"])

    def test_a_failed_command_is_a_tool_error_with_its_stderr(self):
        _server, client = self.serve()
        result = client.call("explain", {"repo": "."})["result"]   # no proofci.yaml in the root
        self.assertTrue(result["isError"])
        self.assertEqual(result["structuredContent"]["exit_code"], 2)
        self.assertIn("proofci", result["structuredContent"]["stderr"])

    def test_explain_a_report_document(self):
        _server, client = self.serve()
        report = json.loads(FIXTURE_REPORT.read_text())
        result = client.call("explain", {"report_document": report, "target": "fees"})["result"]
        self.assertFalse(result["isError"], result)
        document = result["structuredContent"]["document"]
        self.assertEqual(document["mode"], "report")
        self.assertEqual(document["target_filter"], "fees")
        # The scratch copy of the report is gone after the call.
        self.assertEqual(list((self.cache / "calls").iterdir()), [])


class SafetyTests(ProtocolBase):
    def test_paths_outside_the_roots_are_refused(self):
        outside = self.tmp / "outside"
        outside.mkdir()
        (self.root / "link").symlink_to(outside)
        _server, client = self.serve()
        for name, arguments in (("doctor", {"repo": str(outside)}),
                                ("doctor", {"repo": "link"}),          # a symlink out of the root
                                ("doctor", {"repo": "../outside"}),
                                ("dev", {"repo": "."  , "vendor": str(outside)}),
                                ("check", {"base": ".", "head": str(outside)}),
                                ("explain", {"report": str(FIXTURE_REPORT)}),
                                ("gaps", {"files": [str(FIXTURE_REPORT)]})):
            result = client.call(name, arguments)["result"]
            self.assertTrue(result["isError"], (name, arguments))
            self.assertIn("outside the server's roots", result["structuredContent"]["error"], (name, arguments))

    def test_repository_relative_arguments_cannot_leave_the_repository(self):
        _server, client = self.serve()
        for name in ("scan", "init"):
            result = client.call(name, {"package": "../.."})["result"]
            self.assertTrue(result["isError"])
            self.assertIn("leaves the repository", result["structuredContent"]["error"])
            result = client.call(name, {"package": "/etc"})["result"]
            self.assertIn("relative to the repository", result["structuredContent"]["error"])
        for field in ("package", "path"):
            result = client.call("local", {field: "../.."})["result"]
            self.assertTrue(result["isError"], field)
            self.assertIn("leaves the repository", result["structuredContent"]["error"])
            result = client.call("local", {field: "/etc"})["result"]
            self.assertIn("relative to the repository", result["structuredContent"]["error"])

    def test_children_never_see_ci_approval_and_start_in_the_private_cache(self):
        python = fake_python(self.tmp, 'printf \'{"approved":"%s","replay":"%s","cwd":"%s","args":"%s"}\' '
                                       '"$PROOFCI_POLICY_APPROVED" "$PROOFCI_REPLAY_BASE" "$PWD" "$*"\n')
        with mock.patch.dict(os.environ, {"PROOFCI_POLICY_APPROVED": "1", "PROOFCI_REPLAY_BASE": "abc"}):
            _server, client = self.serve(python=python)
            result = client.call("check", {"base": ".", "head": ".", "policy": "head"})["result"]
        document = result["structuredContent"]["document"]
        self.assertEqual(document["approved"], "")
        self.assertEqual(document["replay"], "")
        self.assertEqual(Path(document["cwd"]).resolve(), self.cache.resolve())
        self.assertIn("--policy=head", document["args"])
        self.assertEqual(result["structuredContent"]["verdict"], "passed")
        self.assertEqual(stat.S_IMODE(self.cache.stat().st_mode), 0o700)

    def test_flag_like_values_stay_values(self):
        python = fake_python(self.tmp, 'printf \'{"args":"%s"}\' "$*"\n')
        _server, client = self.serve(python=python)
        result = client.call("capabilities", {"query": "--help"})["result"]
        self.assertIn("--query=--help", result["structuredContent"]["document"]["args"])
        result = client.call("explain", {"target": "--report=/etc/passwd"})["result"]
        self.assertIn("-- --report=/etc/passwd", result["structuredContent"]["document"]["args"])

    def test_a_cache_dir_owned_by_someone_else_or_a_symlink_is_refused(self):
        target = self.tmp / "real"
        target.mkdir()
        link = self.tmp / "link-cache"
        link.symlink_to(target)
        with self.assertRaises(mcp.ToolError):
            mcp.Server(None, None, roots=[self.root], cache_dir=link)


class CancellationTests(ProtocolBase):
    def test_cancel_stops_the_child_process_group_and_suppresses_the_response(self):
        pids = self.tmp / "pids"
        python = fake_python(self.tmp, f'sleep 300 &\necho "$$ $!" > {pids}\nwait\n')
        _server, client = self.serve(python=python)
        client.initialize()
        call_id = client.start("tools/call", {"name": "capabilities", "arguments": {}})
        deadline = time.monotonic() + TIMEOUT
        while not (pids.is_file() and len(pids.read_text().split()) == 2):
            self.assertLess(time.monotonic(), deadline, "the child never started")
            time.sleep(0.05)
        shell, sleeper = map(int, pids.read_text().split())
        self.assertTrue(alive(sleeper))
        client.notify("notifications/cancelled", {"requestId": call_id, "reason": "user stopped it"})
        deadline = time.monotonic() + 15
        while alive(shell) or alive(sleeper):
            self.assertLess(time.monotonic(), deadline, "the child process group survived the cancellation")
            time.sleep(0.05)
        # The server is still responsive, and never answers the cancelled call.
        ping = client.request("ping")
        self.assertEqual(ping["result"], {})
        with self.assertRaises(queue.Empty):
            client.receive(timeout=1)

    def test_calls_in_flight_at_eof_are_still_answered(self):
        python = fake_python(self.tmp, 'sleep 1; printf \'{"ok":true}\'\n')
        harness = InProcess(self, [self.root], self.cache, python=python)
        call_id = harness.client.start("tools/call", {"name": "capabilities", "arguments": {}})
        harness.client.write_file.close()
        response = harness.client.wait_for(call_id)
        self.assertEqual(response["result"]["structuredContent"]["document"], {"ok": True})
        harness.thread.join(TIMEOUT)
        self.assertFalse(harness.thread.is_alive())


class WarmWorkspaceTests(ProtocolBase):
    """The server's side of the warm `dev` path, with a stand-in child that
    reports what `proofci dev --json` reports."""

    def test_one_workspace_per_repository_reused_across_calls(self):
        log = self.tmp / "calls.log"
        python = fake_python(self.tmp, (
            'for a in "$@"; do case "$prev" in --work-dir) work="$a";; esac; prev="$a"; done\n'
            f'echo "$work" >> {log}\n'
            'if [ -f "$work/state.json" ]; then t=reused; else t=rebuilt; mkdir -p "$work"; : > "$work/state.json"; fi\n'
            'printf \'{"ok":true,"errors":[],"cache":{"translation":"%s","key":"k"}}\' "$t"\n'))
        (self.root / "a").mkdir()
        (self.root / "b").mkdir()
        _server, client = self.serve(python=python)
        first = client.call("dev", {"repo": "a"})["result"]["structuredContent"]
        second = client.call("dev", {"repo": "a"})["result"]["structuredContent"]
        other = client.call("dev", {"repo": "b"})["result"]["structuredContent"]
        fresh = client.call("dev", {"repo": "a", "fresh": True})["result"]["structuredContent"]
        self.assertEqual(first["workspace"]["translation"], "rebuilt")
        self.assertFalse(first["workspace"]["warm"])
        self.assertTrue(second["workspace"]["warm"])
        self.assertEqual(second["workspace"]["calls"], 2)
        self.assertEqual(first["workspace"]["path"], second["workspace"]["path"])
        self.assertNotEqual(first["workspace"]["path"], other["workspace"]["path"])
        self.assertFalse(other["workspace"]["warm"])
        self.assertFalse(fresh["workspace"]["warm"])   # `fresh` discards the cache
        works = log.read_text().split()
        self.assertTrue(all(Path(w).is_relative_to(self.cache.resolve() / "dev") for w in works))


class EndToEndTests(unittest.TestCase):
    """Spawn `python -m proofci mcp` like a client would."""

    def setUp(self):
        self.cache = Path(tempfile.mkdtemp(prefix="proofci-mcp-e2e-"))
        self.addCleanup(shutil.rmtree, self.cache, True)
        env = dict(os.environ, PYTHONPATH=str(ROOT))
        self.process = subprocess.Popen(
            [sys.executable, "-m", "proofci", "mcp", "--root", str(ROOT), "--cache-dir", str(self.cache)],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=ROOT, env=env)
        self.addCleanup(self.stop)
        self.client = Client(self.process.stdin, self.process.stdout)

    def stop(self):
        try:
            self.process.stdin.close()
        except OSError:
            pass
        try:
            self.process.wait(TIMEOUT)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
        self.process.stdout.close()
        self.process.stderr.close()

    def test_capabilities_doctor_and_explain(self):
        init = self.client.initialize()
        self.assertEqual(init["result"]["serverInfo"]["version"], proofci.__version__)
        capabilities = self.client.call("capabilities", {"language": "typescript", "query": "for-of"})["result"]
        self.assertFalse(capabilities["isError"], capabilities)
        self.assertEqual(capabilities["structuredContent"]["document"]["version"], 1)
        doctor = self.client.call("doctor", {"repo": "examples/ts-bank"}, timeout=120)["result"]
        self.assertIn(doctor["structuredContent"]["exit_code"], (0, 1), doctor)
        self.assertFalse(doctor["isError"])
        self.assertEqual(doctor["structuredContent"]["document"]["version"], 1)
        explain = self.client.call("explain", {"repo": "examples/ts-bank"})["result"]
        self.assertFalse(explain["isError"], explain)
        self.assertEqual(explain["structuredContent"]["document"]["mode"], "repo")
        report = self.client.call("explain", {"report": str(FIXTURE_REPORT.relative_to(ROOT))})["result"]
        self.assertFalse(report["isError"], report)
        self.assertEqual(report["structuredContent"]["document"]["summary"]["status_counts"], {"unproven": 1})
        # Nothing but protocol messages reached stdout.
        self.process.stdin.close()
        self.assertEqual(self.process.wait(TIMEOUT), 0)


@unittest.skipUnless(os.environ.get("PROOFCI_TOOLCHAIN"), "needs the toolchain image")
class WarmDevInImage(unittest.TestCase):
    """Two `dev` calls through the server on a copy of an example: the first
    translates and assembles the workspace, the second (after an edit to
    Proofs.lean only) reuses it and returns the same verdicts."""

    EXAMPLE = "ts-bank"

    def test_second_dev_call_reuses_the_translation_and_agrees(self):
        tmp = Path(tempfile.mkdtemp(prefix="proofci-mcp-dev-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        repo = tmp / "repo"
        shutil.copytree(ROOT / "examples" / self.EXAMPLE, repo)
        cache = tmp / "cache"
        env = dict(os.environ, PYTHONPATH=str(ROOT))
        process = subprocess.Popen([sys.executable, "-m", "proofci", "mcp", "--root", str(tmp),
                                    "--cache-dir", str(cache)],
                                   stdin=subprocess.PIPE, stdout=subprocess.PIPE, cwd=tmp, env=env)
        self.addCleanup(process.wait, TIMEOUT)
        self.addCleanup(process.stdin.close)
        client = Client(process.stdin, process.stdout)
        client.initialize()
        cold = client.call("dev", {"repo": str(repo), "judge": True}, timeout=1800)["result"]
        self.assertFalse(cold["isError"], json.dumps(cold["structuredContent"])[:4000])
        proofs = repo / "proofci" / "Proofs.lean"
        proofs.write_text(proofs.read_text() + "\n-- an edit to the proofs only\n")
        warm = client.call("dev", {"repo": str(repo), "judge": True}, timeout=1800)["result"]
        self.assertFalse(warm["isError"], json.dumps(warm["structuredContent"])[:4000])
        cold_s, warm_s = cold["structuredContent"], warm["structuredContent"]
        self.assertEqual(cold_s["workspace"]["translation"], "rebuilt")
        self.assertEqual(warm_s["workspace"]["translation"], "reused")
        self.assertTrue(warm_s["workspace"]["warm"])
        self.assertEqual(cold_s["workspace"]["path"], warm_s["workspace"]["path"])
        same = ("ok", "errors", "unsupported", "guarantees")
        self.assertEqual({k: cold_s["document"][k] for k in same}, {k: warm_s["document"][k] for k in same})
        self.assertTrue(cold_s["document"]["ok"])
        self.assertTrue(all(g["verified"] for g in warm_s["document"]["guarantees"]))
        print(f"\nMCP dev on {self.EXAMPLE}: cold {cold_s['seconds']:.1f}s, warm {warm_s['seconds']:.1f}s",
              flush=True)


if __name__ == "__main__":
    unittest.main()
