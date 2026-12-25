"""`proofci mcp`: ProofCI's commands as Model Context Protocol tools over stdio.

    claude mcp add proofci -- proofci mcp

The server speaks JSON-RPC 2.0, one message per line (the MCP stdio
transport): `initialize`, `notifications/initialized`, `ping`, `tools/list`,
`tools/call` and `notifications/cancelled`. It needs no MCP SDK.

Each tool is a thin wrapper: it validates the arguments, turns them into the
command line of the matching `proofci` command with `--json`, runs that command
in a child process exactly as a person would, and returns the command's JSON
document as the tool's structured content together with its exit code. So a
`check` verdict through MCP is the CLI's verdict, byte for byte; nothing here
re-implements a command. Children run in their own process group, so a
`notifications/cancelled` stops the whole tree (Lean, Node, the Docker client).

Safety:
- every path argument must resolve (symlinks included) inside one of the
  server's roots (`--root`, default the working directory);
- the server picks every work, report and cache directory itself, under its
  private cache directory; a tool cannot name a file to write;
- children never inherit the runner-owned CI facts (`PROOFCI_POLICY_APPROVED`,
  `PROOFCI_REPLAY_*`), so a `check --policy head` here is never reported as
  maintainer-approved;
- the child interpreter starts in the server's cache directory, not in the
  repository, so a repository cannot shadow the `proofci` package.

The `dev` tool keeps one workspace per repository (and vendor directory) for
the server's lifetime. `proofci dev` caches the translated, assembled Lean
workspace there, keyed by the candidate's code, proofci.yaml, the vendored
dependencies and the toolchain; when only the proofs changed, the next call
reuses it and rebuilds just the proofs. Each `dev` result says whether the
translation was `reused` or `rebuilt` and why.
"""

import argparse
import hashlib
import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from . import __version__

PROTOCOL_VERSIONS = ("2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05")
SERVER_NAME = "proofci"

PARSE_ERROR = -32700
INVALID_REQUEST = -32600
METHOD_NOT_FOUND = -32601
INVALID_PARAMS = -32602
INTERNAL_ERROR = -32603

# Environment a child never inherits: facts only the CI runner may assert.
WITHHELD_ENV_PREFIXES = ("PROOFCI_REPLAY_",)
WITHHELD_ENV = ("PROOFCI_POLICY_APPROVED",)
STDERR_LIMIT = 20000
TERMINATE_GRACE = 10.0

INSTRUCTIONS = """\
ProofCI proves guarantees about TypeScript and Rust functions in Lean and gates pull requests on them.
Trust model: a guarantee is `verified` only when Lean proved it about the code's Lean view; `tested, not
proved` means only the comparison with the real runtime passed; `not compared` means no evidence. The
protected statements (proofci.yaml, Contract.lean, mutants) always come from the base branch, and any
policy change needs a maintainer's approval -- never weaken a guarantee or the policy to make a check pass.
Loop: `skill` (read SKILL.md once) -> `scan`/`suggest` -> write Contract.lean and Proofs.lean -> `dev`
(repeat until the proofs build; the second call reuses the translation) -> `dev` with judge=true ->
`check` (in the toolchain image) or `local` (on a host with Docker) -> `explain` the report -> `replay`
a reported behaviour difference."""


class ToolError(Exception):
    """Arguments a tool refuses; reported as a tool result with isError."""


class ProtocolError(Exception):
    def __init__(self, code, message, data=None):
        super().__init__(message)
        self.code, self.message, self.data = code, message, data


# --------------------------------------------------------------------- schemas
def _string(description, **extra):
    return {"type": "string", "description": description, **extra}


def _bool(description):
    return {"type": "boolean", "description": description}


def _object(properties, required=()):
    schema = {"type": "object", "properties": properties, "additionalProperties": False}
    if required:
        schema["required"] = list(required)
    return schema


REPO = _string("Repository checkout (absolute, or relative to the server's first root). Default: the first root.")
VENDOR = _string("Dependencies installed by `proofci fetch` (a directory inside the server's roots).")
ENVELOPE_SCHEMA = {
    "type": "object",
    "properties": {
        "command": {"type": "array", "items": {"type": "string"}},
        "exit_code": {"type": ["integer", "null"]},
        "document": {"description": "the command's JSON document, as `proofci <command> --json` prints it"},
        "stderr": {"type": "string"},
        "seconds": {"type": "number"},
    },
    "required": ["command", "exit_code", "document"],
}


def validate(schema, value, path="arguments"):
    """The JSON Schema subset the tool schemas use: type, properties,
    required, additionalProperties: false, enum, items, minimum."""
    kind = schema.get("type")
    kinds = kind if isinstance(kind, list) else [kind] if kind else []
    checks = {"object": lambda v: isinstance(v, dict), "array": lambda v: isinstance(v, list),
              "string": lambda v: isinstance(v, str), "boolean": lambda v: isinstance(v, bool),
              "integer": lambda v: isinstance(v, int) and not isinstance(v, bool),
              "number": lambda v: isinstance(v, (int, float)) and not isinstance(v, bool),
              "null": lambda v: v is None}
    if kinds and not any(checks[k](value) for k in kinds):
        raise ToolError(f"{path} must be {' or '.join(kinds)}")
    if "enum" in schema and value not in schema["enum"]:
        raise ToolError(f"{path} must be one of {', '.join(map(str, schema['enum']))}")
    if "minimum" in schema and isinstance(value, (int, float)) and value < schema["minimum"]:
        raise ToolError(f"{path} must be at least {schema['minimum']}")
    if isinstance(value, dict) and "properties" in schema:
        for name in schema.get("required", ()):
            if name not in value:
                raise ToolError(f"{path}.{name} is required")
        for name, item in value.items():
            if name not in schema["properties"]:
                if schema.get("additionalProperties") is False:
                    raise ToolError(f"{path}.{name} is not a known argument")
                continue
            validate(schema["properties"][name], item, f"{path}.{name}")
    if isinstance(value, list) and "items" in schema:
        for index, item in enumerate(value):
            validate(schema["items"], item, f"{path}[{index}]")


# ----------------------------------------------------------------------- tools
class Tool:
    def __init__(self, name, title, description, schema, build=None, run=None, read_only=True,
                 open_world=False, output_schema=ENVELOPE_SCHEMA):
        self.name, self.title, self.description, self.schema = name, title, description, schema
        self.build, self.run = build, run
        self.read_only, self.open_world, self.output_schema = read_only, open_world, output_schema

    def listing(self):
        return {"name": self.name, "title": self.title, "description": self.description,
                "inputSchema": self.schema, "outputSchema": self.output_schema,
                "annotations": {"title": self.title, "readOnlyHint": self.read_only,
                                "destructiveHint": False, "idempotentHint": self.read_only,
                                "openWorldHint": self.open_world}}


class Invocation:
    """One child command: its argv after `proofci`, the directories the server
    made for it, and the workspace lock it must hold."""

    def __init__(self, argv, scratch=None, lock=None, after=None):
        self.argv, self.scratch, self.lock, self.after = argv, scratch, lock, after


class Call:
    def __init__(self, request_id):
        self.id = request_id
        self.cancelled = threading.Event()
        self.process = None
        self.lock = threading.Lock()

    def cancel(self):
        self.cancelled.set()
        with self.lock:
            process = self.process
        if process is not None:
            _terminate(process)


def _terminate(process):
    """Stop a child's whole process group: SIGTERM (the Docker client proxies
    it to the container), then SIGKILL after a grace period."""
    if process.poll() is not None:
        return
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except (ProcessLookupError, PermissionError, OSError):
        return

    def reap():
        try:
            process.wait(TERMINATE_GRACE)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError, OSError):
                pass
    threading.Thread(target=reap, daemon=True).start()


class Server:
    def __init__(self, reader, writer, roots=None, cache_dir=None, python=None, max_workers=4,
                 log=lambda text: print(text, file=sys.stderr, flush=True)):
        self.reader, self.writer, self.log = reader, writer, log
        self.roots = [Path(r).resolve() for r in (roots or [Path.cwd()])]
        self.python = python or sys.executable
        self.cache_dir = Path(cache_dir) if cache_dir else default_cache_dir()
        self._prepare_cache()
        self.write_lock = threading.Lock()
        self.calls = {}
        self.calls_lock = threading.Lock()
        self.pool = ThreadPoolExecutor(max_workers=max_workers, thread_name_prefix="proofci-mcp")
        self.workspaces = {}
        self.workspaces_lock = threading.Lock()
        self.protocol_version = PROTOCOL_VERSIONS[0]
        self.tools = {tool.name: tool for tool in self._tools()}

    def _prepare_cache(self):
        self.cache_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
        if self.cache_dir.is_symlink() or self.cache_dir.stat().st_uid != os.getuid():
            raise ToolError(f"cache directory {self.cache_dir} is a symlink or belongs to another user")
        os.chmod(self.cache_dir, 0o700)
        self.cache_dir = self.cache_dir.resolve()
        for name in ("dev", "calls"):
            (self.cache_dir / name).mkdir(exist_ok=True)

    # ------------------------------------------------------------ transport
    def send(self, message):
        data = json.dumps(message, separators=(",", ":"), ensure_ascii=False).encode() + b"\n"
        with self.write_lock:
            self.writer.write(data)
            self.writer.flush()

    def reply(self, request_id, result):
        self.send({"jsonrpc": "2.0", "id": request_id, "result": result})

    def error(self, request_id, code, message, data=None):
        payload = {"code": code, "message": message}
        if data is not None:
            payload["data"] = data
        self.send({"jsonrpc": "2.0", "id": request_id, "error": payload})

    def serve(self):
        """Read until EOF. In-flight calls then finish and are answered (the
        MCP stdio shutdown: the client closes stdin and waits); SIGTERM or
        SIGINT instead stops every child at once."""
        try:
            while True:
                line = self.reader.readline()
                if not line:
                    break
                if not line.strip():
                    continue
                self.handle_line(line)
        except BaseException:
            self.cancel_all()
            raise
        finally:
            self.pool.shutdown(wait=True)

    def cancel_all(self):
        with self.calls_lock:
            calls = list(self.calls.values())
        for call in calls:
            call.cancel()

    def handle_line(self, line):
        try:
            message = json.loads(line)
        except (UnicodeDecodeError, ValueError) as error:
            self.error(None, PARSE_ERROR, f"parse error: {error}")
            return
        if isinstance(message, list):
            # JSON-RPC batches were removed from MCP in 2025-06-18.
            self.error(None, INVALID_REQUEST, "batches are not supported; send one message per line")
            return
        if not isinstance(message, dict) or message.get("jsonrpc") != "2.0":
            self.error(message.get("id") if isinstance(message, dict) else None,
                       INVALID_REQUEST, "not a JSON-RPC 2.0 message")
            return
        method = message.get("method")
        has_id = "id" in message
        request_id = message.get("id")
        if method is None:
            return  # a response to a request we never send; ignore
        if not isinstance(method, str) or (has_id and not isinstance(request_id, (str, int))) \
                or isinstance(request_id, bool):
            self.error(request_id if isinstance(request_id, (str, int)) else None,
                       INVALID_REQUEST, "invalid request")
            return
        params = message.get("params", {})
        if params is None:
            params = {}
        if not has_id:
            self.notification(method, params)
            return
        if not isinstance(params, dict):
            self.error(request_id, INVALID_PARAMS, "params must be an object")
            return
        try:
            if method == "tools/call":
                self.start_call(request_id, params)
                return
            self.reply(request_id, self.request(method, params))
        except ProtocolError as error:
            self.error(request_id, error.code, error.message, error.data)
        except Exception as error:  # noqa: BLE001 - never kill the server on one request
            self.log(f"proofci mcp: internal error in {method}: {error!r}")
            self.error(request_id, INTERNAL_ERROR, f"internal error: {error}")

    def notification(self, method, params):
        if method == "notifications/cancelled" and isinstance(params, dict):
            with self.calls_lock:
                call = self.calls.get(params.get("requestId"))
            if call is not None:
                call.cancel()
        # notifications/initialized and anything unknown need no answer.

    def request(self, method, params):
        if method == "initialize":
            requested = params.get("protocolVersion")
            self.protocol_version = requested if requested in PROTOCOL_VERSIONS else PROTOCOL_VERSIONS[0]
            return {"protocolVersion": self.protocol_version,
                    "capabilities": {"tools": {"listChanged": False}},
                    "serverInfo": {"name": SERVER_NAME, "title": "ProofCI", "version": __version__},
                    "instructions": INSTRUCTIONS}
        if method == "ping":
            return {}
        if method == "tools/list":
            return {"tools": [tool.listing() for tool in self.tools.values()]}
        raise ProtocolError(METHOD_NOT_FOUND, f"method not found: {method}")

    # ------------------------------------------------------------ tool calls
    def start_call(self, request_id, params):
        name = params.get("name")
        tool = self.tools.get(name) if isinstance(name, str) else None
        if tool is None:
            raise ProtocolError(INVALID_PARAMS, f"unknown tool: {name!r}",
                                {"tools": sorted(self.tools)})
        arguments = params.get("arguments") or {}
        call = Call(request_id)
        with self.calls_lock:
            if request_id in self.calls:
                raise ProtocolError(INVALID_REQUEST, f"request id {request_id!r} is already in flight")
            self.calls[request_id] = call
        self.pool.submit(self._finish_call, call, tool, arguments)

    def _finish_call(self, call, tool, arguments):
        try:
            result = self.call_tool(call, tool, arguments)
        except Exception as error:  # noqa: BLE001
            self.log(f"proofci mcp: {tool.name} failed: {error!r}")
            result = _tool_result({"error": f"internal error: {error}"}, True)
        finally:
            with self.calls_lock:
                self.calls.pop(call.id, None)
        if not call.cancelled.is_set():  # a cancelled request gets no response
            self.reply(call.id, result)

    def call_tool(self, call, tool, arguments):
        try:
            validate(tool.schema, arguments)
            if tool.run is not None:
                return _tool_result(tool.run(arguments), False)
            invocation = tool.build(arguments)
        except ToolError as error:
            return _tool_result({"error": str(error)}, True)
        try:
            if invocation.lock is not None:
                with invocation.lock:
                    envelope = self.execute(call, invocation)
            else:
                envelope = self.execute(call, invocation)
            if invocation.after is not None and envelope.get("exit_code") is not None:
                invocation.after(envelope)
        finally:
            if invocation.scratch is not None:
                shutil.rmtree(invocation.scratch, ignore_errors=True)
        failed = envelope["document"] is None or envelope["exit_code"] not in (0, 1)
        return _tool_result(envelope, failed)

    def child_env(self):
        env = {key: value for key, value in os.environ.items()
               if key not in WITHHELD_ENV and not key.startswith(WITHHELD_ENV_PREFIXES)}
        return env

    def execute(self, call, invocation):
        """Run `proofci <argv>` as a child and collect its JSON document."""
        package_parent = str(Path(__file__).resolve().parent.parent)
        bootstrap = ("import sys; sys.path[:] = [p for p in sys.path if p not in ('', '.')]; "
                     "sys.path.insert(0, sys.argv.pop(1)); "
                     "from proofci.cli import main; raise SystemExit(main(sys.argv[1:]))")
        command = [self.python, "-c", bootstrap, package_parent, *invocation.argv]
        started = time.monotonic()
        if call.cancelled.is_set():
            return {"command": invocation.argv, "exit_code": None, "document": None,
                    "stderr": "cancelled", "seconds": 0.0}
        process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, cwd=self.cache_dir, env=self.child_env(),
                                   start_new_session=True)
        with call.lock:
            call.process = process
        if call.cancelled.is_set():
            _terminate(process)
        stdout, stderr = process.communicate()
        with call.lock:
            call.process = None
        text = stdout.decode("utf-8", "replace")
        try:
            document = json.loads(text) if text.strip() else None
        except ValueError:
            document = None
        errors = stderr.decode("utf-8", "replace")
        if len(errors) > STDERR_LIMIT:
            errors = "… (truncated)\n" + errors[-STDERR_LIMIT:]
        if document is None and text.strip():
            errors = (errors + "\n" if errors else "") + text[-STDERR_LIMIT:]
        return {"command": invocation.argv, "exit_code": process.returncode, "document": document,
                "stderr": errors, "seconds": round(time.monotonic() - started, 3)}

    # ------------------------------------------------------------ paths
    def path(self, value, field, kind="dir"):
        if not isinstance(value, str) or not value:
            raise ToolError(f"{field} must be a non-empty path")
        path = Path(value).expanduser()
        if not path.is_absolute():
            path = self.roots[0] / path
        path = path.resolve()
        if not any(path == root or path.is_relative_to(root) for root in self.roots):
            raise ToolError(f"{field} {path} is outside the server's roots "
                            f"({', '.join(map(str, self.roots))}); start the server with --root to allow it")
        if kind == "dir" and not path.is_dir():
            raise ToolError(f"{field} {path} is not a directory")
        if kind == "file" and not path.is_file():
            raise ToolError(f"{field} {path} is not a file")
        return path

    def repo(self, arguments, field="repo"):
        return self.path(arguments.get(field, "."), field)

    @staticmethod
    def inside(repo, value, field):
        """A repository-relative directory argument (`package`, `crate`)."""
        if Path(value).is_absolute():
            raise ToolError(f"{field} must be relative to the repository")
        resolved = (repo / value).resolve()
        if not (resolved == repo or resolved.is_relative_to(repo)):
            raise ToolError(f"{field} {value!r} leaves the repository")
        return value

    def scratch(self):
        return Path(tempfile.mkdtemp(prefix="call-", dir=self.cache_dir / "calls"))

    def vendor(self, arguments, argv):
        if arguments.get("vendor"):
            argv += ["--vendor", str(self.path(arguments["vendor"], "vendor"))]

    # ------------------------------------------------------------ the tools
    def _tools(self):
        return [
            Tool("capabilities", "Capabilities",
                 "Supported and refused TypeScript/Rust constructs (with minimal snippets and refusal codes), "
                 "the Effect surface, and the CLI's commands. Local and read-only.",
                 _object({"language": {"type": "string", "enum": ["all", "typescript", "rust"]},
                          "category": {"type": "string",
                                       "enum": ["all", "supported", "refused", "effect", "commands"]},
                          "query": _string("Case-insensitive construct, code or reason substring.")}),
                 build=self._capabilities),
            Tool("doctor", "Doctor",
                 "Read-only diagnostics for the host (Python, git, Docker sandbox), the toolchain image and "
                 "the repository's adoption files. exit_code 1 means an error-severity check failed.",
                 _object({"repo": REPO, "image": _string("Toolchain image reference to inspect.")}),
                 build=self._doctor),
            Tool("skill", "Skill",
                 "The ProofCI agent skill shipped with this server's CLI: SKILL.md, or one reference "
                 "document (commands, contracts, proving, report, typescript-subset).",
                 _object({"reference": _string("Reference document name; omit for SKILL.md.")}),
                 run=self._skill,
                 output_schema={"type": "object",
                                "properties": {"name": {"type": "string"}, "text": {"type": "string"},
                                               "references": {"type": "array", "items": {"type": "string"}},
                                               "proofci_version": {"type": "string"}},
                                "required": ["name", "text"]}),
            Tool("init", "Init",
                 "Scaffold proofci.yaml, proofci/Contract.lean (placeholder guarantees that fail until "
                 "replaced), proofci/Proofs.lean and the CI workflow inside the repository. Never overwrites "
                 "a file. Use preview=true to see the plan without writing.",
                 _object({"repo": REPO,
                          "package": _string("TypeScript package directory (relative to repo)."),
                          "crate": _string("Rust library crate directory (relative to repo)."),
                          "targets": {"type": "array", "items": {"type": "string"},
                                      "description": "TypeScript file.ts::fn or Rust crate::function targets."},
                          "limit": {"type": "integer", "minimum": 1,
                                    "description": "How many ranked TypeScript candidates without targets."},
                          "vendor": VENDOR, "preview": _bool("Validate and print the plan; write nothing.")}),
                 build=self._init, read_only=False),
            Tool("scan", "Scan",
                 "TypeScript: which exported functions translate, with a fix-it hint for each refusal and the "
                 "translated signatures used to write contracts.",
                 _object({"repo": REPO, "package": _string("Package directory when there is no proofci.yaml."),
                          "vendor": VENDOR}),
                 build=self._scan),
            Tool("suggest", "Suggest",
                 "Ranked, advisory Lean guarantee candidates from translated TypeScript signatures. Writes "
                 "nothing; review every precondition before adopting one.",
                 _object({"repo": REPO,
                          "targets": {"type": "array", "items": {"type": "string"},
                                      "description": "file.ts::function targets (default: proofci.yaml's)."},
                          "vendor": VENDOR}),
                 build=self._suggest),
            Tool("dev", "Dev (proof rebuild)",
                 "Rebuild the proofs and return Lean's errors with file/line, plus (judge=true) each "
                 "guarantee's comparator verdict. Keeps a warm workspace per repository: when only "
                 "Proofs.lean/Contract.lean changed, the translation is reused (document.cache.translation). "
                 "Needs the toolchain (run the server inside the toolchain image).",
                 _object({"repo": REPO, "vendor": VENDOR,
                          "judge": _bool("Also run the CI comparator on each guarantee."),
                          "fresh": _bool("Discard the warm workspace and rebuild from scratch.")}),
                 build=self._dev, read_only=False),
            Tool("check", "Check",
                 "The CI check itself: verify the candidate checkout against the protected policy of the base "
                 "checkout. exit_code 0 passed, 1 a guarantee is not verified or the policy changed without "
                 "approval, 2 configuration/infrastructure error. Needs the toolchain image; on a host use "
                 "`local`.",
                 _object({"base": _string("Checkout holding the protected policy."),
                          "head": _string("Checkout of the candidate."),
                          "policy": {"type": "string", "enum": ["base", "head"],
                                     "description": "head trusts the candidate's own policy; never approved here."},
                          "vendor": VENDOR,
                          "bridge_timeout": {"type": "integer", "minimum": 1},
                          "bridge_budget": {"type": "integer", "minimum": 1}},
                         required=("base", "head")),
                 build=self._check),
            Tool("local", "Local check",
                 "Run the CI check on a git working tree inside the toolchain image with Docker (uncommitted "
                 "changes count), or with scan=true only translate, or with replay=PAYLOAD replay one "
                 "reported behaviour difference at pinned revisions. Same verdicts and exit codes as `check`.",
                 _object({"repo": REPO,
                          "base": _string("Git ref holding the protected policy (default: merge-base with the "
                                          "remote's default branch)."),
                          "policy": {"type": "string", "enum": ["base", "head"]},
                          "image": _string("Toolchain image (default $PROOFCI_IMAGE or proofci-toolchain:dev)."),
                          "scan": _bool("Only translate."),
                          "package": _string("With scan: package directory when there is no proofci.yaml."),
                          "fetch": _bool("Install dependencies first (needs network)."),
                          "path": _string("Repository-relative directory holding proofci.yaml."),
                          "head": _string("With replay: pinned candidate git ref."),
                          "replay": _string("A report's replay payload.")}),
                 build=self._local, open_world=True),
            Tool("replay", "Replay",
                 "Replay one embedded TypeScript behaviour difference exactly, on checkouts of the pinned base "
                 "and candidate commits (in the toolchain image). exit_code 0 reproduced, 1 not reproduced or "
                 "diverges differently. On a host, use `local` with replay instead.",
                 _object({"base": _string("Checkout of the pinned base commit."),
                          "head": _string("Checkout of the pinned candidate commit."),
                          "payload": _string("The report's copy-safe replay payload."),
                          "vendor": VENDOR},
                         required=("base", "head", "payload")),
                 build=self._replay),
            Tool("explain", "Explain",
                 "Explain a check report (pass report as a path or report_document as the JSON object), or "
                 "statically explain the repository's guarantees, placeholders, policy flags and contract "
                 "quality. Optionally focus on one target, guarantee, function or theorem.",
                 _object({"repo": REPO, "target": _string("Target, guarantee, function or theorem."),
                          "report": _string("Path to a report JSON inside the server's roots."),
                          "report_document": {"type": "object",
                                              "description": "A report document, e.g. a check result's document."}}),
                 build=self._explain),
            Tool("gaps", "Gaps",
                 "Aggregate proofci/gaps.jsonl logs (what the skill missed) into ranked rows.",
                 _object({"repo": REPO,
                          "files": {"type": "array", "items": {"type": "string"},
                                    "description": "gaps.jsonl files (default: <repo>/proofci/gaps.jsonl)."}}),
                 build=self._gaps),
        ]

    def _capabilities(self, a):
        argv = ["capabilities", "--json"]
        for name in ("language", "category", "query"):
            if a.get(name) is not None:
                argv.append(f"--{name}={a[name]}")
        return Invocation(argv)

    def _doctor(self, a):
        argv = ["doctor", "--json", "--repo", str(self.repo(a))]
        if a.get("image"):
            argv.append(f"--image={a['image']}")
        return Invocation(argv)

    def _skill(self, a):
        from . import skill
        try:
            document = skill.document(a.get("reference"))
        except skill.SkillError as error:
            raise ToolError(str(error)) from None
        return {key: document[key] for key in ("name", "text", "references", "proofci_version")}

    def _init(self, a):
        repo = self.repo(a)
        scratch = self.scratch()
        argv = ["init", "--json", "--repo", str(repo), "--work-dir", str(scratch)]
        for name in ("package", "crate"):
            if a.get(name):
                argv.append(f"--{name}={self.inside(repo, a[name], name)}")
        if a.get("targets"):
            argv.append(f"--targets={','.join(a['targets'])}")
        if a.get("limit") is not None:
            argv.append(f"--limit={a['limit']}")
        self.vendor(a, argv)
        if a.get("preview"):
            argv.append("--preview")
        return Invocation(argv, scratch=scratch)

    def _scan(self, a):
        repo = self.repo(a)
        scratch = self.scratch()
        argv = ["scan", "--json", "--repo", str(repo), "--work-dir", str(scratch)]
        if a.get("package"):
            argv.append(f"--package={self.inside(repo, a['package'], 'package')}")
        self.vendor(a, argv)
        return Invocation(argv, scratch=scratch)

    def _suggest(self, a):
        scratch = self.scratch()
        argv = ["suggest", "--json", "--repo", str(self.repo(a)), "--work-dir", str(scratch)]
        argv += [f"--target={target}" for target in a.get("targets") or ()]
        self.vendor(a, argv)
        return Invocation(argv, scratch=scratch)

    def dev_workspace(self, repo, vendor):
        key = hashlib.sha256(f"{repo}\0{vendor or ''}".encode()).hexdigest()[:16]
        work = self.cache_dir / "dev" / key
        with self.workspaces_lock:
            entry = self.workspaces.setdefault(str(work), {
                "path": str(work), "repo": str(repo), "vendor": str(vendor) if vendor else None,
                "lock": threading.Lock(), "calls": 0, "key": None})
        return work, entry

    def _dev(self, a):
        repo = self.repo(a)
        vendor = self.path(a["vendor"], "vendor") if a.get("vendor") else None
        work, entry = self.dev_workspace(repo, vendor)
        argv = ["dev", "--json", "--repo", str(repo), "--work-dir", str(work)]
        if vendor:
            argv += ["--vendor", str(vendor)]
        if a.get("judge"):
            argv.append("--judge")
        fresh = bool(a.get("fresh"))

        def before_and_after(envelope):
            cache = (envelope.get("document") or {}).get("cache") or {}
            entry["calls"] += 1
            entry["key"] = cache.get("key", entry["key"])
            envelope["workspace"] = {"path": entry["path"], "calls": entry["calls"],
                                     "translation": cache.get("translation"),
                                     "warm": cache.get("translation") == "reused"}
            if cache.get("reason"):
                envelope["workspace"]["reason"] = cache["reason"]

        class FreshLock:
            """Hold the workspace lock, and discard the cache inside it."""
            def __enter__(self_inner):
                entry["lock"].acquire()
                if fresh:
                    shutil.rmtree(work, ignore_errors=True)
                    entry["key"] = None

            def __exit__(self_inner, *exc):
                entry["lock"].release()

        return Invocation(argv, lock=FreshLock(), after=before_and_after)

    def _check(self, a):
        scratch = self.scratch()
        argv = ["check", "--json", "--base", str(self.path(a["base"], "base")),
                "--head", str(self.path(a["head"], "head")), f"--policy={a.get('policy', 'base')}",
                "--work-dir", str(scratch)]
        self.vendor(a, argv)
        for name in ("bridge_timeout", "bridge_budget"):
            if a.get(name) is not None:
                argv.append(f"--{name.replace('_', '-')}={a[name]}")
        return Invocation(argv, scratch=scratch, after=_verdict)

    def _local(self, a):
        repo = self.repo(a)
        argv = ["local", "--json", "--repo", str(repo)]
        for name in ("base", "policy", "image", "package", "path", "head", "replay"):
            if a.get(name):
                # Repository-relative directories stay inside the repository, as for init and scan.
                value = self.inside(repo, a[name], name) if name in ("package", "path") else a[name]
                argv.append(f"--{name}={value}")
        for name in ("scan", "fetch"):
            if a.get(name):
                argv.append(f"--{name}")
        return Invocation(argv, after=None if a.get("scan") or a.get("replay") else _verdict)

    def _replay(self, a):
        scratch = self.scratch()
        argv = ["replay", "--json", "--base", str(self.path(a["base"], "base")),
                "--head", str(self.path(a["head"], "head")), f"--payload={a['payload']}",
                "--work-dir", str(scratch)]
        self.vendor(a, argv)
        return Invocation(argv, scratch=scratch)

    def _explain(self, a):
        argv = ["explain", "--json", "--repo", str(self.repo(a))]
        scratch = None
        if a.get("report") and a.get("report_document") is not None:
            raise ToolError("pass report or report_document, not both")
        if a.get("report"):
            argv += ["--report", str(self.path(a["report"], "report", kind="file"))]
        elif a.get("report_document") is not None:
            scratch = self.scratch()
            report = scratch / "report.json"
            report.write_text(json.dumps(a["report_document"]))
            argv += ["--report", str(report)]
        if a.get("target"):
            argv += ["--", a["target"]]
        return Invocation(argv, scratch=scratch)

    def _gaps(self, a):
        repo = self.repo(a)
        files = [str(self.path(str(repo / f) if not Path(f).is_absolute() else f, "files", kind="file"))
                 for f in a.get("files") or ()]
        if not files:
            default = repo / "proofci" / "gaps.jsonl"
            files = [str(self.path(str(default), "files", kind="file"))]
        return Invocation(["gaps", "--json", *files])


def _verdict(envelope):
    envelope["verdict"] = {0: "passed", 1: "failed"}.get(envelope["exit_code"], "error")


def _tool_result(structured, is_error):
    return {"content": [{"type": "text", "text": json.dumps(structured, indent=2, ensure_ascii=False)}],
            "structuredContent": structured, "isError": bool(is_error)}


def default_cache_dir():
    configured = os.environ.get("PROOFCI_MCP_CACHE")
    if configured:
        return Path(configured)
    return Path(tempfile.gettempdir()) / f"proofci-mcp-{os.getuid()}"


def main(argv=None):
    parser = argparse.ArgumentParser(prog="proofci mcp")
    parser.add_argument("--root", action="append", type=Path, default=None)
    parser.add_argument("--cache-dir", type=Path, default=None)
    args = parser.parse_args(argv)
    return serve_stdio(args.root, args.cache_dir)


def serve_stdio(roots=None, cache_dir=None):
    """Serve on this process's stdin/stdout. File descriptor 1 is moved aside
    for the protocol and pointed at stderr, so nothing else in the process
    (a stray print, an inherited child) can corrupt the message stream."""
    sys.stdout.flush()
    protocol = os.fdopen(os.dup(1), "wb", buffering=0)
    os.dup2(2, 1)
    sys.stdout = sys.stderr
    reader = sys.stdin.buffer

    def stop(signum, _frame):
        raise SystemExit(128 + signum)
    signal.signal(signal.SIGTERM, stop)
    try:
        server = Server(reader, protocol, roots=roots, cache_dir=cache_dir)
    except (OSError, ToolError) as error:
        print(f"proofci: {error}", file=sys.stderr)
        return 2
    try:
        server.serve()
    except KeyboardInterrupt:
        return 130
    return 0


__all__ = ["Server", "main", "serve_stdio", "validate", "PROTOCOL_VERSIONS"]
