"""Exact replay of one recorded TypeScript behaviour difference.

The report embeds the generated input and, for async code, both sides' effect
traces as compressed JSON. This module validates that data as inert data,
checks out the two pinned commits, and runs only the recorded comparison in
the same sandboxed Node harness. Nothing in the payload is executed.
"""

import base64
import json
import math
import posixpath
import re
import shlex
import types
import zlib
from pathlib import Path

PREFIX = "pcr1."
MAX_TOKEN = 60000
MAX_JSON = 2 * 1024 * 1024
_TARGET = re.compile(r"^[A-Za-z0-9_./-]+::[A-Za-z_$][A-Za-z0-9_$]*(?:\.[A-Za-z_$][A-Za-z0-9_$]*)*$")
_NAME = re.compile(r"^[A-Za-z_$][A-Za-z0-9_$]*(?:\.[A-Za-z_$][A-Za-z0-9_$]*)*$")
_ENCODING = "__proofciValue"
_ENCODING_TAGS = {"undefined", "bigint", "number", "decimal", "map", "set", "object", "error"}
_EFFECT_ID = re.compile(r"^[a-z][A-Za-z0-9_]{0,63}$")
# A `decode:`/`encode:` entry's schema constant, and the `Schema` members that use one.
_SCHEMA_NAME = re.compile(r"^[A-Za-z_$][A-Za-z0-9_$]{0,127}$")
_SCHEMA_MEMBERS = ("decodeUnknownEffect", "decodeEffect", "encodeUnknownEffect", "encodeEffect")
_TOP_LEVEL = {
    "version", "target", "package", "basePackage", "input", "inputText", "baseOutcome",
    "headOutcome", "signature", "baseTrace", "headTrace", "files", "imports", "effects",
    "services", "effectsUsed",
}
_REQUIRED = {
    "version", "target", "package", "input", "baseOutcome", "headOutcome", "signature",
    "files", "imports",
}


_COMMIT = re.compile(r"^[0-9a-f]{40}$")
# Docker/OCI image references, restricted to a printable single token shape.
# Either a tag or a sha256 digest (or both) is fine; whitespace, shell syntax,
# substitutions and non-digest algorithms never are.
_IMAGE = re.compile(
    r"^(?:[A-Za-z0-9](?:[A-Za-z0-9.-]{0,252}[A-Za-z0-9])?(?::[0-9]{1,5})?/)?"
    r"[a-z0-9]+(?:[._-][a-z0-9]+)*(?:/[a-z0-9]+(?:[._-][a-z0-9]+)*)*"
    r"(?::[A-Za-z0-9_][A-Za-z0-9._-]{0,127})?"
    r"(?:@sha256:[0-9a-f]{64})?$"
)


def repository_path(value):
    """Normalize a user/action supplied repository subdirectory without letting it escape."""
    if value in (None, ""):
        return "."
    if not isinstance(value, str) or len(value) > 500:
        raise ReplayError("the replay repository path is invalid")
    if any(ord(char) < 32 or ord(char) == 127 for char in value) or "\\" in value:
        raise ReplayError("the replay repository path is unsafe")
    if value.startswith(("/", "~")) or posixpath.isabs(value):
        raise ReplayError("the replay repository path is unsafe")
    normalized = posixpath.normpath(value)
    if normalized == ".." or normalized.startswith("../"):
        raise ReplayError("the replay repository path leaves the repository")
    return normalized


def validate_context(context: dict) -> dict:
    """The trusted, structured facts a copyable replay command may use."""
    if not isinstance(context, dict):
        raise ReplayError("the replay command context is missing")
    base, head, image = context.get("base"), context.get("head"), context.get("image")
    if not isinstance(base, str) or not _COMMIT.fullmatch(base):
        raise ReplayError("the replay command context has no exact pinned base commit")
    if not isinstance(head, str) or not _COMMIT.fullmatch(head):
        raise ReplayError("the replay command context has no exact pinned head commit")
    if not isinstance(image, str) or len(image) > 500 or not _IMAGE.fullmatch(image):
        raise ReplayError("the replay command context has an unsafe toolchain image reference")
    policy = context.get("policy", "base")
    if policy not in ("base", "head"):
        raise ReplayError("the replay command context has an invalid policy choice")
    provenance = context.get("image_provenance", "unknown")
    if provenance not in ("verified", "override", "unknown"):
        raise ReplayError("the replay command context has invalid image provenance")
    return {
        "base": base, "head": head, "image": image, "policy": policy,
        "path": repository_path(context.get("path", ".")),
        "image_provenance": provenance,
    }


def command_for(token: str, context: dict) -> str:
    """Build the copyable command from validated structured fields alone.

    The payload is decoded and validated before it is quoted. A report-supplied
    command string is never consulted here or rendered by the summary.
    """
    decode(token)
    trusted = validate_context(context)
    parts = [
        "proofci", "local", "--repo", ".",
        "--replay", shlex.quote(token),
        "--base", trusted["base"], "--head", trusted["head"],
        "--image", shlex.quote(trusted["image"]),
    ]
    if trusted["path"] != ".":
        parts += ["--path", shlex.quote(trusted["path"])]
    if trusted["policy"] == "head":
        parts += ["--policy", "head"]
    parts.append("--fetch")
    return " ".join(parts)


class ReplayError(ValueError):
    """The embedded replay evidence is absent, malformed, or unsafe to use."""


def encode(payload: dict) -> str:
    """Compact, copy-safe text for a validated replay payload."""
    validate(payload)
    raw = json.dumps(payload, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode()
    if len(raw) > MAX_JSON:
        raise ReplayError("the replay evidence expands beyond the size limit")
    token = PREFIX + base64.b85encode(zlib.compress(raw, 9)).decode("ascii")
    if len(token) > MAX_TOKEN:
        raise ReplayError("the replay evidence is too large to paste safely")
    return token


def decode(token: str) -> dict:
    if not isinstance(token, str) or not token.startswith(PREFIX) or len(token) > MAX_TOKEN:
        raise ReplayError("the replay evidence is missing or too large to paste safely")
    body = token[len(PREFIX):]
    if not re.fullmatch(r"[A-Za-z0-9!#$%&()*+\-;<=>?@^_`{|}~]+", body or ""):
        raise ReplayError("the replay evidence is not in the expected copy-safe encoding")
    try:
        compressed = base64.b85decode(body.encode("ascii"))
        inflater = zlib.decompressobj()
        raw = inflater.decompress(compressed, MAX_JSON + 1)
        if not inflater.eof or inflater.unconsumed_tail or inflater.unused_data or len(raw) > MAX_JSON:
            raise ReplayError("the replay evidence expands beyond the size limit")
        payload = json.loads(raw)
    except ReplayError:
        raise
    except Exception as error:
        raise ReplayError(f"the replay evidence could not be decoded: {error}") from error
    validate(payload)
    return payload


def _relative(path, what, dot=True):
    """A canonical repository-relative POSIX path, never host-absolute or escaping."""
    if not isinstance(path, str) or not path or len(path) > 500:
        raise ReplayError(f"the replay evidence has an invalid {what}")
    if any(ord(char) < 32 or ord(char) == 127 for char in path) or "\\" in path:
        raise ReplayError(f"the replay evidence has an unsafe {what}")
    if path.startswith(("/", "~")) or posixpath.isabs(path):
        raise ReplayError(f"the replay evidence has an unsafe {what}")
    if dot and path == ".":
        return path
    parts = path.split("/")
    if ((not dot and path == ".") or any(part in ("", ".", "..") for part in parts)
            or posixpath.normpath(path) != path):
        raise ReplayError(f"the replay evidence has an unsafe {what}")
    return path


def _integer_representable(value):
    """Whether a JSON integer denotes exactly the same IEEE-754 binary64 value."""
    try:
        as_double = float(value)
    except OverflowError:
        return False
    return math.isfinite(as_double) and int(as_double) == value


def _encoded(value, depth=0):
    """Validate the self-describing JavaScript value encoding replay decodes."""
    if depth > 24:
        raise ReplayError("the replay evidence is nested too deeply")
    if isinstance(value, dict):
        if len(value) > 200:
            raise ReplayError("the replay evidence has an oversized object")
        if _ENCODING in value:
            tag = value.get(_ENCODING)
            if not isinstance(tag, str) or tag not in _ENCODING_TAGS:
                raise ReplayError("the replay evidence uses an unsupported encoded value")
            if tag == "undefined":
                if set(value) != {_ENCODING}:
                    raise ReplayError("the replay evidence has a malformed encoded undefined")
                return
            if set(value) != {_ENCODING, "value"}:
                raise ReplayError("the replay evidence has a malformed encoded value")
            item = value["value"]
            if tag == "bigint":
                if not isinstance(item, str) or not re.fullmatch(r"-?\d{1,2000}", item):
                    raise ReplayError("the replay evidence has a malformed encoded bigint")
            elif tag == "number":
                if item not in ("-0", "NaN", "Infinity", "-Infinity"):
                    raise ReplayError("the replay evidence has a malformed special number")
            elif tag == "decimal":
                if not isinstance(item, str) or len(item) > 2000:
                    raise ReplayError("the replay evidence has a malformed encoded decimal")
            elif tag == "error":
                if (not isinstance(item, list) or len(item) != 2
                        or any(not isinstance(part, str) for part in item)):
                    raise ReplayError("the replay evidence has a malformed encoded error")
                if len(item[0]) > 300:
                    raise ReplayError("the replay evidence has an oversized encoded error name")
            elif tag in ("map", "set", "object"):
                if not isinstance(item, list) or len(item) > 500:
                    raise ReplayError("the replay evidence has an oversized encoded container")
                if tag == "object":
                    keys = [entry[0] for entry in item
                            if isinstance(entry, list) and len(entry) == 2 and isinstance(entry[0], str)]
                    if len(keys) != len(item) or len(set(keys)) != len(keys):
                        raise ReplayError("the replay evidence has duplicate or invalid object keys")
                for entry in item:
                    if tag == "set":
                        _encoded(entry, depth + 1)
                        continue
                    if not isinstance(entry, list) or len(entry) != 2:
                        raise ReplayError("the replay evidence has a malformed encoded entry")
                    if tag == "object" and (not isinstance(entry[0], str) or len(entry[0]) > 300):
                        raise ReplayError("the replay evidence has an invalid object key")
                    if tag == "map":
                        _encoded(entry[0], depth + 1)
                    _encoded(entry[1], depth + 1)
            return
        for key, item in value.items():
            if not isinstance(key, str) or len(key) > 300:
                raise ReplayError("the replay evidence has an invalid object key")
            _encoded(item, depth + 1)
    elif isinstance(value, list):
        if len(value) > 500:
            raise ReplayError("the replay evidence has an oversized array")
        for item in value:
            _encoded(item, depth + 1)
    elif isinstance(value, str):
        if len(value) > 20000:
            raise ReplayError("the replay evidence has an oversized string")
    elif isinstance(value, bool) or value is None:
        return
    elif isinstance(value, int):
        if not _integer_representable(value):
            raise ReplayError("the replay evidence contains a number JavaScript cannot represent exactly")
    elif isinstance(value, float):
        if not math.isfinite(value):
            raise ReplayError("the replay evidence contains a non-finite raw number")
    else:
        raise ReplayError("the replay evidence contains a value JSON cannot safely carry")


def _bounded_json(value, depth=0):
    if depth > 24:
        raise ReplayError("the replay evidence is nested too deeply")
    if isinstance(value, dict):
        if len(value) > 200:
            raise ReplayError("the replay evidence has an oversized object")
        for key, item in value.items():
            if not isinstance(key, str) or len(key) > 300:
                raise ReplayError("the replay evidence has an invalid object key")
            _bounded_json(item, depth + 1)
    elif isinstance(value, list):
        if len(value) > 500:
            raise ReplayError("the replay evidence has an oversized array")
        for item in value:
            _bounded_json(item, depth + 1)
    elif isinstance(value, str):
        if len(value) > 20000:
            raise ReplayError("the replay evidence has an oversized string")
    elif isinstance(value, bool) or value is None:
        return
    elif isinstance(value, int):
        if not _integer_representable(value):
            raise ReplayError("the replay evidence contains a number JavaScript cannot represent exactly")
    elif isinstance(value, float):
        if not math.isfinite(value):
            raise ReplayError("the replay evidence contains a non-finite raw number")
    else:
        raise ReplayError("the replay evidence contains a value JSON cannot safely carry")


def _trace(value, name):
    if value is None:
        return []
    if not isinstance(value, list) or len(value) > 300:
        raise ReplayError(f"the replay evidence has an invalid {name}")
    for call in value:
        if not isinstance(call, dict) or set(call) - {"id", "args", "answer", "turns"}:
            raise ReplayError(f"the replay evidence has an invalid call in {name}")
        if not _NAME.fullmatch(str(call.get("id", ""))):
            raise ReplayError(f"the replay evidence has an invalid call in {name}")
        args = call.get("args", [])
        if not isinstance(args, list) or len(args) > 30:
            raise ReplayError(f"the replay evidence has invalid call arguments in {name}")
        for arg in args:
            _encoded(arg)
        answer = call.get("answer")
        if answer is not None:
            if (not isinstance(answer, dict)
                    or sum(k in answer for k in ("value", "failed", "reject")) != 1
                    or set(answer) - {"value", "failed", "reject", "kind", "sync"}):
                raise ReplayError(f"the replay evidence has an invalid effect answer in {name}")
            if "sync" in answer and ("reject" not in answer or answer["sync"] is not True):
                raise ReplayError(f"the replay evidence has an invalid synchronous throw mark in {name}")
            if "reject" in answer:
                reject = answer["reject"]
                encoded_error = isinstance(reject, dict) and reject.get(_ENCODING) == "error"
                if not isinstance(answer.get("kind"), str) or len(answer["kind"]) > 300:
                    raise ReplayError(f"the replay evidence has an invalid error kind in {name}")
                if encoded_error:
                    _encoded(reject)
                    if reject["value"][0] != answer["kind"]:
                        raise ReplayError(f"the replay evidence has an inconsistent error kind in {name}")
                elif not isinstance(reject, str):
                    raise ReplayError(f"the replay evidence has an invalid error rejection in {name}")
            else:
                _encoded(answer.get("value" if "value" in answer else "failed"))
        turns = call.get("turns", 0)
        if not isinstance(turns, int) or isinstance(turns, bool) or not 0 <= turns <= 2:
            raise ReplayError(f"the replay evidence has an invalid effect timing in {name}")
        _bounded_json(call)
    return value


def validate(payload: dict):
    """Fail closed unless the payload is exactly the inert shape replay consumes."""
    if not isinstance(payload, dict) or payload.get("version") != 1:
        raise ReplayError("the replay evidence version is not supported")
    if set(payload) - _TOP_LEVEL or _REQUIRED - set(payload):
        raise ReplayError("the replay evidence does not have the required replay fields")
    target = payload.get("target")
    if not isinstance(target, str) or not _TARGET.fullmatch(target) or target.count("::") != 1:
        raise ReplayError("the replay evidence has an invalid target")
    target_file, _, target_name = target.partition("::")
    _relative(target_file, "target source path", dot=False)
    if not _NAME.fullmatch(target_name):
        raise ReplayError("the replay evidence has an invalid target")
    _relative(payload.get("package"), "package directory")
    if payload.get("basePackage") is not None:
        _relative(payload.get("basePackage"), "base package directory")
    signature = payload.get("signature")
    if not isinstance(signature, dict) or not isinstance(signature.get("params"), list) or len(signature["params"]) > 30:
        raise ReplayError("the replay evidence has an invalid function signature")
    if set(signature) - {"file", "exported", "name", "lean", "params", "result", "async", "overloads", "dbl",
                         "baseName", "baseFile", "local", "broad"}:
        raise ReplayError("the replay evidence has an invalid function signature")
    if not isinstance(signature.get("file"), str) or not isinstance(signature.get("name"), str):
        raise ReplayError("the replay evidence has an invalid function signature")
    if "result" in signature and not isinstance(signature["result"], dict):
        raise ReplayError("the replay evidence has an invalid function signature")
    if any(not isinstance(param, dict) for param in signature["params"]):
        raise ReplayError("the replay evidence has an invalid function signature")
    for key in ("exported", "async", "broad"):
        if key in signature and not isinstance(signature[key], bool):
            raise ReplayError("the replay evidence has an invalid function signature")
    if "overloads" in signature and (not isinstance(signature["overloads"], list) or len(signature["overloads"]) > 10):
        raise ReplayError("the replay evidence has an invalid function signature")
    _relative(signature["file"], "signature source path", dot=False)
    if "baseFile" in signature:
        _relative(signature["baseFile"], "base signature source path", dot=False)
    if signature["file"] != target_file:
        raise ReplayError("the replay evidence signature does not match its target")
    if not _NAME.fullmatch(signature["name"].split("#")[-1]):
        raise ReplayError("the replay evidence has an invalid function signature")
    if "async" in signature and not isinstance(signature["async"], bool):
        raise ReplayError("the replay evidence has an invalid function signature")
    if not isinstance(payload.get("input"), list) or len(payload["input"]) != len(signature["params"]):
        raise ReplayError("the replay input does not match the recorded signature")
    for item in payload["input"]:
        _encoded(item)
    for key in ("baseOutcome", "headOutcome"):
        if not isinstance(payload.get(key), str) or len(payload[key]) > 5000:
            raise ReplayError(f"the replay evidence has an invalid {key}")
    for key in ("inputText",):
        if key in payload and (not isinstance(payload[key], str) or len(payload[key]) > 20000):
            raise ReplayError(f"the replay evidence has an invalid {key}")
    files = payload.get("files")
    if not isinstance(files, list) or len(files) > 500:
        raise ReplayError("the replay evidence has invalid source metadata")
    for path in files:
        _relative(path, "source path", dot=False)
    imports = payload.get("imports")
    if not isinstance(imports, dict) or len(imports) > 1000:
        raise ReplayError("the replay evidence has invalid import metadata")
    for source, targets in imports.items():
        _relative(source, "import source", dot=False)
        if not isinstance(targets, dict) or len(targets) > 200:
            raise ReplayError("the replay evidence has invalid import metadata")
        for specifier, resolved in targets.items():
            if (not isinstance(specifier, str) or len(specifier) > 500
                    or any(ord(char) < 32 or ord(char) == 127 for char in specifier)
                    or not isinstance(resolved, (str, type(None)))):
                raise ReplayError("the replay evidence has invalid import metadata")
            if isinstance(resolved, str):
                _relative(resolved, "resolved import", dot=False)
    base_trace = _trace(payload.get("baseTrace"), "base effect trace")
    head_trace = _trace(payload.get("headTrace"), "pull request effect trace")
    if signature.get("async") and (payload.get("baseTrace") is None or payload.get("headTrace") is None):
        raise ReplayError("the replay evidence for async code is missing an effect trace")
    if not signature.get("async") and (base_trace or head_trace):
        raise ReplayError("the replay evidence for synchronous code carries an effect trace")
    effects = payload.get("effects", [])
    services = payload.get("services", [])
    if not isinstance(effects, list) or len(effects) > 200 or not isinstance(services, list) or len(services) > 200:
        raise ReplayError("the replay evidence has invalid effect metadata")
    effect_ids = set()
    for effect in effects:
        if (not isinstance(effect, dict)
                or not {"id", "call", "kind", "params", "returns"} <= set(effect)
                or set(effect) - {"id", "call", "kind", "narrowed", "lean", "params", "returns", "settled", "schema"}):
            raise ReplayError("the replay evidence has invalid effect metadata")
        if not isinstance(effect["id"], str) or not _EFFECT_ID.fullmatch(effect["id"]):
            raise ReplayError("the replay evidence has an invalid effect id")
        if effect["id"] in effect_ids:
            raise ReplayError("the replay evidence has a duplicate effect id")
        effect_ids.add(effect["id"])
        if effect["kind"] not in ("read", "write") or not isinstance(effect["call"], str) or len(effect["call"]) > 500:
            raise ReplayError("the replay evidence has invalid effect metadata")
        if any(ord(char) < 32 or ord(char) == 127 for char in effect["call"]):
            raise ReplayError("the replay evidence has unsafe effect metadata")
        if not isinstance(effect["params"], list) or len(effect["params"]) > 30 or not isinstance(effect["returns"], (dict, list)):
            raise ReplayError("the replay evidence has invalid effect metadata")
        for key in ("narrowed", "lean"):
            if key in effect and (not isinstance(effect[key], str) or len(effect[key]) > 2000
                                  or any(ord(char) < 32 and char != "\n" or ord(char) == 127 for char in effect[key])):
                raise ReplayError("the replay evidence has invalid effect metadata")
        if "settled" in effect and not isinstance(effect["settled"], bool):
            raise ReplayError("the replay evidence has invalid effect metadata")
        if "schema" in effect:
            schema = effect["schema"]
            if (not isinstance(schema, dict) or set(schema) != {"file", "name", "direction", "member"}
                    or schema.get("direction") not in ("decode", "encode")
                    or schema.get("member") not in _SCHEMA_MEMBERS
                    or not isinstance(schema.get("name"), str) or not _SCHEMA_NAME.fullmatch(schema["name"])
                    or not isinstance(schema.get("file"), str) or len(schema["file"]) > 500):
                raise ReplayError("the replay evidence has invalid effect metadata")
            _relative(schema["file"], "schema source path", dot=False)
    for service in services:
        if (not isinstance(service, dict) or set(service) != {"id", "service", "tag", "handle"}
                or not isinstance(service["id"], str) or not _EFFECT_ID.fullmatch(service["id"])):
            raise ReplayError("the replay evidence has invalid service metadata")
        if service["id"] in effect_ids:
            raise ReplayError("the replay evidence has a duplicate effect id")
        effect_ids.add(service["id"])
        for key in ("service", "tag"):
            if (not isinstance(service[key], str) or len(service[key]) > 500
                    or any(ord(char) < 32 or ord(char) == 127 for char in service[key])):
                raise ReplayError("the replay evidence has invalid service metadata")
        if (not isinstance(service["handle"], int) or isinstance(service["handle"], bool)
                or not 0 <= service["handle"] < 2**53):
            raise ReplayError("the replay evidence has invalid service metadata")
        service_file, separator, service_tag = service["service"].rpartition("::")
        if not separator or not service_tag:
            raise ReplayError("the replay evidence has invalid service metadata")
        _relative(service_file, "service source path", dot=False)
    used = payload.get("effectsUsed", {})
    if not isinstance(used, dict) or len(used) > 500:
        raise ReplayError("the replay evidence has invalid effect-use metadata")
    for function, ids in used.items():
        if (not isinstance(function, str) or len(function) > 500 or function.count("::") != 1
                or not isinstance(ids, list) or len(ids) > 200
                or any(not isinstance(item, str) or not _EFFECT_ID.fullmatch(item) for item in ids)):
            raise ReplayError("the replay evidence has invalid effect-use metadata")
        if any(item not in effect_ids for item in ids):
            raise ReplayError("the replay evidence uses an effect it does not define")
    _bounded_json(payload)


def payload_for(function, evidence, extraction, package, base_package=None) -> dict:
    """The minimum metadata exact replay needs, as JSON data only.

    Import targets are repository-relative, never host-absolute: the checkout a
    reviewer replays in is at a different path from the CI runner's staging copy.
    """
    checkout = Path(extraction.checkout).resolve()
    imports = {}
    for source, specifiers in (extraction.imports or {}).items():
        imports[source] = {}
        for specifier, resolved in specifiers.items():
            try:
                imports[source][specifier] = str(Path(resolved).resolve().relative_to(checkout)) if resolved else None
            except (TypeError, ValueError):
                imports[source][specifier] = None
    return {
        "version": 1,
        "target": function,
        "package": package or ".",
        "basePackage": base_package or package or ".",
        "input": evidence.get("input"),
        "inputText": evidence.get("inputText"),
        "baseOutcome": evidence.get("baseOutcome"),
        "headOutcome": evidence.get("headOutcome"),
        "signature": evidence.get("signature"),
        "baseTrace": evidence.get("baseTrace"),
        "headTrace": evidence.get("headTrace"),
        "files": extraction.files or [],
        "imports": imports,
        "effects": extraction.effect_list or [],
        "services": getattr(extraction, "service_list", None) or [],
        "effectsUsed": extraction.effects or {},
    }


def run(base_checkout: Path, head_checkout: Path, vendor_dir: Path, work: Path, payload: dict):
    """Replay one validated payload against two already-materialized checkouts."""
    # PR comment rendering imports the codec on a standard-library-only runner.
    from . import typescript

    validate(payload)
    work.mkdir(parents=True, exist_ok=True)
    target = payload["target"]
    head_staged, head_binds = typescript.prepare(head_checkout, work / "head", vendor_dir)
    base_vendor = Path(vendor_dir) / "base" if vendor_dir and (Path(vendor_dir) / "base" / typescript.INDEX).is_file() else vendor_dir
    base_prepared = typescript.prepare(base_checkout, work / "base", base_vendor)
    imports = {
        source: {specifier: (str((head_staged / resolved).resolve()) if resolved else None)
                 for specifier, resolved in specifiers.items()}
        for source, specifiers in payload["imports"].items()}
    extraction = types.SimpleNamespace(
        checkout=head_staged, signatures={target: payload["signature"]}, assumed={},
        files=payload["files"], imports=imports, effect_list=payload.get("effects") or [],
        service_list=payload.get("services") or [], effects=payload.get("effectsUsed") or {}, binds=head_binds)
    entries, notes = typescript.equivalence(
        base_checkout, payload["package"], payload.get("basePackage") or payload["package"], work, extraction, [target], cases=1,
        literals={}, vendor_dir=vendor_dir, broad=False, base_prepared=base_prepared,
        replay={"target": target, "input": payload["input"], "baseTrace": payload.get("baseTrace") or [],
                "headTrace": payload.get("headTrace") or [],
                "expected": {"base": payload["baseOutcome"], "head": payload["headOutcome"]}})
    result_file = work / "equivalence" / "result.json"
    result = json.loads(result_file.read_text()) if result_file.is_file() else {}
    replay = result.get("replay")
    entry = next((item for item in entries if item.get("function") == target), {})
    if replay is None:
        status = "error"
        detail = entry.get("reason") or "the replay comparison did not produce a result"
    else:
        exact = bool(replay.get("outcomeMatchesRecord")) and replay.get("traceMatchesRecord") is True
        if replay.get("reproduced") and exact:
            status, detail = "reproduced", "the recorded input and effect trace reproduce the reported base and pull request outcomes"
        elif replay.get("reproduced") and replay.get("outcomeMatchesRecord"):
            status, detail = "diverges-differently", "the outcomes match the record, but the effect trace does not replay exactly"
        elif replay.get("reproduced"):
            status, detail = "diverges-differently", "the versions still differ, but not with the recorded outcomes"
        else:
            status, detail = "not-reproduced", "the recorded input now produces the same outcome on both versions"
    return {
        "version": 1, "target": target, "status": status, "detail": detail, "notes": notes,
        "reproduced": bool(replay and replay.get("reproduced")),
        "outcomeMatchesRecord": bool(replay and replay.get("outcomeMatchesRecord")),
        "traceMatchesRecord": bool(replay and replay.get("traceMatchesRecord") is True),
        "baseOutcome": replay and replay.get("baseOutcome"), "headOutcome": replay and replay.get("headOutcome"),
        "expectedBaseOutcome": payload["baseOutcome"], "expectedHeadOutcome": payload["headOutcome"],
        "inputText": payload.get("inputText"),
    }
