"""Exact replay of one recorded TypeScript behaviour difference.

The report embeds the generated input and, for async code, both sides' effect
traces as compressed JSON. This module validates that data as inert data,
checks out the two pinned commits, and runs only the recorded comparison in
the same sandboxed Node harness. Nothing in the payload is executed.
"""

import base64
import json
import math
import re
import types
import zlib
from pathlib import Path

from . import typescript

PREFIX = "pcr1."
MAX_TOKEN = 60000
MAX_JSON = 2 * 1024 * 1024
_TARGET = re.compile(r"^[A-Za-z0-9_./-]+::[A-Za-z_$][A-Za-z0-9_$]*(?:\.[A-Za-z_$][A-Za-z0-9_$]*)*$")
_NAME = re.compile(r"^[A-Za-z_$][A-Za-z0-9_$]*(?:\.[A-Za-z_$][A-Za-z0-9_$]*)*$")


class ReplayError(ValueError):
    """The embedded replay evidence is absent, malformed, or unsafe to use."""


def encode(payload: dict) -> str:
    """Compact, copy-safe text for a validated replay payload."""
    raw = json.dumps(payload, separators=(",", ":"), ensure_ascii=True).encode()
    return PREFIX + base64.b85encode(zlib.compress(raw, 9)).decode("ascii")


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
        if not inflater.eof or inflater.unconsumed_tail or len(raw) > MAX_JSON:
            raise ReplayError("the replay evidence expands beyond the size limit")
        payload = json.loads(raw)
    except ReplayError:
        raise
    except Exception as error:
        raise ReplayError(f"the replay evidence could not be decoded: {error}") from error
    validate(payload)
    return payload


def _relative(path, what):
    if not isinstance(path, str) or not path or len(path) > 500 or path.startswith(("/", "~")):
        raise ReplayError(f"the replay evidence has an invalid {what}")
    parts = Path(path).parts
    if ".." in parts or any(part.startswith("\x00") for part in parts):
        raise ReplayError(f"the replay evidence has an unsafe {what}")
    return path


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
        if abs(value) > 2**53 - 1:
            raise ReplayError("the replay evidence contains an integer JavaScript cannot represent exactly")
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
        if not isinstance(call, dict) or not _NAME.fullmatch(str(call.get("id", ""))):
            raise ReplayError(f"the replay evidence has an invalid call in {name}")
        if not isinstance(call.get("args", []), list) or len(call.get("args", [])) > 30:
            raise ReplayError(f"the replay evidence has invalid call arguments in {name}")
        answer = call.get("answer")
        if answer is not None and (not isinstance(answer, dict) or sum(k in answer for k in ("value", "failed", "reject")) != 1):
            raise ReplayError(f"the replay evidence has an invalid effect answer in {name}")
        turns = call.get("turns", 0)
        if not isinstance(turns, int) or isinstance(turns, bool) or not 0 <= turns <= 2:
            raise ReplayError(f"the replay evidence has an invalid effect timing in {name}")
        _bounded_json(call)
    return value


def validate(payload: dict):
    """Fail closed unless the payload is exactly the inert shape replay consumes."""
    if not isinstance(payload, dict) or payload.get("version") != 1:
        raise ReplayError("the replay evidence version is not supported")
    target = payload.get("target")
    if not isinstance(target, str) or not _TARGET.fullmatch(target):
        raise ReplayError("the replay evidence has an invalid target")
    _relative(payload.get("package"), "package directory")
    if payload.get("basePackage") is not None:
        _relative(payload.get("basePackage"), "base package directory")
    signature = payload.get("signature")
    if not isinstance(signature, dict) or not isinstance(signature.get("params"), list) or len(signature["params"]) > 30:
        raise ReplayError("the replay evidence has an invalid function signature")
    if not isinstance(payload.get("input"), list) or len(payload["input"]) != len(signature["params"]):
        raise ReplayError("the replay input does not match the recorded signature")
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
        _relative(path, "source path")
    imports = payload.get("imports", {})
    if not isinstance(imports, dict) or len(imports) > 1000:
        raise ReplayError("the replay evidence has invalid import metadata")
    for source, targets in imports.items():
        _relative(source, "import source")
        if not isinstance(targets, dict):
            raise ReplayError("the replay evidence has invalid import metadata")
        for specifier, resolved in targets.items():
            if not isinstance(specifier, str) or len(specifier) > 500 or not isinstance(resolved, (str, type(None))):
                raise ReplayError("the replay evidence has invalid import metadata")
            if isinstance(resolved, str):
                _relative(resolved, "resolved import")
    _trace(payload.get("baseTrace"), "base effect trace")
    _trace(payload.get("headTrace"), "pull request effect trace")
    for key in ("effects", "services"):
        if not isinstance(payload.get(key, []), list) or len(payload.get(key, [])) > 200:
            raise ReplayError(f"the replay evidence has invalid {key}")
    if not isinstance(payload.get("effectsUsed", {}), dict):
        raise ReplayError("the replay evidence has invalid effect-use metadata")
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
    elif replay.get("reproduced") and replay.get("outcomeMatchesRecord"):
        status, detail = "reproduced", "the recorded input reproduces the reported base and pull request outcomes"
    elif replay.get("reproduced"):
        status, detail = "diverges-differently", "the versions still differ, but not with the recorded outcomes"
    else:
        status, detail = "not-reproduced", "the recorded input now produces the same outcome on both versions"
    return {
        "version": 1, "target": target, "status": status, "detail": detail, "notes": notes,
        "reproduced": bool(replay and replay.get("reproduced")),
        "outcomeMatchesRecord": bool(replay and replay.get("outcomeMatchesRecord")),
        "baseOutcome": replay and replay.get("baseOutcome"), "headOutcome": replay and replay.get("headOutcome"),
        "expectedBaseOutcome": payload["baseOutcome"], "expectedHeadOutcome": payload["headOutcome"],
        "inputText": payload.get("inputText"),
    }
