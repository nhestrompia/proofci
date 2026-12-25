"""`proofci dev`: fast feedback while writing proofs.

Keeps a workspace between runs. The Rust code is re-translated and the
contract rebuilt only when they change; otherwise a run only rebuilds the
proofs and prints Lean's messages (errors, unsolved goals), which is what a
person or an agent needs to iterate. `--judge` then runs the same comparator
check as CI on the current proofs. `--json` prints one machine-readable
document instead of log lines: what failed to translate, Lean's errors with
file and line, and each guarantee's verdict.

This is a convenience for authors. CI always runs `proofci check`, which
shares none of this cached state.
"""

import hashlib
import json
import os
import shutil
import time
from pathlib import Path

from . import __version__, claims, extract, lean, manifest as manifest_mod, typescript
from .check import ConfigError, _contract_text, lean_function, load_manifest


def _digest(paths, exclude=()):
    excluded = tuple(Path(e).resolve() for e in exclude)
    h = hashlib.sha256()
    for root in paths:
        root = Path(root)
        files = sorted(p for p in root.rglob("*") if p.is_file()) if root.is_dir() else [root]
        for p in files:
            if any(part in ("target", ".lake", ".git") for part in p.parts):
                continue
            if any(p.resolve().is_relative_to(e) for e in excluded):
                continue  # generated output (the exported views), not an input
            h.update(str(p).encode() + b"\0" + p.read_bytes() + b"\0")
    return h.hexdigest()


def _hash_file(h, path: Path):
    try:
        h.update(str(path).encode() + b"\0" + path.read_bytes() + b"\0")
    except OSError:
        h.update(str(path).encode() + b"\0missing\0")


def toolchain_fingerprint():
    """What, besides the repository, decides the translation and the assembled
    workspace: this ProofCI's code and Lean runtime, the TypeScript translator,
    the Aeneas/Lean pins, and the translator binaries. A cached workspace built
    by another toolchain is never reused."""
    h = hashlib.sha256(__version__.encode() + b"\0")
    here = Path(__file__).resolve().parent
    for path in sorted(here.glob("*.py")) + sorted((here / "lean").glob("*.lean")):
        _hash_file(h, path)
    for path in (lean.F64_MODEL, typescript.translator()):
        _hash_file(h, Path(path))
    support = typescript.support_dir()
    for path in sorted(support.glob("*.mjs")) + sorted(support.glob("*.json")):
        _hash_file(h, path)
    aeneas = lean.aeneas_lean_dir()
    for name in ("lean-toolchain", "lake-manifest.json"):
        _hash_file(h, aeneas / name)
    for tool in ("lean", "lake", "charon", "aeneas", "node"):
        found = shutil.which(tool)
        try:
            stat = os.stat(found) if found else None
        except OSError:
            stat = None
        h.update(f"{tool}={found}:{stat.st_size if stat else 0}:{stat.st_mtime_ns if stat else 0}\0".encode())
    return h.hexdigest()


# Files in the Lean directory that are not translation inputs: `dev` copies the
# contract and proofs into the workspace on every run, writes the views itself,
# and never reads the mutants or the gap log. A TypeScript package at the
# repository root would otherwise count an edit to Proofs.lean as a code change.
NOT_TRANSLATED = ("Contract.lean", "Proofs.lean", "Contract", "Proofs", "views", "mutants", "gaps.jsonl")


def _not_translated(repo: Path, manifest):
    return [repo / manifest.lean / name for name in NOT_TRANSLATED]


def translation_key(repo: Path, manifest, vendor=None):
    """The cache key of `dev`'s translated, assembled workspace: the candidate's
    code, the policy that selects and models it (proofci.yaml), the vendored
    dependencies and the toolchain. Any change means a cold rebuild."""
    functions = sorted({t.function for t in manifest.targets})
    h = hashlib.sha256()
    h.update(_digest([repo / manifest.crate], exclude=_not_translated(repo, manifest)).encode())
    h.update(json.dumps(functions).encode())
    h.update(json.dumps([manifest.assumes, [e.entry() for e in manifest.effects]]).encode())
    _hash_file(h, repo / manifest_mod.MANIFEST_NAME)
    if vendor and (Path(vendor) / typescript.INDEX).is_file():
        h.update((Path(vendor) / typescript.INDEX).read_bytes())
    h.update(toolchain_fingerprint().encode())
    return h.hexdigest()


def _report(output, limit=60000):
    """Lean's messages, errors first (in full), then infos; warnings only counted."""
    blocks, current = [], None
    for line in output.splitlines():
        if line.startswith(("error:", "warning:", "info:")):
            current = [line]
            blocks.append(current)
        elif line.startswith(("trace:", "✔", "ℹ [", "⚠ [", "✖ [", "Build completed", "Some required", "- ")):
            current = None
        elif current is not None:
            current.append(line)
    errors = [b for b in blocks if b[0].startswith("error:") and b[0] != "error: build failed"]
    infos = [b for b in blocks if b[0].startswith("info:")]
    warnings = [b for b in blocks if b[0].startswith("warning:")]
    text = "\n\n".join("\n".join(b) for b in errors + infos)
    if len(text) > limit:
        text = text[:limit] + "\n… (truncated)"
    summary = f"{len(errors)} error(s), {len(warnings)} warning(s)"
    return (text + "\n\n" if text else "") + summary


def run(repo: Path, work: Path, vendor=None, judge=False, show=False, as_json=False, out=print):
    # The work dir is often a named Docker volume or a host bind mount shared
    # with another user; create everything world-writable so root ownership
    # inside the container doesn't lock the host side out. Files `dev` writes
    # into the repository itself (the exported views) keep normal permissions —
    # `_export_view` chmods them back to 644/755.
    saved_umask = os.umask(0)
    try:
        return _run(repo, work, vendor, judge, show, as_json, out)
    finally:
        os.umask(saved_umask)


VIEW_MARKER = "-- Generated by `proofci dev`; do not edit.\n"
# The whole first line must equal the marker (a CRLF checkout still counts);
# a header that merely starts with the marker text is not a generated file.
_VIEW_MARKER_PREFIX = VIEW_MARKER.rstrip("\r\n").encode()


def _export_view(repo: Path, manifest, ws_root: Path, module: str, say):
    """Copy the emitted Lean view next to the contract, where a person or an
    agent can read it without entering the work dir/volume. Best-effort: a
    read-only repo keeps the view only under `<work>/lean/`; a file already at
    the export path is only overwritten when it carries the generated marker,
    and a symlinked target is never followed."""
    view = ws_root / f"{module}.lean"
    views = repo / manifest.lean / "views"
    dest = views / f"{module}.lean"
    try:
        if not view.is_file() or not os.access(repo / manifest.lean, os.W_OK):
            return
        if views.is_symlink() or dest.is_symlink() or not views.resolve().is_relative_to(repo.resolve()):
            say(f"skipped exporting the Lean view: {dest} is a symlink")
            return
        if dest.exists() and dest.read_bytes().split(b"\n", 1)[0].rstrip(b"\r") != _VIEW_MARKER_PREFIX:
            say(f"skipped exporting the Lean view: {dest} is not a generated file")
            return
        views.mkdir(exist_ok=True)
        # `run` sets umask 0 for the shared work dir; repo files keep normal
        # permissions.
        os.chmod(views, 0o755)
        dest.write_text(VIEW_MARKER + view.read_text())
        os.chmod(dest, 0o644)
        say(f"the emitted Lean view is at {dest}")
    except OSError:
        pass


def _fresh_dir(path: Path):
    """Remove and recreate a work subdirectory. A directory a previous run
    (e.g. a container as another uid, or `docker -w` creating it first) left
    with files this user can't delete survives `rmtree(ignore_errors)`; rename
    it aside instead of failing later on `mkdir` or a copied-over file."""
    shutil.rmtree(path, ignore_errors=True)
    if path.exists():
        try:
            path.rename(path.with_name(f"{path.name}.stale-{os.getpid()}"))
        except OSError:
            pass
    path.mkdir(parents=True, exist_ok=True)


def _run(repo: Path, work: Path, vendor=None, judge=False, show=False, as_json=False, out=print):
    repo = repo.resolve()
    manifest = load_manifest(repo)
    work.mkdir(parents=True, exist_ok=True)
    try:
        os.chmod(work, 0o777)
    except OSError:
        pass
    state_file = work / "state.json"
    state = json.loads(state_file.read_text()) if state_file.exists() else {}
    functions = sorted({t.function for t in manifest.targets})
    result = {"unsupported": {}, "errors": [], "guarantees": []}
    started = time.monotonic()

    say = (lambda *args: None) if as_json else out

    def done(status):
        result["ok"] = status == 0
        result["seconds"] = round(time.monotonic() - started, 3)
        if as_json:
            out(json.dumps(result, indent=2))
        return status

    t0 = time.monotonic()
    crate_key = translation_key(repo, manifest, vendor)
    ws_root = work / "lean"
    # An emptied work dir (left by a run whose translation failed) is no cache hit.
    if state.get("crate") is None or not (ws_root / "lakefile.lean").is_file():
        cache_reason = "no cached workspace"
    elif state.get("crate") != crate_key:
        cache_reason = "the code, proofci.yaml, dependencies or toolchain changed"
    else:
        cache_reason = None
    result["cache"] = {"translation": "rebuilt" if cache_reason else "reused", "key": crate_key}
    if cache_reason:
        result["cache"]["reason"] = cache_reason
    if cache_reason:
        for name in ("translate", "lean"):
            _fresh_dir(work / name)
        try:
            if manifest.language == "typescript":
                ex = typescript.extract(repo, manifest.crate, work / "translate", functions, policy_checkout=repo, assumes=manifest.assumes, effects=manifest.effects,
                                   vendor_dir=vendor)
                for function, reason in ex.failures.items():
                    say(f"unsupported: {function}: {reason}")
                    head, hint = typescript.split_hint(reason)
                    result["unsupported"][function] = {"reason": head, "hint": hint}
                if len(ex.failures) == len(functions):
                    return done(1)
            else:
                ex = extract.extract(repo, manifest.crate, work / "translate", start_from=functions, vendor_dir=vendor)
        except extract.Unsupported as error:
            say(f"unsupported: {error}")
            head, hint = typescript.split_hint(str(error))
            result["unsupported"]["*"] = {"reason": head, "hint": hint}
            return done(1)
        ws = lean.assemble(ws_root, ex.lean_file, ex.module, repo / manifest.lean, repo / manifest.lean)
        state = {"crate": crate_key, "module": ex.module, "modelled": ex.modelled,
                 "names": ex.names or {}, "unsupported": result["unsupported"]}
        say(f"translated the code ({time.monotonic() - t0:.1f}s); "
            f"standard-library models used: {len(ex.modelled)}")
    else:
        result["unsupported"] = state.get("unsupported", {})
        ws = lean.Workspace(ws_root, state["module"])
        # Refresh the Lean sources from the repository.
        for module in ("Contract", "Proofs"):
            for stale in (ws_root / f"{module}.lean", ws_root / module):
                if stale.is_dir():
                    shutil.rmtree(stale)
                elif stale.exists():
                    stale.unlink()
            lean._copy_lean_tree(repo / manifest.lean, module, ws_root, required=module == "Contract")
    state_file.write_text(json.dumps(state))
    result["cache"]["translate_seconds"] = round(time.monotonic() - t0, 3)
    _export_view(repo, manifest, ws_root, state["module"], say)
    if show:
        say((ws_root / f"{state['module']}.lean").read_text())

    t1 = time.monotonic()
    contract = lean._lake(ws, ["build", "Contract"])
    if contract.status != 0:
        say("the contract does not build:\n" + lean._errors(contract.output, limit=80))
        result["errors"] = lean.structured_errors(contract.output)
        return done(1)
    if not (ws_root / "Proofs.lean").exists():
        say(f"no {manifest.proofs} yet")
        return done(1)
    proofs = lean._lake(ws, ["build", "Proofs"])
    say(_report(proofs.output))
    say(f"proofs {'build' if proofs.status == 0 else 'do not build'} ({time.monotonic() - t1:.1f}s)")
    result["errors"] = lean.structured_errors(proofs.output)
    if proofs.status != 0 or not judge:
        return done(0 if proofs.status == 0 else 1)

    status = 0
    stated = claims.theorems(_contract_text(repo, manifest.lean))
    for target, guarantee in manifest.guarantees():
        trial = lean.clone(ws, work / f"judge-{guarantee.theorem}")
        try:
            verdict = lean.comparator(trial, [guarantee.theorem])
        finally:
            shutil.rmtree(trial.root, ignore_errors=True)
        mark = "verified" if verdict.accepted else f"not verified: {verdict.reason}"
        lean_name = state.get("names", {}).get(target.function, lean_function(target.function))
        say(f"{target.id}/{guarantee.id} ({lean_name}): {mark}")
        info = stated.get(guarantee.theorem) or {}
        result["guarantees"].append({
            "guarantee": f"{target.id}/{guarantee.id}", "function": target.function,
            "theorem": guarantee.theorem, "verified": verdict.accepted, "reason": verdict.reason,
            "claim": info.get("claim"), "hypotheses": info.get("hypotheses")})
        status |= 0 if verdict.accepted else 1
    return done(status)


__all__ = ["run", "ConfigError"]
