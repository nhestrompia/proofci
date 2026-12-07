"""Prepared-proof bundles: local export, bounded transport, independent checking.

A prepared bundle carries one thing that matters to CI: the NDJSON export of a
completed `Proofs` module. The bundle is data, not a verdict, and the export is
not evidence that the adjacent proof source elaborates. CI rebuilds the
challenge export from the protected policy and the freshly translated candidate
model, then `lake comparator` compares both exports and replays the solution
through Lean's kernel and nanoda as experimental advisory evidence. The ordinary
source-building gate remains authoritative.
"""

import gzip
import hashlib
import io
import json
import os
import re
import shutil
import tarfile
import tempfile
import time
import zlib
from dataclasses import dataclass
from pathlib import Path

from . import extract, lean, typescript

FORMAT = "proofci-prepared-proof-v1"
BUNDLE_NAME = "prepared-proof.tar.gz"
MAX_BUNDLE_BYTES = 64 * 1024 * 1024
MAX_EXPORT_BYTES = 384 * 1024 * 1024
MAX_TAR_BYTES = MAX_EXPORT_BYTES + 8 * 1024 * 1024
MAX_BUNDLE_MANIFEST_BYTES = 1024 * 1024
LEAN_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")

BUNDLE_MISSING = "bundle-missing"
BUNDLE_INVALID = "bundle-invalid"
BUNDLE_STALE = "bundle-stale"
BUNDLE_UNSUPPORTED = "bundle-unsupported"
BUNDLE_VERIFICATION_FAILED = "bundle-verification-failed"
PREPARED_CHECKER_ERROR = "prepared-checker-error"
PROOF_FAILED = "proof-failed"
TOOLCHAIN_SETUP_FAILED = "toolchain-setup-failed"

PREPARE_ACTION = "run `proofci prepare --repo . --json` after fixing the proof source"
DEV_ACTION = "run `proofci dev --repo . --json` and fix the reported goal; do not weaken the contract"


class PreparedError(Exception):
    """A preparation or bundle problem with a stable machine-readable code."""

    def __init__(self, code, message, *, action=None, details=None, status=2, diagnostics=None):
        super().__init__(message)
        self.code = code
        self.message = message
        self.action = action
        self.details = details or {}
        self.status = status
        self.diagnostics = diagnostics or []

    def diagnostic(self):
        return diagnostic(self.code, category_for(self.code), self.message,
                          action=self.action, **self.details)


def category_for(code):
    if code == PROOF_FAILED:
        return "proof-failure"
    if code == TOOLCHAIN_SETUP_FAILED:
        return "toolchain-setup-failure"
    if code == PREPARED_CHECKER_ERROR:
        return "checker-infrastructure"
    if code == BUNDLE_VERIFICATION_FAILED:
        return "verification-advisory"
    if code.startswith("bundle-"):
        return "bundle-fallback"
    return "setup-failure"


def verdict_infrastructure(verdict):
    """Whether an export-comparator rejection is checker infrastructure.

    Kernel/statement/sorry/axiom rejections are semantic evidence about the
    export. Timeouts, unavailable checker components, admission failures and
    mutable-input violations are operational failures of ProofCI's checker and
    must never be reported as though the proof itself had been refuted.
    """
    text = f"{verdict.reason}\n{verdict.output}".lower()
    markers = (
        "comparator did not start", "comparator timed out", "wall deadline expired",
        "cpu lane", "no cpu lane became available", "input export changed",
        "input export unavailable", "nanoda kernel unavailable", "nanoda_bin",
        "sandbox unavailable", "bwrap", "export comparator", "lake comparator",
    )
    semantic = ("kernel rejects", "nanoda kernel rejected", "statements do not match",
                "statement do not match", "uses `sorry`", "forbidden axiom",
                "states something different")
    if any(marker in text for marker in semantic):
        return False
    return getattr(verdict, "timed_out", False) or any(marker in text for marker in markers)


def diagnostic(code, category, message, *, action=None, guarantee=None, theorem=None,
               file=None, line=None, column=None, goal=None, evidence=None, **extra):
    """One bounded, stable machine-readable diagnostic."""
    entry = {
        "code": code,
        "category": category,
        "message": str(message)[:1200],
        "action": action,
        "guarantee": guarantee,
        "theorem": theorem,
        "file": file,
        "line": line,
        "column": column,
        "goal": (str(goal)[:4000] if goal else None),
        "evidence": (str(evidence)[:4000] if evidence else None),
    }
    for key, value in extra.items():
        if value is not None:
            entry[key] = value
    return entry


def json_digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def file_digest(path: Path):
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def lean_tree_digest(checkout: Path, lean_dir: str, module: str):
    """Digest exactly the Lean source tree ProofCI copies for `module`."""
    root = checkout / lean_dir
    files = [root / f"{module}.lean"]
    tree = root / module
    if tree.is_dir() and not tree.is_symlink():
        files += sorted(p for p in tree.rglob("*.lean"))
    digest = hashlib.sha256()
    for path in files:
        rel = str(path.relative_to(root))
        if path.is_file() and not path.is_symlink():
            digest.update(rel.encode() + b"\0" + path.read_bytes() + b"\0")
        else:
            digest.update(rel.encode() + b"\0<missing>\0")
    return digest.hexdigest()


def context_for(policy_checkout: Path, head_checkout: Path, active, translation_file: Path, theorems):
    """The exact facts CI can independently rederive before using a bundle."""
    manifest_path = policy_checkout / "proofci.yaml"
    return {
        "language": active.language,
        "crate": active.crate,
        "lean": active.lean,
        "manifest_sha256": file_digest(manifest_path),
        "contract_sha256": lean_tree_digest(policy_checkout, active.lean, "Contract"),
        # Conservative applicability inputs: a candidate-side policy or
        # contract edit makes the artifact stale even when the protected base
        # policy is still the one being enforced. This keeps policy evolution
        # simple and reviewable rather than asking the bundle format to prove
        # which policy fields affect verification.
        "candidate_manifest_sha256": file_digest(head_checkout / "proofci.yaml"),
        "candidate_contract_sha256": lean_tree_digest(head_checkout, active.lean, "Contract"),
        "proofs_sha256": lean_tree_digest(head_checkout, active.lean, "Proofs"),
        "translation_sha256": file_digest(translation_file),
        "theorems_sha256": json_digest(list(theorems)),
        "comparator_sha256": json_digest({
            "axioms": list(lean.PERMITTED_AXIOMS),
            "primitive_targets": list(lean.COMPARATOR_PRIMITIVE_TARGETS),
        }),
    }


def default_bundle_path(repo: Path, active):
    return repo / active.lean / BUNDLE_NAME


def export_metadata_bytes(data: bytes):
    first = data.split(b"\n", 1)[0]
    try:
        meta = json.loads(first.decode()).get("meta")
    except (UnicodeDecodeError, json.JSONDecodeError, AttributeError):
        meta = None
    if not isinstance(meta, dict) or not isinstance(meta.get("lean"), dict) or not isinstance(meta.get("format"), dict):
        raise PreparedError(BUNDLE_INVALID, "the solution export has no valid Lean export metadata",
                            action=PREPARE_ACTION)
    return meta


def export_metadata(path: Path):
    with path.open("rb") as handle:
        first = handle.readline(1024 * 1024)
    return export_metadata_bytes(first + b"\n")


def _tarinfo(name, size):
    info = tarfile.TarInfo(name)
    info.size = size
    info.mode = 0o644
    info.mtime = 0
    info.uid = info.gid = 0
    info.uname = info.gname = ""
    return info


def write_bundle(path: Path, *, context, input_sha256, challenge_sha256, export: bytes,
                 theorems, export_meta):
    """Write a deterministic gzip-compressed tar bundle atomically.

    The compressed artifact is bounded at 64 MiB. The plaintext export is bounded
    separately, so a small compressed input cannot expand without limit.
    """
    if len(export) > MAX_EXPORT_BYTES:
        raise PreparedError(BUNDLE_UNSUPPORTED,
                            f"the proof export is too large ({len(export)} bytes; limit {MAX_EXPORT_BYTES})",
                            action="keep the proof smaller or use the normal gate")
    manifest = {
        "format": FORMAT,
        "context": context,
        "input_sha256": input_sha256,
        "challenge_sha256": challenge_sha256,
        "theorems": list(theorems),
        "solution": {
            "member": "solution.ndjson",
            "sha256": hashlib.sha256(export).hexdigest(),
            "bytes": len(export),
            "export_meta": export_meta,
        },
        # Informational only. Verification never reads this field; it exists so
        # a reviewer can tell which command produced the artifact.
        "created_by": {"tool": "proofci prepare", "format": FORMAT},
    }
    manifest_bytes = (json.dumps(manifest, indent=1, sort_keys=True) + "\n").encode()
    tar_data = io.BytesIO()
    with tarfile.open(fileobj=tar_data, mode="w", format=tarfile.PAX_FORMAT) as tf:
        tf.addfile(_tarinfo("manifest.json", len(manifest_bytes)), io.BytesIO(manifest_bytes))
        tf.addfile(_tarinfo("solution.ndjson", len(export)), io.BytesIO(export))
    compressed = gzip.compress(tar_data.getvalue(), compresslevel=9, mtime=0)
    if len(compressed) > MAX_BUNDLE_BYTES:
        raise PreparedError(BUNDLE_UNSUPPORTED,
                            f"the compressed proof bundle is too large ({len(compressed)} bytes; "
                            f"limit {MAX_BUNDLE_BYTES})",
                            action="keep the proof smaller or use the normal gate")
    path.parent.mkdir(parents=True, exist_ok=True)
    unchanged = path.is_file() and path.read_bytes() == compressed
    if not unchanged:
        fd, tmp = tempfile.mkstemp(prefix=path.name + ".", dir=path.parent)
        try:
            with os.fdopen(fd, "wb") as handle:
                handle.write(compressed)
            os.replace(tmp, path)
        finally:
            Path(tmp).unlink(missing_ok=True)
    return {"bytes": len(compressed), "sha256": hashlib.sha256(compressed).hexdigest(), "unchanged": unchanged}


@dataclass
class Bundle:
    path: Path
    manifest: dict
    export: bytes
    compressed_bytes: int
    compressed_sha256: str


def _read_bounded_gzip(path: Path):
    try:
        compressed = path.read_bytes()
    except OSError as error:
        raise PreparedError(BUNDLE_INVALID, f"the prepared-proof bundle cannot be read: {error}",
                            action=PREPARE_ACTION)
    if len(compressed) > MAX_BUNDLE_BYTES:
        raise PreparedError(BUNDLE_INVALID,
                            f"the prepared-proof bundle exceeds the compressed size limit "
                            f"({len(compressed)} bytes; limit {MAX_BUNDLE_BYTES})",
                            action=PREPARE_ACTION)
    chunks, total = [], 0
    try:
        with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as gz:
            while True:
                chunk = gz.read(1024 * 1024)
                if not chunk:
                    break
                chunks.append(chunk)
                total += len(chunk)
                if total > MAX_TAR_BYTES:
                    raise PreparedError(BUNDLE_INVALID,
                                        f"the prepared-proof bundle expands beyond {MAX_TAR_BYTES} bytes",
                                        action=PREPARE_ACTION)
    except (OSError, EOFError, zlib.error) as error:
        raise PreparedError(BUNDLE_INVALID, f"the prepared-proof bundle is not valid gzip data: {error}",
                            action=PREPARE_ACTION)
    return b"".join(chunks), compressed


def read_bundle(path: Path):
    """Read and validate a bundle without executing or trusting its contents."""
    if not path.is_file():
        raise PreparedError(BUNDLE_MISSING, f"no prepared-proof bundle at `{path.name}`",
                            action=PREPARE_ACTION, details={"path": str(path)})
    tar_data, compressed = _read_bounded_gzip(path)
    try:
        with tarfile.open(fileobj=io.BytesIO(tar_data), mode="r:") as tf:
            members = [member for member in tf.getmembers() if member.name != "."]
            names = sorted(member.name for member in members)
            if names != ["manifest.json", "solution.ndjson"]:
                raise PreparedError(BUNDLE_INVALID,
                                    "the prepared-proof bundle must contain exactly manifest.json and solution.ndjson",
                                    action=PREPARE_ACTION)
            for member in members:
                if not member.isfile() or member.issym() or member.islnk() or member.name.startswith(("/", "../")):
                    raise PreparedError(BUNDLE_INVALID, "the prepared-proof bundle has an unsafe member",
                                        action=PREPARE_ACTION)
            info = tf.getmember("manifest.json")
            if info.size > MAX_BUNDLE_MANIFEST_BYTES:
                raise PreparedError(BUNDLE_INVALID, "the prepared-proof bundle manifest is too large",
                                    action=PREPARE_ACTION)
            manifest = json.loads(tf.extractfile(info).read().decode())
            export_info = tf.getmember("solution.ndjson")
            if export_info.size > MAX_EXPORT_BYTES:
                raise PreparedError(BUNDLE_INVALID,
                                    f"the solution export exceeds {MAX_EXPORT_BYTES} bytes",
                                    action=PREPARE_ACTION)
            export = tf.extractfile(export_info).read()
    except PreparedError:
        raise
    except (tarfile.TarError, UnicodeDecodeError, json.JSONDecodeError, AttributeError) as error:
        raise PreparedError(BUNDLE_INVALID, f"the prepared-proof bundle is malformed: {error}",
                            action=PREPARE_ACTION)

    if not isinstance(manifest, dict) or manifest.get("format") != FORMAT:
        raise PreparedError(BUNDLE_UNSUPPORTED, "the prepared-proof bundle uses an unsupported format",
                            action=PREPARE_ACTION)
    solution = manifest.get("solution")
    context = manifest.get("context")
    theorems = manifest.get("theorems")
    if not isinstance(solution, dict) or not isinstance(context, dict) or not isinstance(theorems, list):
        raise PreparedError(BUNDLE_INVALID, "the prepared-proof bundle manifest is incomplete",
                            action=PREPARE_ACTION)
    if solution.get("bytes") != len(export) or solution.get("sha256") != hashlib.sha256(export).hexdigest():
        raise PreparedError(BUNDLE_INVALID, "the solution export does not match its manifest hash",
                            action=PREPARE_ACTION)
    if not all(isinstance(name, str) and LEAN_NAME.fullmatch(name) for name in theorems):
        raise PreparedError(BUNDLE_INVALID, "the prepared-proof bundle names an invalid theorem",
                            action=PREPARE_ACTION)
    solution["export_meta"] = export_metadata_bytes(export)
    return Bundle(path, manifest, export, len(compressed), hashlib.sha256(compressed).hexdigest())


def assess_bundle(bundle: Bundle, context, challenge_sha256, challenge_meta, theorems):
    """Whether CI may use this artifact, and precisely why not."""
    meta = bundle.manifest["solution"].get("export_meta") or {}
    current = {
        "exporter": challenge_meta.get("exporter"),
        "format": challenge_meta.get("format"),
        "lean": challenge_meta.get("lean"),
    }
    theirs = {
        "exporter": meta.get("exporter"),
        "format": meta.get("format"),
        "lean": meta.get("lean"),
    }
    if theirs != current:
        return BUNDLE_UNSUPPORTED, [
            "the bundle was exported by a different Lean/exporter toolchain "
            f"(bundle {theirs.get('lean', {}).get('version')}, here {current.get('lean', {}).get('version')})"
        ]
    if list(bundle.manifest.get("theorems") or []) != list(theorems):
        return BUNDLE_STALE, ["the required theorem set changed"]
    reasons = []
    stored = bundle.manifest.get("context") or {}
    for key, expected in sorted(context.items()):
        actual = stored.get(key)
        if actual != expected:
            reasons.append(f"{key} changed")
    if bundle.manifest.get("challenge_sha256") != challenge_sha256:
        reasons.append("the independently derived challenge export changed")
    return (BUNDLE_STALE, reasons) if reasons else ("fresh", [])


def _export_required(ws, module, theorems, destination: Path, what):
    try:
        produced = lean.export_module(ws, module, list(theorems), destination)
    except (OSError, RuntimeError) as error:
        raise PreparedError(TOOLCHAIN_SETUP_FAILED,
                            f"Lean could not export {what}: {error}",
                            action="verify that the pinned ProofCI toolchain is installed correctly",
                            details={"evidence": str(error)[:1000]})
    if produced is None or Path(produced) != destination:
        raise PreparedError(TOOLCHAIN_SETUP_FAILED,
                            f"Lean could not export {what} with the pinned toolchain",
                            action="verify that the pinned ProofCI toolchain is installed correctly")
    return destination


def prepare_verification(ws, work: Path, policy_checkout: Path, head_checkout: Path,
                         active, theorems, bundle_path: Path, challenge_export: Path = None):
    """Load a bundle and compare it with a freshly derived challenge export.

    Returns a dictionary with `state`: `fresh`, `bundle-missing`, `bundle-invalid`,
    `bundle-stale` or `bundle-unsupported`. When fresh, `verdict` is the export
    comparator's independent verdict.
    """
    started = time.monotonic()
    result = {"state": BUNDLE_MISSING, "reasons": [], "path": str(bundle_path)}
    try:
        bundle = read_bundle(bundle_path)
    except PreparedError as error:
        result.update({"state": error.code, "reasons": [error.message], "error": error})
        return result

    export_dir = work / "prepared-export"
    export_dir.mkdir(parents=True, exist_ok=True)
    challenge = Path(challenge_export) if challenge_export is not None else export_dir / "challenge.ndjson"
    if challenge_export is None:
        _export_required(ws, "Contract", theorems, challenge, "the independent challenge")
    challenge_sha = file_digest(challenge)
    challenge_meta = export_metadata(challenge)
    context = context_for(policy_checkout, head_checkout, active,
                          ws.root / f"{ws.crate_module}.lean", theorems)
    state, reasons = assess_bundle(bundle, context, challenge_sha, challenge_meta, theorems)
    result.update({
        "state": state, "reasons": reasons, "bundle": bundle, "context": context,
        "challenge_sha256": challenge_sha, "challenge_meta": challenge_meta,
        "export_seconds": round(time.monotonic() - started, 1),
    })
    if state != "fresh":
        return result

    solution = export_dir / "solution.ndjson"
    solution.write_bytes(bundle.export)
    judge_dir = work / "prepared-judge"
    if judge_dir.exists():
        shutil.rmtree(judge_dir)
    verdict = lean.comparator_export_files(ws, challenge, solution, theorems, judge_dir)
    result["verdict"] = verdict
    result["challenge_path"] = challenge
    result["solution_path"] = solution
    result["verify_seconds"] = round(time.monotonic() - started, 1)
    return result


def _copy_module_sources(repo: Path, manifest, ws_root: Path):
    """Refresh Contract and Proofs in a cached workspace, as `proofci dev` does."""
    for module in ("Contract", "Proofs"):
        for stale in (ws_root / f"{module}.lean", ws_root / module):
            if stale.is_dir():
                shutil.rmtree(stale)
            elif stale.exists():
                stale.unlink()
        lean._copy_lean_tree(repo / manifest.lean, module, ws_root, required=module == "Contract")


def _workspace(repo: Path, manifest, work: Path, vendor, out: Path, digest_exclude=()):
    """Open the cached dev workspace or translate and assemble it afresh."""
    from . import dev as dev_mod

    crate_key = dev_mod._digest(
        [repo / manifest.crate], exclude=[repo / manifest.lean / "views", out, *digest_exclude]) \
        + json.dumps(sorted({t.function for t in manifest.targets})) \
        + json.dumps([manifest.assumes, [e.entry() for e in manifest.effects]])
    if vendor and (Path(vendor) / typescript.INDEX).is_file():
        crate_key += (Path(vendor) / typescript.INDEX).read_text()
    ws_root = work / "lean"
    state_file = work / "state.json"
    state = json.loads(state_file.read_text()) if state_file.exists() else {}
    if state.get("crate") == crate_key and (ws_root / "lakefile.lean").is_file():
        ws = lean.Workspace(ws_root, state["module"])
        _copy_module_sources(repo, manifest, ws_root)
        return ws, crate_key

    for name in ("translate", "lean"):
        dev_mod._fresh_dir(work / name)
    functions = sorted({t.function for t in manifest.targets})
    try:
        if manifest.language == "typescript":
            extraction = typescript.extract(repo, manifest.crate, work / "translate", functions,
                                            assumes=manifest.assumes, effects=manifest.effects,
                                            vendor_dir=vendor)
            if extraction.failures:
                first = sorted(extraction.failures.items())[0]
                head, hint = typescript.split_hint(first[1])
                raise PreparedError(BUNDLE_UNSUPPORTED,
                                    f"`{first[0]}` cannot be translated, so no complete proof bundle can be prepared: {head}",
                                    action=hint or "make every target translate, then run `proofci prepare --repo . --json`",
                                    details={"evidence": first[1]})
        else:
            extraction = extract.extract(repo, manifest.crate, work / "translate", start_from=functions,
                                         vendor_dir=vendor)
    except PreparedError:
        raise
    except extract.Unsupported as error:
        head, hint = typescript.split_hint(str(error))
        raise PreparedError(BUNDLE_UNSUPPORTED, f"the target code cannot be translated: {head}",
                            action=hint or "make every target translate, then run `proofci prepare --repo . --json`",
                            details={"evidence": str(error)})
    ws = lean.assemble(ws_root, extraction.lean_file, extraction.module,
                       repo / manifest.lean, repo / manifest.lean)
    state_file.write_text(json.dumps({"crate": crate_key, "module": extraction.module}))
    return ws, crate_key


def _proof_outcomes(manifest):
    from . import check as check_mod
    return [check_mod.Outcome(target.id, guarantee.id, target.function, guarantee.theorem,
                              guarantee.required, check_mod.ERROR)
            for target, guarantee in manifest.guarantees()]


def prepare_export(repo: Path, work: Path, out: Path = None, vendor=None, allow_external_out=False, digest_exclude=()):
    """Build, validate and write the prepared-proof bundle for a checkout."""
    from . import check as check_mod
    started = time.monotonic()
    repo = repo.resolve()
    work = work.resolve()
    manifest = check_mod.load_manifest(repo)
    out = (out or default_bundle_path(repo, manifest)).resolve()
    if not out.is_relative_to(repo) and not allow_external_out:
        raise PreparedError(TOOLCHAIN_SETUP_FAILED, "the prepared-proof bundle must be written inside the repository",
                            action=f"write it at `{manifest.lean}/{BUNDLE_NAME}` or pass a repository-relative --out")
    work.mkdir(parents=True, exist_ok=True)
    ws, crate_key = _workspace(repo, manifest, work, vendor, out, digest_exclude=digest_exclude)

    contract = lean._lake(ws, ["build", "Contract"])
    if contract.status != 0:
        errors = lean.structured_errors(contract.output)
        first = errors[0] if errors else {}
        raise PreparedError(PROOF_FAILED, "the contract does not build against this checkout",
                            action=DEV_ACTION, status=1,
                            details={"file": first.get("file"), "line": first.get("line"),
                                     "column": first.get("column"), "evidence": lean._errors(contract.output)})
    if not (ws.root / "Proofs.lean").is_file():
        raise PreparedError(PROOF_FAILED, f"no proofs found at `{manifest.proofs}`",
                            action="write the proofs, then " + PREPARE_ACTION, status=1)

    theorems = [guarantee.theorem for _target, guarantee in manifest.guarantees()]
    export_dir = work / "exports"
    export_dir.mkdir(parents=True, exist_ok=True)
    challenge = export_dir / "challenge.ndjson"
    _export_required(ws, "Contract", theorems, challenge, "the challenge")

    build_root = work / "proof-build"
    if build_root.exists():
        shutil.rmtree(build_root)
    trial = lean.clone(ws, build_root)
    entries = []
    removed = lean.build_proofs(trial, diagnostics=entries)
    if removed is None or removed:
        outcomes = _proof_outcomes(manifest)
        details = check_mod.proof_failure_diagnostics(entries, outcomes) if entries else None
        first = entries[0] if entries else {}
        message = ("the proofs do not build" if removed is None else
                   "one or more proof declarations do not build")
        raise PreparedError(PROOF_FAILED, message, action=DEV_ACTION, status=1,
                            details={"file": first.get("file"), "line": first.get("line"),
                                     "column": first.get("column"), "goal": first.get("goal"),
                                     "evidence": first.get("message")},
                            diagnostics=details.get("failures") if details else [])

    solution = export_dir / "solution.ndjson"
    _export_required(trial, "Proofs", theorems, solution, "the proofs")

    judge_dir = work / "export-judge"
    if judge_dir.exists():
        shutil.rmtree(judge_dir)
    verdict = lean.comparator_export_files(ws, challenge, solution, theorems, judge_dir)
    if not verdict.accepted:
        raise PreparedError(BUNDLE_VERIFICATION_FAILED,
                            "the exported proof was rejected by the independent comparator",
                            action=DEV_ACTION, status=1,
                            details={"evidence": verdict.reason or verdict.output[-2000:]})

    export = solution.read_bytes()
    if len(export) > MAX_EXPORT_BYTES:
        raise PreparedError(BUNDLE_UNSUPPORTED,
                            f"the proof export is too large ({len(export)} bytes; limit {MAX_EXPORT_BYTES})",
                            action="keep the proof smaller or use the normal gate")
    context = context_for(repo, repo, manifest, ws.root / f"{ws.crate_module}.lean", theorems)
    input_sha = json_digest({
        "crate": crate_key,
        "manifest": context["manifest_sha256"], "contract": context["contract_sha256"],
        "proofs": context["proofs_sha256"], "translation": context["translation_sha256"],
    })
    written = write_bundle(out, context=context, input_sha256=input_sha,
                           challenge_sha256=file_digest(challenge), export=export,
                           theorems=theorems, export_meta=export_metadata(solution))
    return {
        "schema": "proofci-prepare-v1",
        "ok": True,
        "bundle": {"path": str(out), **written},
        "theorems": list(theorems),
        "challenge_sha256": file_digest(challenge),
        "solution_sha256": hashlib.sha256(export).hexdigest(),
        "export_bytes": len(export),
        "seconds": round(time.monotonic() - started, 1),
        "diagnostics": [],
    }
