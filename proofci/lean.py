"""Assemble the Lean workspace and judge the proofs.

Workspace layout (all assembled by ProofCI, never taken whole from the PR):

    lakefile.lean, lake-manifest.json   generated; dependencies are the pinned
                                        Aeneas library and Mathlib, by path
    <Crate>.lean                        regenerated from the PR's Rust
    Contract.lean, Contract/**          protected statements (policy commit)
    Proofs.lean, Proofs/**              proofs from the pull request
    comparator.json                     generated from the protected manifest

`lake comparator` builds the contract and the proofs inside its own sandbox,
exports both, and checks that every named theorem in the proofs has exactly
the contract's statement (including every constant it mentions, such as the
extracted Rust functions), uses only permitted axioms, and is accepted by
Lean's kernel and by nanoda.
"""

import hashlib
import json
import os
import re
import shutil
import sys
import tempfile
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path

from . import claims, resources, sandbox

PERMITTED_AXIOMS = ("propext", "Quot.sound", "Classical.choice")
AUDIT_MARKER = "PROOFCI_AUDIT "
MAX_LEAN_BYTES = 2 * 1024 * 1024
MAX_LEAN_FILES = 200
JS_RUNTIME = Path(__file__).parent / "lean" / "ProofciJs.lean"
ASYNC_RUNTIME = Path(__file__).parent / "lean" / "ProofciAsync.lean"
F64_MODEL = Path(__file__).parent.parent / "spike" / "core" / "F64.lean"
if not F64_MODEL.is_file():  # an installed wheel keeps it under sys.prefix
    F64_MODEL = Path(sys.prefix) / "proofci-runtime" / "spike" / "core" / "F64.lean"


class ContractError(Exception):
    """The protected contract does not elaborate against the candidate."""


def aeneas_lean_dir():
    return Path(os.environ.get("PROOFCI_AENEAS_LEAN", "/opt/aeneas/backends/lean"))


def _lake_manifest(name):
    base = aeneas_lean_dir()
    upstream = json.loads((base / "lake-manifest.json").read_text())
    packages = [{
        "type": "path", "scope": "", "name": "aeneas", "manifestFile": "lake-manifest.json",
        "inherited": False, "dir": str(base), "configFile": "lakefile.lean",
    }]
    for entry in upstream["packages"]:
        directory = base / ".lake" / "packages" / entry["name"]
        config = "lakefile.lean" if (directory / "lakefile.lean").exists() else "lakefile.toml"
        packages.append({
            "type": "path", "scope": "", "name": entry["name"], "manifestFile": "lake-manifest.json",
            "inherited": True, "dir": str(directory), "configFile": config,
        })
    return {"version": upstream["version"], "packagesDir": ".lake/packages",
            "packages": packages, "name": name, "lakeDir": ".lake"}


def _copy_lean_tree(source_dir: Path, module: str, dest: Path, required=True):
    """Copy `<module>.lean` and `<module>/**/*.lean` (regular files only)."""
    root = source_dir / f"{module}.lean"
    if not root.is_file() or root.is_symlink():
        if required:
            raise FileNotFoundError(f"{root} is missing")
        return
    files = [root]
    tree = source_dir / module
    if tree.is_dir() and not tree.is_symlink():
        files += sorted(p for p in tree.rglob("*.lean"))
    total = 0
    for path in files:
        if path.is_symlink() or any(p.is_symlink() for p in path.relative_to(source_dir).parents
                                    if (source_dir / p) != source_dir and (source_dir / p).is_symlink()):
            raise ValueError(f"symbolic links are not allowed: {path}")
        data = path.read_bytes()
        total += len(data)
        if len(files) > MAX_LEAN_FILES or total > MAX_LEAN_BYTES:
            raise ValueError(f"{module} sources exceed the size limits")
        target = dest / path.relative_to(source_dir)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)


FROM_PAIRS = [  # lossless conversions Aeneas defines, with their `from_val_eq` lemmas
    ("U16", "U8"), ("U32", "U8"), ("U32", "U16"), ("U64", "U8"), ("U64", "U16"), ("U64", "U32"),
    ("U128", "U8"), ("U128", "U16"), ("U128", "U32"), ("U128", "U64"),
    ("Usize", "U8"), ("Usize", "U16"), ("Usize", "U32"),
    ("I16", "I8"), ("I32", "I8"), ("I32", "I16"), ("I64", "I8"), ("I64", "I16"), ("I64", "I32"),
    ("I128", "I8"), ("I128", "I16"), ("I128", "I32"), ("I128", "I64"),
    ("Isize", "I8"), ("Isize", "I16"), ("Isize", "I32"),
]
SCALARS = ["U8", "U16", "U32", "U64", "U128", "Usize", "I8", "I16", "I32", "I64", "I128", "Isize"]


def specs_module():
    """`ProofciSpecs`: step lemmas for common library calls that Aeneas
    defines but gives no `@[step]` spec. Proof modules may `import ProofciSpecs`.
    Every lemma is proved, so importing it adds nothing to what is trusted."""
    lines = ["import Aeneas", "open Aeneas Aeneas.Std Result", "", "namespace ProofciSpecs", ""]
    for dst, src in FROM_PAIRS:
        f = f"core.convert.num.From{dst}{src}.from"
        lines += [f"@[step] theorem from_{dst.lower()}_{src.lower()} (x : Std.{src}) :",
                  f"    lift ({f} x) ⦃ y => y.val = x.val ⦄ := by",
                  f"  simp [lift, WP.spec_ok, core.convert.num.From{dst}{src}.from_val_eq]", ""]
    for ty in SCALARS:
        lines += [f"@[step] theorem cmp_{ty.lower()} (a b : Std.{ty}) :",
                  f"    lift (core.cmp.impls.Ord{ty}.cmp a b) ⦃ o => o = compare a.val b.val ⦄ := by",
                  f"  simp [lift, WP.spec_ok, core.cmp.impls.Ord{ty}.cmp]", ""]
    lines += [
        "@[step] theorem ok_or_some {T E : Type _} (v : T) (e : E) :",
        "    core.option.Option.ok_or (some v) e ⦃ r => r = .Ok v ⦄ := by",
        "  simp [core.option.Option.ok_or, WP.spec_ok]", "",
        "@[step] theorem ok_or_none {T E : Type _} (e : E) :",
        "    core.option.Option.ok_or (none : Option T) e ⦃ r => r = .Err e ⦄ := by",
        "  simp [core.option.Option.ok_or, WP.spec_ok]", "",
        "@[step] theorem map_err_ok {T E F O : Type _} (fnOnce : core.ops.function.FnOnce O E F) (v : T) (f : O) :",
        "    core.result.Result.map_err fnOnce (.Ok v) f ⦃ r => r = .Ok v ⦄ := by",
        "  simp [core.result.Result.map_err, WP.spec_ok]", "",
        "end ProofciSpecs", ""]
    return "\n".join(lines)


def _lib(module, root):
    if (root / module).is_dir():
        return f"lean_lib {module} where\n  globs := #[.andSubmodules `{module}]\n"
    return f"lean_lib {module}\n"


@dataclass
class Workspace:
    root: Path
    crate_module: str
    theorems: list = field(default_factory=list)
    # Optional precomputed search path. Mutation overlays use this to put
    # their small artifact directory ahead of the trusted workspace's.
    lean_path: str = None


RUNTIME_CACHE = Path("/opt/proofci/lean-runtime-cache")
RUNTIME_SOURCES = ("ProofciSpecs.lean", "F64.lean", "ProofciJs.lean", "ProofciAsync.lean")
RUNTIME_MODULES = tuple(Path(name).stem for name in RUNTIME_SOURCES)


def runtime_source_hashes(root: Path):
    return {name: hashlib.sha256((root / name).read_bytes()).hexdigest() for name in RUNTIME_SOURCES}


def runtime_artifact(relative):
    """Whether a cache path is a compiled artifact of an immutable runtime module."""
    parts = Path(relative).parts
    if len(parts) == 3 and parts[0] == "lib" and parts[1] == "lean":
        name = parts[2]
    elif len(parts) == 2 and parts[0] == "ir" and not parts[1].endswith(".setup.json"):
        name = parts[1]
    else:
        return False
    return any(Path(name).name.startswith(module + ".") for module in RUNTIME_MODULES)


def restore_runtime_cache(root: Path):
    """Restore precompiled artifacts for the image's immutable runtime modules when they match exactly."""
    manifest = RUNTIME_CACHE / "manifest.json"
    build = RUNTIME_CACHE / "build"
    if not manifest.is_file() or not build.is_dir():
        return False
    try:
        payload = json.loads(manifest.read_text())
        expected = payload.get("sources", {})
    except (OSError, json.JSONDecodeError):
        return False
    if expected != runtime_source_hashes(root):
        return False
    artifacts = payload.get("artifacts")
    if artifacts is None:
        artifacts = [str(path.relative_to(build)) for path in build.rglob("*") if path.is_file()]
    target_build = root / ".lake" / "build"
    copied = False
    for relative in artifacts:
        if not runtime_artifact(relative):
            continue
        source = build / relative
        if not source.is_file() or source.is_symlink():
            continue
        target = target_build / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        copied = True
    return copied


def runtime_lean_path_template():
    manifest = RUNTIME_CACHE / "manifest.json"
    try:
        value = json.loads(manifest.read_text()).get("lean_path_template")
    except (OSError, json.JSONDecodeError):
        return None
    return value or None


def runtime_header_snapshot(ws, imports):
    """The longest trusted import-prefix snapshot valid for this workspace.

    Lean's incremental loader reuses a snapshot up to the first syntactic
    difference. A cached header may therefore be a prefix of the module's
    imports, but never a superset or reordering: extra imports can change
    instances and notation. The manifest's runtime source hashes are checked
    again here so a stale cache can never validate artifacts Lake rebuilt.
    """
    manifest = RUNTIME_CACHE / "manifest.json"
    try:
        payload = json.loads(manifest.read_text())
        entries = payload.get("header_snapshots", {})
    except (OSError, json.JSONDecodeError):
        return None
    try:
        if payload.get("sources", {}) != runtime_source_hashes(ws.root):
            return None
    except OSError:
        return None
    matches = []
    for entry in entries.values():
        prefix = entry.get("imports") or []
        if len(prefix) <= len(imports) and list(imports[:len(prefix)]) == prefix:
            path = RUNTIME_CACHE / entry.get("file", "")
            deps = path.with_name(path.name + ".deps")
            if path.is_file() and deps.is_file():
                matches.append((len(prefix), path, deps))
    if not matches:
        return None
    _, path, deps = max(matches, key=lambda item: item[0])
    return path, deps


def prepare_header_snapshot(ws, imports):
    """Place a workspace-correct dependency sidecar beside a shared snapshot.

    Lean looks for `<snapshot>.deps`. The large snapshot itself is immutable and
    shared; only the small dependency manifest needs each workspace's artifact
    paths, so a symlink avoids copying the snapshot into every workspace.
    """
    found = runtime_header_snapshot(ws, imports)
    if found is None:
        return None
    snapshot, deps_template = found
    try:
        text = deps_template.read_text()
    except OSError:
        return None
    build_lib = str(ws.root / ".lake" / "build" / "lib" / "lean")
    directory = ws.root / ".lake" / "proofci-incremental"
    directory.mkdir(parents=True, exist_ok=True)
    key = hashlib.sha256("\0".join(imports).encode()).hexdigest()[:16]
    link = directory / f"header-{key}.snap"
    try:
        if link.exists() or link.is_symlink():
            link.unlink()
        link.symlink_to(snapshot)
        link.with_name(link.name + ".deps").write_text(text.replace("{build_lib}", build_lib))
    except OSError:
        return None
    return link


def assemble(root: Path, extracted_file: Path, crate_module: str, contract_dir: Path, proofs_dir: Path):
    # Only an empty root is safe to fill: leftovers of an earlier run would be
    # compiled alongside the new sources. `dev` resets its work dirs itself.
    if root.exists() and any(root.iterdir()):
        raise FileExistsError(f"workspace is not empty: {root}")
    root.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(extracted_file, root / f"{crate_module}.lean")
    _copy_lean_tree(contract_dir, "Contract", root)
    _copy_lean_tree(proofs_dir, "Proofs", root, required=False)
    (root / "ProofciSpecs.lean").write_text(specs_module())
    shutil.copyfile(JS_RUNTIME, root / "ProofciJs.lean")
    shutil.copyfile(ASYNC_RUNTIME, root / "ProofciAsync.lean")
    shutil.copyfile(F64_MODEL, root / "F64.lean")
    (root / "lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\n"
        "package proofci_check\n"
        f'require aeneas from "{aeneas_lean_dir()}"\n'
        f"lean_lib {crate_module}\n"
        "lean_lib ProofciSpecs\n"
        "lean_lib F64\n"
        "lean_lib ProofciJs\n"
        "lean_lib ProofciAsync\n"
        + _lib("Contract", root) + _lib("Proofs", root)
    )
    (root / "lake-manifest.json").write_text(json.dumps(_lake_manifest("proofci_check"), indent=1))
    (root / ".lake").mkdir(exist_ok=True)
    restore_runtime_cache(root)
    return Workspace(root, crate_module)



def overlay_lean_path(base_lean_path: str, root: Path):
    """A search path whose first artifact directory belongs to `root`.

    Every later entry is the trusted workspace path exactly as Lake computed
    it. Lean therefore reads unchanged dependency artifacts in place while
    freshly compiled overlay modules never write into that trusted tree.
    """
    overlay = root / ".lake" / "build" / "lib" / "lean"
    return str(overlay) + os.pathsep + base_lean_path


def source_overlay(ws, dest: Path, module_text: str, base_lean_path: str):
    """A lightweight source copy of `ws` with `<crate_module>.lean` replaced.

    Unlike `clone`, no `.lake` tree is copied. The copy carries the small
    trusted source files direct compilation needs and a precomputed LEAN_PATH
    that overlays its own artifact directory on the trusted workspace's
    artifacts. It is not a Lake workspace fallback: callers that cannot use
    direct compilation must make an ordinary `clone` instead.
    """
    if dest.exists() and any(dest.iterdir()):
        raise FileExistsError(f"workspace is not empty: {dest}")
    dest.mkdir(parents=True, exist_ok=True)
    (dest / f"{ws.crate_module}.lean").write_text(module_text)
    for name in RUNTIME_SOURCES:
        source = ws.root / name
        if source.is_file():
            shutil.copyfile(source, dest / name)
    _copy_lean_tree(ws.root, "Contract", dest, required=False)
    _copy_lean_tree(ws.root, "Proofs", dest, required=False)
    for name in ("lakefile.lean", "lake-manifest.json"):
        source = ws.root / name
        if source.is_file():
            shutil.copyfile(source, dest / name)
    return Workspace(dest, ws.crate_module, list(ws.theorems),
                     overlay_lean_path(base_lean_path, dest))

def clone(ws, dest: Path, proofs_from=None):
    """Copy a workspace, including its build directory.

    Proof code runs while proofs are built, and that build can write to
    `.lake`. Every step that runs proof code therefore gets its own copy of a
    workspace in which only trusted code (the extracted model and the
    contract) has ever been built. In particular, a compiled contract that a
    proof overwrote is never shown to the comparator. With `proofs_from`, the
    proof sources are taken from that workspace instead.
    """
    shutil.copytree(ws.root, dest, symlinks=True)
    if proofs_from is not None:
        for name in ("Proofs.lean", "Proofs"):
            target = dest / name
            if target.is_dir():
                shutil.rmtree(target)
            elif target.exists():
                target.unlink()
            source = proofs_from.root / name
            if source.is_dir():
                shutil.copytree(source, target, symlinks=True)
            elif source.is_file():
                shutil.copyfile(source, target)
    return Workspace(dest, ws.crate_module, list(ws.theorems))


def clone_comparator_controller(ws, dest: Path, proofs_from=None):
    """Copy trusted comparator inputs without any compiled workspace artifacts.

    The export-mode comparator only needs the generated Lake configuration and
    source tree as its launch context. Leaving `.lake` behind keeps the copy
    cheap and, more importantly, guarantees that no artifact produced while
    the candidate proofs were compiled can influence the trusted comparison.
    """
    def ignore(directory, names):
        return {".lake"} if Path(directory) == ws.root and ".lake" in names else set()

    shutil.copytree(ws.root, dest, symlinks=True, ignore=ignore)
    if proofs_from is not None:
        for name in ("Proofs.lean", "Proofs"):
            target = dest / name
            if target.is_dir():
                shutil.rmtree(target)
            elif target.exists():
                target.unlink()
            source = proofs_from.root / name
            if source.is_dir():
                shutil.copytree(source, target, symlinks=True)
            elif source.is_file():
                shutil.copyfile(source, target)
    (dest / ".lake").mkdir()
    return Workspace(dest, ws.crate_module, list(ws.theorems))


def _lake(ws, args, timeout=900, cwd=None, writable=True, extra_readable=(), deadline=None):
    return sandbox.run(["lake", *args], readable=[ws.root, *extra_readable],
                       writable=[ws.root / ".lake"] if writable else [],
                       cwd=cwd or ws.root, timeout=timeout, deadline=deadline)


_AUTO_HEADER_SNAPSHOT = object()


def _hidden_by_sandbox_tmpfs(path, root):
    try:
        lexical = Path(path).absolute()
        root = Path(root).absolute()
        if lexical == root or root in lexical.parents:
            return False
        return str(lexical).startswith("/tmp/")
    except (OSError, RuntimeError):
        return False


def _direct_readables(ws, lean_path):
    readable = [ws.root]
    for entry in (Path(item) for item in lean_path.split(os.pathsep) if item):
        if _hidden_by_sandbox_tmpfs(entry, ws.root) and entry not in readable:
            readable.append(entry)
    return readable


def build_module_direct(ws, module: str, timeout=900, snapshot_save=None, lean_path=None, runner=None,
                        deadline=None, header_snapshot=_AUTO_HEADER_SNAPSHOT):
    """Compile a flat workspace module without another Lake dependency-graph pass.

    The workspace adds no custom plugins, options or module headers beyond the
    pinned toolchain's, so its Lake setup input is small and deterministic.
    Prebuilt runtime and dependency artifacts are already on `LEAN_PATH`;
    hierarchical proof/contract trees still use Lake because their sibling
    modules must be built in dependency order.
    """
    source = ws.root / f"{module}.lean"
    if not source.is_file() or (ws.root / module).is_dir():
        return None
    binary = shutil.which("lean")
    if not binary:
        return None
    if lean_path is None:
        lean_path = ws.lean_path
    if lean_path is None:
        try:
            lean_path = _export_lean_path(ws)
        except RuntimeError:
            return None
    imported = re.findall(r"^(?:public\s+|private\s+)?import\s+(\S+)",
                          source.read_text(), flags=re.MULTILINE)
    paths = [Path(entry) for entry in lean_path.split(os.pathsep) if entry]

    def artifact_exists(name):
        relative = Path(*name.split(".")).with_suffix(".olean")
        return any((root / relative).is_file() for root in paths)

    # Unlike Lake, this direct invocation cannot build a missing dependency
    # first. Leave those workspaces to Lake rather than misreporting a valid
    # proof or contract as broken merely because it imports a less common
    # library module.
    if any(name != module and not artifact_exists(name) for name in imported):
        return None
    build = ws.root / ".lake" / "build"
    ir = build / "ir"
    library = build / "lib" / "lean"
    ir.mkdir(parents=True, exist_ok=True)
    library.mkdir(parents=True, exist_ok=True)
    snapshot = (prepare_header_snapshot(ws, imported)
                if header_snapshot is _AUTO_HEADER_SNAPSHOT else header_snapshot)
    setup = ir / f"{module}.setup.json"
    lean_root = Path(binary).resolve().parent.parent
    plugins = [lean_root / "lib" / "lean" / "libLake_shared.so",
               aeneas_lean_dir() / ".lake" / "build" / "lib" / "libaeneas_AeneasMeta.so"]
    setup.write_text(json.dumps({
        "plugins": [{"path": str(plugin)} for plugin in plugins if plugin.is_file()],
        "package": "proofci_check", "options": {}, "name": module,
        "isModule": False, "importArts": {}, "dynlibs": [],
    }))
    env = {
        "LEAN_PATH": lean_path,
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "LEAN_ABORT_ON_PANIC": "1",
    }
    def invoke(header_snapshot):
        command = [binary, str(source), "-o", str(library / f"{module}.olean")]
        if header_snapshot is not None:
            command += [f"--plugin={plugin}" for plugin in plugins if plugin.is_file()]
            command += ["--incr-load", str(header_snapshot)]
        if snapshot_save is not None:
            command += ["--incr-header-save", str(snapshot_save)]
        command += ["--setup", str(setup)]
        readable = _direct_readables(ws, lean_path)
        if header_snapshot is not None and _hidden_by_sandbox_tmpfs(header_snapshot, ws.root):
            readable.append(header_snapshot)
            deps = Path(str(header_snapshot) + ".deps")
            if deps.is_file():
                readable.append(deps)
        run = runner or sandbox.run
        kwargs = {"timeout": timeout}
        if deadline is not None:
            kwargs["deadline"] = deadline
        return run(
            command, readable=readable, writable=[ws.root / ".lake"], cwd=ws.root, env=env,
            **kwargs)

    result = invoke(snapshot)
    # Incremental snapshots are an optimization, never a new way for valid code
    # to fail. A corrupt or unreadable snapshot is internal evidence (Lean names
    # the snapshot path or its dependency sidecar), so discard it and use the
    # ordinary direct compiler input. Source errors are returned unchanged.
    if (result.status != 0 and snapshot is not None
            and (str(snapshot) in result.output or f"{snapshot}.deps" in result.output
                 or ("failed to read" in result.output and ".snap" in result.output))):
        result = invoke(None)
    return result


def build_contract(ws):
    result = build_module_direct(ws, "Contract") or _lake(ws, ["build", "Contract"])
    if result.status != 0:
        raise ContractError(_errors(result.output))


def build_translation(ws):
    """Compile the translated code alone. Output the translator can't make
    compile is its own limitation, not a problem with the contract."""
    result = build_module_direct(ws, ws.crate_module) or _lake(ws, ["build", ws.crate_module])
    return None if result.status == 0 else _errors(result.output)


def _generated_lean(ws, name, text, timeout=300, deadline=None):
    """Run generated trusted Lean outside the workspace, leaving it immutable."""
    with tempfile.TemporaryDirectory(prefix="proofci-lean-") as tmp:
        directory = Path(tmp)
        (directory / f"{name}.lean").write_text(text)
        binary = shutil.which("lean")
        if binary:
            try:
                env = {"LEAN_PATH": _export_lean_path(ws), "PATH": os.environ.get("PATH", "/usr/bin:/bin")}
            except RuntimeError:
                env = None
            if env is not None:
                return sandbox.run([binary, f"{name}.lean"], readable=[ws.root, directory],
                                   writable=[], cwd=directory, env=env, timeout=timeout,
                                   deadline=deadline)
        return _lake(ws, ["--dir", str(ws.root), "env", "lean", f"{name}.lean"], timeout=timeout,
                     cwd=directory, writable=False, extra_readable=[directory], deadline=deadline)


AUDIT_LEAN = r"""
import Contract
open Lean Meta

/-- Constants reachable from `root` through definitions of the same module
    (the extracted crate), so the walk never descends into the libraries. -/
partial def proofciReach (env : Environment) (root : Name) : NameSet := Id.run do
  let modIdx := env.getModuleIdxFor? root
  let mut seen : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if env.getModuleIdxFor? n != modIdx then continue
    match env.find? n with
    | some (.defnInfo d) => todo := d.value.getUsedConstants.toList ++ todo
    | some (.opaqueInfo d) => todo := d.value.getUsedConstants.toList ++ todo
    | _ => pure ()
  return seen

/-- Every application of `fn` inside `e` (nested applications included). -/
partial def proofciApps (e : Expr) (fn : Name) (acc : Array Expr := #[]) : Array Expr :=
  let acc := if e.isAppOf fn then acc.push e else acc
  match e with
  | .app f a => proofciApps a fn (proofciApps f fn acc)
  | .lam _ t b _ | .forallE _ t b _ => proofciApps b fn (proofciApps t fn acc)
  | .letE _ t v b _ => proofciApps b fn (proofciApps v fn (proofciApps t fn acc))
  | .mdata _ e | .proj _ _ e => proofciApps e fn acc
  | _ => acc

/-- Does the postcondition of a `WP.spec` triple ignore the result while
    still claiming something? (`f x ⦃ _ => True ⦄`, "never panics or
    overflows", is a meaningful guarantee and is not flagged.) -/
def proofciPostIgnoresResult (e : Expr) : Bool :=
  if e.isAppOf ``Aeneas.Std.WP.spec then
    match e.getAppArgs.back? with
    | some (.lam _ _ body _) => !body.hasLooseBVars && !body.isConstOf ``True
    | _ => false
  else false

/-- Reduces `decide p` to `true`/`false`, or none when `p` has no `Decidable`
    instance or still depends on variables. Used only to judge contract
    hypotheses, never proofs. -/
def proofciDecide (p : Expr) : MetaM (Option Bool) := do
  try
    let d ← mkAppOptM ``decide #[some p, none]
    let r ← withTransparency .all (whnf d)
    if r.isConstOf ``Bool.true then return some true
    if r.isConstOf ``Bool.false then return some false
    return none
  catch _ => return none

/-- A hypothesis that can never hold: `False`, `a ≠ a`, `¬ (a = a)`, or a
    closed proposition that `decide` refutes. A theorem with one proves every
    implementation, so it tells the reader nothing. -/
def proofciUnsatisfiable (p : Expr) : MetaM (Option String) := do
  if p.isConstOf ``False then return some "False"
  if p.isAppOfArity ``Ne 3 && p.appArg! == p.appFn!.appArg! then return some "a ≠ a"
  if p.isAppOfArity ``Not 1 then
    let inner := p.appArg!
    if inner.isAppOfArity ``Eq 3 && inner.appArg! == inner.appFn!.appArg! then return some "¬ (a = a)"
  if !p.hasLooseBVars && !p.hasFVar then
    if let some false ← proofciDecide p then
      return some (toString (← ppExpr p) ++ " (which decides to false)")
  return none

def proofciAudit (thm fn : Name) (models : List Name) : MetaM Unit := do
  let env ← getEnv
  let fnFound := env.contains fn
  let mut kind := "missing"
  let mut conclusion := false
  let mut hypothesis := false
  let mut trivial := false
  let mut ignores := false
  let mut vacuous := Json.null
  let mut exampleOnly := false
  match env.find? thm with
  | some (.thmInfo info) =>
    kind := "theorem"
    let r ← forallTelescope info.type fun xs body => do
      let mut hyp := false
      let mut bad := Json.null
      for x in xs do
        let ty ← inferType x
        if (← isProp ty) then
          if ty.getUsedConstants.contains fn then hyp := true
          if bad.isNull then
            if let some why ← proofciUnsatisfiable ty then
              bad := Json.str s!"{← ppExpr ty} — {why}"
      let refl := body.isAppOfArity ``Eq 3 && body.appFn!.appArg! == body.appArg!
      -- A call whose arguments name none of the binders is one fixed input:
      -- `f 3 ⦃ … ⦄` checks that call alone, not `f` in general. Only calls
      -- that actually apply `fn` to something count (a bare `f` is no call).
      -- Variables bound inside the statement (an inner `∀`/`∃`) show as loose
      -- bound variables — they quantify too. Parameters of `fn` typed
      -- `World.Oracle`/`World.Hist` are async plumbing, not inputs: a bound
      -- oracle or history argument does not make a fixed input general.
      let worldParam : Array Bool := ← match env.find? fn with
        | some info => forallTelescope info.type fun ps _ => ps.mapM fun p => do
          let head := (← inferType p).getAppFn.constName?.map Name.toString |>.getD ""
          pure (head.endsWith "World.Oracle" || head.endsWith "World.Hist")
        | none => pure #[]
      let calls := proofciApps body fn |>.filter fun e => !e.getAppArgs.isEmpty
      let fixed ← calls.allM fun e => do
        (e.getAppArgs.mapIdx fun i a => (i, a)).allM fun (i, a) =>
          pure (worldParam[i]? == some true || (!a.hasFVar && !a.hasLooseBVars))
      -- A contract about an overload form (`f.last`) counts as mentioning `f`;
      -- an auxiliary `f.match_…`/`f._proof_…` does not.
      pure (body.getUsedConstants.any (fun c => c == fn || c == fn.str "last"), hyp, body.isConstOf ``True || refl,
            proofciPostIgnoresResult body, bad, !calls.isEmpty && fixed)
    (conclusion, hypothesis, trivial, ignores, vacuous, exampleOnly) := r
  | some _ => kind := "other"
  | none => pure ()
  let axioms ← if fnFound then collectAxioms fn else pure #[]
  let reach := if fnFound then proofciReach env fn else {}
  let used := models.filter reach.contains
  IO.println ("PROOFCI_AUDIT " ++ (Json.mkObj [
    ("theorem", Json.str thm.toString), ("function", Json.str fn.toString),
    ("kind", Json.str kind), ("function_found", Json.bool fnFound),
    ("conclusion_mentions_function", Json.bool conclusion),
    ("hypothesis_mentions_function", Json.bool hypothesis),
    ("trivial_conclusion", Json.bool trivial), ("post_ignores_result", Json.bool ignores),
    ("unsatisfiable_hypothesis", vacuous), ("example_only", Json.bool exampleOnly),
    ("models", Json.arr (used.map (fun n => Json.str n.toString)).toArray),
    ("function_axioms", Json.arr (axioms.map (fun a => Json.str a.toString)))]).compress)
"""


VACUITY_MARKER = "PROOFCI_VACUITY "
VACUITY_LEAN = r"""
import Contract
open Lean Meta Elab

/-- Reduces `decide p` to `true`/`false`, or none when `p` has no `Decidable`
    instance or still depends on variables. `whnf` reduces arithmetic by unary
    recursion, so a comparison against the safe-integer bound (2^53-1) hits
    maxRecDepth and bit-level operations on doubles don't reduce at all; the
    compiler evaluates both natively. Used only to judge contract hypotheses,
    never proofs. -/
unsafe def proofciEvalBool (d : Expr) : MetaM (Option Bool) := do
  try
    return some (← evalExpr Bool (mkConst ``Bool) d)
  catch _ => return none

unsafe def proofciDecide (p : Expr) : MetaM (Option Bool) := do
  try
    let d ← mkAppOptM ``decide #[some p, none]
    match ← proofciEvalBool d with
    | some v => return some v
    | none =>
      let r ← withTransparency .all (whnf d)
      if r.isConstOf ``Bool.true then return some true
      if r.isConstOf ``Bool.false then return some false
      return none
  catch _ => return none

/-- Do the hypotheses of `thm` hold of the concrete `args` (one term per
    non-proposition binder, in order)? A theorem whose hypotheses no input
    satisfies is vacuous: it proves for every implementation.
    No early `return` inside `for`: that compiles through spec functions that
    carry `sorry`, and evaluating them is refused. -/
unsafe def proofciVacuity (thm : Name) (args : Array (TSyntax `term)) : MetaM Json := do
  let env ← getEnv
  match env.find? thm with
  | some (.thmInfo info) =>
    forallTelescope info.type fun xs _ => do
      let init : Array Expr × Array Expr × Array (Expr × Expr) × Json := (#[], #[], #[], Json.null)
      let s0 ← xs.foldlM (init := init) fun s x => do
        let (binders, values, hyps, bad) := s
        if !bad.isNull then return s
        let raw ← inferType x
        let ty := raw.replaceFVars binders values
        -- The raw hypothesis is kept beside the substituted one: the report
        -- shows the reader the contract's own statement, never an input value
        -- with its machine-inferred proof fields.
        if (← isProp ty) then return (binders, values, hyps.push (ty, raw), bad)
        -- Binders beyond the generated inputs (e.g. an async oracle and
        -- history) stay free: hypotheses not mentioning them still decide,
        -- ones that do come back `unknown` rather than checking nothing.
        if values.size ≥ args.size then return (binders, values, hyps, bad)
        try
          let e ← Lean.Elab.Term.TermElabM.run' do
            let e ← Term.elabTerm args[values.size]! (some ty)
            Term.synthesizeSyntheticMVars
            instantiateMVars e
          if (e.find? (·.isConstOf ``sorryAx)).isSome then
            return (binders, values, hyps, Json.mkObj [("result", "unchecked"),
              ("reason", "a generated input doesn't match the statement")])
          return (binders.push x, values.push e, hyps, bad)
        catch _ =>
          return (binders, values, hyps, Json.mkObj [("result", "unchecked"),
            ("reason", "a generated input doesn't match the statement")])
      let (_, values, hyps, bad) := s0
      if !bad.isNull then return bad
      if values.size != args.size then
        return Json.mkObj [("result", "unchecked"),
          ("reason", "the statement takes fewer arguments than generated")]
      let init2 : Option String × Nat := (none, 0)
      let (failed, unknown) ← hyps.foldlM (init := init2) fun s pq => do
        match s with
        | (some _, _) => return s
        | (none, u) =>
          let (p, raw) := pq
          match ← proofciDecide p with
          | some false => return (some (toString (← ppExpr raw)), u)
          | some true => return s
          | none => return (none, u + 1)
      match failed with
      | some h =>
        return Json.mkObj [("result", "unsatisfied"), ("hypothesis", Json.str h)]
      | none =>
        return Json.mkObj [("result", Json.str (if unknown > 0 then "unknown" else "satisfied"))]
  | _ => return Json.mkObj [("result", "unchecked"), ("reason", "no such theorem")]
"""


def _vacuity_run(ws, cases, name="Vacuity", timeout=300, deadline=None):
    """One Vacuity file for `cases` — a list of `(theorem, vector)` where a
    vector is one argument list — run under `lake env lean`.
    Returns ({case index: payload}, the sandbox result)."""
    lines = [VACUITY_LEAN.strip(), ""]
    for i, (theorem, vector) in enumerate(cases):
        binds = "\n".join(f"  let a{j} : TSyntax `term ← `({term})"
                          for j, term in enumerate(vector))
        args = "#[" + ", ".join(f"a{j}" for j in range(len(vector))) + "]"
        lines.append(f"#eval! do\n{binds}\n"
                     f"  IO.println (\"{VACUITY_MARKER}{i} \" ++ "
                     f"(← proofciVacuity `{theorem} {args}).compress)")
    result = _generated_lean(ws, name, "\n".join(lines) + "\n", timeout=timeout, deadline=deadline)
    found = {}
    for line in result.output.splitlines():
        if line.startswith(VACUITY_MARKER):
            case, _, payload = line[len(VACUITY_MARKER):].partition(" ")
            try:
                found[int(case)] = json.loads(payload)
            except json.JSONDecodeError:
                pass  # a kill can cut the last line mid-payload; the case is missing
    return found, result


def _vacuity_error(output):
    """A Lean failure trimmed to what the report can carry. Generated-file
    positions (`VacuitySingle.lean:65:0:`) are dropped: a reader needs the
    reason, not where in generated code it was raised."""
    lines = [line for line in output.splitlines()
             if line.strip() and not line.startswith(VACUITY_MARKER)]
    text = " ".join(" ".join(lines).split())
    text = re.sub(r"\S+\.lean:\d+:\d+:\s*(?:error|warning|info):\s*", "", text)
    return text[:400] or "no output"


VACUITY_RETRY_BUDGET = 300   # total seconds the per-theorem retries may add
VACUITY_PER_THEOREM = int(os.environ.get("PROOFCI_VACUITY_PER_THEOREM", "120"))  # hard wall-clock limit per theorem

# A hypothesis can be expensive to decide — a bounded quantifier unfolded over a
# large domain runs as long as it likes in compiled code, and heartbeats don't
# stop it. When the wall-clock limit cuts a run short, the inputs it never
# reached are `unchecked` with the reason, not an error: the guarantee is
# neither weaker nor stronger for them, and CI never hangs on one.
VACUITY_TIMEOUT_PAYLOAD = {"result": "unchecked",
                           "reason": "checking the hypotheses exceeded the time limit"}



def vacuity(ws, checks):
    """Whether each theorem's hypotheses hold of generated inputs.

    `checks` is a list of `(theorem, vectors)`; a vector is a list of Lean
    terms, one per argument of the statement. Runs over trusted inputs only:
    the contract and terms generated from the code's own types.

    One batched run judges everything it can; only theorems it did not finish
    — a hypothesis expensive enough to decide that it ate the batch's time —
    are retried alone, each with a hard wall-clock limit, so one expensive
    theorem takes down none of the others and can never hang CI.

    Returns `(verdicts, errors)`: {theorem: [payload]} for the cases the check
    judged, and {theorem: trimmed Lean output} for the ones that failed to
    elaborate at all."""
    cases = [(t, v) for t, vs in checks for v in vs]
    found, _ = _vacuity_run(ws, cases)
    missing = [i for i in range(len(cases)) if i not in found]
    verdicts = {}
    errors = {}
    deadline = time.monotonic() + VACUITY_RETRY_BUDGET
    for theorem in sorted({cases[i][0] for i in missing}):
        indices = [i for i in missing if cases[i][0] == theorem]
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            for i in indices:
                found[i] = dict(VACUITY_TIMEOUT_PAYLOAD)
            continue
        refound, rerun = _vacuity_run(ws, [cases[i] for i in indices], name="VacuitySingle",
                                      timeout=min(VACUITY_PER_THEOREM, int(remaining)),
                                      deadline=deadline)
        for j, i in enumerate(indices):
            if j in refound:
                found[i] = refound[j]
            elif rerun.timed_out:
                found[i] = dict(VACUITY_TIMEOUT_PAYLOAD)
            elif refound:
                # The run died after judging earlier inputs — a hard crash in
                # compiled evaluation. What it never reached is unchecked.
                found[i] = {"result": "unchecked",
                            "reason": "the check stopped before reaching this input"}
            else:
                errors[theorem] = _vacuity_error(rerun.output)
                # Inputs the retry never judged must not vanish: dropping them
                # would leave only the batch's decidably-failing inputs, and a
                # vacuity warning no full run would have given.
                found[i] = {"result": "unchecked",
                            "reason": "the hypothesis-witness check could not elaborate"}
    for i in sorted(found):
        verdicts.setdefault(cases[i][0], []).append(found[i])
    return verdicts, errors


def audit(ws, checks, models=()):
    """For each (theorem, lean_function): existence, how the statement uses
    the function, the function's axioms, and which ProofCI models it uses.

    Runs only over trusted inputs: the protected contract and the extracted
    model. Proof modules are never loaded here.
    """
    model_list = "[" + ", ".join(f"`{name}" for name in models) + "]"
    lines = [AUDIT_LEAN.strip(), ""]
    for theorem, function in checks:
        lines.append(f"#eval proofciAudit `{theorem} `{function} {model_list}")
    result = _generated_lean(ws, "ProofciAudit", "\n".join(lines) + "\n")
    found = {}
    for line in result.output.splitlines():
        if line.startswith(AUDIT_MARKER):
            item = json.loads(line[len(AUDIT_MARKER):])
            found[item["theorem"]] = item
    if result.status != 0 or len(found) != len(checks):
        raise ContractError("contract audit failed:\n" + _errors(result.output))
    return found


DECL_START = re.compile(
    r"^(?:@\[|/--|(?:private |protected |noncomputable |partial |unsafe )*"
    r"(?:theorem|lemma|def|abbrev|instance|example|structure|inductive|class|opaque|axiom)\b)")
TOP_LEVEL = re.compile(r"^\S")
DECL_NAME = re.compile(r"\b(?:theorem|lemma|def|abbrev|instance|opaque|axiom)\s+([^\s(:{\[]+)")
# Lake prints `error: Proofs.lean:L:C: msg`; plain lean prints `Proofs.lean:L:C: error: msg`.
# Pruning uses only these explicit error spellings: warnings never make a block doomed.
LAKE_DIAGNOSTIC = re.compile(r"^(error|warning|info):\s*(\S+\.lean):(\d+):(\d+):\s*(.*)$")
PLAIN_DIAGNOSTIC = re.compile(r"^(\S+\.lean):(\d+):(\d+):\s*(error|warning|info):\s*(.*)$")
LAKE_FILE_DIAGNOSTIC = re.compile(r"^(error|warning|info):\s*(\S+\.lean):\s*(.*)$")
PLAIN_FILE_DIAGNOSTIC = re.compile(r"^(\S+\.lean):\s*(error|warning|info):\s*(.*)$")
LAKE_BOUNDARY = re.compile(
    r"^(?:[✖ℹ✔⚠](?=\s|$)|\[\d+/\d+\]|(?:error|warning|info):|Some required targets logged failures:|"
    r"\d+\s+(?:error|warning)\(s\)|proofs do not build)")
ANSI = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")


def _diagnostic(line):
    match = LAKE_DIAGNOSTIC.match(line)
    if match:
        severity, file, line_no, column, message = match.groups()
    else:
        match = PLAIN_DIAGNOSTIC.match(line)
        if match:
            file, line_no, column, severity, message = match.groups()
        else:
            # Lake reports a failed import without a coordinate:
            # `error: Proofs.lean: bad import 'Proofs.Missing'`. Keep that
            # file-level form instead of dropping the only useful diagnostic.
            match = LAKE_FILE_DIAGNOSTIC.match(line)
            if match:
                severity, file, message = match.groups()
                line_no = column = None
            else:
                match = PLAIN_FILE_DIAGNOSTIC.match(line)
                if not match:
                    return None
                file, severity, message = match.groups()
                line_no = column = None
    prefix = severity + ":"
    if message.lower().startswith(prefix):
        message = message[len(prefix):].lstrip()
    return severity, {"file": file, "line": None if line_no is None else int(line_no),
                      "column": None if column is None else int(column), "message": message}


def structured_errors(text):
    """Lean errors in `text` as {file, line, column, message} entries. A
    message keeps its continuation lines. Lean 4 prints unsolved-goal
    context (`case`, hypotheses and `⊢`) without indentation, so a
    diagnostic continues until the next diagnostic or a real Lake output
    boundary. Warnings and informational diagnostics are boundaries, not errors."""
    out, current = [], None
    for line in ANSI.sub("", text).splitlines():
        diagnostic = _diagnostic(line)
        if diagnostic:
            severity, entry = diagnostic
            current = entry if severity == "error" else None
            if current is not None:
                out.append(current)
        elif current is not None and not LAKE_BOUNDARY.match(line):
            current["message"] += "\n" + line
        else:
            current = None
    for entry in out:
        entry["message"] = entry["message"].rstrip()
    return out


PROOF_MESSAGE_LIMIT = 4000
PROOF_GOAL_LIMIT = 1200


def proof_goal(message):
    """The first goal Lean printed in an error message, bounded for a report."""
    lines = str(message).splitlines()
    for index, line in enumerate(lines):
        stripped = line.strip()
        if not stripped.startswith("⊢"):
            continue
        goal = [stripped]
        for follow in lines[index + 1:]:
            text = follow.strip()
            if not text or text.startswith(("case ", "⊢")):
                break
            goal.append(text)
            if len("\n".join(goal)) >= PROOF_GOAL_LIMIT:
                break
        return "\n".join(goal)[:PROOF_GOAL_LIMIT]
    return None


def _bounded_error(entry):
    message = entry.get("message", "")[:1000]
    return {"file": entry.get("file"), "line": entry.get("line"),
            "column": entry.get("column"), "message": message}


def _format_error(entry):
    message = entry.get("message", "")
    first, *rest = message.splitlines() or [""]
    if entry.get("line") is None:
        text = f"{entry.get('file')}: {first}"
    else:
        text = f"{entry.get('file')}:{entry.get('line')}:{entry.get('column')}: {first}"
    if rest:
        text += "\n" + "\n".join(rest)
    return text[:2000]


def proof_line_basis(file):
    """The coordinate basis shown in reports for a submitted proof file."""
    return f"submitted {file or 'proof sources'}"


def normalize_proof_file(file, root=None):
    """Normalize a Lean diagnostic path to a submitted proof-tree relative file.

    Lake prints paths relative to the workspace in its own diagnostics, while a
    direct Lean invocation can print the absolute path it was given. Only the
    user-controlled proof tree (`Proofs.lean` and `Proofs/**`) is evidence here;
    generated files, dependencies, parent traversals and paths outside the
    workspace are not.
    """
    text = str(file or "").replace("\\", "/")
    while text.startswith("./"):
        text = text[2:]
    if not text:
        return None
    if text.startswith("/"):
        if root is None:
            return None
        try:
            text = Path(text).resolve(strict=False).relative_to(Path(root).resolve()).as_posix()
        except ValueError:
            return None
    parts = [part for part in text.split("/") if part not in ("", ".")]
    if not parts or any(part == ".." for part in parts):
        return None
    normalized = "/".join(parts)
    if normalized == "Proofs.lean":
        return normalized
    if (len(parts) > 1 and parts[0] == "Proofs" and normalized.endswith(".lean")
            and all(part not in ("", ".", "..") for part in parts)):
        return normalized
    return None


def _proof_errors(text, root=None):
    """Structured errors in the submitted proof tree, with normalized paths."""
    found = []
    root_path = Path(root).resolve() if root is not None else None
    for entry in structured_errors(text):
        normalized = normalize_proof_file(entry.get("file"), root_path)
        if normalized is None:
            continue
        if root_path is not None and not (root_path / normalized).is_file():
            # A missing imported module is not a submitted file. The importing
            # file's own `bad import` diagnostic carries the useful evidence.
            continue
        entry["file"] = normalized
        found.append(entry)
    return found


def _declaration_kind(block):
    match = re.search(r"\b(theorem|lemma|def|abbrev|instance|opaque|axiom)\s+", block)
    return match.group(1) if match else "command"


def _blocks(lines):
    """Split a Lean file into top-level blocks: (start, end, is_decl)."""
    starts = [i for i, line in enumerate(lines) if TOP_LEVEL.match(line)]
    blocks, i = [], 0
    while i < len(starts):
        start = starts[i]
        j = i + 1
        # a docstring or attribute line belongs to the declaration that follows
        while lines[start].startswith(("/--", "@[")) and j < len(starts) and not DECL_NAME.search(
                "\n".join(lines[start:starts[j]])):
            j += 1
        end = starts[j] if j < len(starts) else len(lines)
        blocks.append((start, end, bool(DECL_START.match(lines[start]))))
        i = j
    return blocks


def _namespace_scopes(lines):
    """Lexical namespace prefixes at each line, with comments masked out."""
    masked = claims._mask("\n".join(lines)).splitlines()
    if len(masked) < len(lines):
        masked += [""] * (len(lines) - len(masked))
    result, stack = [], []
    for line in masked:
        result.append([name for kind, name in stack if kind == "namespace" and name])
        match = claims.SCOPE.match(line)
        if not match:
            continue
        kind, name = match.group(1), match.group(2) or ""
        if kind != "end":
            stack.append((kind, name))
        elif stack and (not name or stack[-1][1] == name):
            stack.pop()
        else:
            deeper = next((entry for entry in reversed(stack) if entry[1] == name), None)
            if deeper is not None:
                stack.remove(deeper)
    return result


def _qualified_name(name, scopes):
    if name.startswith("_root_."):
        return name[len("_root_."):]
    prefix = [scope for scope in scopes if scope]
    return ".".join([*prefix, name]) if prefix else name


BAD_IMPORT_REFERENCE = re.compile(r"\bbad import\s+['\"`]?([^'\"`\s]+)")
IMPORT_DECLARATION = re.compile(r"^\s*import\s+([\w.]+)")


def _locate_fileless_import_errors(errors, ws):
    """Give Lake's coordinate-free `bad import` errors their submitted import line."""
    for entry in errors:
        if entry.get("line") is not None:
            continue
        match = BAD_IMPORT_REFERENCE.search(str(entry.get("message") or "").splitlines()[0])
        if not match:
            continue
        source = ws.root / entry["file"]
        if not source.is_file():
            continue
        wanted = match.group(1)
        for line_no, line in enumerate(source.read_text().splitlines(), 1):
            imported = IMPORT_DECLARATION.match(line)
            if imported and imported.group(1) == wanted:
                entry["line"] = line_no
                break


def proof_input_digest(ws):
    """Bind a proof build to the exact proof, model, and contract source bytes."""
    digest = hashlib.sha256()
    files = []
    for module in (ws.crate_module, "Contract", "Proofs"):
        root = ws.root / f"{module}.lean"
        if root.is_file():
            files.append(root)
        tree = ws.root / module
        if tree.is_dir():
            files += sorted(path for path in tree.rglob("*.lean") if path.is_file())
    for path in sorted(set(files)):
        relative = path.relative_to(ws.root).as_posix()
        digest.update(relative.encode())
        digest.update(b"\0")
        digest.update(path.read_bytes())
        digest.update(b"\0")
    return digest.hexdigest()


def build_proofs(ws, max_rounds=8, diagnostics=None, deadline=None, initial_evidence=None,
                 header_snapshot=_AUTO_HEADER_SNAPSHOT, use_direct=False):
    """Build the proof module, blanking declarations that fail to elaborate.

    Returns {theorem name: Lean error} for removed declarations. This only
    decides which proofs reach the comparator; the comparator re-checks
    everything that remains against the protected statements, so removal
    cannot make a false guarantee pass. Returns None when the proofs
    cannot be built even after removals (e.g. an error in an import).

    When `diagnostics` is a list, each removal appends the structured Lean
    evidence it was attributed to. Removed lines are blanked rather than
    deleted, so every round keeps the submitted file's line coordinates.
    Errors in submitted helper modules under `Proofs/` are retained as
    file-level evidence only: they never select a block in `Proofs.lean`.
    `initial_evidence` is trusted stage metadata for compiler output already
    observed from the same proof/model/contract input in the first comparator
    pass. Generic comparator output never seeds pruning, and incomplete output
    is ignored; a real round-zero build still runs in both cases.
    """
    initial_output = None
    if initial_evidence is not None:
        try:
            same_input = initial_evidence.input_digest == proof_input_digest(ws)
        except OSError:
            same_input = False
        if (initial_evidence.complete and same_input
                and initial_evidence.compile_kind in ("direct", "lake")):
            initial_output = initial_evidence.output
    removed = {}
    path = ws.root / "Proofs.lean"
    seen_file_evidence = set()

    def record_file_evidence(entry, round_index):
        if diagnostics is None:
            return
        message = entry.get("message", "")[:PROOF_MESSAGE_LIMIT]
        key = (entry.get("file"), entry.get("line"), entry.get("column"),
               message.splitlines()[0] if message else "")
        if key in seen_file_evidence:
            return
        seen_file_evidence.add(key)
        diagnostics.append({
            "name": None, "kind": "file", "file": entry["file"], "line": entry.get("line"),
            "column": entry.get("column"), "round": round_index, "block_line": None,
            "message": message, "goal": proof_goal(message),
            "errors": [_bounded_error(entry)],
        })

    round_index = 0
    while round_index < max_rounds:
        if deadline is not None and float(deadline) - time.monotonic() <= 0:
            return None
        seeded = round_index == 0 and initial_output is not None
        if seeded:
            output = initial_output
            status = 1
        else:
            # A flat proof module can compile directly against artifacts that
            # are already built. Hierarchical proof trees, missing dependency
            # artifacts and toolchains without `lean` still use Lake, exactly
            # as before. Error normalization below handles the absolute paths
            # direct Lean prints.
            result = (build_module_direct(ws, "Proofs", deadline=deadline,
                                          header_snapshot=header_snapshot) if use_direct else None)
            if result is None:
                result = (_lake(ws, ["build", "Proofs"], deadline=deadline) if deadline is not None
                          else _lake(ws, ["build", "Proofs"]))
            output = result.output
            status = result.status
        if status == 0:
            return removed
        text = ANSI.sub("", output)
        errors = _proof_errors(text, ws.root)
        _locate_fileless_import_errors(errors, ws)
        main_errors = [entry for entry in errors if entry.get("file") == "Proofs.lean"]
        helper_errors = [entry for entry in errors if entry.get("file") != "Proofs.lean"]
        error_lines = sorted({entry["line"] - 1 for entry in main_errors if entry.get("line") is not None})
        lines = path.read_text().splitlines()
        scopes = _namespace_scopes(lines)
        doomed = []
        for start, end, _ in _blocks(lines):
            # Any failing top-level block (declaration or command such as
            # `#eval`) is removed; imports are not, as removing one changes
            # what every later declaration means.
            if not lines[start].startswith("import ") and any(start <= n < end for n in error_lines):
                doomed.append((start, end))

        def covered_by_removal(entry):
            line = entry.get("line")
            return line is not None and any(start <= line - 1 < end for start, end in doomed)

        unassigned_main = [entry for entry in main_errors if not covered_by_removal(entry)]
        unassigned_ids = {id(entry) for entry in unassigned_main}
        helper_ids = {id(entry) for entry in helper_errors}
        file_evidence = [entry for entry in errors if id(entry) in helper_ids or id(entry) in unassigned_ids]
        for entry in file_evidence[:5]:
            record_file_evidence(entry, round_index)

        if not doomed:
            if seeded:
                # Bounded comparator output can omit the compiler diagnostics.
                # Do not guess from it; discard the seed and run round zero
                # exactly as the unseeded implementation would have.
                initial_output = None
                continue
            return None
        removals = []
        for start, end in doomed:
            block = "\n".join(lines[start:end])
            match = DECL_NAME.search(block)
            local_name = match.group(1) if match else None
            namespace = ".".join(scopes[start]) if start < len(scopes) else ""
            name = _qualified_name(local_name, scopes[start]) if local_name else f"line {start + 1}"
            entries = [entry for entry in main_errors
                       if entry.get("line") is not None and start <= entry["line"] - 1 < end]
            messages = [_format_error(entry) for entry in entries]
            removed[name] = "\n".join(messages) or "does not elaborate"
            removals.append((start, end, name, local_name, namespace, block, entries, removed[name]))
        for start, end, name, local_name, namespace, block, entries, message in removals:
            if diagnostics is not None:
                first = entries[0] if entries else {}
                diagnostics.append({
                    "name": name if local_name else None,
                    "local_name": local_name,
                    "namespace": namespace or None,
                    "kind": _declaration_kind(block), "file": "Proofs.lean",
                    "line": first.get("line", start + 1), "column": first.get("column"),
                    "round": round_index, "block_line": start + 1,
                    "message": message[:PROOF_MESSAGE_LIMIT], "goal": proof_goal(message),
                    "errors": [_bounded_error(entry) for entry in entries[:5]],
                })
        for start, end, _name, _local, _namespace, _block, _entries, _message in reversed(removals):
            for index in range(start, end):
                lines[index] = ""
        path.write_text("\n".join(lines) + "\n")
        round_index += 1
    return None

def _messages(text):
    return [(entry["line"], _format_error(entry)) for entry in _proof_errors(text)]


@dataclass(frozen=True)
class ProofBuildEvidence:
    """Compiler output ProofCI itself attributes to one proof-module build."""

    output: str
    input_digest: str
    compile_kind: str
    complete: bool


@dataclass
class Verdict:
    accepted: bool
    reason: str
    output: str
    proof_build_evidence: ProofBuildEvidence | None = None


COMPARATOR_PRIMITIVE_TARGETS = (
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
    "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat",
    "String", "String.mk", "Char", "optParam", "autoParam", "semiOutParam", "outParam",
)


def comparator_export_targets(theorems):
    return ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *theorems,
            *PERMITTED_AXIOMS, *COMPARATOR_PRIMITIVE_TARGETS]


_EXPORT_LEAN_PATHS = {}
_EXPORT_LEAN_PATHS_LOCK = threading.Lock()


def cached_lean_path(ws):
    template = runtime_lean_path_template()
    if not template:
        return None
    return template.replace("{build_lib}", str(ws.root / ".lake" / "build" / "lib" / "lean"))


def _export_lean_path(ws):
    """The search path Lake would compute for this workspace, without another Lake startup."""
    key = str(ws.root)
    with _EXPORT_LEAN_PATHS_LOCK:
        cached = _EXPORT_LEAN_PATHS.get(key)
    if cached:
        return cached
    value = cached_lean_path(ws)
    if value is None:
        result = _lake(ws, ["env"], writable=False)
        if result.status != 0:
            raise RuntimeError("lake env failed")
        value = next((line[len("LEAN_PATH="):] for line in result.output.splitlines()
                      if line.startswith("LEAN_PATH=")), "")
    if not value:
        raise RuntimeError("lake env did not report LEAN_PATH")
    with _EXPORT_LEAN_PATHS_LOCK:
        _EXPORT_LEAN_PATHS[key] = value
    return value


def forget_lean_path(ws):
    """Drop a disposable workspace's cached Lake search path."""
    with _EXPORT_LEAN_PATHS_LOCK:
        _EXPORT_LEAN_PATHS.pop(str(ws.root), None)


def export_module(ws, module, theorems, destination: Path, timeout=900, deadline=None):
    """Export a compiled module exactly as the comparator does, or None when the exporter cannot run.

    The export is produced in a read-only sandbox and streamed through an
    already-open file descriptor, so the untrusted build tree never needs write
    access outside `.lake`. The comparator still performs all comparisons and
    kernel checks on the result."""
    binary = shutil.which("leanexport")
    if not binary:
        return None
    destination.parent.mkdir(parents=True, exist_ok=True)
    temporary = destination.with_name(destination.name + ".tmp")
    try:
        env = {
            "LEAN_PATH": _export_lean_path(ws),
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "LEAN_ABORT_ON_PANIC": "1",
        }
        result = sandbox.run(
            [binary, module, "--", *comparator_export_targets(theorems)],
            readable=[ws.root], writable=[], cwd=ws.root, env=env, timeout=timeout,
            stdout_path=temporary, deadline=deadline)
        if result.status == 0 and not result.timed_out and temporary.is_file() and temporary.stat().st_size:
            os.replace(temporary, destination)
            try:
                os.chmod(destination, 0o444)
            except OSError:
                try:
                    destination.unlink()
                except OSError:
                    pass
                return None
            return destination
    except (OSError, RuntimeError, sandbox.SandboxUnavailable):
        pass
    try:
        temporary.unlink()
    except OSError:
        pass
    return None


def write_comparator_config(ws, theorems, external_nanoda=True, path=None):
    config = {
        "challenge_module": "Contract", "solution_module": "Proofs",
        "theorem_names": list(theorems), "definition_names": [],
        "permitted_axioms": list(PERMITTED_AXIOMS),
    }
    if external_nanoda:
        config["external_kernels"] = {"nanoda": ["nanoda_bin"]}
    (path or ws.root / "comparator.json").write_text(json.dumps(config))


def comparator(ws, theorems, timeout=1800, challenge_export=None, controller_ws=None, deadline=None,
               prebuilt_input_digest=None, read_only_solution_cache=False):
    """Judge proofs, keeping proof compilation out of the comparator workspace.

    Without exports `lake comparator` is the first and only consumer of the
    proof workspace, exactly as before. Export mode is different: proof code
    has already run before the comparator starts. In that mode `ws` is either
    kept pristine and internally cloned for the solution build or, when
    `controller_ws` is supplied, is already the caller-owned disposable
    solution copy and `controller_ws` is the pristine workspace to clone for a
    fallback. Either way the comparator never launches in the proof-built
    solution tree. `prebuilt_input_digest` may skip only an artifact build whose exact proof,
    model, and contract source bytes were already observed successfully in this
    verifier run. With `read_only_solution_cache`, `ws` may be shared by
    concurrent export-only judges; a cache miss therefore falls back to an
    ordinary comparator instead of ever compiling into that shared tree.
    """
    started = time.monotonic()
    overall_deadline = started + timeout
    if deadline is not None:
        overall_deadline = min(overall_deadline, float(deadline))
    result = None
    # Comparator invocations can share one proof-built workspace. Their input
    # files still need invocation-unique names: per-theorem judges run
    # concurrently and must never overwrite each other's config or export.
    config_fd, config_name = tempfile.mkstemp(
        prefix=f"{ws.root.name}-comparator-", suffix=".json", dir=ws.root.parent)
    os.close(config_fd)
    config_path = Path(config_name)
    if challenge_export is not None:
        try:
            result = _comparator_from_exports(
                ws, theorems, timeout, challenge_export,
                controller_ws=controller_ws, config_path=config_path, deadline=overall_deadline,
                prebuilt_input_digest=prebuilt_input_digest,
                read_only_solution_cache=read_only_solution_cache)
        except (OSError, sandbox.SandboxUnavailable):
            # Export mode is only an optimization. A failure before a verdict
            # falls back to the standard comparator from fresh trusted state.
            result = None
    if result is None:
        fallback_ws = ws
        fallback_tmp = None
        if challenge_export is not None and controller_ws is not None:
            # `ws` is the proof-built solution copy in this fast path. Never
            # launch Lake there again: rebuild a pristine fallback workspace
            # from the trusted controller, overlaying only the proof sources.
            fallback_tmp = tempfile.TemporaryDirectory(
                prefix=f"{ws.root.name}-fallback-", dir=ws.root.parent)
            fallback_ws = clone(controller_ws, Path(fallback_tmp.name) / "workspace", proofs_from=ws)
        try:
            # lake comparator applies its own bwrap sandbox to the untrusted build.
            write_comparator_config(ws, theorems, external_nanoda=True, path=config_path)
            remaining = max(1, int(overall_deadline - time.monotonic()))
            result = _comparator_run(fallback_ws, remaining, config_path=config_path,
                                     deadline=overall_deadline)
        finally:
            if fallback_tmp is not None:
                fallback_tmp.cleanup()
    accepted = result.status == 0 and "Your solution is okay!" in result.output
    evidence = getattr(result, "proof_build_evidence", None)
    return Verdict(accepted, "" if accepted else classify(result.output), result.output, evidence)


def _path_within(path: Path, root: Path):
    try:
        path.resolve().relative_to(root.resolve())
        return True
    except (OSError, ValueError):
        return False


def _export_identity(path: Path):
    """A content and inode identity for checking that an export stayed immutable."""
    try:
        if not path.is_file():
            return None
        stat = path.stat()
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
        return (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, digest.hexdigest())
    except OSError:
        return None


def _comparator_from_exports(ws, theorems, timeout, challenge_export, controller_ws=None,
                             config_path=None, deadline=None, prebuilt_input_digest=None,
                             read_only_solution_cache=False):
    deadline = min(time.monotonic() + timeout, deadline if deadline is not None else time.monotonic() + timeout)
    export_base = ws
    solution_tmp = None
    if controller_ws is None:
        # Backward-compatible safe path: the workspace passed by the caller is
        # the pristine controller, so candidate compilation needs its own copy.
        solution_tmp = tempfile.TemporaryDirectory(
            prefix=f"{ws.root.name}-solution-", dir=ws.root.parent)
        solution_ws = clone(ws, Path(solution_tmp.name) / "workspace")
    else:
        # Fast path used by the pipeline: the caller already made this copy
        # exclusively for the solution build. `controller_ws` stays pristine.
        solution_ws = ws
    controller_tmp = None
    try:
        # Capture a clean comparator launch context before proof code runs.
        # It deliberately has an empty `.lake`: Lake documents export-mode
        # comparison as a clean-build operation, and no proof-produced artifact
        # can be present before compilation has started.
        controller_tmp = tempfile.TemporaryDirectory(
            prefix=f"{export_base.root.name}-controller-", dir=export_base.root.parent)
        controller_template = ws if controller_ws is None else controller_ws
        controller = clone_comparator_controller(
            controller_template, Path(controller_tmp.name) / "workspace", proofs_from=solution_ws)

        prebuilt = False
        if prebuilt_input_digest is not None:
            # The input digest is trusted metadata from this verifier run. The
            # artifact cache itself is deliberately not inspected or copied on
            # the host: `leanexport` consumes it inside the sandbox, and any
            # export/comparison failure uses the ordinary comparator below.
            prebuilt = proof_input_digest(solution_ws) == prebuilt_input_digest
            if not prebuilt and read_only_solution_cache:
                # A shared proof-built tree may be serving concurrent read-only
                # exports. Never compile into it, even when its inputs changed.
                return None
        build_input_digest = None
        compile_kind = None
        if prebuilt:
            build = sandbox.Result(0, "")
        else:
            build_input_digest = proof_input_digest(solution_ws)
            build = build_module_direct(solution_ws, "Proofs", timeout=timeout, deadline=deadline)
            if build is None:
                compile_kind = "lake"
                build = _lake(solution_ws, ["build", "Proofs"], timeout=timeout, deadline=deadline)
            else:
                compile_kind = "direct"
        if build.timed_out:
            return sandbox.Result(124, build.output or "comparator timed out", True,
                                  queued=getattr(build, "queued", False), deadline_exceeded=getattr(build, "deadline_exceeded", False))
        if build.status != 0:
            # Direct Lean prints absolute paths in the disposable solution
            # workspace. Pruning consumes this output in a separate repair
            # copy of the same sources, so make proof-tree paths relative at
            # the point where their origin is known exactly.
            output = "Building Proofs\n" + build.output.replace(str(solution_ws.root) + "/", "")
            result = sandbox.Result(build.status, output)
            if build_input_digest is not None and compile_kind is not None:
                complete = bool(getattr(build, "output_complete", False))
                result.proof_build_evidence = ProofBuildEvidence(
                    output, build_input_digest, compile_kind, complete)
            return result

        solution_export = config_path.with_name(config_path.stem + "-solution.export")
        remaining = max(1, int(deadline - time.monotonic()))
        exported = export_module(solution_ws, "Proofs", theorems, solution_export, timeout=remaining,
                                 deadline=deadline)
        if exported is None or Path(exported) != solution_export:
            return None
        if callable(challenge_export):
            try:
                challenge_export = challenge_export()
            except Exception:
                return None
        if challenge_export is None:
            return None
        challenge_path = Path(challenge_export)
        if not challenge_path.is_file():
            return None
        checked_paths = [Path(exported), challenge_path]
        if config_path is not None:
            checked_paths.append(Path(config_path))
        if any(_path_within(path, solution_ws.root) for path in checked_paths):
            return None
        return _run_export_comparator(
            controller, theorems, challenge_path, exported, deadline, config_path=config_path)
    finally:
        if controller_tmp is not None:
            controller_tmp.cleanup()
        if solution_tmp is not None:
            solution_tmp.cleanup()
        forget_lean_path(solution_ws)


def _run_export_comparator(ws, theorems, challenge_export: Path, exported: Path, deadline,
                           config_path=None):
    remaining = max(1, int(deadline - time.monotonic()))
    write_comparator_config(ws, theorems, external_nanoda=False, path=config_path)
    solution_identity = _export_identity(Path(exported))
    challenge_identity = _export_identity(Path(challenge_export))
    if solution_identity is None or challenge_identity is None:
        return sandbox.Result(2, "comparator input export unavailable")
    nanoda_thread, nanoda_results = start_nanoda_kernel(exported, remaining, deadline=deadline)
    try:
        result = _comparator_run(ws, remaining, Path(challenge_export), exported,
                                 config_path=config_path, deadline=deadline)
    finally:
        nanoda = finish_nanoda_kernel(nanoda_thread, nanoda_results)
    if (_export_identity(Path(exported)) != solution_identity
            or _export_identity(Path(challenge_export)) != challenge_identity):
        return sandbox.Result(2, "comparator input export changed during comparison")
    if nanoda.status != 0:
        output = result.output
        if output and not output.endswith("\n"):
            output += "\n"
        if getattr(nanoda, "queued", False) or getattr(nanoda, "deadline_exceeded", False):
            output += nanoda.output or "nanoda kernel timed out before it started"
        else:
            output += "nanoda kernel rejected the solution"
            if nanoda.output:
                output += "\n" + nanoda.output[-2000:]
        return sandbox.Result(result.status or nanoda.status, output, nanoda.timed_out,
                              queued=getattr(nanoda, "queued", False), deadline_exceeded=getattr(nanoda, "deadline_exceeded", False))
    return result


def nanoda_kernel(export_path: Path, timeout=900, deadline=None):
    """Run nanoda over an export with the same input Lake's comparator gives it."""
    binary = shutil.which("nanoda_bin")
    if not binary:
        return sandbox.Result(2, "nanoda kernel unavailable")
    config_path = export_path.with_name(export_path.name + ".nanoda.json")
    config_path.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(export_path),
        "permitted_axioms": list(PERMITTED_AXIOMS),
        "unpermitted_axiom_hard_error": False, "num_threads": 4,
        "nat_extension": True, "string_extension": True,
    }))
    readable = [export_path, config_path, Path(binary)]
    resolved = Path(binary).resolve()
    if resolved != Path(binary):
        readable.append(resolved)
    try:
        return sandbox.run([binary, str(config_path)], readable=readable, writable=[], cwd="/tmp",
                           env={"LEAN_ABORT_ON_PANIC": "1"}, timeout=timeout, deadline=deadline)
    except (OSError, RuntimeError, sandbox.SandboxUnavailable) as error:
        return sandbox.Result(2, f"nanoda kernel unavailable: {error}")


def start_nanoda_kernel(export_path: Path, timeout=900, deadline=None):
    results = []

    def run():
        try:
            results.append(nanoda_kernel(export_path, timeout, deadline=deadline))
        except BaseException as error:
            results.append(sandbox.Result(2, f"nanoda kernel unavailable: {error}"))

    thread = threading.Thread(target=run)
    thread.start()
    return thread, results


def finish_nanoda_kernel(thread, results):
    thread.join()
    return results[0] if results else sandbox.Result(2, "nanoda kernel did not report a result")


def _comparator_run(ws, timeout, challenge_export=None, solution_export=None, config_path=None,
                    deadline=None):
    import subprocess
    command = ["lake", "comparator"]
    if config_path is not None:
        command.append(f"--config={config_path}")
    if challenge_export is not None and solution_export is not None:
        command += ["--challenge-from-export", str(challenge_export),
                    "--solution-from-export", str(solution_export)]
    try:
        with resources.cpu_lane(timeout=timeout, deadline=deadline):
            execution_timeout = timeout
            if deadline is not None:
                remaining = float(deadline) - time.monotonic()
                if remaining <= 0:
                    return sandbox.Result(124, "comparator wall deadline expired before it started", True,
                                          queued=True, deadline_exceeded=True)
                execution_timeout = min(timeout, remaining)
            done = subprocess.run(command, cwd=ws.root, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, timeout=execution_timeout,
                                  env={**os.environ, "HOME": "/tmp/home"})
        return sandbox.Result(done.returncode, done.stdout[-sandbox.MAX_OUTPUT:].decode("utf-8", "replace"))
    except resources.CpuAdmissionTimeout as error:
        return sandbox.Result(124, str(error), True, queued=True,
                              deadline_exceeded=error.deadline_exceeded)
    except subprocess.TimeoutExpired:
        return sandbox.Result(124, "comparator timed out", True)


def classify(output):
    text = output
    if "wall deadline expired" in text or "CPU lane" in text or "no CPU lane became available" in text:
        return "the comparator did not start: " + " ".join(text.strip().split())
    if "comparator input export changed during comparison" in text:
        return "a comparator input export changed during comparison"
    if "comparator input export unavailable" in text:
        return "a comparator input export is unavailable"
    if "nanoda kernel rejected the solution" in text:
        return "the external nanoda kernel rejects the proof"
    if "kernel rejected the solution" in text:
        return "the Lean kernel rejects the proof"
    if "statement do not match" in text or "statements do not match" in text:
        match = re.search(r"do not match: '([^']+)'", text)
        name = f" `{match.group(1)}`" if match else ""
        return f"the proof of{name} states something different from the contract"
    if "Building Proofs" in text and re.search(r"error: .*Proofs", text) and "Exporting" not in text.split("Building Proofs", 1)[1]:
        return "the proofs do not build:\n" + _errors(text.split("Building Proofs", 1)[1])
    if "sorryAx" in text or "uses `sorry`" in text.split("Building Proofs", 1)[-1]:
        return "a proof uses `sorry`"
    match = re.search(r"(?im)^.*axiom.*$", text.split("Building Proofs", 1)[-1])
    if match and "kernel accepts" not in match.group(0):
        return "a proof depends on a forbidden axiom: " + match.group(0).strip()
    for pattern in (r"(?im)^.*(does not match|mismatch|differs).*$", r"(?im)^.*not found.*$",
                    r"(?im)^.*rejects.*$", r"(?im)^error.*$"):
        match = re.search(pattern, text)
        if match:
            return match.group(0).strip()
    return "the comparator rejected the proofs"


def _errors(text, limit=30):
    cleaned = re.sub(r"\x1b\[[0-9;?]*[A-Za-z]", "", text)
    keep = [line for line in cleaned.splitlines()
            if not line.startswith(("- ", "⚠", "✔", "warning:", "Note:")) and line.strip()]
    errors = [i for i, line in enumerate(keep) if "error" in line]
    if errors:
        keep = keep[errors[0]:]
    return "\n".join(keep[:limit])
