"""`proofci init`: scaffold a ProofCI adoption in a TypeScript or Rust repository.

For coding agents onboarding a repository that has no `proofci.yaml` yet. In a
TypeScript package one command runs the same analysis as `scan` (every exported
function is translated or refused, nothing is re-implemented here), picks
targets a reviewer cares about -- translated, called by other code in the
repository, preferring the pure decision/arithmetic helpers. In a Rust library
crate the selection is deliberately conservative: the crate shape is validated
with the same staging rules verification uses, targets must be named explicitly,
and Rust source is not parsed. Target existence and translation are left to the
real toolchain.

Both flows write:

    proofci.yaml                     the manifest: targets + placeholder guarantees
    proofci/Contract.lean            one placeholder guarantee per target
    proofci/Proofs.lean              imports only; the agent writes the proofs
    .github/workflows/proofci.yml    the pull_request_target workflow

The placeholders are honest: each contract theorem states `False`, so the
check fails until an agent writes a real statement -- a scaffolded guarantee
can never pass trivially. Init fails closed: it refuses to overwrite any file
it would write, and `--preview` reports the same plan without writing anything.
"""

import json
import os
import re
import sys
import tempfile
from pathlib import Path

from . import check as check_mod
from . import manifest, rust, typescript
from .extract import lean_module_name

# The action ref the scaffolded workflow pins: the latest release. Each release
# bumps this constant -- the scaffold's JSON and stderr both show which ref was
# written.
ACTION_REF = "nhestrompia/proofci@v0.3.2"

# The workflow from docs/getting-started.md#6: pull_request_target, so a pull
# request can't edit the check that judges it.
WORKFLOW = f"""name: ProofCI
on:
  pull_request_target:
    types: [opened, synchronize, reopened]
  merge_group:
  push:
    branches: [main]
permissions:
  contents: read
  pull-requests: read
jobs:
  proofci:
    runs-on: ubuntu-latest
    timeout-minutes: 30
    steps:
      - uses: {ACTION_REF}
        with:
          path: .
"""

# The placeholder statement. `False` mentions no function and can never be
# proved, so the contract audit reports it `contract-stale` until the agent
# replaces it -- it cannot pass as a trivial guarantee.
PLACEHOLDER = """\
/-- TODO: state in plain words what `{function}` guarantees (a reviewer reads
    this sentence in the report), then replace `False` with the real
    statement. This placeholder proves nothing and is meant to fail. See
    {reference} for statement shapes the checker accepts. -/
theorem {theorem} : False := by sorry
"""

TS_REFERENCE = "docs/skills/proofci/reference/contracts.md"
RUST_REFERENCE = "docs/getting-started.md and docs/writing-proofs.md"

# A `boolean`/`number`/`bigint` return annotation marks the pure decision and
# arithmetic helpers: ranking heuristic only, an unannotated target still
# ranks, just later.
_TS_RETURN = re.compile(
    r"export\s+(?:async\s+)?function\s+{name}\s*\([^)]*\)\s*:\s*(boolean|number|bigint)\b"
    r"|export\s+const\s+{name}\s*=\s*(?:async\s*)?\([^)]*\)\s*:\s*(boolean|number|bigint)\b")


def _snake(name):
    """`calculateFee` -> `calculate_fee`, for manifest ids and theorem names."""
    name = re.sub(r"([A-Z]+)(?=[A-Z][a-z])", r"\1_", name)
    name = re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", name)
    return name.lower().replace("$", "_")


def _kebab(name):
    return _snake(name).replace("_", "-")


def _function_name(function):
    """The leaf function name in either `file.ts::fn` or `crate::module::fn`."""
    return function.rsplit("::", 1)[-1]


def _decision_like(checkout, package_rel, function):
    file, name = function.split("::", 1)
    try:
        text = (checkout / package_rel / file).read_text(errors="replace")
    except OSError:
        return False
    return bool(re.search(_TS_RETURN.pattern.format(name=re.escape(name)), text))


def _rank_candidates(checkout, package_rel, probe_outcome):
    """Order exported functions for targeting: translated first, called by
    other code in the repository (a proof about dead code proves nothing),
    then the pure decision/arithmetic helpers."""
    functions = probe_outcome.get("functions", [])
    translated = [entry["function"] for entry in functions if entry.get("translated")]
    dead = set(typescript.uncalled(checkout, package_rel, translated)) if translated else set()
    order = {entry["function"]: index for index, entry in enumerate(functions)}
    ranked = sorted(translated,
                    key=lambda f: (f in dead,
                                   not _decision_like(checkout, package_rel, f),
                                   order[f]))
    return ranked, dead


def _pick(probe_outcome, ranked, dead, targets, limit):
    """The requested `file::fn` list, or the top `limit` ranked candidates.
    A requested target that doesn't translate is an error, never silently
    dropped; dead code is never a default target (pass it in --targets)."""
    if targets is None:
        return [f for f in ranked if f not in dead][:limit]
    functions = {entry["function"]: entry for entry in probe_outcome.get("functions", [])}
    chosen = []
    for function in targets:
        entry = functions.get(function)
        if entry is None:
            known = "\n  ".join(sorted(functions)) or "(none)"
            raise check_mod.ConfigError(
                f"`{function}` is not an exported function of this package; the scan found:\n  {known}")
        if entry.get("skipped"):
            raise check_mod.ConfigError(f"`{function}` was not scanned; run `proofci scan` first")
        if not entry.get("translated"):
            hint = f" ({entry['hint']})" if entry.get("hint") else ""
            raise check_mod.ConfigError(
                f"`{function}` does not translate: {entry.get('reason', 'unsupported')}{hint}")
        chosen.append(function)
    return chosen


def _target_id(function, taken):
    base = _kebab(_function_name(function)) or "target"
    base = re.sub(r"[^a-z0-9-]", "", base).strip("-") or "target"
    if not base[0].isalpha():
        base = "f-" + base
    base = base[:56].rstrip("-")  # manifest ids cap at 64; leave room for "-NN"
    candidate, suffix = base, 2
    while candidate in taken:
        candidate = f"{base}-{suffix}"
        suffix += 1
    taken.add(candidate)
    return candidate


def _theorem(function, taken):
    base = _snake(_function_name(function))
    base = re.sub(r"[^a-z0-9_']", "", base).strip("_") or "spec"
    if not re.match(r"^[A-Za-z_]", base):
        base = "spec_" + base
    candidate, suffix = f"{base}_spec", 2
    while candidate in taken:
        candidate = f"{base}_spec_{suffix}"
        suffix += 1
    taken.add(candidate)
    return candidate


def _yaml(value):
    """A scalar for the manifest: JSON quoting is valid YAML and escapes any
    `:`/`#`/space a path or name could hold."""
    return json.dumps(value)


def _manifest(package_rel, plan):
    lines = ["version: 1", "language: typescript",
             f"package: {_yaml(package_rel)}", "lean: proofci",
             "", "# behavior: block    # make a behaviour change on any export of a changed",
             "#                    # module block (default `report`: it warns only)",
             "",
             "# Block a guarantee unless its function's Lean view is proved to match JavaScript",
             "# (the bridge). Without it, a guarantee about a function that is only tested",
             "# against Node, or not compared with Node at all (an assumed outside call),",
             "# still verifies — about the Lean view only. Changing it is a policy change.",
             "require_bridge: true",
             "", "targets:"]
    for target in plan:
        lines += [f"  - id: {_yaml(target['id'])}", f"    function: {_yaml(target['function'])}",
                  "    guarantees:", "      - id: spec", f"        theorem: {_yaml(target['theorem'])}"]
    return "\n".join(lines) + "\n"


def _rust_manifest(crate_rel, plan):
    lines = ["version: 1", f"crate: {_yaml(crate_rel)}", "lean: proofci", "", "targets:"]
    for target in plan:
        lines += [f"  - id: {_yaml(target['id'])}", f"    function: {_yaml(target['function'])}",
                  "    guarantees:", "      - id: spec", f"        theorem: {_yaml(target['theorem'])}"]
    return "\n".join(lines) + "\n"


def _lean_opening(module, crate_namespace=None):
    opening = f"import {module}\n"
    if crate_namespace:
        opening += f"open Aeneas Aeneas.Std Result {crate_namespace}\n"
    return opening + "\n"


def _contract(module, plan, reference=TS_REFERENCE, crate_namespace=None):
    return (_lean_opening(module, crate_namespace)
            + "\n".join(PLACEHOLDER.format(function=t["function"], theorem=t["theorem"],
                                            reference=reference)
                         for t in plan))


def _proofs(module, crate_namespace=None):
    return (_lean_opening(module, crate_namespace)
            + "-- Prove each theorem of Contract.lean here, restated exactly.\n"
              "-- Iterate with `proofci dev --repo . --json`.\n")


def _requested_targets(targets):
    return [t.strip() for t in targets.split(",") if t.strip()] if targets else None


def _plan_writes(checkout, files):
    """Validate every output path and staging sibling before anything is written."""
    planned = []
    for path in files:
        parent = path.parent.resolve()
        if parent != checkout and checkout not in parent.parents:
            raise check_mod.ConfigError(
                f"{path.parent} resolves outside the checkout; refusing to write there")
        temp = path.with_name(path.name + ".proofci-tmp")
        if temp.exists() or temp.is_symlink():
            raise check_mod.ConfigError(
                f"{temp} already exists; refusing to overwrite it")
        missing = []
        current = path.parent
        while current != checkout and not current.exists() and checkout in current.parents:
            missing.append(current)
            current = current.parent
        planned.append((path, temp, missing))
    return planned


def _write_files(checkout, files, planned):
    """Stage complete files, then publish each without replacing a late arrival."""
    made, staged = {}, {}
    created = {directory for _, _, missing in planned for directory in missing}
    try:
        for path, temp, _ in planned:
            path.parent.mkdir(parents=True, exist_ok=True)
            with temp.open("x", encoding="utf-8") as stream:
                staged[temp] = os.fstat(stream.fileno())
                stream.write(files[path])
        for path, temp, _ in planned:
            # A sibling hard link publishes the complete file atomically and
            # fails if another writer created the destination after preflight.
            path.hardlink_to(temp)
            made[path] = staged[temp]
        for temp in staged:
            temp.unlink()
    except OSError as error:
        # A concurrent editor may have replaced an earlier destination.
        for path, original in (made | staged).items():
            try:
                if os.path.samestat(path.lstat(), original):
                    path.unlink()
            except FileNotFoundError:
                pass
        for directory in sorted(created, key=lambda item: len(item.parts), reverse=True):
            try:
                directory.rmdir()
            except OSError:
                pass
        raise check_mod.ConfigError(f"could not write {error.filename}: {error.strerror}")
    return [str(path.relative_to(checkout)) for path in made]


def _finish(checkout, language, module, plan, files, as_json, preview, extra=None):
    planned = _plan_writes(checkout, files)
    made = [str(path.relative_to(checkout)) for path in files]
    document = {
        "version": 1,
        "language": language,
        "module": module,
        "targets": plan,
        "files": made,
        "action": ACTION_REF,
        "next": [
            "fill in each placeholder theorem in proofci/Contract.lean",
            "prove them in proofci/Proofs.lean (iterate with `proofci dev --repo . --json`)",
            "run `proofci local --repo .` before opening the pull request",
        ],
    }
    if extra:
        document.update(extra)
    if preview:
        document["preview"] = True
        document["file_contents"] = {str(path.relative_to(checkout)): text for path, text in files.items()}
    else:
        made = _write_files(checkout, files, planned)
        document["files"] = made
    if as_json:
        print(json.dumps(document, indent=2))
    verb = "previewed" if preview else "scaffolded"
    print(f"proofci: {verb} {len(plan)} target(s) in {checkout}" +
          (" (nothing written)" if preview else "") + ":", file=sys.stderr)
    for target in plan:
        print(f"  {target['id']}: {target['function']} -> {target['theorem']}", file=sys.stderr)
    print(("proofci: would write " if preview else "proofci: wrote ") + ", ".join(made), file=sys.stderr)
    print("proofci: each contract theorem is a `False` placeholder that fails until a real "
          "statement replaces it; the placeholder itself proves nothing. Then prove the "
          "statement in proofci/Proofs.lean and run `proofci local`.",
          file=sys.stderr)
    print(f"proofci: the workflow pins {ACTION_REF}", file=sys.stderr)
    return 0


def _adoption_files(checkout):
    return {
        "manifest": checkout / manifest.MANIFEST_NAME,
        "contract": checkout / "proofci" / "Contract.lean",
        "proofs": checkout / "proofci" / "Proofs.lean",
        "workflow": checkout / ".github" / "workflows" / "proofci.yml",
    }


def _refuse_existing(checkout):
    # Fail closed before any analysis: never overwrite an existing adoption.
    written = list(_adoption_files(checkout).values())
    existing = [str(path.relative_to(checkout)) for path in written
                if path.exists() or path.is_symlink()]
    if existing:
        raise check_mod.ConfigError(
            "refusing to overwrite existing files: " + ", ".join(existing))


def _run_typescript(checkout, package_rel, targets, limit, as_json, preview, vendor, work_dir):
    if not (checkout / package_rel / "package.json").is_file():
        raise check_mod.ConfigError(
            f"no package.json in {package_rel} -- init onboards TypeScript packages")
    if package_rel == ".":
        try:
            declared = json.loads((checkout / "package.json").read_text()).get("name")
        except (ValueError, OSError):
            declared = None
        if not isinstance(declared, str) or not declared:
            raise check_mod.ConfigError(
                "a root package needs a `name` in package.json: the check mounts the "
                "checkout under a different directory name, so the Lean module can only "
                "be named after the declared package name -- add one and re-run init")

    try:
        active = check_mod.load_manifest(checkout)
    except (check_mod.ConfigError, manifest.ManifestError):
        active = None
    with tempfile.TemporaryDirectory(prefix="proofci-init-", dir=work_dir) as tmp:
        outcome = typescript.probe(
            checkout, package_rel, Path(tmp),
            assumes=active.assumes if active else (), effects=active.effects if active else (),
            vendor_dir=vendor.resolve() if vendor else None)

    ranked, dead = _rank_candidates(checkout, package_rel, outcome)
    chosen = _pick(outcome, ranked, dead, targets, limit)
    if not chosen:
        raise check_mod.ConfigError(
            "no translatable, called exported function found -- run `proofci scan --repo .` "
            "to see what the translator refused, then pass `--targets file::fn,...` once fixed")

    ids, theorems = set(), set()
    plan = [{"function": f,
             "id": _target_id(f, ids),
             "theorem": _theorem(f, theorems)} for f in chosen]
    module = lean_module_name(typescript.module_name(checkout / package_rel))

    files = {
        checkout / manifest.MANIFEST_NAME: _manifest(package_rel, plan),
        checkout / "proofci" / "Contract.lean": _contract(module, plan),
        checkout / "proofci" / "Proofs.lean": _proofs(module),
        checkout / ".github" / "workflows" / "proofci.yml": WORKFLOW,
    }
    return _finish(checkout, "typescript", module, plan, files, as_json, preview)


def _rust_plan(crate, requested):
    if not requested:
        raise check_mod.ConfigError(
            "Rust init does not guess targets. Pass them explicitly, for example:\n"
            f"  proofci init --repo . --crate {crate.relative} --targets {crate.crate_name}::function\n"
            "Init validates the crate shape and target path form only; it does not parse Rust source "
            "or run Charon/Aeneas. Target existence and translation are checked with `proofci dev`.")
    if len(set(requested)) != len(requested):
        raise check_mod.ConfigError("a Rust target is listed twice; remove the duplicate")
    for function in requested:
        if not manifest.RUST_PATH.match(function):
            raise check_mod.ConfigError(
                f"`{function}` is not a Rust target path such as `{crate.crate_name}::function`")
        if not function.startswith(crate.crate_name + "::"):
            raise check_mod.ConfigError(
                f"`{function}` is not in crate `{crate.crate_name}`; name the crate explicitly, "
                f"for example `{crate.crate_name}::{function.rsplit('::', 1)[-1]}`")
    ids, theorems = set(), set()
    return [{"function": f,
             "id": _target_id(f, ids),
             "theorem": _theorem(f, theorems)} for f in requested]


def _run_rust(checkout, crate_rel, targets, as_json, preview, work_dir):
    try:
        crate_rel = rust.relative_path(crate_rel)
    except rust.DiscoveryError as error:
        raise check_mod.ConfigError(str(error)) from None
    try:
        with tempfile.TemporaryDirectory(prefix="proofci-rust-init-", dir=work_dir) as tmp:
            crate = rust.inspect_crate(checkout, crate_rel, Path(tmp) / "stage")
    except (rust.DiscoveryError, check_mod.extract.Unsupported) as error:
        raise check_mod.ConfigError(str(error)) from None

    plan = _rust_plan(crate, targets)
    files = {
        checkout / manifest.MANIFEST_NAME: _rust_manifest(crate.relative, plan),
        checkout / "proofci" / "Contract.lean": _contract(
            crate.module, plan, reference=RUST_REFERENCE, crate_namespace=crate.crate_name),
        checkout / "proofci" / "Proofs.lean": _proofs(crate.module, crate_namespace=crate.crate_name),
        checkout / ".github" / "workflows" / "proofci.yml": WORKFLOW,
    }
    diagnostics = {
        "crate": crate.relative,
        "crate_name": crate.crate_name,
        "discovery": {
            "library": crate.library,
            "target_selection": "explicit",
            "target_resolution": "path-form-only",
            "translation": "not-run",
        },
        "limits": [
            "init validated the Cargo library shape and target path form, "
            "but did not parse Rust source or run Charon/Aeneas",
            "the False placeholders are scaffolding only; they prove nothing and must be replaced",
        ],
    }
    return _finish(checkout, "rust", crate.module, plan, files, as_json, preview, extra=diagnostics)


def _select_language(checkout, package_rel, package_given, crate_arg):
    if crate_arg is not None and package_given:
        raise check_mod.ConfigError("pass either --crate for Rust or --package for TypeScript, not both")
    if crate_arg is not None:
        return "rust", crate_arg
    if package_given:
        return "typescript", package_rel

    root_package = (checkout / "package.json").is_file()
    root_cargo = (checkout / "Cargo.toml").is_file()
    if root_package and root_cargo:
        raise check_mod.ConfigError(
            "this checkout has both package.json and Cargo.toml at its root; pass --package for "
            "TypeScript or --crate for Rust so init does not guess")
    if root_package:
        return "typescript", package_rel

    candidates, problems = rust.find_libraries(checkout)
    if len(candidates) == 1 and candidates[0] == ".":
        return "rust", candidates[0]
    if len(candidates) == 1:
        raise check_mod.ConfigError(
            f"found one supported Rust library crate at `{candidates[0]}`; pass "
            f"`--crate {candidates[0]}` explicitly so init does not guess")
    if len(candidates) > 1:
        shown = "\n  ".join(candidates)
        raise check_mod.ConfigError(
            "more than one supported Rust library crate was found; pass --crate explicitly:\n  " + shown)
    if root_cargo or problems:
        detail = "\n".join("- " + problem for problem in problems[:8])
        raise check_mod.ConfigError(
            "no supported Rust library crate could be selected" + (":\n" + detail if detail else ""))
    raise check_mod.ConfigError(
        f"no package.json in {package_rel} and no supported Rust library crate found -- "
        "init onboards TypeScript packages or one explicitly selected Rust library crate")


def run(repo: Path, package=None, targets=None, limit=3, as_json=False, vendor=None, work_dir=None,
        crate=None, preview=False):
    """Scaffold the adoption; exit code (0 written/previewed, 2 refused/failed)."""
    checkout = Path(repo).resolve()
    if not checkout.is_dir():
        raise check_mod.ConfigError(f"{checkout} is not a directory")
    try:
        package_rel = rust.relative_path(package if package is not None else ".", field="package")
    except rust.DiscoveryError as error:
        raise check_mod.ConfigError(str(error)) from None
    _refuse_existing(checkout)

    language, selected = _select_language(checkout, package_rel, package is not None, crate)
    requested = _requested_targets(targets)
    if language == "rust":
        return _run_rust(checkout, selected, requested, as_json, preview, work_dir)
    return _run_typescript(checkout, selected, requested, limit, as_json, preview, vendor, work_dir)
