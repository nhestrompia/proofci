"""`proofci init`: scaffold a ProofCI adoption in a TypeScript repository.

For coding agents onboarding a repository that has no `proofci.yaml` yet. One
command runs the same analysis as `scan` (every exported function is translated
or refused, nothing is re-implemented here), picks targets a reviewer cares
about -- translated, called by other code in the repository, preferring the
pure decision/arithmetic helpers -- and writes:

    proofci.yaml                     the manifest: targets + placeholder guarantees
    proofci/Contract.lean            one placeholder guarantee per target
    proofci/Proofs.lean              imports only; the agent writes the proofs
    .github/workflows/proofci.yml    the pull_request_target workflow

The placeholders are honest: each contract theorem states `False`, so the
check fails until an agent writes a real statement -- a scaffolded guarantee
can never pass trivially. Init fails closed: it refuses to overwrite any file
it would write, and it refuses a Rust package outright (init is TypeScript
only; Rust onboarding follows docs/getting-started.md by hand).
"""

import json
import re
import sys
import tempfile
from pathlib import Path

from . import check as check_mod
from . import manifest, typescript
from .extract import lean_module_name

# The action ref the scaffolded workflow pins: the latest release. Each release
# bumps this constant -- the scaffold's JSON and stderr both show which ref was
# written.
ACTION_REF = "nhestrompia/proofci@v0.3.0"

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
    statement. See docs/skills/proofci/reference/contracts.md for statement
    shapes the checker accepts. -/
theorem {theorem} : False := by sorry
"""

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
    base = _kebab(function.split("::", 1)[1]) or "target"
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
    base = _snake(function.split("::", 1)[1])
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


def _contract(module, plan):
    return (f"import {module}\n\n"
            + "\n".join(PLACEHOLDER.format(function=t["function"], theorem=t["theorem"])
                        for t in plan))


def _proofs(module):
    return (f"import {module}\n\n"
            "-- Prove each theorem of Contract.lean here, restated exactly.\n"
            "-- Iterate with `proofci dev --repo . --json`.\n")


def run(repo: Path, package: str, targets=None, limit=3, as_json=False, vendor=None, work_dir=None):
    """Scaffold the adoption; exit code (0 written, 2 refused/failed)."""
    checkout = Path(repo).resolve()
    if not checkout.is_dir():
        raise check_mod.ConfigError(f"{checkout} is not a directory")
    package_rel = package.strip("/") or "."

    # Fail closed before any analysis: never overwrite an existing adoption.
    written = [checkout / manifest.MANIFEST_NAME,
               checkout / "proofci" / "Contract.lean",
               checkout / "proofci" / "Proofs.lean",
               checkout / ".github" / "workflows" / "proofci.yml"]
    existing = [str(path.relative_to(checkout)) for path in written
                if path.exists() or path.is_symlink()]
    if existing:
        raise check_mod.ConfigError(
            "refusing to overwrite existing files: " + ", ".join(existing))

    try:
        active = check_mod.load_manifest(checkout)
    except (check_mod.ConfigError, manifest.ManifestError):
        active = None
    if active is not None and active.language != "typescript":
        raise check_mod.ConfigError(
            "init scaffolds a TypeScript adoption; this repository's proofci.yaml is for Rust")
    if ((checkout / package_rel / "Cargo.toml").is_file()
            or (checkout / "Cargo.toml").is_file()):
        raise check_mod.ConfigError(
            "this looks like a Rust package, and `init` is TypeScript-only for now; "
            "follow docs/getting-started.md to adopt ProofCI by hand")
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

    with tempfile.TemporaryDirectory(prefix="proofci-init-", dir=work_dir) as tmp:
        outcome = typescript.probe(
            checkout, package_rel, Path(tmp),
            assumes=active.assumes if active else (), effects=active.effects if active else (),
            vendor_dir=vendor.resolve() if vendor else None)

    ranked, dead = _rank_candidates(checkout, package_rel, outcome)
    requested = [t.strip() for t in targets.split(",") if t.strip()] if targets else None
    chosen = _pick(outcome, ranked, dead, requested, limit)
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
    # Stage every file as a temp sibling first, then rename them all: a failed
    # write leaves nothing behind, so a re-run still passes the overwrite check.
    made, staged = [], []
    try:
        for path, text in files.items():
            parent = path.parent.resolve()
            if parent != checkout and checkout not in parent.parents:
                raise check_mod.ConfigError(
                    f"{path.parent} resolves outside the checkout; refusing to write there")
            temp = path.with_name(path.name + ".proofci-tmp")
            if temp.exists() or temp.is_symlink():
                raise check_mod.ConfigError(
                    f"{temp} already exists; refusing to overwrite it")
            path.parent.mkdir(parents=True, exist_ok=True)
            temp.write_text(text)
            staged.append((temp, path))
        for temp, path in staged:
            temp.rename(path)
            made.append(str(path.relative_to(checkout)))
    except check_mod.ConfigError:
        for temp, _ in staged:
            temp.unlink(missing_ok=True)
        for rel in made:
            (checkout / rel).unlink(missing_ok=True)
        raise
    except OSError as error:
        for temp, _ in staged:
            temp.unlink(missing_ok=True)
        for rel in made:
            (checkout / rel).unlink(missing_ok=True)
        raise check_mod.ConfigError(f"could not write {error.filename}: {error.strerror}")

    document = {
        "version": 1, "module": module,
        "targets": plan,
        "files": made,
        "action": ACTION_REF,
        "next": [
            "fill in each placeholder theorem in proofci/Contract.lean",
            "prove them in proofci/Proofs.lean (iterate with `proofci dev --repo . --json`)",
            "run `proofci local --repo .` before opening the pull request",
        ],
    }
    if as_json:
        print(json.dumps(document, indent=2))
    print(f"proofci: scaffolded {len(plan)} target(s) in {checkout}:", file=sys.stderr)
    for target in plan:
        print(f"  {target['id']}: {target['function']} -> {target['theorem']}", file=sys.stderr)
    print("proofci: wrote " + ", ".join(made), file=sys.stderr)
    print("proofci: each contract theorem is a `False` placeholder that fails until a real "
          "statement replaces it; then prove it in proofci/Proofs.lean and run `proofci local`.",
          file=sys.stderr)
    print(f"proofci: the workflow pins {ACTION_REF}", file=sys.stderr)
    return 0
