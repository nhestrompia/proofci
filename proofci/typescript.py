"""Translate a TypeScript package into Lean inside the sandbox.

The translator reads and type-checks the candidate's sources and never runs
them. See `typescript/translate.mjs` for the subset and `lean/ProofciJs.lean`
for what `number` means.
"""

import json
import os
import re
import shutil
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import urlparse

import yaml

from . import lean, resources, sandbox
from .extract import Extraction, FetchError, InfrastructureFailure, Unsupported, lean_module_name


MARKER = "PROOFCI_DIFF "
MAX_CASES = 4000


def support_dir():
    """Where the translator's companions (the comparison with Node) sit, whatever `PROOFCI_TRANSLATOR` says."""
    for candidate in (Path("/opt/proofci/typescript"),
                      Path(__file__).resolve().parent.parent / "typescript",
                      Path(sys.prefix) / "proofci-runtime" / "typescript"):
        if candidate.exists():
            return candidate
    return Path(sys.prefix) / "proofci-runtime" / "typescript"


def translator():
    """The translator sits beside its installed compiler. Tests that mount a
    checkout over the code still use the compiler from the image."""
    installed = Path("/opt/proofci/typescript/translate.mjs")
    default = installed if installed.exists() else support_dir() / "translate.mjs"
    return Path(os.environ.get("PROOFCI_TRANSLATOR", default))


def _lean_errors(output):
    return " ".join(line for line in output.splitlines() if not line.startswith(MARKER))[:800]


_MARKER_WORD = MARKER.rstrip()
_MARKER_ATTEMPT = re.compile(re.escape(_MARKER_WORD) + r"(?:\s|$)")
_RESULT_LINE = re.compile(re.escape(MARKER) + r"(agree|differ|failed|skipped) (0|[1-9][0-9]*)")


def _preview(text, limit=120):
    return repr(text[:limit]) + ("..." if len(text) > limit else "")


def _replay_infra(reason, output):
    errors = _lean_errors(output)
    return reason + (f": {errors}" if errors else "")


def _case_labels(path):
    try:
        labels = json.loads(path.read_text())
    except (OSError, ValueError, RecursionError) as error:
        return None, f"the comparison case index could not be read: {str(error)[:200]}"
    if not isinstance(labels, list) or any(not isinstance(label, str) for label in labels):
        return None, "the comparison case index is malformed"
    return labels, None


def _run_model_replay(out, ws, timeout, deadline=None):
    """Run one generated Lean comparison in the same sandbox shape as the main replay."""
    binary = shutil.which("lean")
    lean_path = lean.cached_lean_path(ws) if binary else None
    if binary and lean_path:
        return sandbox.run([binary, str(out / "Differential.lean")], readable=[ws.root, out],
                           writable=[], cwd=ws.root, timeout=timeout, deadline=deadline,
                           env={"LEAN_PATH": lean_path, "PATH": os.environ.get("PATH", "/usr/bin:/bin")})
    return sandbox.run(["lake", "env", "lean", str(out / "Differential.lean")], readable=[ws.root, out],
                       writable=[ws.root / ".lake"], cwd=ws.root, timeout=timeout, deadline=deadline)


def _replay_verdict_classes(output, expected):
    """Best-effort failure-class lines emitted beside exact legacy verdict lines."""
    pattern = re.compile(r"PROOFCI_DIFF_CLASS (0|[1-9][0-9]*) ([A-Za-z0-9_-]+)")
    classes = {}
    for line in output.splitlines():
        match = pattern.fullmatch(line)
        if match is None:
            continue
        index = int(match.group(1))
        if index < expected:
            classes[index] = match.group(2)
    return classes


def _replay_events(output, expected):
    """Parse replay markers as (case index, outcome), or return one bounded validation error."""
    events = []
    seen = set()
    widest = str(expected - 1) if expected else "0"
    for line in output.splitlines():
        if not _MARKER_ATTEMPT.match(line):
            continue
        match = _RESULT_LINE.fullmatch(line)
        if match is None:
            return None, f"malformed comparison result line {_preview(line)}"
        kind, index_text = match.groups()
        if expected == 0:
            return None, f"comparison result line names a case when none were expected: {_preview(line)}"
        if len(index_text) > len(widest) or int(index_text) >= expected:
            return None, (f"comparison result case id is outside the expected range 0..{expected - 1}: "
                          f"{_preview(line)}")
        index = int(index_text)
        if index in seen:
            return None, f"comparison result case {index} was reported more than once"
        seen.add(index)
        events.append((index, kind))
    missing = [index for index in range(expected) if index not in seen]
    if missing:
        shown = ", ".join(str(index) for index in missing[:5])
        more = f" and {len(missing) - 5} more" if len(missing) > 5 else ""
        return None, f"missing comparison results for {len(missing)} of {expected} cases (first missing: {shown}{more})"
    return events, None


def module_name(root: Path):
    """The Lean module, from the package name: `@acme/bank-core` -> `BankCore`."""
    name = root.resolve().name
    manifest = root / "package.json"
    if manifest.is_file() and not manifest.is_symlink():
        try:
            declared = json.loads(manifest.read_text()).get("name")
        except (ValueError, OSError):
            declared = None
        if isinstance(declared, str) and declared:
            name = declared.rsplit("/", 1)[-1]
    name = re.sub(r"[^A-Za-z0-9_]", "_", name).lstrip("_0123456789")
    return name or "package"


# --------------------------------------------------------------- dependencies
#
# The type checker reads the declarations of the packages a file imports, so a
# project that imports packages needs them installed. Installing is the only step
# with network access, and it never runs the project's code: the package manager
# gets `--ignore-scripts`, the project's own settings and plugins are removed from
# a private copy, and the lockfile may only name the public registry. The
# check itself stays offline and reads the result from `vendor_dir`, the way
# Rust reads its vendored crates.

REGISTRIES = {"registry.npmjs.org", "registry.yarnpkg.com"}
LOCKFILES = (("package-lock.json", "npm"), ("npm-shrinkwrap.json", "npm"),
             ("pnpm-lock.yaml", "pnpm"), ("yarn.lock", "yarn"))
# Files that configure or extend a package manager. A pull request controls
# them, and some run code (`.pnpmfile.cjs`, `yarnPath`), so the install never sees them.
CONFIG_FILES = {".npmrc", ".yarnrc", ".yarnrc.yml", ".pnpmfile.cjs", ".pnp.cjs", ".pnp.loader.mjs"}
CONFIG_DIRS = {".yarn"}
SKIPPED = {".git", "node_modules"}
MODULES = "modules"
INDEX = "dependencies.json"


def _tools():
    """The package managers sit in the image, pinned by lockfile (toolchain/Dockerfile)."""
    tools = Path(os.environ.get("PROOFCI_TS_TOOLS", "/opt/proofci/tools/node_modules"))
    npm = Path(os.environ.get("PROOFCI_NPM", "/opt/node/lib/node_modules/npm/bin/npm-cli.js"))
    return {"npm": npm, "pnpm": tools / "pnpm" / "bin" / "pnpm.cjs", "yarn": tools / "yarn" / "bin" / "yarn.js"}


def find_lockfile(checkout: Path, package_rel: str):
    """The nearest lockfile at or above the package, as (directory, file name, manager)."""
    checkout = checkout.resolve()
    directory = (checkout / package_rel).resolve()
    while checkout in (directory, *directory.parents):
        for name, manager in LOCKFILES:
            if (directory / name).is_file() and not (directory / name).is_symlink():
                return directory, name, manager
        if directory == checkout:
            break
        directory = directory.parent
    return None


def declares_dependencies(checkout: Path, package_rel: str):
    manifest = checkout / package_rel / "package.json"
    try:
        data = json.loads(manifest.read_text())
    except (OSError, ValueError):
        return False
    return any(data.get(key) for key in ("dependencies", "devDependencies", "optionalDependencies", "peerDependencies"))


def stage(checkout: Path, dest: Path, exclude=None):
    """A private copy of the checkout without Git data, installed packages or
    package manager settings. Package managers and the translator may write
    here; the checkout stays untouched. `exclude` is a directory (the vendor
    output) that must not be copied along: vendored packages sit inside the
    repo on some setups, and copying them back in would copy the repo into
    itself."""
    excluded = Path(exclude).resolve() if exclude else None

    def is_excluded(path):
        if excluded is None:
            return False
        resolved = path.resolve()
        if excluded in (resolved, *resolved.parents):
            return True
        try:
            # A bind mount makes the same directory appear under another path
            # (the vendor dir is mounted inside the checkout in Docker).
            return path.samefile(excluded)
        except OSError:
            return False

    def skip(directory, names):
        found = {name for name in names if name in SKIPPED or name in CONFIG_FILES or name in CONFIG_DIRS}
        if excluded is not None:
            found |= {name for name in names if is_excluded(Path(directory, name))}
        return found

    shutil.copytree(checkout, dest, symlinks=True, ignore=skip)
    return dest


def _pnpm_links_outside(lockfile: Path, checkout: Path):
    """`link:` workspace dependencies that resolve outside the staged checkout.

    pnpm resolves `link:` entries in each importer relative to the importer's
    directory; a link that stays inside the checkout installs fine from the
    staged copy (formbricks, t3code and other pnpm workspaces all use them).
    """
    try:
        # pnpm writes `---`-separated documents in one lockfile.
        docs = [d for d in yaml.safe_load_all(lockfile.read_text(errors="replace")) if isinstance(d, dict)]
    except yaml.YAMLError:
        return ["<unparseable lockfile>"]
    data = {}
    for doc in docs:
        if "importers" in doc:
            data.setdefault("importers", {}).update(doc["importers"] or {})
    root = checkout.resolve()
    escaped = []
    for importer, spec in (data.get("importers") or {}).items():
        base = (lockfile.parent / importer).resolve()
        for section in ("dependencies", "devDependencies", "optionalDependencies"):
            for name, entry in ((spec or {}).get(section) or {}).items():
                version = entry.get("version") if isinstance(entry, dict) else entry
                if isinstance(version, str) and version.startswith("link:"):
                    if not (base / version[len("link:"):]).resolve().is_relative_to(root):
                        escaped.append(f"{name} ({version})")
    return escaped


def check_lockfile(path: Path, manager: str, checkout: Path | None = None):
    """Reject a lockfile that would make the installer contact anything but the
    public registry (a git repository, another host, a local path). The lock's
    integrity hashes then decide what the packages are."""
    text = path.read_text(errors="replace")
    urls, problems = [], []
    if manager == "npm":
        try:
            data = json.loads(text)
        except ValueError as error:
            raise Unsupported(f"{path.name} is not valid JSON: {error}")
        if isinstance(data.get("packages"), dict):
            return  # lockfile version 2 or 3: packages from elsewhere are left out of the install
        stack = list(data.get("dependencies", {}).values())
        while stack:
            entry = stack.pop()
            if isinstance(entry, dict):
                if entry.get("resolved") and not entry.get("link"):
                    urls.append(entry["resolved"])
                stack.extend(entry.get("dependencies", {}).values())
    elif manager == "pnpm":
        urls += re.findall(r"tarball:\s*['\"]?([^\s,}'\"]+)", text)
        if re.search(r"type:\s*git|repo:\s|directory:\s", text):
            problems.append("a git or local dependency")
        escaped = _pnpm_links_outside(path, checkout or path.parent)
        if escaped:
            raise Unsupported("pnpm-lock.yaml has `link:` dependencies that resolve outside the "
                              f"checkout ({', '.join(escaped[:3])}); the staged install cannot see "
                              "them — vendor the packages and pass --vendor")
    else:
        if "__metadata:" in text:
            extra = (" Its `link:`/`workspace:` dependencies resolve inside the repo but the lockfile "
                     "itself requires the project's own Yarn to install."
                     if re.search(r"@link:|@workspace:", text) else "")
            raise Unsupported("this is a Yarn Berry lockfile (yarn 2 or later), which can run project code while "
                              f"installing; ProofCI installs with npm, pnpm or Yarn 1 only.{extra} "
                              "Vendor the dependencies (`proofci fetch` from a package-lock.json, pnpm-lock.yaml "
                              "or Yarn 1 lockfile) and pass --vendor")
        urls += re.findall(r'^\s*resolved\s+"?([^"\s]+)', text, re.M)
    for url in urls:
        host = urlparse(url).hostname
        if urlparse(url).scheme != "https" or host not in REGISTRIES:
            problems.append(url if len(url) < 100 else url[:97] + "...")
    if problems:
        raise Unsupported(f"{path.name} names a source other than the public npm registry ({problems[0]}); "
                          "only registry.npmjs.org and registry.yarnpkg.com are installed")


def drop_foreign_packages(cwd: Path, root: Path | None = None):
    """Remove from the private copy's npm lockfile the packages that would be
    fetched from anywhere but the public registry (git repositories, other
    hosts, paths), along with the root's dependencies on them. The rest is
    installed, and the dropped names are returned so the report can say that
    their types are unknown. Only the copy changes."""
    lock = cwd / "package-lock.json"
    if not lock.is_file():
        lock = cwd / "npm-shrinkwrap.json"
    data = json.loads(lock.read_text())
    packages = data.get("packages")
    if not isinstance(packages, dict):
        return []  # a lockfile without `packages` (version 1) is checked and installed as it is

    def foreign(entry):
        url = entry.get("resolved") if isinstance(entry, dict) else None
        if not url or entry.get("link"):
            return False
        if url.startswith("file:"):
            # A `file:` tarball that resolves inside the staged checkout installs without
            # the network; one that escapes it is foreign like any other non-registry source.
            boundary = (root or cwd).resolve()
            target = (cwd / url[5:]).resolve()
            try:
                target.relative_to(boundary)
            except ValueError:
                return True
            return not target.is_file()
        return not _from_registry(url)

    dropped = sorted(key for key, entry in packages.items() if key and foreign(entry))
    if not dropped:
        return []
    names = {key.rsplit("node_modules/", 1)[-1] for key in dropped}
    for key in [k for k in packages if k and any(k == d or k.startswith(d + "/") for d in dropped)]:
        del packages[key]  # the package and what is nested inside it
    for key, entry in packages.items():
        if not isinstance(entry, dict):
            continue
        own = key == "" or not key.startswith("node_modules/") and "/node_modules/" not in key  # root and workspaces
        for field in ("dependencies", "devDependencies", "optionalDependencies", "peerDependencies"):
            for name in names & set(entry.get(field, {})):
                del entry[field][name]  # the lock's record of what each package needs
                manifest = cwd / key / "package.json"
                if own and manifest.is_file():
                    written = json.loads(manifest.read_text())
                    written.get(field, {}).pop(name, None)
                    manifest.write_text(json.dumps(written))
    lock.write_text(json.dumps(data))
    return sorted(names)


def _from_registry(url: str):
    parsed = urlparse(url)
    return parsed.scheme == "https" and parsed.hostname in REGISTRIES


def _install_command(manager: str, cache: Path):
    tools = _tools()
    program = tools[manager]
    if manager == "npm":
        # Empty settings files, so that nothing but the flags below configures npm.
        user, system = cache / "npmrc-user", cache / "npmrc-global"
        user.write_text("")
        system.write_text("")
        return ["node", str(program), "ci", "--ignore-scripts", "--no-audit", "--no-fund", "--no-update-notifier",
                "--userconfig", str(user), "--globalconfig", str(system), "--registry", "https://registry.npmjs.org/",
                "--cache", str(cache / "npm")]
    if manager == "pnpm":
        return ["node", str(program), "install", "--frozen-lockfile", "--ignore-scripts", "--ignore-pnpmfile",
                "--config.manage-package-manager-versions=false", "--store-dir", str(cache / "pnpm-store"),
                "--registry", "https://registry.npmjs.org/"]
    (cache / "yarnrc").write_text("")
    return ["node", str(program), "install", "--frozen-lockfile", "--ignore-scripts", "--ignore-engines",
            "--non-interactive", "--no-progress", "--cache-folder", str(cache / "yarn"),
            "--registry", "https://registry.npmjs.org/", "--use-yarnrc", str(cache / "yarnrc")]


def _excerpt(output: str, size=1800):
    """The start and the end of a package manager's output: the first error and its summary."""
    if len(output) <= 2 * size:
        return output
    return output[:size] + "\n[...]\n" + output[-size:]


def _module_dirs(root: Path):
    """Every `node_modules` below `root`, not counting those inside another."""
    found = []
    for directory, names, _ in os.walk(root):
        if "node_modules" in names:
            found.append(Path(directory) / "node_modules")
            names.remove("node_modules")
    return found


def install(checkout: Path, package_rel: str, vendor_dir: Path, work: Path):
    """Install the package's dependencies from its lockfile into `vendor_dir`.

    The only step with network access. Without a lockfile or without
    dependencies there is nothing to install. Packages that stay missing are
    handled by the translator as before: an outside call needs an `assumes` entry."""
    vendor_dir.mkdir(parents=True, exist_ok=True)
    lock = find_lockfile(checkout, package_rel)
    if lock is None or not declares_dependencies(checkout, package_rel):
        return None
    directory, name, manager = lock
    try:
        check_lockfile(directory / name, manager, checkout=checkout)
    except Unsupported as problem:
        # `check` still runs and says why packages are missing.
        (vendor_dir / INDEX).write_text(json.dumps({"lockfile": name, "manager": manager, "modules": [], "error": str(problem)}))
        raise
    staged = stage(checkout, work / "install", exclude=vendor_dir)
    cwd = staged / directory.relative_to(checkout.resolve())
    skipped = drop_foreign_packages(cwd, staged) if manager == "npm" else []
    cache = work / "install-cache"
    cache.mkdir()
    env = {"CI": "1", "npm_config_update_notifier": "false", "COREPACK_ENABLE_STRICT": "0",
           "PNPM_HOME": str(cache / "pnpm-home")}
    result = sandbox.run(_install_command(manager, cache), writable=[staged, cache], readable=[],
                         cwd=cwd, env=env, network=True, timeout=1800)
    if result.status != 0:
        raise FetchError(f"{manager} could not install the dependencies from {name}:\n" + _excerpt(result.output))
    modules = []
    for found in _module_dirs(staged):
        relative = found.parent.relative_to(staged)
        destination = vendor_dir / MODULES / relative / "node_modules"
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.move(str(found), str(destination))
        modules.append(relative.as_posix())
    (vendor_dir / INDEX).write_text(json.dumps({"lockfile": name, "manager": manager, "modules": modules, "skipped": skipped}))
    return modules


def prepare(checkout: Path, work: Path, vendor_dir=None):
    """The code the translator and the comparison with Node read, and the
    directories to mount into it: `(root, binds)`.

    It is the checkout itself unless packages were installed for it. Then it is
    a private copy with an empty `node_modules` where each installed one belongs,
    because the translator only reads declarations that sit inside the code it
    reads, and the checkout is read-only. The sandbox mounts the installed
    packages onto those empty directories."""
    index = Path(vendor_dir) / INDEX if vendor_dir else None
    if index is None or not index.is_file():
        return checkout, []
    staged = stage(checkout, work / "code", exclude=vendor_dir)
    binds = []
    # An install that failed records {"error": ...} and no modules — there is
    # nothing to mount, but the comparison still runs package-free targets.
    for relative in json.loads(index.read_text()).get("modules", []):
        source = Path(vendor_dir) / MODULES / relative / "node_modules"
        place = staged / relative
        if source.is_dir() and place.is_dir() and not (place / "node_modules").exists():
            (place / "node_modules").mkdir()
            binds.append((source, place / "node_modules"))
    return staged, binds


HINT = "\nHow to fix: "


def with_note(reason, note):
    """Adds `note` to a translator reason, before its hint."""
    head, mark, hint = reason.partition(HINT)
    return head + "\n" + note + mark + hint


def split_hint(reason):
    """A translator reason and its "How to fix" hint, or None."""
    head, _, hint = reason.partition(HINT)
    return head, hint or None


def missing_packages_hint(checkout: Path, package_rel: str, vendor_dir=None):
    """Why a type from a package may be unknown: they were not installed."""
    index = Path(vendor_dir) / INDEX if vendor_dir else None
    recorded = json.loads(index.read_text()) if index and index.is_file() else {}
    if recorded.get("error"):
        return "This project's packages were not installed: " + recorded["error"]
    if recorded.get("skipped"):
        return ("Not installed, because they do not come from the public npm registry: "
                + ", ".join(recorded["skipped"][:8]) + (", ..." if len(recorded["skipped"]) > 8 else ""))
    if recorded.get("modules") or not declares_dependencies(checkout, package_rel):
        return None
    if find_lockfile(checkout, package_rel) is None:
        return ("This project's packages are not installed, so types from them are unknown. ProofCI installs "
                "them from a lockfile; commit package-lock.json, pnpm-lock.yaml or yarn.lock.")
    return ("This project's packages are not installed, so types from them are unknown. "
            "Run `proofci fetch` and pass its output as --vendor.")


def extract(checkout: Path, package_rel: str, work: Path, functions, policy_checkout=None, assumes=(),
            vendor_dir=None, effects=(), deadline=None) -> Extraction:
    original = checkout
    checkout, binds = prepare(checkout, work, vendor_dir)
    root = checkout / package_rel
    crate_name = module_name(root)
    module = lean_module_name(crate_name)
    out = work / "translated"
    out.mkdir()
    config = out / "config.json"
    policy = Path(policy_checkout or checkout)
    # A policy checkout means the caller will elaborate protected statements.
    # A fabricated stub type would mislabel unrelated guarantees as stale.
    config.write_text(json.dumps({"root": str(root), "module": module, "out": str(out), "targets": list(functions),
                                  "contractStubs": policy_checkout is not None,
                                  "repository": str(checkout), "policyRoot": str(policy), "requireTypes": True,
                                  "assumes": [{"call": call, "signature": signature} for call, signature in assumes],
                                  "effects": [e.entry() for e in effects]}))
    program = translator()
    result = sandbox.run(["node", str(program), str(config)], readable=[checkout, policy, program.parent],
                         binds=binds, writable=[out], cwd=out, timeout=300, deadline=deadline)
    if result.status != 0:
        if getattr(result, "queued", False) or getattr(result, "deadline_exceeded", False):
            detail = " ".join(result.output.strip().split()) or "no CPU lane was available"
            raise InfrastructureFailure("the TypeScript translator did not start: " + detail)
        raise Unsupported("the TypeScript translator failed:\n" + result.output[-4000:])
    outcome = json.loads(result.output.splitlines()[-1])
    hint = missing_packages_hint(original, package_rel, vendor_dir)
    unknown = re.compile(r"not supported yet|TypeScript error|Cannot find|no source")
    if outcome.get("fatal"):
        raise Unsupported(with_note(outcome["fatal"], hint) if hint and unknown.search(outcome["fatal"]) else outcome["fatal"])
    lean_file = out / f"{module}.lean"
    extraction = Extraction(module, lean_file, crate_name, result.output, [], outcome["names"], outcome["failures"])
    extraction.signatures = outcome["signatures"]
    extraction.assumptions = {call: signature for call, signature in assumes}
    extraction.assumed = outcome["assumed"]
    extraction.effects = outcome.get("effects") or {}
    extraction.arguments_relied = outcome.get("argumentsRelied") or {}
    extraction.constants_relied = outcome.get("constantsRelied") or {}
    extraction.effect_list = outcome.get("effectList") or []
    extraction.service_list = outcome.get("serviceList") or []
    extraction.effect_text = {e.id: f"{e.kind} {e.target}{e.signature}" + (f", assumed to answer {e.narrowed}" if e.narrowed else "") for e in effects}
    extraction.files = outcome["files"]
    extraction.imports = outcome["imports"]
    for function, reason in list(extraction.failures.items()):
        if hint and unknown.search(reason):
            extraction.failures[function] = with_note(reason, hint)
    extraction.checkout = checkout
    extraction.binds = binds
    # What the bridge generator needs to read the code the same way the translator did.
    extraction.root = root
    extraction.policy = policy
    extraction.effect_entries = [e.entry() for e in effects]
    return extraction


def probe(checkout: Path, package_rel: str, work: Path, assumes=(), effects=(), vendor_dir=None):
    """Which exported functions of the package translate, and why the rest don't.

    The agent-facing scan behind `proofci scan`: same translator and sandbox as
    `extract`, over every exported function rather than only the manifest's
    targets. Returns {"module": name, "functions": [{"function", "translated",
    "reason", "hint"}]}; a refused function's reason is split into its fix-it
    hint the way `check` reports it."""
    checkout, binds = prepare(checkout, work, vendor_dir)
    root = checkout / package_rel
    out = work / "probe"
    out.mkdir(parents=True, exist_ok=True)
    config = out / "config.json"
    progress = out / "progress.json"
    config.write_text(json.dumps({
        "root": str(root), "module": lean_module_name(module_name(root)), "repository": str(checkout),
        "assumes": [{"call": call, "signature": signature} for call, signature in assumes],
        "effects": [e.entry() for e in effects], "progress": str(progress)}))
    program = support_dir() / "probe.mjs"
    result = sandbox.run(["node", str(program), str(config)], readable=[checkout, program.parent],
                         binds=binds, writable=[out], cwd=out, timeout=300)
    outcome = None
    if result.status == 0 and result.output.strip():
        try:
            outcome = json.loads(result.output.splitlines()[-1])
        except ValueError:
            outcome = None
    if outcome is None and progress.is_file():
        # Node died (crash, OOM, timeout): the probe checkpoints after every
        # batch, so answer with the partial scan — files it never reached are
        # marked skipped.
        try:
            outcome = json.loads(progress.read_text())
        except ValueError:
            outcome = None
    if outcome is None:
        raise Unsupported("the scan failed:\n" + result.output[-2000:])
    if outcome.get("fatal"):
        # A partial inventory would read as the answer; refuse instead.
        raise Unsupported("the scan failed: " + outcome["fatal"])
    for entry in outcome.get("functions", []):
        if entry.get("reason"):
            entry["reason"], entry["hint"] = split_hint(entry["reason"])
    return outcome


def _node_summary(output):
    lines = output.splitlines()
    if not lines:
        return None, "the Node process that runs the comparison produced no result summary"
    try:
        result = json.loads(lines[-1])
    except (ValueError, RecursionError) as error:
        return None, ("the Node process that runs the comparison produced a malformed result summary: "
                      f"{str(error)[:200]}")
    skipped = result.get("skipped") if isinstance(result, dict) else None
    if not isinstance(skipped, list) or any(not isinstance(item, str) for item in skipped):
        return None, "the Node process that runs the comparison produced a malformed result summary"
    return skipped, None


def _node_failure(result):
    """Why the Node comparison never ran, with the process's last output: an
    infrastructure failure (crash, OOM, timeout), never a disagreement."""
    lines = [line.strip() for line in result.output.strip().splitlines() if line.strip()]
    error_line = next((line for line in lines if re.match(r"(?:[A-Z][A-Za-z]*)?Error\b|ENOENT\b|EACCES\b", line)), "")
    tail = " ".join(lines)[-400:]
    if error_line and error_line not in tail:
        tail = (error_line + " ... " + tail)[:1000]
    if getattr(result, "queued", False) or getattr(result, "deadline_exceeded", False):
        head = "the Node process that runs the comparison was not started"
        return head + (f": {tail}" if tail else ": no CPU lane was available before its deadline")
    if result.timed_out:
        head = "the Node process that runs the comparison did not finish in time"
    elif result.status in (134, 137, -6, -9) or "out of memory" in result.output.lower() or "heap" in result.output.lower():
        head = "the Node process that runs the comparison ran out of memory"
    else:
        head = f"the Node process that runs the comparison exited with status {result.status}"
    return head + (f"; its last output was: {tail}" if tail else " and printed nothing")


def uncalled(checkout: Path, package_rel: str, functions):
    """Target functions nothing else in the repository imports or calls.

    A proof about a copy no shipped file references covers dead code. Returns
    the subset of `functions` (`file.ts::name`, package-relative) with no
    importer: static, and conservative — relative specifiers are resolved over
    the whole checkout, bare specifiers only through each package's published
    name, re-exports are followed, a reference in the target's own file counts,
    published entry points are shipped code, and any doubt means no warning."""
    root = checkout.resolve()
    package_root = package_rel.strip("/")
    sources = {}   # normalized repo-relative extensionless path -> Path
    refs = {}      # source key -> (text, [(resolved key, reexport, names, ns_alias)])
    packages = {}  # published package name -> repo-relative dir (monorepo neighbours)
    entries = set()  # module keys a package.json names as a published entry
    manifests = []  # (relative dir, parsed package.json) for every real manifest
    for path in sorted(root.rglob("package.json")):
        rel = path.relative_to(root)
        if any(p in _SKIP_DIRS or p.startswith(".") for p in rel.parts):
            continue
        manifests.append((rel.parent, _package_json(path)))
    # `dist`/`build` directly under a package root hold generated output — skip
    # them, but never a source dir that merely shares the name (`src/build`).
    build_dirs = {str(d / name) for d, _ in manifests for name in ("dist", "build")}
    # npm's default entry is <pkg>/index — only when the manifest names no
    # entry of its own.
    entryless_dirs = {str(d) for d, m in manifests
                      if not (m.get("main") or m.get("exports"))}
    def skipped(rel):
        return (any(p in _SKIP_DIRS or p.startswith(".") for p in rel.parts)
                or any(str(d) in build_dirs for d in rel.parents))
    for path in sorted(p for ext in ("*.ts", "*.tsx", "*.mts", "*.cts") for p in root.rglob(ext)):
        if not path.is_file() or path.is_symlink():
            continue
        rel = path.relative_to(root)
        if rel.name.endswith(".d.ts") or _TEST_FILE.search(rel.name):
            continue
        if skipped(rel):
            continue
        key = str(rel.with_suffix(""))
        sources[key] = path
        try:
            text = path.read_text(errors="replace")
        except OSError:
            continue
        refs[key] = (text, _references(text))
    for path in sorted(root.rglob("package.json")):
        rel = path.relative_to(root)
        if skipped(rel):
            continue
        manifest = next((m for d, m in manifests if d == rel.parent), None)
        if manifest is None:
            continue
        name = manifest.get("name")
        if isinstance(name, str) and name:
            packages[name] = "" if str(rel.parent) == "." else str(rel.parent)
        pkg_dir = rel.parent
        for entry in _entry_points(manifest):
            point = os.path.normpath(str(pkg_dir / entry))
            for ext in _EXTS:
                if point.endswith(ext):
                    point = point[: -len(ext)]
            if point in sources:
                entries.add(point)
    resolved = {
        key: (text, [
            (frozenset(_resolve(spec, Path(key).parent, root, packages)), reexport, names, ns)
            for spec, reexport, names, ns in items])
        for key, (text, items) in refs.items()}
    referenced_by = {}  # module key -> [files that import or re-export it]
    for key, (text, items) in resolved.items():
        for mods, reexport, names, ns in items:
            for mod in mods:
                referenced_by.setdefault(mod, []).append(key)
    uncalled = []
    for function in functions:
        file_part, _, name = function.rpartition("::")
        target_key = str(Path(package_root) / file_part)
        for ext in _EXTS:
            if target_key.endswith(ext):
                target_key = target_key[: -len(ext)]
        if target_key not in sources:
            continue
        # The package's published entry (or its conventional `index`/`src/index`
        # barrel) is shipped code even when nothing in the repo imports it,
        # and a reference to `name` in its own file — the original delegating
        # to an extracted core — is a use too.
        if (target_key in entries or target_key == "src/index"
                or target_key.endswith("/src/index")
                or (target_key.rsplit("/", 1)[-1] == "index"
                    and (target_key.rsplit("/", 1)[0] if "/" in target_key else ".")
                    in entryless_dirs)
                or _uses_in_own_file(refs[target_key][0], name)):
            continue
        providers = {target_key}
        users = set()
        queue = [target_key]
        while queue:   # re-exports make another file provide the same name
            mod_key = queue.pop()
            for key in {k for mod in (mod_key, mod_key + "/index") for k in referenced_by.get(mod, [])}:
                if key in users or key == target_key:
                    continue
                text, items = resolved[key]
                for mods, reexport, names, ns in items:
                    if not any(mod in providers or mod + "/index" in providers for mod in mods):
                        continue
                    if names is not None and name not in names:
                        if ns is None or not re.search(rf"\b{re.escape(ns)}\s*\.\s*{re.escape(name)}\b", text):
                            continue
                    users.add(key)
                    if reexport and key not in providers:
                        providers.add(key)
                        queue.append(key)
                    break
        if not users:
            uncalled.append(function)
    return uncalled


_SKIP_DIRS = {"node_modules", ".git", "proofci", "__tests__", "__mocks__", "test", "tests", "spec", "e2e"}
_ENTRY_FIELDS = ("main", "module", "source")


def _entry_points(manifest):
    """Repo-relative published entry paths a package.json names."""
    found = [manifest.get(field) for field in _ENTRY_FIELDS]
    exports = manifest.get("exports")
    todo = [exports] if isinstance(exports, (dict, list)) else [exports]
    while todo:
        item = todo.pop()
        if isinstance(item, dict):
            todo.extend(item.values())
        elif isinstance(item, list):
            todo.extend(item)
        elif isinstance(item, str) and item.startswith("."):
            found.append(item)
    return [entry for entry in found if isinstance(entry, str)
            and not entry.endswith(".d.ts")
            and (entry.startswith(".") or "/" in entry
                 or re.search(r"\.[cm]?[jt]sx?$", entry))]


def _sanitize(text):
    """Comments, string and regex literals and the text of templates blanked
    to spaces — lengths and newlines kept — so only code shapes remain. A
    `${...}` interpolation's code stays visible."""
    out = list(text)
    n = len(text)

    def blank(a, b):
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "

    comment_flag = bytearray(n)   # 1 where `out` is blanked by a comment
    interp_opens = set()          # index of each `${` opening interpolation
    interp_closes = set()         # index of each `}` closing one

    def literal_end(i, quote):
        j, in_class = i + 1, False   # a regex's [...] class may hold a `/`
        while j < n:
            c = text[j]
            if c == "\\":
                j += 2
                continue
            if quote == "/" and c == "[":
                in_class = True
            elif quote == "/" and c == "]":
                in_class = False
            elif (c == quote and not in_class) or (quote == "/" and c == "\n"):
                break
            j += 1
        j = min(j + 1, n)
        blank(i, j)
        return j

    def word_before(j):
        """The word ending at `j` in the sanitized text, and the char before
        it — a property name after `.` is no keyword."""
        k = j
        while k >= 0 and (out[k].isalnum() or out[k] in "_$"):
            k -= 1
        word = "".join(out[k + 1:j + 1])
        return "" if k >= 0 and out[k] == "." else word

    def value_expected(i, for_regex=False):
        # A literal can only open where a value may start; after a value,
        # `/` is division and a quote is JSX text or a stray apostrophe.
        # Reads `out` so blanked comments and literals don't fool the scan.
        j = i - 1
        while j >= 0 and out[j] in " \t\r\n":
            j -= 1
        if j < 0:
            return True
        # A blanked span sat between them: comments vanish, an open
        # `${` re-enters code, and anything else means the operand ended.
        clean_end = i - 1
        while (clean_end > j and (text[clean_end].isspace()
                                  or comment_flag[clean_end])):
            clean_end -= 1
        if clean_end > j:
            if text[clean_end] == "{" and clean_end - 1 in interp_opens:
                return True
            for k in range(j + 1, clean_end + 1):
                if (text[k].isspace() or comment_flag[k]
                        or k in interp_opens or k - 1 in interp_opens
                        or k in interp_closes):
                    continue
                return False
        if out[j] in "=(:,[!&|?{};+-*%<>^~":
            if out[j] in "+-" and out[j - 1:j] == out[j]:
                return False   # postfix ++/--
            if out[j] == "!":
                # TypeScript's non-null `!` follows a value; a unary `!`
                # follows an operator or a keyword like `return`.
                k = j - 1
                while k >= 0 and out[k] in " \t\r\n":
                    k -= 1
                if k < 0:
                    return True
                if out[k] in ")]}\"'`":
                    return False
                if out[k] in "=(:,[!&|?{};+-*%<>^~":
                    return True
                return word_before(k) in ("return", "if", "while", "for",
                                          "case", "typeof", "in", "of", "new",
                                          "delete", "void", "throw", "yield",
                                          "await", "do", "else")
            return True
        if out[j] in ")]}\"'`":
            return False
        words = ("return", "typeof", "instanceof", "in", "of", "new",
                 "delete", "void", "throw", "yield", "await", "case",
                 "do", "else")
        # `from` precedes a string in an import, but is often a variable
        # name — never evidence for a regex.
        return word_before(j) in (words + (() if for_regex else ("from",)))

    in_template, interp, i = False, [], 0
    while i < n:
        c = text[i]
        if in_template:
            if c == "\\":
                blank(i, i + 2)
                i += 2
            elif c == "`":
                blank(i, i + 1)
                in_template = False
                i += 1
            elif c == "$" and text[i + 1:i + 2] == "{":
                blank(i, i + 2)
                interp_opens.add(i)
                interp.append(0)
                in_template = False
                i += 2
            else:
                blank(i, i + 1)
                i += 1
        elif c == "/" and text[i + 1:i + 2] == "/":
            j = text.find("\n", i)
            e = n if j == -1 else j
            comment_flag[i:e] = b"\x01" * (e - i)
            blank(i, e)
            i = e
        elif c == "/" and text[i + 1:i + 2] == "*":
            j = text.find("*/", i + 2)
            e = n if j == -1 else j + 2
            comment_flag[i:e] = b"\x01" * (e - i)
            blank(i, e)
            i = e
        elif c in "'\"" and value_expected(i):
            i = literal_end(i, c)
        elif c == "`":
            blank(i, i + 1)
            in_template = True
            i += 1
        elif c == "/" and value_expected(i, for_regex=True):
            i = literal_end(i, "/")
        elif c == "{":
            if interp:
                interp[-1] += 1
            i += 1
        elif c == "}":
            if interp:
                if interp[-1] == 0:
                    interp.pop()
                    interp_closes.add(i)
                    in_template = True
                    blank(i, i + 1)   # the interpolation's closing brace
                else:
                    interp[-1] -= 1
            i += 1
        else:
            i += 1
    return "".join(out)


def _uses_in_own_file(text, name):
    """`name` is referenced in its own file outside its own body — the
    original delegating to an extracted core counts as a use; a recursive
    call inside `name` itself, or the name inside a comment or string, does
    not."""
    text = re.sub(r"\bexport\s*\{[^}]*\}", "", _sanitize(text))
    pattern = re.compile(rf"(?:async\s+)?(?:function\*?|const|let|var|class)\s+{re.escape(name)}\b")
    while True:
        decl = pattern.search(text)
        if decl is None:
            return bool(re.search(rf"\b{re.escape(name)}\b", text))
        text = text[: decl.start()] + text[_decl_end(text, decl):]


def _decl_end(text, decl):
    """The index just past the declaration starting at `decl`: the body's
    closing brace for a function or class (the text is sanitized, so braces
    in strings and comments are already blank), or the keyword itself — an
    arrow body may call `name` again, so a `const`/`let`/`var` body's
    self-reference stays conservative."""
    if not re.match(r"(?:async\s+)?(?:function\*?|class)\b", decl.group(0)):
        return decl.end()
    body = text.find("{", decl.end())
    if body == -1:
        return decl.end()
    depth = 0
    for i in range(body, len(text)):
        depth += text[i] == "{"
        depth -= text[i] == "}"
        if depth == 0:
            return i + 1
    return decl.end()
_TEST_FILE = re.compile(r"[._-](test|spec|stories|e2e)\.[cm]?[jt]sx?$")
# The file universe the broad behaviour check watches — mirrors changedModules
# in differential.mjs: package modules plus dependency manifests, whose changes
# affect every module importing a package.
MODULE_SUFFIXES = (".ts", ".tsx", ".mts", ".cts",
                   ".js", ".jsx", ".mjs", ".cjs")
PACKAGE_FILES = {"package.json", "package-lock.json", "npm-shrinkwrap.json",
                 "yarn.lock", "pnpm-lock.yaml", "bun.lock", "bun.lockb"}


def _package_json(path: Path):
    try:
        parsed = json.loads(path.read_text(errors="replace"))
    except (OSError, json.JSONDecodeError):
        return {}
    return parsed if isinstance(parsed, dict) else {}


_REFERENCE = re.compile(r"""(?x)
    \bimport\s+(?:type\s+)?(?P<iclause>[^'";]*?)\s+from\s*['"](?P<ispec>[^'"]+)['"]
    |\bexport\s+(?:type\s+)?(?P<eclause>\{[^}]*\}|\*)\s+from\s*['"](?P<espec>[^'"]+)['"]
    |\bimport\s*['"](?P<sspec>[^'"]+)['"]
    |\b(?:require|import)\s*\(\s*['"](?P<dspec>[^'"]+)['"]\s*\)""")
_EXTS = (".d.ts", ".ts", ".tsx", ".mts", ".cts", ".js", ".mjs", ".cjs", ".jsx")


def _strip_ext(key):
    for ext in _EXTS:
        if key.endswith(ext):
            return key[: -len(ext)]
    return key


def _resolve(spec, base: Path, root: Path, packages):
    """An import specifier to its candidate module keys: relative specifiers
    resolve against the importer's directory; a bare specifier resolves only
    when it names a known package — its entry file or the subpath it names.
    Unresolvable specifiers produce no key (no evidence either way)."""
    if spec.startswith("."):
        return {_strip_ext(os.path.normpath(str(base / spec)))}
    segments = spec.split("/")
    if spec.startswith("@"):
        if len(segments) < 2:
            return set()
        name, sub = "/".join(segments[:2]), "/".join(segments[2:])
    else:
        name, sub = segments[0], "/".join(segments[1:])
    directory = packages.get(name)
    if directory is None:
        return set()
    if sub:
        return {_strip_ext(os.path.normpath(f"{directory}/{sub}"))}
    candidates = set()
    manifest = _package_json(root / directory / "package.json")
    for entry in ("main", "module", "source"):
        value = manifest.get(entry)
        if isinstance(value, str) and value:
            candidates.add(_strip_ext(os.path.normpath(
                f"{directory}/{value}" if directory else value)))
    candidates |= {f"{directory}/index" if directory else "index",
                   f"{directory}/src/index" if directory else "src/index"}
    return candidates


def _names(clause):
    """Imported/exported source names, or None for 'anything in this module'."""
    clause = clause.strip()
    if clause == "*":
        return None, None   # export * — re-exports everything
    named = re.search(r"\{([^}]*)\}", clause)
    if named:
        names = set()
        for part in named.group(1).split(","):
            part = part.strip()
            if part:
                names.add(part.split(" as ")[0].strip())
        return names, None
    ns = re.match(r"\*\s+as\s+(\w+)", clause)
    if ns:
        return set(), ns.group(1)
    return None, None   # a default import may name any export — can't tell, so don't warn


def _references(text):
    """(specifier, reexport?, names, ns alias) per import/export/require in `text`."""
    found = []
    for m in _REFERENCE.finditer(text):
        if m.group("ispec") is not None:
            reexport, spec = False, m.group("ispec")
            names, ns = _names(m.group("iclause"))
        elif m.group("espec") is not None:
            reexport, spec = True, m.group("espec")
            names, ns = _names(m.group("eclause"))
        else:
            reexport, spec, names, ns = False, m.group("sspec") or m.group("dspec"), None, None
        found.append((spec, reexport, names, ns))
    return found


def _run_input_case_batch(config_data, checkout, extraction, node_args, target, entries, batch_out, priority, timeout):
    """Run the ordinary sandboxed Node comparison for one encoded input wave."""
    batch_out.mkdir(parents=True, exist_ok=True)
    data = dict(config_data)
    data["out"] = str(batch_out)
    data["signatures"] = {target: config_data["signatures"][target]}
    data["cases"] = len(entries)
    data["effectCases"] = {}
    data["inputCases"] = {target: entries}
    path = batch_out / "config.json"
    path.write_text(json.dumps(data))
    program = support_dir() / "differential.mjs"
    return sandbox.run(["node", *node_args, str(program), str(path)],
                       readable=[checkout, program.parent],
                       binds=getattr(extraction, "binds", ()), writable=[batch_out], cwd=batch_out,
                       timeout=max(1, min(60, timeout)), deadline=time.monotonic() + timeout, priority=priority)


def _evaluate_input_case_batch(config_data, checkout, extraction, node_args, ws, target, entries,
                               batch_out, priority, timeout):
    """Evaluate one shrink wave with one Node invocation and one Lean invocation."""
    deadline = time.monotonic() + timeout
    node = _run_input_case_batch(config_data, checkout, extraction, node_args, target, entries,
                                 batch_out, priority, timeout)
    if node.status != 0 or node.timed_out:
        return None, _node_failure(node)
    if not node.output_complete:
        return None, "the Node comparison output exceeded the bounded capture"
    replay = _run_model_replay(batch_out, ws, timeout, deadline=deadline)
    if replay.timed_out:
        return None, f"replaying a minimization wave did not finish in {timeout} seconds"
    if replay.status != 0:
        return None, _replay_infra(f"replaying a minimization wave exited with status {replay.status}", replay.output)
    if not getattr(replay, "output_complete", True):
        return None, _replay_infra("replaying a minimization wave produced more output than the bounded capture",
                                   replay.output)
    labels, labels_error = _case_labels(batch_out / "cases.json")
    if labels_error:
        return None, labels_error
    if len(labels) != len(entries):
        return None, "a minimization wave replay produced the wrong number of cases"
    events, events_error = _replay_events(replay.output, len(labels))
    if events_error:
        return None, _replay_infra(f"a minimization wave replay is invalid: {events_error}", replay.output)
    classes = _replay_verdict_classes(replay.output, len(labels))
    by_index = dict(events)
    verdicts = []
    for index in range(len(entries)):
        kind = by_index.get(index)
        if kind is None:
            return None, "a minimization wave replay omitted a case"
        verdicts.append({
            "kind": kind,
            "differs": kind == "differ",
            "class": classes.get(index, kind if kind != "differ" else "unclassified"),
            "label": labels[index] if index < len(labels) else None,
        })
    return verdicts, None


def _run_shrink_driver(driver, directory, request, priority, timeout=10):
    """Run the trusted deterministic shrink controller; it evaluates no candidate code."""
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / "request.json"
    path.write_text(json.dumps(request))
    result = sandbox.run(["node", str(driver), str(path)], readable=[driver.parent], writable=[directory],
                         cwd=directory, timeout=max(0.1, min(10, timeout)), priority=priority)
    if result.status != 0 or result.timed_out:
        return None, _node_failure(result)
    try:
        return json.loads(result.output.splitlines()[-1]), None
    except (IndexError, ValueError):
        return None, "the deterministic shrink controller produced malformed output"


def _minimize_differential_case(target, signature, original_label, encoded_entry, initial_class,
                                config_data, checkout, extraction, node_args, ws, out, priority,
                                timeout, options):
    """Minimize one verified model disagreement through the deterministic controller.

    Every accepted candidate has been replayed under both Node and the Lean model.
    A candidate counts only when its classifier is byte-for-byte the original
    disagreement class; all evaluation errors degrade to the original input.
    """
    failure_class = initial_class
    original = {
        "label": original_label,
        "input": encoded_entry.get("inputs"),
        "minimized": False,
        "shrink_steps": 0,
        "failure_class": failure_class,
    }
    if not failure_class or not isinstance(encoded_entry.get("inputs"), list):
        return {**original, "evaluation_error": "the original disagreement had no exact failure class"}
    overload = encoded_entry.get("overload")
    params = signature.get("params") or []
    if isinstance(overload, int) and not isinstance(overload, bool):
        try:
            params = signature.get("overloads", [])[overload].get("params") or []
        except (IndexError, AttributeError, TypeError):
            return {**original, "evaluation_error": "the recorded overload form is malformed"}
    cache = {}
    in_flight = 0
    labels_by_key = {}
    fallback = None
    input_key = None
    completed = False
    timed_out = False
    evaluation_error = None
    max_steps = int(options.get("maxSteps", 40))
    deadline = time.monotonic() + max(0, int(options.get("timeoutMs", 1000))) / 1000
    driver = support_dir() / "shrink-driver.mjs"
    driver_dir = out / "shrink-control" / re.sub(r"[^A-Za-z0-9_.-]", "_", target)
    rounds = 0
    while rounds <= max_steps + 1:
        if time.monotonic() >= deadline:
            timed_out = True
            break
        request = {
            "params": params,
            "input": encoded_entry["inputs"],
            "failureClass": failure_class,
            "cache": cache,
            # The latest wave's verdicts have not yet been consumed by the
            # controller. Its deterministic re-run must be allowed to reach
            # that wave again; cached verdicts themselves do not spend budget.
            "evaluatedCount": len(cache) - in_flight,
            "maxSteps": max_steps,
            "waveSize": options.get("waveSize", 8),
        }
        control, control_error = _run_shrink_driver(driver, driver_dir, request, priority,
                                                        max(0.1, deadline - time.monotonic()))
        if control_error:
            evaluation_error = control_error
            break
        input_key = input_key or control.get("inputKey")
        if input_key:
            labels_by_key.setdefault(input_key, original_label)
        result = control.get("result") or {}
        if result.get("key"):
            fallback = result
        unknown = sorted(control.get("requests") or [], key=lambda item: item.get("order", 0))
        if not unknown:
            completed = True
            break
        first = unknown[0]
        if first.get("kind") == "batch":
            wave = first.get("wave")
            selected = [item for item in unknown if item.get("kind") == "batch" and item.get("wave") == wave]
        else:
            selected = [first]
        selected = [item for item in selected
                    if isinstance(item.get("key"), str) and isinstance(item.get("input"), list)
                    and item["key"] not in cache]
        if not selected:
            evaluation_error = "the deterministic shrink controller did not make progress"
            break
        remaining_steps = max_steps - len(cache)
        if remaining_steps <= 0:
            break
        # A wave is batched so Lean is invoked once, but the evaluation cap is
        # still exact: a wave may never carry the count past max_steps. A
        # truncated suffix is simply requested again on the deterministic
        # continuation until the cap is reached.
        selected = selected[:remaining_steps]
        entries = []
        for item in selected:
            entry = {"inputs": item["input"]}
            if "trace" in encoded_entry:
                entry["trace"] = encoded_entry["trace"]
            if "overload" in encoded_entry:
                entry["overload"] = encoded_entry["overload"]
            entries.append(entry)
        if time.monotonic() >= deadline:
            timed_out = True
            break
        batch_out = out / "shrink-waves" / re.sub(r"[^A-Za-z0-9_.-]", "_", target) / str(rounds)
        budget_remaining = deadline - time.monotonic()
        wave_timeout = max(0.1, min(timeout, budget_remaining))
        verdicts, batch_error = _evaluate_input_case_batch(
            config_data, checkout, extraction, node_args, ws, target, entries, batch_out, priority, wave_timeout)
        if batch_error:
            # A wave killed by the shrink budget's own clock is the wall-clock
            # guard firing, not an infrastructure error: the last verified
            # input still stands, and only further shrinkage was unaffordable.
            if budget_remaining <= timeout and "did not finish" in batch_error:
                timed_out = True
            else:
                evaluation_error = batch_error
            break
        for item, verdict in zip(selected, verdicts):
            cache[item["key"]] = {"differs": verdict["differs"], "class": verdict["class"]}
            if verdict.get("label"):
                labels_by_key[item["key"]] = verdict["label"]
        in_flight = len(selected)
        rounds += 1
        if len(cache) >= max_steps:
            # Let the controller consume the now-complete cache once more; it
            # may already have reached the best input exactly at the cap.
            if rounds > max_steps:
                break
    final = fallback or {}
    final_key = final.get("key") or input_key
    final_input = final.get("input") if isinstance(final.get("input"), list) else encoded_entry["inputs"]
    minimized = bool(final_key and input_key and final_key != input_key)
    label = labels_by_key.get(final_key)
    if label is None:
        label = original_label if not minimized else f"{target} {final_input}"
    metadata = {
        "label": label,
        "input": final_input,
        "minimized": minimized,
        "shrink_steps": len(cache),
        "failure_class": failure_class,
    }
    if timed_out:
        metadata["timed_out"] = True
    if len(cache) >= max_steps or final.get("exhausted"):
        metadata["budget_exhausted"] = True
    if evaluation_error:
        metadata["evaluation_error"] = evaluation_error[:300]
    if not completed and not timed_out and not evaluation_error and len(cache) < max_steps:
        metadata["budget_exhausted"] = True
    if minimized:
        original_args = encoded_entry["inputs"]
        if len(json.dumps(original_args, separators=(",", ":"), ensure_ascii=True)) <= 2000:
            metadata["original_args"] = original_args
        metadata["original_input_text"] = original_label[len(target) + 1:][:500]
    return metadata


def differential(checkout: Path, package_rel: str, work: Path, ws, extraction, cases=None, timeout=300, detail=None,
                 literals=None, witness_ready=None, model_ready=None, priority=True, effect_cases=None):
    """Compare the translated functions with Node on generated inputs.

    Returns (disagreements, notes, infra): notes are informational, infra is a
    reason the comparison itself could not run (Node crash, OOM, timeout, or
    missing replay results) — an infrastructure failure, never a disagreement.
    Only code that passed the translator's checks runs here, and only in the
    sandbox: it is the candidate's code, so this finds translator bugs and
    defends against nothing else.

    With a dict as `detail`, it also says which functions were involved:
    `detail["differ"]` lists the functions with a disagreement and
    `detail["skipped"]` maps a function that wasn't compared to the reason.
    `detail["cases"]` maps every function to its replayed cases by kind
    (`agree`, `differ`, `failed`, `skipped`): `agree` is the number of Node
    comparisons that ran and matched. A function it can't count (the run
    failed before replaying) is absent. `witness_ready`, when supplied, is
    signalled as soon as the sandboxed input-generation process exits; the
    model replay still validates those inputs before the caller uses the
    comparison verdict. `model_ready`, when supplied, lets input generation
    overlap compilation of that model: the Lean replay waits for the event
    before reading the workspace."""
    if detail is None:
        detail = {}
    detail.update(differ=[], skipped={}, cases={})
    checkout = getattr(extraction, "checkout", None) or checkout  # the copy with packages mounted
    out = work / "differential"
    out.mkdir()
    # The model of an assumed call has no body to run, so nothing can be compared.
    signatures = {t: s for t, s in extraction.signatures.items() if not extraction.assumed.get(t)}
    skipped = [f"not compared with Node: {t} relies on an assumed outside call"
               for t in extraction.signatures if extraction.assumed.get(t)]
    for t in extraction.signatures:
        if extraction.assumed.get(t):
            detail["skipped"][t] = "it relies on an assumed outside call"
            detail["cases"][t] = dict.fromkeys(("agree", "differ", "failed", "skipped"), 0)
    if not signatures:
        return [], skipped, None
    if cases is None:  # each case takes about 8 ms to replay
        cases = max(25, min(200, MAX_CASES // max(len(signatures), 1)))
    config_data = {
        "root": str(checkout / package_rel), "out": str(out), "module": extraction.module, "cases": cases,
        "signatures": signatures, "files": extraction.files,
        "imports": extraction.imports, "effects": extraction.effect_list or [],
        "services": extraction.service_list or [], "effectsUsed": extraction.effects or {},
        "literals": literals or {}, "effectCases": effect_cases or {}}
    config = out / "config.json"
    config.write_text(json.dumps(config_data))
    program = support_dir() / "differential.mjs"
    # PROOFCI_NODE_HEAP (megabytes) is the only Node flag the comparison may take; anything
    # else NODE_OPTIONS could carry never reaches the sandbox.
    heap = os.environ.get("PROOFCI_NODE_HEAP") or ""
    node_args = [f"--max-old-space-size={int(heap)}"] if heap.isdigit() and 0 < int(heap) <= 16384 else []
    node = sandbox.run(["node", *node_args, str(program), str(config)], readable=[checkout, program.parent],
                       binds=getattr(extraction, "binds", ()), writable=[out], cwd=out, timeout=60,
                       # 60 s bounds the comparison itself. Waiting for a CPU lane while
                       # Lean compiles beside it uses the shared admission bound instead.
                       admission_timeout=resources.default_admission_timeout(), priority=priority)
    if witness_ready is not None:
        witness_ready.set()
    if node.status != 0 or node.timed_out:
        return [], skipped, _node_failure(node)
    if not node.output_complete:
        return [], skipped, "the Node comparison output exceeded the bounded capture"
    left_out, summary_error = _node_summary(node.output)
    if summary_error:
        return [], skipped, summary_error
    for item in left_out:
        function, _, why = item.partition(": ")
        detail["skipped"][function] = why
    crashed = [item for item in left_out if ": the module could not be run" in item]
    if crashed and len(crashed) == len(left_out) and all(t in detail["skipped"] for t in signatures):
        # Every needed module failed to load — the comparison itself never ran.
        # That is an infrastructure failure, not a disagreement. Declared skips
        # (not exported, generic bounds) stay notes so the bridge still verifies.
        return [], skipped, "no module the comparison needed could be loaded: " + "; ".join(crashed[:3])
    notes = skipped + [f"not compared with Node: {item}" for item in left_out]
    if model_ready is not None:
        model_ready.wait()
    replay = _run_model_replay(out, ws, timeout)
    if replay.timed_out:
        return [], notes, f"replaying the comparison did not finish in {timeout} seconds"
    if replay.status != 0:
        return [], notes, _replay_infra(f"replaying the comparison exited with status {replay.status}", replay.output)
    if not getattr(replay, "output_complete", True):
        return [], notes, _replay_infra("replaying the comparison produced more output than the bounded capture",
                                        replay.output)
    counts = {"agree": 0, "differ": 0, "failed": 0, "skipped": 0}
    labels, labels_error = _case_labels(out / "cases.json")
    if labels_error:
        return [], notes, labels_error
    expected = len(labels)
    events, events_error = _replay_events(replay.output, expected)
    if events_error:
        # Every case must report exactly once. One that doesn't compile compares nothing.
        return [], notes, _replay_infra(f"the comparison replay is invalid: {events_error}", replay.output)
    # A label is "<function> <inputs>"; the longest function name that prefixes it wins.
    by_length = sorted(signatures, key=len, reverse=True)
    def owner(index):
        label = labels[index]
        return next((t for t in by_length if label.startswith(t + " ")), None)
    per_function = {t: dict.fromkeys(counts, 0) for t in signatures}
    disagreement_indexes = []
    for index, kind in events:
        function = owner(index)
        if function not in per_function:
            return [], notes, _replay_infra(
                f"the comparison replay is invalid: case {index} does not name a compared function", replay.output)
        counts[kind] += 1
        per_function[function][kind] += 1
        if kind == "differ":
            disagreement_indexes.append(index)
    # The marker set can be complete for an index that silently omitted a target.
    for target, results in per_function.items():
        if not any(results.values()) and not detail["skipped"].get(target, "").strip():
            return [], notes, f"no comparison cases or skip reason for {_preview(target)}"
    replacement_labels = {}
    minimizations = {}
    if disagreement_indexes:
        try:
            encoded_cases = json.loads((out / "inputs-encoded.json").read_text())
        except (OSError, ValueError, RecursionError):
            encoded_cases = {}
        verdict_classes = _replay_verdict_classes(replay.output, expected)
        shrink_options = _shrink_options()
        if not os.environ.get("PROOFCI_SHRINK_MS"):
            # A model-vs-Node candidate wave is a compiler invocation, unlike
            # the in-process behaviour-equivalence probe. Keep the same hard
            # cap, but use a realistic default for one bounded minimization.
            shrink_options["timeoutMs"] = 8000
        shrink_deadline = time.monotonic() + shrink_options["timeoutMs"] / 1000
        minimized_targets = set()
        for index in disagreement_indexes:
            target = owner(index)
            if target in minimized_targets or target not in signatures:
                continue
            minimized_targets.add(target)
            entry = (encoded_cases.get(target) or {}).get(str(index))
            if not isinstance(entry, dict):
                minimizations[target] = {
                    "minimized": False, "shrink_steps": 0,
                    "evaluation_error": "the original counterexample was not recorded in a replayable encoding",
                }
                continue
            remaining = max(0, int((shrink_deadline - time.monotonic()) * 1000))
            options = dict(shrink_options, timeoutMs=remaining)
            metadata = _minimize_differential_case(
                target, signatures[target], labels[index], entry, verdict_classes.get(index),
                config_data, checkout, extraction, node_args, ws, out, priority, timeout, options)
            minimizations[target] = {key: value for key, value in metadata.items() if key not in ("label", "input")}
            if metadata.get("label") and metadata["label"] != labels[index]:
                replacement_labels[index] = metadata["label"]
    if minimizations:
        detail["minimization"] = minimizations
    disagreements = [replacement_labels.get(index, labels[index]) for index in disagreement_indexes]
    detail["differ"] = sorted({owner(index) for index in disagreement_indexes if owner(index)})
    detail["cases"].update(per_function)
    notes.append(f"compared with Node: {counts['agree']} results agree, "
                 f"{counts['failed']} inputs left the safe-integer model"
                 + (f", {counts['skipped']} unmodelled Node outcomes" if counts["skipped"] else ""))
    return disagreements, notes, None


NODE_COMPARISON_TIMEOUT = 120


def _bounded_integer_env(name, default, upper):
    try:
        value = int(os.environ.get(name) or default)
    except (TypeError, ValueError):
        return default
    return max(0, min(upper, value))


def _shrink_options(overrides=None):
    options = {
        "maxSteps": _bounded_integer_env("PROOFCI_SHRINK_STEPS", 40, 200),
        "timeoutMs": _bounded_integer_env("PROOFCI_SHRINK_MS", 1000, 10000),
        "waveSize": _bounded_integer_env("PROOFCI_SHRINK_WAVE", 8, 64),
    }
    if overrides:
        for key, upper in (("maxSteps", 200), ("timeoutMs", 10000)):
            if isinstance(overrides.get(key), int) and not isinstance(overrides.get(key), bool):
                options[key] = max(0, min(upper, overrides[key]))
        if isinstance(overrides.get("waveSize"), int) and not isinstance(overrides.get("waveSize"), bool):
            options["waveSize"] = max(1, min(64, overrides["waveSize"]))
    return options


def _comparison_process(config, out, checkout, base_staged, extraction, base_binds, program, node_args, timeout,
                        deadline=None):
    """Run one sandboxed comparison phase and return its process result and wall time."""
    out.mkdir(parents=True, exist_ok=True)
    config = dict(config, out=str(out))
    path = out / "config.json"
    path.write_text(json.dumps(config))
    started = time.monotonic()
    node = sandbox.run(["node", *node_args, str(program), str(path)],
                       readable=[checkout, base_staged, program.parent],
                       binds=[*getattr(extraction, "binds", ()), *base_binds],
                       writable=[out], cwd=out, timeout=timeout, deadline=deadline,
                       priority=not config.get("broadOnly"))
    return node, time.monotonic() - started


def _process_result(node, out):
    """Parse a comparison phase result, recovering its checkpoint when the process died."""
    if node.status == 0 and not node.timed_out:
        try:
            return json.loads(node.output.splitlines()[-1]), None
        except (IndexError, ValueError):
            pass
    failure = _node_failure(node)
    checkpoint = out / "checkpoint.json"
    if checkpoint.is_file():
        try:
            return json.loads(checkpoint.read_text()), failure
        except ValueError:
            pass
    return {"equivalence": {}, "broad": {"exports": 0, "compared": 0, "skipped": 0}}, failure


def _complete_checkpoint(result, failure, out):
    """Mark entries a killed process never finished as unexamined, never as clean.

    Node checkpoints a target's initial `same` placeholder as well as terminal
    states. Only keys in `completed` may keep that clean state; everything else
    either fails closed (required targets and callers) or is named as a skipped
    broad export. Enumerated broad keys missing from the checkpoint are named
    too, so a timeout cannot silently drop them.
    """
    if failure is None:
        return result
    states = result.setdefault("equivalence", {})
    coverage = result.setdefault("broad", {"exports": 0, "compared": 0, "skipped": 0})
    completed = set(result.get("completed") or ())
    for key, state in list(states.items()):
        if key in completed or state.get("state") != "same":
            continue
        if state.get("broad"):
            coverage["skipped"] = coverage.get("skipped", 0) + 1
            states[key] = {"state": "skipped", "broad": True, "code": "behavior-budget",
                           "reason": f"the export was not examined before the behaviour comparison stopped: {failure}",
                           "recovered": True}
        else:
            states[key] = {"state": "uncomparable", "for": state.get("for"),
                           "reason": "the behaviour comparison could not run to completion: "
                                     f"{key} did not finish before it stopped: {failure}",
                           "recovered": True}
    broad_listing = out / "broad.json"
    if broad_listing.is_file():
        try:
            keys = json.loads(broad_listing.read_text()).get("keys", [])
        except ValueError:
            keys = []
        for key in keys:
            if key in states:
                continue
            coverage["skipped"] = coverage.get("skipped", 0) + 1
            states[key] = {"state": "skipped", "broad": True, "code": "behavior-budget",
                           "reason": f"the export was not examined before the behaviour comparison stopped: {failure}",
                           "recovered": True}
    return result


def _states_entries(states, block):
    """Convert Node equivalence states to report entries and comparison counts."""
    entries = []
    counts = {"compared": 0, "differ": 0, "broad_compared": 0, "broad_differ": 0}
    for target, state in states.items():
        if state["state"] == "new":
            continue
        entry = {"function": target}
        if state.get("for"):
            entry["for"] = state["for"]
        if state.get("broad"):
            entry["broad"] = True
            entry["blocking"] = bool(block)
        if state["state"] == "same":
            if state.get("broad"):
                counts["broad_compared"] += 1
            else:
                counts["compared"] += 1
            continue
        if state["state"] == "differ":
            if state.get("broad"):
                counts["broad_differ"] += 1
                counts["broad_compared"] += 1
            else:
                counts["compared"] += 1
                counts["differ"] += 1
            entry.update(compared=True, count=state["count"], differences=state["differences"])
            if state.get("evidence"):
                entry["evidence"] = state["evidence"]
            if state.get("tested"):
                entry["tested"] = state["tested"]
            entries.append(entry)
            continue
        # "skipped" is a broad-only state: listed as not compared, never
        # blocking. A target coming back "skipped" for any reason stays
        # uncompared, which blocks.
        uncompared = entry | {"compared": False, "reason": state["reason"]}
        if state.get("recovered") and not state.get("broad"):
            uncompared["infrastructure"] = True
        if state["state"] == "skipped" and state.get("broad"):
            uncompared["skipped"] = True
        entries.append(uncompared)
    return entries, counts


def _comparison_totals(entries, required_counts, required_failure, required_ran,
                       broad_counts, broad_coverage, broad_failure, broad_enabled, broad_ran,
                       required_states=None, broad_states=None):
    """Exact comparison counts kept by phase.

    `compared` counts completed comparisons whether the outcomes matched or
    differed; `differ` is a subset of it. Required signatures and broad export
    names are disjoint lanes in differential.mjs, so the totals normally add
    without double counting a function. If a recovered checkpoint ever violates
    that reservation, the aggregate still counts the overlapping function once;
    the per-lane counts keep the evidence of what each phase reported. A partial
    phase reports what its checkpoint completed rather than pretending the
    unchecked remainder was clean.
    """
    def count(value):
        return value if isinstance(value, int) and not isinstance(value, bool) and value >= 0 else 0

    def not_compared(broad):
        return sum(1 for entry in entries if bool(entry.get("broad")) == broad and not entry.get("compared"))

    def lane_states(states, broad):
        return {key: state for key, state in (states or {}).items()
                if isinstance(state, dict) and bool(state.get("broad")) == broad}

    def compared_state(state):
        return state.get("state") in ("same", "differ")

    required_compared = count(required_counts.get("compared"))
    required_differ = count(required_counts.get("differ"))
    broad_differ = count(broad_counts.get("broad_differ"))
    broad_compared = count(broad_coverage.get("compared", broad_counts.get("broad_compared")))
    broad_exports = count(broad_coverage.get("exports"))
    broad_skipped = count(broad_coverage.get("skipped"))
    required_status = "not-run" if not required_ran else "partial" if required_failure else "complete"
    if not broad_enabled:
        broad_status = "disabled"
    elif not broad_ran:
        broad_status = "not-run"
    else:
        broad_status = "partial" if broad_failure else "complete"

    overlap = both_differ = 0
    if required_states is not None and broad_states is not None:
        required_lane = lane_states(required_states, False)
        broad_lane = lane_states(broad_states, True)
        for key, required_state in required_lane.items():
            broad_state = broad_lane.get(key)
            if not broad_state or not compared_state(required_state) or not compared_state(broad_state):
                continue
            overlap += 1
            if required_state.get("state") == "differ" and broad_state.get("state") == "differ":
                both_differ += 1

    total_compared = max(0, required_compared + broad_compared - overlap)
    total_differ = min(total_compared, max(0, required_differ + broad_differ - both_differ))
    return {
        "version": 1,
        "required": {
            "status": required_status,
            "compared": required_compared,
            "same": max(0, required_compared - required_differ),
            "differ": required_differ,
            "not_compared": not_compared(False),
            "records": required_compared + not_compared(False),
        },
        "broad": {
            "status": broad_status,
            "exports": broad_exports,
            "compared": broad_compared,
            "same": max(0, broad_compared - broad_differ),
            "differ": broad_differ,
            "skipped": broad_skipped,
            "not_compared": not_compared(True),
        },
        "total": {
            "compared": total_compared,
            "same": max(0, total_compared - total_differ),
            "differ": total_differ,
        },
    }


def equivalence(base_checkout: Path, package_rel: str, base_package_rel: str, work: Path, extraction,
                functions, cases=None, literals=None, block=False, vendor_dir=None, broad=True,
                base_prepared=None, skip=(), replay=None, deadline=None, shrink=None):
    """Run each of `functions` (PR targets the protected base already had) in Node,
    base version against PR version, on the same generated inputs.

    Returns (entries, notes). Each entry is `{function, compared, reason?, differences?, count?}`:
    `compared` false means the comparison could not run for that function and `reason`
    says why — that fails closed, like a refused check. A new function (no base
    version) produces no entry: there is nothing to compare it with.

    Required targets and extracted callers run in a separate Node process from
    the optional broad export sweep. The two phases start together so their
    independent compile and comparison work can use idle cores, while both
    remain inside the existing 120 second wall-clock budget; completed results
    are checkpointed so a broad timeout cannot erase a required verdict."""
    out = work / "equivalence"
    out.mkdir()
    entries = []
    candidates = [t for t in functions if not extraction.assumed.get(t)]
    signatures = {t: extraction.signatures[t] for t in candidates if t in extraction.signatures}
    for t in functions:
        if extraction.assumed.get(t):
            entries.append({"function": t, "compared": False, "skipped": True,
                            "reason": "it relies on an assumed outside call — there is no modelled body to compare"})
        elif t not in extraction.signatures:
            entries.append({"function": t, "compared": False, "skipped": True,
                            "reason": "it has no signature to generate inputs for"})
    # The broad layer needs no signatures: it compares every pre-existing export
    # of a module the pull request affected, from the TypeScript parameter types.
    # Skip the Node run only when nothing could compare — no target signatures
    # and no changed module. The watched-file universe matches the one Node's
    # changedModules uses (module extensions plus package.json and lockfiles),
    # so the two sides cannot disagree on whether there is work. A PR that
    # touches no TypeScript module does no extra work.
    if not signatures:
        head_pkg, base_pkg = extraction.checkout / package_rel, base_checkout / base_package_rel
        def watched(f):
            return (f.is_file()
                    and not any(p in _SKIP_DIRS or p.startswith(".") for p in f.relative_to(head_pkg).parts)
                    and not any(f.is_relative_to(extraction.checkout / s) for s in skip)
                    and (f.suffix in MODULE_SUFFIXES or f.parent == head_pkg and f.name in PACKAGE_FILES)
                    and not _TEST_FILE.search(f.name))
        changed = any(
            not (base_pkg / f.relative_to(head_pkg)).is_file()
            or (base_pkg / f.relative_to(head_pkg)).read_bytes() != f.read_bytes()
            for f in head_pkg.rglob("*") if watched(f))
        if not changed:
            # Dependency manifests: for each name, the first ancestor on
            # either side that has it decides — a member's package.json does
            # not shadow the workspace lockfile above it. Mirrors
            # changedModules in differential.mjs.
            for name in PACKAGE_FILES:
                pkg_dir, base_dir = head_pkg, base_pkg
                while True:
                    head_f, base_f = pkg_dir / name, base_dir / name
                    if head_f.is_file() or base_f.is_file():
                        if head_f.is_file() != base_f.is_file() or (
                                head_f.is_file() and head_f.read_bytes() != base_f.read_bytes()):
                            changed = True
                        break
                    if pkg_dir == extraction.checkout or not pkg_dir.is_relative_to(extraction.checkout):
                        break
                    pkg_dir, base_dir = pkg_dir.parent, base_dir.parent
                if changed:
                    break
    else:
        changed = True
    if not changed:
        zero = {"compared": 0, "differ": 0, "broad_compared": 0, "broad_differ": 0}
        result = {"equivalence": {}, "broad": {"exports": 0, "compared": 0, "skipped": 0},
                  "comparison": _comparison_totals(entries, zero, None, False,
                                                   zero, {}, None, broad, False)}
        (out / "result.json").write_text(json.dumps(result))
        return entries, _skipped_notes(entries)
    if cases is None:
        cases = max(25, min(200, MAX_CASES // max(len(signatures), 1)))
    checkout = extraction.checkout  # the copy with packages mounted
    # The base's emitted modules resolve package imports from its own vendored
    # packages when `fetch` installed them; otherwise the head's.
    base_index = vendor_dir / "base" / INDEX if vendor_dir else None
    # The base's dependencies could not be installed: the comparison runs it under
    # the head's mounts so package-free targets still compare, while targets whose
    # base code imports a package are reported uncomparable — running them under
    # the pull request's own packages could mask the change an upgrade made.
    base_missing = bool(base_index is not None and base_index.is_file()
                        and "error" in json.loads(base_index.read_text()))
    base_vendor = vendor_dir / "base" if base_index is not None and base_index.is_file() else vendor_dir
    if base_prepared is not None:  # a copy already staged, with its package mounts
        base_staged, base_binds = base_prepared
    else:
        base_staged, base_binds = prepare(base_checkout, work / "code-base",
                                          base_vendor) if vendor_dir else (base_checkout, [])
    common = {
        "root": str(checkout / package_rel), "base": str(base_staged / base_package_rel),
        "repository": str(checkout), "baseRepository": str(base_staged),
        "basePackagesMissing": base_missing,
        "cases": cases, "signatures": signatures, "files": extraction.files,
        "imports": extraction.imports, "effects": extraction.effect_list or [],
        "services": extraction.service_list or [],
        "effectsUsed": extraction.effects or {},
        "literals": literals or {}, "skip": list(skip), "replay": replay,
        "shrink": _shrink_options(shrink),
        "budget": int(os.environ.get("PROOFCI_BEHAVIOR_BUDGET") or 90)}
    program = support_dir() / "differential.mjs"
    heap = os.environ.get("PROOFCI_NODE_HEAP") or ""
    node_args = [f"--max-old-space-size={int(heap)}"] if heap.isdigit() and 0 < int(heap) <= 16384 else []

    comparison_deadline = time.monotonic() + NODE_COMPARISON_TIMEOUT
    if deadline is not None:
        comparison_deadline = min(comparison_deadline, float(deadline))

    def run_phase(phase_out, extra, timeout):
        config = common | extra
        node, seconds = _comparison_process(config, phase_out, checkout, base_staged, extraction,
                                            base_binds, program, node_args, timeout,
                                            deadline=comparison_deadline)
        result, failure = _process_result(node, phase_out)
        if failure and not extra.get("broadOnly") and not result.get("discoveryComplete"):
            result = {"equivalence": {}}
        result = _complete_checkpoint(result, failure, phase_out)
        if extra.get("broadOnly"):
            result["equivalence"] = {key: state for key, state in result["equivalence"].items()
                                     if state.get("broad")}
        return result, failure, seconds

    def absorb(result):
        states = result.get("equivalence") or {}
        found, counts = _states_entries(states, block)
        coverage = result.get("broad") or {}
        broad_compared = coverage.get("compared", counts["broad_compared"])
        total_compared = counts["compared"]
        total_differ = counts["differ"]
        return states, found, counts, coverage, total_compared, total_differ

    def missing_required(states, failure):
        """Entries for protected signatures absent even from a checkpoint."""
        missing = []
        for target in signatures:
            if target in states or any(e["function"] == target for e in entries):
                continue
            reason = "the behaviour comparison could not run to completion: no result for this required target"
            if failure:
                reason += f": {failure}"
            missing.append({"function": target, "compared": False, "infrastructure": True,
                            "reason": reason})
        return missing

    split = broad and replay is None
    if not split:
        result, failure, _ = run_phase(out, {"broad": broad}, NODE_COMPARISON_TIMEOUT)
        result = dict(result, timings=dict(result.get("timings") or {}, process=round(_, 1)))
        states, found, counts, coverage, _, _ = absorb(result)
        entries += found
        entries += missing_required(states, failure)
        comparison = _comparison_totals(entries, counts, failure, bool(signatures),
                                        counts, coverage, failure, broad, True,
                                        required_states=states, broad_states=states)
        result["comparison"] = comparison
        (out / "result.json").write_text(json.dumps(result))
        total = comparison["total"]
        notes = [f"behaviour compared with the base: {total['compared']} functions, {total['differ']} differ"]
        if coverage.get("exports"):
            broad_differ = counts["broad_differ"]
            notes.append(f"compared {coverage.get('compared', counts['broad_compared'])} of {coverage['exports']} exports "
                         f"of the modules the pull request affected, {broad_differ} differ")
        return entries, notes + _skipped_notes(entries)

    deadline = comparison_deadline
    merged_states = {}
    phase_seconds = {}
    notes = []
    coverage = {"exports": 0, "compared": 0, "skipped": 0}
    required_states, broad_states = {}, {}
    required_counts = {"compared": 0, "differ": 0, "broad_compared": 0, "broad_differ": 0}
    broad_counts = {"compared": 0, "differ": 0, "broad_compared": 0, "broad_differ": 0}
    required_failure = broad_failure = None

    # The phases are independent: they write separate checkpoint directories
    # and only read the staged checkouts. Running them together does not enlarge
    # the wall-clock budget — each receives the same deadline-derived timeout —
    # but it avoids serializing two compile-heavy Node processes on multi-core
    # hosted runners. The required future is still consumed first so its
    # fail-closed entries and error text stay deterministic.
    phase_budget = max(1, int(deadline - time.monotonic()))
    with ThreadPoolExecutor(max_workers=2 if signatures else 1) as pool:
        required_future = (pool.submit(run_phase, out / "required", {"broad": False}, phase_budget)
                           if signatures else None)
        broad_future = pool.submit(run_phase, out / "broad", {"broad": True, "broadOnly": True}, phase_budget)

        if required_future is not None:
            required_result, required_failure, phase_seconds["required"] = required_future.result()
            states, found, required_counts, _, _, _ = absorb(required_result)
            required_states = states
            merged_states.update(states)
            entries += found
            entries += missing_required(states, required_failure)

        broad_result, broad_failure, phase_seconds["broad"] = broad_future.result()
        states, found, broad_counts, coverage, _, _ = absorb(broad_result)
        broad_states = states
        merged_states.update(states)
        entries += found

    if broad_failure:
        reason = f"the export sweep did not finish: {broad_failure}"
        notes.append(reason)
        if block and not (out / "broad" / "broad.json").is_file():
            entries.append({"function": "export discovery", "compared": False,
                            "infrastructure": True, "reason": reason})

    comparison = _comparison_totals(entries, required_counts, required_failure, required_future is not None,
                                    broad_counts, coverage, broad_failure, broad, True,
                                    required_states=required_states, broad_states=broad_states)
    total = comparison["total"]
    notes.insert(0, f"behaviour compared with the base: {total['compared']} functions, {total['differ']} differ")
    if coverage.get("exports"):
        notes.append(f"compared {coverage.get('compared', broad_counts['broad_compared'])} of {coverage['exports']} exports "
                     f"of the modules the pull request affected, {broad_counts['broad_differ']} differ")
    merged = {"equivalence": merged_states, "broad": coverage, "comparison": comparison,
              "phases": {"required": round(phase_seconds.get("required", 0), 1),
                         "broad": round(phase_seconds.get("broad", 0), 1)}}
    (out / "result.json").write_text(json.dumps(merged))
    return entries, notes + _skipped_notes(entries)

def _skipped_notes(entries):
    return [f"not compared with the base: {e['function']} — {e['reason']}"
            for e in entries if e.get("skipped")]
