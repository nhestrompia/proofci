"""`proofci doctor`: read-only host, toolchain and repository diagnostics.

The command is safe to run in an untrusted checkout. It reads only the small
set of adoption files it names, never follows a symlink outside the checkout,
never runs repository code or package-manager lifecycle scripts, and never
pulls a container image. Docker is queried with bounded timeouts only.
"""

import json
import os
import platform
import re
import shlex
import shutil
import stat
import subprocess
import sys
from pathlib import Path

import yaml

from . import check as check_mod
from . import local, manifest, next_actions

DOCKER_TIMEOUT = 3
GIT_TIMEOUT = 2
DEFAULT_IMAGE = "proofci-toolchain:dev"
MAX_WORKFLOW_BYTES = 256 * 1024
TS_LOCKFILES = ("package-lock.json", "bun.lock", "pnpm-lock.yaml", "yarn.lock")
RUST_LOCKFILE = "Cargo.lock"
DIGEST = re.compile(r"@sha256:[0-9a-fA-F]{64}$")
PINNED_TAG = re.compile(r"^v?[0-9]+\.[0-9]+\.[0-9]+(?:[-+][A-Za-z0-9.-]+)?$")
SHA = re.compile(r"^[0-9a-f]{40}$")


def _bounded(value, limit=next_actions.MAX_MESSAGE):
    text = str(value or "").replace("\x00", "")
    return text if len(text) <= limit else text[:limit - 1] + "…"


def _check(check_id, category, status, summary, detail=None, fix=None):
    item = {
        "id": check_id,
        "category": category,
        "status": status,
        "summary": _bounded(summary, 300),
    }
    if detail:
        item["detail"] = _bounded(detail)
    if fix:
        item["fix"] = _bounded(fix)
    return item


def _completed(command, timeout):
    try:
        return subprocess.run(command, capture_output=True, timeout=timeout), None
    except FileNotFoundError:
        return None, "not-found"
    except subprocess.TimeoutExpired:
        return None, "timeout"
    except OSError as error:
        return None, str(error)


def _stdout(done):
    if done is None:
        return ""
    value = done.stdout
    return value.decode(errors="replace") if isinstance(value, bytes) else str(value or "")


def _output(done):
    if done is None:
        return ""
    parts = []
    for value in (done.stdout, done.stderr):
        text = value.decode(errors="replace") if isinstance(value, bytes) else str(value or "")
        if text.strip():
            parts.append(text.strip())
    return _bounded("; ".join(parts), 500)


def _host_checks():
    checks = []
    version = platform.python_version()
    if sys.version_info >= (3, 10):
        checks.append(_check("host.python", "host", "ok", f"Python {version} satisfies the >= 3.10 requirement"))
    else:
        checks.append(_check("host.python", "host", "error", f"Python {version} is too old",
                             fix="run ProofCI with Python 3.10 or newer"))

    git = shutil.which("git")
    if not git:
        checks.append(_check("host.git", "host", "error", "git is not on PATH",
                             fix="install git and rerun `proofci doctor`"))
    else:
        done, error = _completed([git, "--version"], GIT_TIMEOUT)
        if error or done.returncode != 0:
            detail = _output(done) or error or "git did not answer"
            checks.append(_check("host.git", "host", "error", "git is present but cannot run",
                                 detail=detail, fix="repair the git installation"))
        else:
            checks.append(_check("host.git", "host", "ok", (_output(done).splitlines() or ["git is available"])[0], detail=git))

    machine = platform.machine().lower()
    arch = {"x86_64": "amd64", "amd64": "amd64", "aarch64": "arm64", "arm64": "arm64"}.get(machine, machine)
    if arch in ("amd64", "arm64"):
        checks.append(_check("host.architecture", "host", "ok",
                             f"platform architecture is supported ({arch})",
                             detail=f"{platform.system() or 'unknown'} {machine}"))
    else:
        checks.append(_check("host.architecture", "host", "warn",
                             f"platform architecture `{machine}` is not one of amd64/arm64",
                             fix="use an amd64 or arm64 host supported by the toolchain image"))

    try:
        profile = local.seccomp()
    except check_mod.ConfigError as error:
        checks.append(_check("host.seccomp", "host", "error", "seccomp.json is not available",
                             detail=str(error),
                             fix="install ProofCI with its runtime resources, or run inside the toolchain image"))
    else:
        checks.append(_check("host.seccomp", "host", "ok", "seccomp.json is available", detail=str(profile)))
    return checks


def valid_image_reference(image):
    """A conservative Docker reference form: enough to prevent option injection."""
    return (isinstance(image, str) and 0 < len(image) <= 300
            and not image.startswith("-")
            and not any(char.isspace() or ord(char) < 32 or ord(char) == 127 for char in image))


def resolve_image(image):
    return image or os.environ.get("PROOFCI_IMAGE") or DEFAULT_IMAGE


def _toolchain_checks(image):
    checks = []
    docker = shutil.which("docker")
    if not docker:
        checks.append(_check("toolchain.docker-binary", "toolchain", "error", "docker is not on PATH",
                             fix="install Docker or run ProofCI in an environment that provides it"))
        checks.append(_check("toolchain.docker-daemon", "toolchain", "error",
                             "the Docker daemon cannot be checked without the docker binary"))
        checks.append(_check("toolchain.image", "toolchain", "error",
                             f"the local availability of `{image}` cannot be checked without docker"))
        return checks
    checks.append(_check("toolchain.docker-binary", "toolchain", "ok", "docker is on PATH", detail=docker))

    done, error = _completed([docker, "version", "--format", "{{.Server.Version}}"], DOCKER_TIMEOUT)
    daemon_ok = not error and done.returncode == 0
    if error == "timeout":
        checks.append(_check("toolchain.docker-daemon", "toolchain", "error",
                             f"the Docker daemon did not answer within {DOCKER_TIMEOUT} seconds",
                             fix="start Docker and rerun `proofci doctor`"))
    elif error or done.returncode != 0:
        checks.append(_check("toolchain.docker-daemon", "toolchain", "error",
                             "the Docker daemon is not reachable",
                             detail=_output(done) or error,
                             fix="start Docker and rerun `proofci doctor`"))
    else:
        server = _output(done).splitlines()[0] if _output(done) else "reachable"
        checks.append(_check("toolchain.docker-daemon", "toolchain", "ok",
                             f"the Docker daemon is reachable ({server})"))

    if not daemon_ok:
        checks.append(_check("toolchain.image", "toolchain", "error",
                             f"the local availability of `{image}` cannot be checked while the daemon is unreachable"))
        return checks

    done, error = _completed([docker, "image", "inspect", "--format", "{{.Id}}", image], DOCKER_TIMEOUT)
    pinned = bool(DIGEST.search(image))
    malformed_digest = "@sha256:" in image and not pinned
    pin_state = "digest-pinned" if pinned else "floating-tag"
    if error == "timeout":
        checks.append(_check("toolchain.image", "toolchain", "error",
                             f"docker did not inspect `{image}` within {DOCKER_TIMEOUT} seconds",
                             detail=f"reference uses a {pin_state}"))
    elif error or done.returncode != 0:
        detail = f"reference uses a {pin_state}; the image was not pulled"
        if malformed_digest:
            detail = "the digest in the image reference is malformed; the image was not pulled"
        checks.append(_check("toolchain.image", "toolchain", "warn",
                             f"toolchain image `{image}` is not present locally",
                             detail=detail,
                             fix="build or pull the trusted toolchain image, then rerun `proofci doctor`"))
    elif pinned:
        checks.append(_check("toolchain.image", "toolchain", "ok",
                             f"digest-pinned toolchain image `{image}` is present locally"))
    else:
        detail = "the reference is a floating tag, not a sha256 digest; the image was not pulled"
        if malformed_digest:
            detail = "the digest in the image reference is malformed"
        checks.append(_check("toolchain.image", "toolchain", "warn",
                             f"toolchain image `{image}` is present locally but uses a floating tag",
                             detail=detail,
                             fix="prefer an explicit @sha256: digest when a supply-chain pin is required"))
    return checks


def _inside(root, path):
    try:
        path.relative_to(root)
        return True
    except ValueError:
        return False


def _safe_file(root, relative):
    """A regular file beneath root, without following a symlink outside it."""
    path = root.joinpath(*relative.split("/"))
    if not path.exists() and not path.is_symlink():
        return None, "missing", path
    try:
        resolved = path.resolve(strict=True)
    except (OSError, RuntimeError) as error:
        return None, f"unreadable: {error}", path
    if not _inside(root, resolved):
        return None, "symlink escapes the repository", path
    if not resolved.is_file():
        return None, "not a regular file", path
    return resolved, None, path


def _plain_file(directory, name):
    """Whether directory/name is a regular file, without following symlinks."""
    try:
        mode = os.lstat(directory / name).st_mode
    except OSError:
        return False
    return stat.S_ISREG(mode)


def _direct_or_child(root, names):
    """The first shallow project directory containing one of names.

    The search is breadth-first, sorted and bounded to three directory levels.
    It uses metadata only and never follows symlinks, so even a hostile tree
    cannot make adoption detection leave the checkout or scan unbounded data.
    """
    def contains_project_file(directory):
        return any(_plain_file(directory, name) for name in names)

    if contains_project_file(root):
        return "."
    queue = [(root, 0, "")]
    skipped = {"node_modules", "target", "proofci"}
    while queue:
        directory, depth, relative = queue.pop(0)
        if depth >= 3:
            continue
        try:
            with os.scandir(directory) as scan:
                entries = sorted(scan, key=lambda entry: entry.name)
        except OSError:
            continue
        for entry in entries:
            if entry.name in skipped or entry.name.startswith("."):
                continue
            if not entry.is_dir(follow_symlinks=False):
                continue
            child = Path(entry.path)
            child_relative = entry.name if not relative else f"{relative}/{entry.name}"
            if contains_project_file(child):
                return child_relative
            queue.append((child, depth + 1, child_relative))
    return None


def _adoption_command(root):
    ts = _direct_or_child(root, ("package.json", "tsconfig.json"))
    rust = _direct_or_child(root, ("Cargo.toml",))
    commands = []
    if ts is not None:
        extra = "" if ts == "." else f" --package {shlex.quote(ts)}"
        commands.append(("typescript", f"proofci init --repo .{extra} --json", ts))
    if rust is not None:
        extra = "" if rust == "." else f" --crate {shlex.quote(rust)}"
        if rust == ".":
            extra = " --crate ."
        commands.append(("rust", f"proofci init --repo .{extra} --targets crate::function,... --json", rust))
    return commands


def _git_check(root):
    git = shutil.which("git")
    if not git:
        return _check("repo.git", "repository", "warn", "whether this is a git repository cannot be checked",
                      detail="git is not on PATH")
    done, error = _completed([git, "-C", str(root), "rev-parse", "--is-inside-work-tree"], GIT_TIMEOUT)
    if not error and done.returncode == 0 and (_stdout(done).splitlines() or [""])[0] == "true":
        return _check("repo.git", "repository", "ok", "the directory is inside a git working tree")
    return _check("repo.git", "repository", "warn", "the directory is not a readable git working tree",
                  detail=_output(done) or error or "git rev-parse failed",
                  fix="run `git init` or point --repo at the intended checkout before using `proofci local`")


def _readability_check(root):
    try:
        with os.scandir(root) as entries:
            for _ in entries:
                break
    except OSError as error:
        return _check("repo.readable", "repository", "error", "the working tree root is not readable",
                      detail=str(error), fix="fix the directory permissions")
    return _check("repo.readable", "repository", "ok",
                  "the working tree root is readable; adoption files are checked without escaping symlinks")


def _lean_file_check(root, relative, check_id, label):
    path, problem, original = _safe_file(root, relative)
    if problem:
        return _check(check_id, "repository", "error", f"{label} is missing or unsafe",
                      detail=f"{relative}: {problem}",
                      fix=f"restore a regular file at `{relative}`")
    if original.is_symlink():
        return _check(check_id, "repository", "error", f"{label} is a symlink",
                      detail=f"{relative} resolves to {path}",
                      fix=f"replace `{relative}` with a regular file")
    return _check(check_id, "repository", "ok", f"{label} exists", detail=relative)


def _safe_directory(root, relative):
    if relative == ".":
        return root, None
    path = root.joinpath(*relative.split("/"))
    if not path.exists() and not path.is_symlink():
        return None, "missing"
    if path.is_symlink():
        return None, "symlinked directory"
    try:
        resolved = path.resolve(strict=True)
    except (OSError, RuntimeError) as error:
        return None, f"unreadable: {error}"
    if not _inside(root, resolved):
        return None, "symlink escapes the repository"
    if not resolved.is_dir():
        return None, "not a directory"
    return resolved, None


def _lockfile_check(root, active):
    _directory, problem = _safe_directory(root, active.crate)
    if problem:
        return _check("repo.lockfile", "repository", "warn",
                      f"the configured {'package' if active.language == 'typescript' else 'crate'} directory is unsafe",
                      detail=f"{active.crate}: {problem}")
    names = TS_LOCKFILES if active.language == "typescript" else (RUST_LOCKFILE,)
    locations = [active.crate] if active.crate == "." else [active.crate, "."]
    found = []
    for location in locations:
        for name in names:
            relative = name if location == "." else f"{location}/{name}"
            path, file_problem, _ = _safe_file(root, relative)
            if path and not file_problem:
                found.append(relative)
        if found:
            break
    if found:
        return _check("repo.lockfile", "repository", "ok", f"lockfile is present ({found[0]})",
                      detail=found[0])
    if active.language == "typescript":
        return _check("repo.lockfile", "repository", "warn", "no TypeScript package lockfile is present",
                      detail="looked in the package and repository root for " + ", ".join(names),
                      fix="commit the lockfile produced by the package manager before relying on `--fetch`")
    return _check("repo.lockfile", "repository", "warn", "Cargo.lock is not present",
                  detail="looked in the crate and repository root",
                  fix="run `cargo generate-lockfile` and commit Cargo.lock")


def _workflow_triggers(text):
    """(Trigger names, YAML error) from workflow YAML, including booleanized `on`."""
    try:
        data = yaml.safe_load(text)
        yaml_error = None
    except yaml.YAMLError as error:
        data = None
        yaml_error = str(error).splitlines()[0] if str(error) else "invalid YAML"
    on = data.get("on", data.get(True)) if isinstance(data, dict) else None
    if isinstance(on, str):
        return {on}, yaml_error
    if isinstance(on, list):
        return {item for item in on if isinstance(item, str)}, yaml_error
    if isinstance(on, dict):
        return {str(key) for key in on}, yaml_error
    # Small fallback for hand-edited YAML that does not parse: line-oriented
    # trigger recognition is only a diagnostic heuristic and executes nothing.
    found = set()
    for name in ("pull_request_target", "pull_request"):
        if re.search(rf"(?m)^\s*{name}\s*:", text):
            found.add(name)
    return found, yaml_error


def _workflow_warnings(text):
    warnings = []
    triggers, yaml_error = _workflow_triggers(text)
    if yaml_error:
        warnings.append(f"the workflow YAML could not be parsed: {yaml_error}")
    has_target = "pull_request_target" in triggers
    has_plain = "pull_request" in triggers
    if has_plain and not has_target:
        warnings.append("it uses `pull_request` rather than `pull_request_target`, so a pull request can influence the workflow that judges it")
    elif has_plain:
        warnings.append("it enables `pull_request` alongside `pull_request_target`; remove the untrusted-code trigger")
    elif not has_target:
        warnings.append("it does not declare a `pull_request_target` trigger")
    for line in text.splitlines():
        match = re.match(r"^\s*(?:-\s*)?uses:\s*['\"]?([^\s'\"]+)", line)
        if not match or "proofci" not in match.group(1).lower():
            continue
        uses = match.group(1)
        if "@" not in uses:
            warnings.append(f"`{uses}` has no pinned ref")
            continue
        ref = uses.rsplit("@", 1)[1]
        if not SHA.fullmatch(ref) and not PINNED_TAG.match(ref):
            warnings.append(f"`{uses}` uses floating ref `{ref}` rather than a tag or commit SHA")
    return warnings


def _workflow_check(root):
    relative = ".github/workflows/proofci.yml"
    path, problem, original = _safe_file(root, relative)
    if problem == "missing":
        return _check("repo.workflow", "repository", "warn", "the ProofCI GitHub workflow is not present",
                      detail=relative,
                      fix="run `proofci init --repo .` or add the pull_request_target workflow before requiring the check")
    if problem:
        return _check("repo.workflow", "repository", "error", "the ProofCI workflow path is unsafe",
                      detail=f"{relative}: {problem}",
                      fix="replace it with a regular file inside the repository")
    if original.is_symlink():
        return _check("repo.workflow", "repository", "error", "the ProofCI workflow is a symlink",
                      fix="replace it with a regular file inside the repository")
    try:
        if path.stat().st_size > MAX_WORKFLOW_BYTES:
            return _check("repo.workflow", "repository", "warn", "the ProofCI workflow is too large to inspect",
                          detail=relative)
        text = path.read_text(errors="replace")
    except OSError as error:
        return _check("repo.workflow", "repository", "error", "the ProofCI workflow is not readable",
                      detail=str(error))
    warnings = _workflow_warnings(text)
    if warnings:
        return _check("repo.workflow", "repository", "warn", "the ProofCI workflow has security-sensitive configuration",
                      detail="; ".join(warnings),
                      fix="use pull_request_target and pin the action to a tag or commit SHA, as scaffolded by `proofci init`")
    return _check("repo.workflow", "repository", "ok", "the ProofCI workflow uses the expected trigger and a pinned action ref")


def _repository_checks(root):
    checks = [_git_check(root), _readability_check(root)]
    manifest_path = root / manifest.MANIFEST_NAME
    if manifest_path.is_symlink():
        checks.append(_check("repo.manifest", "repository", "error", "proofci.yaml is a symlink",
                             fix="replace proofci.yaml with a regular file inside the repository"))
        return checks
    if not manifest_path.exists():
        commands = _adoption_command(root)
        if commands:
            kinds = " and ".join(kind for kind, _command, _location in commands)
            detail = "; ".join(f"{kind} project at `{location}`: `{command}`" for kind, command, location in commands)
            fix = commands[0][1]
        else:
            kinds = "neither TypeScript nor Rust"
            detail = "no package.json, tsconfig.json or Cargo.toml was found within three directory levels"
            fix = "create or select a TypeScript package or Rust library crate, then run `proofci init --repo .`"
        checks.append(_check("repo.manifest", "repository", "warn", "repository is unadopted: proofci.yaml is absent",
                             detail=f"detected {kinds}; {detail}", fix=fix))
        return checks

    try:
        active = check_mod.load_manifest(root)
    except (check_mod.ConfigError, manifest.ManifestError, OSError, UnicodeDecodeError, ValueError) as error:
        checks.append(_check("repo.manifest", "repository", "error", "proofci.yaml is invalid",
                             detail=str(error),
                             fix="fix proofci.yaml or regenerate the adoption with `proofci init --repo .`"))
        return checks
    checks.append(_check("repo.manifest", "repository", "ok",
                         f"proofci.yaml is valid ({active.language}, {len(active.targets)} target(s))"))
    checks.append(_lean_file_check(root, active.contract, "repo.contract", "Contract.lean"))
    checks.append(_lean_file_check(root, active.proofs, "repo.proofs", "Proofs.lean"))
    checks.append(_lockfile_check(root, active))
    checks.append(_workflow_check(root))
    return checks


def _next_actions(checks):
    actions = []
    for item in checks:
        if item["status"] == "ok":
            continue
        action = {
            "code": item["id"],
            "category": item["category"],
            "blocking": item["status"] == "error",
            "message": _bounded(item["summary"]),
            "action": _bounded(item.get("fix") or "inspect the diagnostic detail and rerun `proofci doctor`"),
        }
        actions.append(action)
    truncated = max(0, len(actions) - next_actions.MAX_ACTIONS)
    return actions[:next_actions.MAX_ACTIONS], truncated


def diagnose(repo=None, image=None):
    checks = _host_checks() + _toolchain_checks(resolve_image(image))
    if repo is not None:
        checks += _repository_checks(repo)
    errors = sum(item["status"] == "error" for item in checks)
    warnings = sum(item["status"] == "warn" for item in checks)
    oks = sum(item["status"] == "ok" for item in checks)
    actions, truncated = _next_actions(checks)
    document = {
        "version": 1,
        "ok": errors == 0,
        "summary": {"checks": len(checks), "ok": oks, "warn": warnings, "error": errors},
        "checks": checks,
        "next_actions": actions,
    }
    if repo is not None:
        document["summary"]["repo"] = str(repo)
    if truncated:
        document["next_actions_truncated"] = truncated
    return document


def _human(document):
    summary = document["summary"]
    lines = [f"proofci doctor: {'ok' if document['ok'] else 'errors found'} "
             f"({summary['ok']} ok, {summary['warn']} warnings, {summary['error']} errors)"]
    for item in document["checks"]:
        lines.append(f"[{item['status']}] {item['id']} — {item['summary']}")
        if item.get("detail") and item["status"] != "ok":
            lines.append(f"  {item['detail']}")
        if item.get("fix") and item["status"] != "ok":
            lines.append(f"  fix: {item['fix']}")
    if document["next_actions"]:
        lines.append("next actions:")
        for index, action in enumerate(document["next_actions"], 1):
            lines.append(f"  {index}. {action['action']}")
        if document.get("next_actions_truncated"):
            lines.append(f"  … {document['next_actions_truncated']} further action(s) omitted")
    return "\n".join(lines)


def run(repo=None, image=None, as_json=False, out=print, err=lambda text: print(text, file=sys.stderr)):
    root = None
    if repo is not None:
        try:
            root = Path(repo).expanduser().resolve()
        except (OSError, RuntimeError) as error:
            err(f"proofci: could not resolve {repo}: {error}")
            return 2
        if not root.is_dir():
            err(f"proofci: {root} is not a directory")
            return 2
    if not valid_image_reference(resolve_image(image)):
        err("proofci: the toolchain image reference is empty, too long, or unsafe to pass to docker")
        return 2
    document = diagnose(root, image)
    if as_json:
        out(json.dumps(document, indent=2))
    else:
        out(_human(document))
    return 0 if document["ok"] else 1
