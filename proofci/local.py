"""`proofci local`: the CI check on a working tree, inside the toolchain image.

For coding agents. One command runs exactly what CI runs -- the same image,
the same container restrictions -- and prints the machine-readable report on
stdout. The Docker flags that isolate the run (no network, dropped
capabilities, read-only mounts) are the ones the action uses
(`action/run.py`); they are baked in here so callers can't weaken them.

    python -m proofci local --repo .                 # check against HEAD's policy
    python -m proofci local --scan                   # only translate: which functions are supported

The check's own code and sandbox do not change for local use; an error or a
timeout exits non-zero and never prints a passing report.
"""

import json
import os
import re
import shutil
import site
import subprocess
import sys
import tempfile
from pathlib import Path

from . import check as check_mod
from . import manifest

SECCOMP_CANDIDATES = (
    Path(__file__).resolve().parent.parent / "action" / "seccomp.json",
    Path(__file__).resolve().parent / "seccomp.json",
    Path("/opt/proofci/action/seccomp.json"),
    Path(sys.prefix) / "proofci-runtime" / "action" / "seccomp.json",
    Path(site.getuserbase()) / "proofci-runtime" / "action" / "seccomp.json",
)


def seccomp():
    """The seccomp profile, wherever the package was laid down: beside the
    action in the checkout, beside the package, or at the toolchain image's
    install location. The check is not the same check without it."""
    for path in SECCOMP_CANDIDATES:
        if path.is_file():
            return path
    raise check_mod.ConfigError("seccomp.json not found next to the proofci package or the action")


# Environment the check honours; `local` passes only these through to the
# container, mirroring the allowlist in action/run.py's bridge_limits. PROOFCI_NODE_HEAP
# is the Node heap for the differential stage, in megabytes (--max-old-space-size).
PASSTHROUGH_ENV = ("PROOFCI_BRIDGE_TIMEOUT", "PROOFCI_BRIDGE_BUDGET", "PROOFCI_MUTATION_FULL",
                   "PROOFCI_MUTANTS", "PROOFCI_MUTATION_BUDGET", "PROOFCI_PARALLEL_JUDGES",
                   "PROOFCI_NODE_HEAP")


def env_opts():
    return [option for name in PASSTHROUGH_ENV if os.environ.get(name)
            for option in ("-e", f"{name}={os.environ[name]}")]


def sandbox_opts():
    """The container restrictions from action/run.py. The seccomp profile is
    shipped with the action; a bare `proofci` package doesn't have it, and
    running the check with no syscall filter isn't the same check."""
    return [
        "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
        "--read-only", "--tmpfs", "/tmp:exec,mode=1777",
        "--security-opt", f"seccomp={seccomp()}",
        "--security-opt", "apparmor=unconfined", "--security-opt", "systempaths=unconfined",
    ]


COMMIT = re.compile(r"^[0-9a-f]{40}$")
PULL_REF = re.compile(r"^refs/pull/[0-9]+/head$")


def _git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True)


def _commit_object(repo, sha):
    return COMMIT.fullmatch(sha or "") and _git(repo, "cat-file", "-e", f"{sha}^{{commit}}").returncode == 0


def _fetch_missing_commit(repo, sha):
    """Fetch one exact missing commit, including a fork PR object, without refspec tricks.

    GitHub often serves a reachable commit by its object name. Pull requests
    from forks are also available under the base repository's `refs/pull/*`
    namespace; when the object name is not directly fetchable, discover only a
    ref whose advertised object exactly equals the pinned SHA, then fetch that
    ref. Nothing but full lowercase object names and numeric pull refs is used.
    """
    if not COMMIT.fullmatch(sha or ""):
        return False
    direct = _git(repo, "fetch", "--no-tags", "--depth=1", "origin", sha)
    if direct.returncode == 0 and _commit_object(repo, sha):
        return True
    listing = _git(repo, "ls-remote", "origin", "refs/pull/*/head")
    if listing.returncode != 0:
        return False
    for line in _text(listing.stdout).splitlines():
        object_name, _, ref = line.partition("	")
        if object_name == sha and PULL_REF.fullmatch(ref):
            fetched = _git(repo, "fetch", "--no-tags", "--depth=1", "origin", ref)
            return fetched.returncode == 0 and _commit_object(repo, sha)
    return False


def resolve_commit(repo: Path, ref, fetch_missing=False):
    """Resolve a commit-ish to a validated full commit object name."""
    if not isinstance(ref, str) or not ref or len(ref) > 300 or ref.startswith("-") or any(ord(c) < 32 or ord(c) == 127 for c in ref):
        raise check_mod.ConfigError(f"git ref {ref!r} is not safe to use")
    if COMMIT.fullmatch(ref) and not _commit_object(repo, ref) and fetch_missing:
        _fetch_missing_commit(repo, ref)
    resolved = _git(repo, "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}")
    sha = _text(resolved.stdout).strip() if resolved.returncode == 0 else ""
    if not COMMIT.fullmatch(sha):
        raise check_mod.ConfigError(f"git could not read `{ref}` as a commit in {repo}")
    if not _commit_object(repo, sha):
        raise check_mod.ConfigError(f"git object `{sha}` is not a commit available in {repo}")
    return sha


def resolve_base(repo: Path, ref, err=print, fetch_missing=False):
    """The commit whose policy the check trusts.

    `ref` wins when given; otherwise the merge-base of HEAD with the remote's
    default branch -- the point a pull request's real base grew from, so an
    agent that committed its own contract edits can't name its own HEAD."""
    if ref is None:
        default = subprocess.run(["git", "-C", str(repo), "rev-parse", "--abbrev-ref", "origin/HEAD"],
                                 capture_output=True)
        remote = _text(default.stdout).strip() if default.returncode == 0 else ""
        if not remote:
            for candidate in ("origin/main", "origin/master"):
                ok = subprocess.run(["git", "-C", str(repo), "rev-parse", "--verify", "--quiet", candidate],
                                    capture_output=True)
                if ok.returncode == 0:
                    remote = candidate
                    break
        if not remote:
            raise check_mod.ConfigError("no remote default branch found; pass --base explicitly")
        merged = subprocess.run(["git", "-C", str(repo), "merge-base", "HEAD", remote],
                                capture_output=True)
        if merged.returncode != 0 or not _text(merged.stdout).strip():
            raise check_mod.ConfigError(f"no merge-base of HEAD and {remote}; pass --base explicitly")
        return resolve_commit(repo, _text(merged.stdout).strip(), fetch_missing)
    return resolve_commit(repo, ref, fetch_missing)


def checkout_ref(repo: Path, ref: str, dest: Path, subtree=None):
    """Materialize `ref` as a plain directory, like the action's `actions/checkout`.

    Without `subtree`, `repo` may be a directory inside a git checkout and only
    its own subtree is archived. With `subtree`, `repo` only has to be an
    existing directory in the checkout: the named tree is read directly from
    the pinned commit, so the path need not exist in the default-branch
    working tree a replay command starts from."""
    inside = subprocess.run(["git", "-C", str(repo), "rev-parse", "--show-prefix"], capture_output=True)
    if inside.returncode != 0:
        raise check_mod.ConfigError(f"{repo} is not inside a git checkout")
    treeish = f"{ref}:{subtree}" if subtree not in (None, "", ".") else ref
    # `git archive` run inside a subdirectory archives just that subtree; the
    # explicit `<commit>:<path>` form does the same when that directory is
    # absent from the working tree.
    archive = subprocess.run(["git", "-C", str(repo), "archive", "--format=tar", treeish],
                             capture_output=True)
    if archive.returncode != 0:
        raise check_mod.ConfigError(f"git could not read `{treeish}` in {repo} ({_text(archive.stderr).strip()})")
    dest.mkdir()
    done = subprocess.run(["tar", "-x", "-C", str(dest)], input=archive.stdout, capture_output=True)
    if done.returncode != 0:
        raise check_mod.ConfigError(f"could not unpack `{treeish}`: {_text(done.stderr).strip()}")
    return dest


def _text(value):
    return value if isinstance(value, str) else value.decode(errors="replace")


def _docker(image, mounts, extra, inner):
    return ["docker", "run", "--rm", "--user", f"{os.getuid()}:{os.getgid()}", *extra, *sandbox_opts(),
            *(x for pair in mounts for x in ("-v", pair)),
            image, *inner]


def run(repo: Path, base_ref, policy, image, scan=False, fetch_deps=False,
        package=None, replay=None, head_ref=None, path=None, err=lambda t: print(t, file=sys.stderr)):
    repo = repo.resolve()
    if not repo.is_dir():
        raise check_mod.ConfigError(f"{repo} is not a directory")
    if scan and replay:
        raise check_mod.ConfigError("--replay cannot be combined with --scan")
    subtree = None
    if path is not None:
        from . import replay as replay_mod
        subtree = replay_mod.repository_path(path)
    working = (repo / subtree).resolve() if subtree not in (None, "", ".") else repo
    if not replay and not working.is_dir():
        raise check_mod.ConfigError(f"{working} is not a directory")
    active = None
    if scan:
        try:
            active = check_mod.load_manifest(working)
        except (check_mod.ConfigError, manifest.ManifestError):
            active = None
        if active and active.language != "typescript":
            raise check_mod.ConfigError("--scan lists supported functions of a TypeScript package; "
                                      "this repository's proofci.yaml is for Rust")
        inner = ["scan", "--repo", "/head", "--report", "/out/report.json"]
        if package is not None:
            inner += ["--package", package]
    elif replay:
        if scan:
            raise check_mod.ConfigError("--replay cannot be combined with --scan")
        inner = ["replay", "--base", "/base", "--head", "/head", "--vendor", "/vendor",
                 "--payload", replay, "--report", "/out/replay.json"]
    else:
        inner = ["check", "--base", "/base", "--head", "/head", "--vendor", "/vendor",
                 "--policy", policy, "--report", "/out/report.json", "--summary", "/out/summary.md"]
    base_sha = None
    work = Path(tempfile.mkdtemp(prefix="proofci-local-"))
    try:
        out_dir = work / "out"
        out_dir.mkdir()
        out_dir.chmod(0o777)
        vendor = work / "vendor"
        vendor.mkdir()
        vendor.chmod(0o777)
        head_sha = None
        if replay:
            base_sha = resolve_base(repo, base_ref, fetch_missing=True)
            head_sha = resolve_base(repo, head_ref or "HEAD", fetch_missing=True)
            err(f"proofci: replay base {base_sha}, head {head_sha}")
            base = checkout_ref(repo, base_sha, work / "base", subtree)
            head = checkout_ref(repo, head_sha, work / "head", subtree)
            mounts = [f"{base}:/base:ro", f"{head}:/head:ro", f"{out_dir}:/out", f"{vendor}:/vendor:ro"]
        else:
            mounts = [f"{working}:/head:ro", f"{out_dir}:/out", f"{vendor}:/vendor:ro"]
            if not scan:
                base_sha = resolve_base(repo, base_ref)
                err(f"proofci: base {base_sha}")
                base = checkout_ref(repo, base_sha, work / "base", subtree)
                mounts.insert(0, f"{base}:/base:ro")
        if fetch_deps:
            if scan and active is None:
                raise check_mod.ConfigError("--fetch installs the packages proofci.yaml names; "
                                            "a repository without one has nothing for it to read")
            # fetch needs a --base even for a scan; the head checkout serves.
            head_mount = f"{work / 'head'}:/head:ro" if replay else f"{working}:/head:ro"
            fetch_mounts = [head_mount, f"{vendor}:/vendor"]
            base_args = ["--base", "/head"]
            if not scan:
                fetch_mounts.insert(0, mounts[0])
                base_args = ["--base", "/base"]
            command = _docker(image, fetch_mounts, ["--memory", "4g", "--pids-limit", "1024"],
                              ["fetch", *base_args, "--head", "/head", "--policy", policy, "--out", "/vendor"])
            done = subprocess.run(command)
            if done.returncode != 0:
                err(f"proofci: the dependency install failed (exit {done.returncode})")
                return 2
        replay_env = []
        if base_sha:
            replay_env += ["-e", f"PROOFCI_REPLAY_BASE={base_sha}"]
        if head_sha:
            replay_env += ["-e", f"PROOFCI_REPLAY_HEAD={head_sha}"]
        replay_env += ["-e", f"PROOFCI_REPLAY_IMAGE={image}"]
        done = subprocess.run(_docker(image, mounts, ["--network", "none", "--cpus", str(os.cpu_count() or 2),
                                                    "--memory", "8g", "--pids-limit", "4096", *env_opts(), *replay_env], inner),
                              capture_output=True, text=True)
        if scan:
            # The in-image command's stdout is the JSON document itself.
            sys.stdout.write(done.stdout)
            if done.stderr:
                err(done.stderr)
            return 0 if done.returncode == 0 else (1 if done.returncode == 1 else 2)
        if done.stdout:
            err(done.stdout)          # the human summary; JSON goes to stdout only
        if done.stderr:
            err(done.stderr)
        report = out_dir / ("replay.json" if replay else "report.json")
        if not report.exists():
            err(f"proofci: no {'replay verdict' if replay else 'report'} was produced (exit {done.returncode})")
            return 2
        document = json.loads(report.read_text())
        document["base"] = base_sha
        if head_sha:
            document["head"] = head_sha
        print(json.dumps(document, indent=2))
        if policy == "head":
            err("proofci: `--policy head` trusted your own manifest and contract; "
                "CI reads them from the base, so this is not the result CI reports.")
        return 0 if done.returncode == 0 else (1 if done.returncode == 1 else 2)
    finally:
        shutil.rmtree(work, ignore_errors=True)   # container-owned files may not be removable


__all__ = ["run"]
