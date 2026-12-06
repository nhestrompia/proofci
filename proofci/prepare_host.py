"""Host-side `proofci prepare`: install the pinned toolchain and run the exporter."""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from . import check as check_mod
from . import local, prepared

DEFAULT_IMAGE = "proofci-toolchain:dev"
IMAGE_REPO = "ghcr.io/nhestrompia/proofci-toolchain"


class SetupError(Exception):
    def __init__(self, message, action=None):
        super().__init__(message)
        self.action = action


def _run(command, *, timeout=None, capture=True):
    return subprocess.run(command, capture_output=capture, text=True, timeout=timeout)


def _toolkit_root():
    return Path(__file__).resolve().parent.parent


def _git(root, *args):
    done = _run(["git", "-C", str(root), *args])
    return done.stdout.strip() if done.returncode == 0 else ""


def published_image(root):
    """The immutable release image corresponding to this source checkout, when published."""
    commit = _git(root, "rev-parse", "HEAD")
    if not commit or len(commit) != 40:
        return None, None
    return f"{IMAGE_REPO}:{commit}", commit


def verify_published(ref, commit):
    """Verify the same signed provenance properties the action verifies."""
    if not shutil.which("gh"):
        raise SetupError("`gh` is needed to verify the published toolchain's provenance",
                         "install GitHub CLI, or build the toolchain locally with `--setup build`")
    inspected = _run(["docker", "buildx", "imagetools", "inspect", ref, "--format", "{{json .Manifest}}"])
    if inspected.returncode != 0:
        raise SetupError(f"no published toolchain image exists at `{ref}`",
                         "use a commit on ProofCI's main branch, pass --image, or use `--setup build`")
    try:
        digest = json.loads(inspected.stdout)["digest"]
    except (KeyError, json.JSONDecodeError):
        raise SetupError(f"could not resolve the digest of `{ref}`")
    image = f"{IMAGE_REPO}@{digest}"
    verified = _run([
        "gh", "attestation", "verify", f"oci://{image}", "--repo", "nhestrompia/proofci",
        "--signer-workflow", "nhestrompia/proofci/.github/workflows/ci.yml",
        "--source-ref", "refs/heads/main", "--source-digest", commit,
    ])
    if verified.returncode != 0:
        raise SetupError(f"the published toolchain `{image}` has no valid signed provenance",
                         "use a release built from ProofCI main or build locally with `--setup build`")
    return image


def ensure_toolchain(image, setup, err):
    """Make `image` available, by verified pull or by the repository's Docker build."""
    root = _toolkit_root()
    exists = subprocess.run(["docker", "image", "inspect", image],
                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
    if exists and setup in ("auto", "none"):
        return image, "present"
    explicit = image != DEFAULT_IMAGE or os.environ.get("PROOFCI_IMAGE")
    if setup in ("auto", "pull"):
        pull_ref, commit = (image, None) if explicit else published_image(root)
        if pull_ref:
            shown = pull_ref
            if not explicit:
                shown = verify_published(pull_ref, commit)
            err(f"proofci: pulling toolchain {shown}")
            done = subprocess.run(["docker", "pull", shown])
            if done.returncode == 0:
                return shown, "pulled"
            if setup == "pull":
                raise SetupError(f"could not pull `{shown}`",
                                 "check the image reference and registry access, or use `--setup build`")
        elif setup == "pull":
            raise SetupError("this ProofCI checkout has no commit for which to pull a published toolchain",
                             "run from a ProofCI release/checkout of main, pass --image, or use `--setup build`")
    if setup in ("auto", "build"):
        dockerfile = root / "toolchain" / "Dockerfile"
        if not dockerfile.is_file():
            raise SetupError("the ProofCI toolchain Dockerfile is not available in this installation",
                             "run `proofci prepare` from a ProofCI source checkout or pull a published image")
        err(f"proofci: building toolchain {image} (the pinned compile can take a long time; Docker reuses its cache)")
        done = subprocess.run(["docker", "build", "-f", str(dockerfile), "-t", image, str(root)])
        if done.returncode != 0:
            raise SetupError(f"the local toolchain build failed (exit {done.returncode})",
                             "fix the Docker build error, or pull a published image with `--setup pull`")
        return image, "built"
    if not exists:
        raise SetupError(f"toolchain image `{image}` is not installed",
                         "run `proofci prepare --setup pull` or `proofci prepare --setup build`")
    return image, "present"


def cache_dir(kind, repo):
    root = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "proofci" / kind
    key = hashlib.sha256(str(repo.resolve()).encode()).hexdigest()[:16]
    return root / key


def run(repo: Path, image, setup="auto", out: Path = None, work_dir: Path = None,
        vendor: Path = None, fetch_deps=False, as_json=False, err=lambda t: print(t, file=sys.stderr)):
    repo = repo.resolve()
    if not repo.is_dir():
        raise check_mod.ConfigError(f"{repo} is not a directory")
    started = time.monotonic()
    try:
        active = check_mod.load_manifest(repo)
    except Exception as error:
        raise check_mod.ConfigError(str(error))
    out = (out or prepared.default_bundle_path(repo, active)).resolve()
    if not out.is_relative_to(repo):
        raise check_mod.ConfigError("the prepared-proof bundle must be written inside the repository")
    setup_started = time.monotonic()
    image, setup_state = ensure_toolchain(image or os.environ.get("PROOFCI_IMAGE") or DEFAULT_IMAGE, setup, err)
    setup_seconds = round(time.monotonic() - setup_started, 1)

    work = (work_dir or cache_dir("prepare-work", repo)).resolve()
    work.mkdir(parents=True, exist_ok=True)
    work.chmod(0o777)
    vendor = (vendor or cache_dir("vendor", repo)).resolve()
    vendor.mkdir(parents=True, exist_ok=True)
    vendor.chmod(0o777)
    if fetch_deps:
        for child in vendor.iterdir():
            if child.is_dir():
                shutil.rmtree(child, ignore_errors=True)
            else:
                child.unlink(missing_ok=True)
        command = local._docker(image, [f"{repo}:/head:ro", f"{vendor}:/vendor"],
                                ["--memory", "4g", "--pids-limit", "1024"],
                                ["fetch", "--base", "/head", "--head", "/head", "--out", "/vendor"])
        done = subprocess.run(command)
        if done.returncode != 0:
            raise SetupError(f"the dependency install failed (exit {done.returncode})",
                             "fix the lockfile or network problem, then rerun `proofci prepare --fetch`")

    rel_out = out.relative_to(repo)
    inner = ["prepare-export", "--repo", "/repo", "--work-dir", "/work",
             "--out", f"/repo/{rel_out.as_posix()}", "--vendor", "/vendor"]
    done = subprocess.run(
        local._docker(image, [f"{repo}:/repo", f"{work}:/work", f"{vendor}:/vendor:ro"],
                      ["--network", "none", "--cpus", str(os.cpu_count() or 2), "--memory", "8g", "--pids-limit", "4096"],
                      inner),
        capture_output=True, text=True)
    if done.stderr:
        err(done.stderr.rstrip())
    try:
        result = json.loads(done.stdout)
    except json.JSONDecodeError:
        result = {"schema": "proofci-prepare-v1", "ok": False,
                  "diagnostics": [prepared.diagnostic(
                      prepared.TOOLCHAIN_SETUP_FAILED, "toolchain-setup-failure",
                      f"the preparation container produced no machine-readable result (exit {done.returncode})",
                      action="inspect the container error shown above")],
                  "error": done.stdout[-2000:]}
    result["image"] = image
    result["toolchain"] = {"state": setup_state, "setup_seconds": setup_seconds}
    result["seconds_total"] = round(time.monotonic() - started, 1)
    if as_json:
        print(json.dumps(result, indent=2, sort_keys=True))
    elif result.get("ok"):
        bundle = result.get("bundle") or {}
        err(f"proofci: prepared {bundle.get('path')} ({bundle.get('bytes', 0)} bytes, "
            f"{result.get('seconds', '?')}s; {'unchanged' if bundle.get('unchanged') else 'written'})")
    else:
        first = (result.get("diagnostics") or [{}])[0]
        err(f"proofci: {first.get('message') or 'preparation failed'}")
        if first.get("action"):
            err(f"next: {first['action']}")
    return 0 if done.returncode == 0 and result.get("ok") else (1 if done.returncode == 1 else 2)
