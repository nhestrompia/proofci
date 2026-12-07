"""Host-side `proofci prepare`: install the pinned toolchain and run the exporter."""

import hashlib
import json
import os
import re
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


def source_repository(root):
    """The GitHub `owner/repo` of this ProofCI source checkout."""
    url = _git(root, "remote", "get-url", "origin")
    match = re.search(r"github\.com[:/]([^/]+)/([^/]+?)(?:\.git)?$", url)
    return f"{match.group(1)}/{match.group(2)}" if match else "nhestrompia/proofci"


def published_image(root, variant="full"):
    """Candidate immutable release tags corresponding to this source checkout."""
    commit = _git(root, "rev-parse", "HEAD")
    if not commit or len(commit) != 40:
        return [], None
    repository = source_repository(root)
    owner = repository.split("/", 1)[0].lower()
    repo = f"ghcr.io/{owner}/proofci-toolchain"
    tags = []
    if variant in ("rust", "typescript"):
        tags.append(f"{repo}:{commit}-{variant}")
    tags.append(f"{repo}:{commit}")
    return tags, (commit, repository)


def image_digest(ref):
    inspected = _run(["docker", "buildx", "imagetools", "inspect", ref, "--format", "{{json .Manifest}}"])
    if inspected.returncode != 0:
        return None
    try:
        return json.loads(inspected.stdout)["digest"]
    except (KeyError, json.JSONDecodeError):
        return None


def verify_published(ref, commit, repository):
    """Verify the same signed provenance properties the action verifies."""
    if not shutil.which("gh"):
        raise SetupError("`gh` is needed to verify the published toolchain's provenance",
                         "install GitHub CLI, or build the toolchain locally with `--setup build`")
    digest = image_digest(ref)
    if digest is None:
        return None
    repo = ref.rsplit(":", 1)[0]
    image = f"{repo}@{digest}"
    verified = _run([
        "gh", "attestation", "verify", f"oci://{image}", "--repo", repository,
        "--signer-workflow", f"{repository}/.github/workflows/ci.yml",
        "--source-ref", "refs/heads/main", "--source-digest", commit,
    ])
    if verified.returncode != 0:
        raise SetupError(f"the published toolchain `{image}` has no valid signed provenance",
                         "use a release built from ProofCI main or build locally with `--setup build`")
    return image



def verify_explicit_published(ref, repository):
    """Verify a caller-pinned image as a signed ProofCI main-branch toolchain.

    The reference may be a tag or an immutable digest. Tags are resolved before
    verification and the digest is the only reference returned. Unlike the
    source-checkout path there is no exact commit to compare, so this requires
    the stronger caller act of naming the image explicitly while still proving
    that it came from ProofCI's CI workflow on main.
    """
    if not shutil.which("gh"):
        raise SetupError("`gh` is needed to verify the pinned toolchain's provenance",
                         "install GitHub CLI, use --setup none for a local image, or build locally")
    digest = ref.split("@", 1)[1] if "@" in ref else image_digest(ref)
    if not digest or not digest.startswith("sha256:"):
        raise SetupError(f"could not resolve the pinned toolchain image `{ref}` to a digest",
                         "use a published ProofCI toolchain tag or image@sha256 digest")
    name = ref.split("@", 1)[0].rsplit(":", 1)[0]
    image = f"{name}@{digest}"
    verified = _run([
        "gh", "attestation", "verify", f"oci://{image}", "--repo", repository,
        "--signer-workflow", f"{repository}/.github/workflows/ci.yml",
        "--source-ref", "refs/heads/main",
    ])
    if verified.returncode != 0:
        detail = (verified.stderr or verified.stdout).strip().splitlines()
        suffix = f": {detail[-1][:300]}" if detail else ""
        raise SetupError(f"the pinned toolchain `{image}` has no valid signed ProofCI main provenance{suffix}",
                         "use an image published by ProofCI CI, or use --setup none only for a local development image")
    return image

def ensure_toolchain(image, setup, err, variant="full"):
    """Make a pinned toolchain available, by verified pull or local Docker build.

    `--setup auto` never treats an arbitrary local `proofci-toolchain:dev` as the
    pinned toolchain: it first resolves the image published for this exact
    ProofCI source commit. An explicit --image is the caller's own override and
    is reused as such.
    """
    root = _toolkit_root()
    explicit = image is not None
    image = image or os.environ.get("PROOFCI_IMAGE")
    explicit = explicit or bool(os.environ.get("PROOFCI_IMAGE"))
    image = image or DEFAULT_IMAGE
    if setup == "none":
        exists = subprocess.run(["docker", "image", "inspect", image],
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
        if not exists:
            raise SetupError(f"toolchain image `{image}` is not installed",
                             "run `proofci prepare --setup pull` or `proofci prepare --setup build`")
        return image, "present"

    if setup in ("auto", "pull") and explicit:
        repository = source_repository(root)
        verified = verify_explicit_published(image, repository)
        err(f"proofci: pulling verified pinned toolchain {verified}")
        done = subprocess.run(["docker", "pull", verified], stdout=sys.stderr)
        if done.returncode != 0:
            raise SetupError(f"could not pull the verified pinned toolchain `{verified}`",
                             "check Docker and registry access, or use --setup none when it is already local")
        return verified, "pulled"

    if setup in ("auto", "pull") and not explicit:
        refs, pinned = published_image(root, variant)
        if pinned:
            commit, repository = pinned
            missing = []
            for candidate in refs:
                try:
                    verified = verify_published(candidate, commit, repository)
                except SetupError as error:
                    # A tag that exists but fails provenance is never a fallback candidate.
                    if "no valid signed provenance" in str(error):
                        raise
                    missing.append(str(error))
                    continue
                if verified is None:
                    missing.append(f"no published image at `{candidate}`")
                    continue
                err(f"proofci: pulling verified toolchain {verified}")
                done = subprocess.run(["docker", "pull", verified], stdout=sys.stderr)
                if done.returncode == 0:
                    return verified, "pulled"
                missing.append(f"could not pull `{verified}`")
            if setup == "pull":
                detail = missing[0] if missing else "this ProofCI checkout has no published toolchain image"
                raise SetupError(detail,
                                 "use a ProofCI commit on its main branch, pass --image with --setup none, "
                                 "or use `--setup build`")
        elif setup == "pull":
            raise SetupError("this ProofCI checkout has no commit for which to pull a published toolchain",
                             "run from a ProofCI source checkout of main, pass --image with --setup none, "
                             "or use `--setup build`")

    if setup in ("auto", "build"):
        dockerfile = root / "toolchain" / "Dockerfile"
        if not dockerfile.is_file():
            if setup == "auto" and subprocess.run(["docker", "image", "inspect", image],
                                                  stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0:
                return image, "present"
            raise SetupError("the ProofCI toolchain Dockerfile is not available in this installation",
                             "run `proofci prepare` from a ProofCI source checkout or pull a published image")
        err(f"proofci: building toolchain {image} (the pinned compile can take a long time; Docker reuses its cache)")
        done = subprocess.run(["docker", "build", "-f", str(dockerfile), "-t", image, str(root)], stdout=sys.stderr)
        if done.returncode != 0:
            raise SetupError(f"the local toolchain build failed (exit {done.returncode})",
                             "fix the Docker build error, or pull a published image with `--setup pull`")
        return image, "built"
    raise SetupError(f"unknown toolchain setup mode `{setup}`")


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
    image, setup_state = ensure_toolchain(image, setup, err, variant=active.language)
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
        command = local._docker(image, [f"{repo}:/head:ro", f"{vendor}:/vendor", f"{_toolkit_root()}:/proofci-host:ro"],
                                ["--memory", "4g", "--pids-limit", "1024", "-e", "PYTHONPATH=/proofci-host"],
                                ["fetch", "--base", "/head", "--head", "/head", "--out", "/vendor"])
        done = subprocess.run(command, stdout=sys.stderr)
        if done.returncode != 0:
            raise SetupError(f"the dependency install failed (exit {done.returncode})",
                             "fix the lockfile or network problem, then rerun `proofci prepare --fetch`")

    rel_out = out.relative_to(repo)
    inner = ["prepare-export", "--repo", "/repo", "--work-dir", "/work",
             "--out", f"/repo/{rel_out.as_posix()}", "--vendor", "/vendor"]
    done = subprocess.run(
        local._docker(image, [f"{repo}:/repo", f"{work}:/work", f"{vendor}:/vendor:ro", f"{_toolkit_root()}:/proofci-host:ro"],
                      ["--network", "none", "--cpus", str(os.cpu_count() or 2), "--memory", "8g", "--pids-limit", "4096",
                       "-e", "PYTHONPATH=/proofci-host"],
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
