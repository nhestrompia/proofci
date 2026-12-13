"""Runner-side driver for the ProofCI GitHub Action.

Runs the pinned toolchain image offline against the base and candidate
checkouts. If the candidate changes the policy (proofci.yaml or the contract),
the check stays blocked unless a repository owner, member or collaborator
other than the author approved a review on the exact candidate commit; only
then is the candidate's own policy used.
"""

import json
import os
import posixpath
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

WORK = Path(".proofci").resolve()
TRUSTED_ASSOCIATIONS = {"OWNER", "MEMBER", "COLLABORATOR"}


def repository_path(rel):
    """Canonical repository-relative action input path, or stop before use."""
    rel = rel or "."
    if any(ord(char) < 32 or ord(char) == 127 for char in rel) or "\\" in rel:
        sys.exit(f"proofci: path {rel!r} is not a portable repository path")
    if rel.startswith(("/", "~")) or posixpath.isabs(rel):
        sys.exit(f"proofci: path {rel!r} leaves the repository")
    normalized = posixpath.normpath(rel)
    if normalized == ".." or normalized.startswith("../"):
        sys.exit(f"proofci: path {rel!r} leaves the repository")
    return normalized


def subdir(root, rel):
    path = (root / repository_path(rel)).resolve()
    if root.resolve() not in (path, *path.parents):
        sys.exit(f"proofci: path {rel!r} leaves the repository")
    return path


TYPESCRIPT_LOCKFILES = {"package-lock.json", "pnpm-lock.yaml", "yarn.lock"}
MAX_LOCKFILE_SCAN_ENTRIES = 100_000


def checkout_has_lockfile(root):
    """Whether any TypeScript lockfile name exists below the mounted checkout.

    A bounded over-approximation is deliberate: unusual trees, scan errors, or
    very large checkouts keep the ordinary in-image fetch rather than risking a
    semantic change. Lockfiles inside symlinked directories are not followed,
    matching the checkout tree and avoiding host-side symlink loops.
    """
    entries = 0
    try:
        for directory, dirnames, filenames in os.walk(root, followlinks=False):
            entries += len(dirnames) + len(filenames)
            if entries > MAX_LOCKFILE_SCAN_ENTRIES:
                return True
            if any(name in TYPESCRIPT_LOCKFILES for name in filenames):
                return True
    except OSError:
        return True
    return False


def typescript_fetch_is_noop(base, head):
    """Whether the network fetch is provably empty before starting the image.

    The host language scanner only selects TypeScript for an explicit ordinary
    manifest scalar. Requiring it for both checkouts is conservative when a
    policy change mixes languages; either side can make the in-image install do
    real work. With no lockfile anywhere, `typescript.install` is defined as a
    no-op, so the network container cannot affect the later check.
    """
    if os.environ.get("PROOFCI_LANGUAGE_BASE") != "typescript":
        return False
    if os.environ.get("PROOFCI_LANGUAGE_HEAD") != "typescript":
        return False
    return not checkout_has_lockfile(base) and not checkout_has_lockfile(head)


SECCOMP = Path(__file__).resolve().parent / "seccomp.json"
SANDBOX_OPTS = [
    # No capabilities, no privilege escalation, read-only filesystem except /tmp.
    "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
    "--read-only", "--tmpfs", "/tmp:exec,mode=1777",
    # Docker's default seccomp profile plus only the namespace syscalls that
    # bubblewrap needs to build the inner sandboxes (see SECURITY.md).
    "--security-opt", f"seccomp={SECCOMP}",
    # Docker's AppArmor profile forbids the mounts bubblewrap makes, and the
    # masked /proc paths stop it mounting a fresh /proc for each sandbox.
    "--security-opt", "apparmor=unconfined", "--security-opt", "systempaths=unconfined",
]


def host_user():
    """The container user that owns files the runner must be able to replace."""
    return f"{os.getuid()}:{os.getgid()}"


def prototype_opt_mount():
    """Experimental read-only host mount that replaces the image's /opt tree."""
    mount = os.environ.get("PROOFCI_OPT_HOST_MOUNT")
    if not mount:
        return []
    path = Path(mount)
    if not path.is_absolute() or not path.is_dir():
        fail("the experimental /opt host mount is not an absolute directory")
    return ["-v", f"{path}:/opt:ro"]


RUNNER_MOUNT_SKIP = {"dev", "opt", "proc", "run", "sys", "tmp"}


def prototype_runner_mount():
    """Experimental read-only host mount that supplies the runner system root."""
    mount = os.environ.get("PROOFCI_RUNNER_HOST_MOUNT")
    if not mount:
        return []
    path = Path(mount)
    if not path.is_absolute() or not path.is_dir():
        fail("the experimental runner host mount is not an absolute directory")
    options = []
    try:
        children = sorted(path.iterdir())
    except OSError:
        fail("the experimental runner host mount is not readable")
    for child in children:
        if child.name in RUNNER_MOUNT_SKIP or child.is_symlink() or not child.is_dir():
            continue
        options += ["-v", f"{child}:/{child.name}:ro"]
    return options


def prototype_action_verifier_overlay():
    """Experimental action-pinned verifier package mounted over an authenticated /opt payload."""
    if os.environ.get("PROOFCI_ACTION_VERIFIER_OVERLAY") != "true":
        return []
    if not os.environ.get("PROOFCI_OPT_HOST_MOUNT"):
        fail("the experimental verifier overlay requires an authenticated /opt host mount")
    package = Path(__file__).resolve().parent.parent / "proofci"
    if not package.is_dir():
        fail("the experimental verifier overlay package is missing")
    return ["-v", f"{package}:/opt/proofci/proofci:ro"]


def fresh_output_dir(policy):
    """An empty report directory owned by this invocation of the check."""
    root = WORK / "out"
    root.mkdir(parents=True, exist_ok=True)
    return Path(tempfile.mkdtemp(prefix=f"{policy}-", dir=root))


def workspace_path(path):
    """A stable runner path for step outputs, relative when inside the workspace."""
    try:
        return str(path.relative_to(Path.cwd().resolve()))
    except ValueError:
        return str(path)


def fetch(base, head, policy, vendor):
    """Download crates.io dependencies, or install a TypeScript project's packages.
    The only step with network access: `cargo vendor` downloads and checksums
    sources but runs none of them, and the package install runs with scripts off
    and only the public registry allowed (see `proofci/typescript.py`)."""
    if vendor.exists():
        shutil.rmtree(vendor)
    vendor.mkdir(parents=True)
    os.chmod(vendor, 0o777)
    if typescript_fetch_is_noop(base, head):
        print("ProofCI: TypeScript manifests have no lockfile; skipping the empty dependency download step.")
        return
    command = [
        "docker", "run", "--rm", "--user", host_user(), *SANDBOX_OPTS, "--memory", "4g", "--pids-limit", "1024",
        "-v", f"{base}:/base:ro", "-v", f"{head}:/head:ro", "-v", f"{vendor}:/vendor",
        *prototype_opt_mount(), *prototype_runner_mount(), *prototype_action_verifier_overlay(),
        os.environ["IMAGE"], "fetch", "--base", "/base", "--head", "/head", "--policy", policy, "--out", "/vendor",
    ]
    status = subprocess.run(command).returncode
    if status != 0:
        reason = ("the dependencies pinned by the lockfile (Cargo.lock, package-lock.json, pnpm-lock.yaml or "
                  "yarn.lock) could not be downloaded"
                  if status == 3 else f"the dependency download step failed (exit {status})")
        fail(f"{reason}. This is a download problem, not a verdict about the code; re-run the job.")


def fail(message):
    """Stop with an error that is not a verdict about the code."""
    print(f"::error::ProofCI: {message}")
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a") as handle:
            handle.write(f"## ProofCI\n\n**Error:** {message}\n")
    sys.exit(2)


def bridge_limits():
    """`docker run` options that hand the TypeScript bridge's time limits to the check."""
    names = ("PROOFCI_BRIDGE_TIMEOUT", "PROOFCI_BRIDGE_BUDGET", "PROOFCI_MUTATION_FULL",
             "PROOFCI_MUTANTS", "PROOFCI_MUTATION_BUDGET", "PROOFCI_NODE_HEAP")
    return [option for name in names if os.environ.get(name) for option in ("-e", f"{name}={os.environ[name]}")]


def replay_env(policy):
    """Trusted structured facts the in-image report may use to derive a command."""
    approved = "1" if policy == "head" and os.environ.get("PROOFCI_APPROVER") else "0"
    provenance = os.environ.get("IMAGE_PROVENANCE", "unknown")
    if provenance == "experimental-runner-verified-source":
        provenance = "verified"
    return [
        "-e", f"PROOFCI_REPLAY_PATH={repository_path(os.environ.get('PROOFCI_PATH') or '.')}",
        "-e", f"PROOFCI_REPLAY_POLICY={policy}",
        "-e", f"PROOFCI_REPLAY_IMAGE_PROVENANCE={provenance}",
        "-e", f"PROOFCI_POLICY_APPROVED={approved}",
    ]


def run_image(base, head, policy, out):
    out.mkdir(parents=True, exist_ok=True)
    os.chmod(out, 0o777)
    for stale in (out / "report.json", out / "summary.md", out / "host-timing.json"):
        stale.unlink(missing_ok=True)
    vendor = WORK / f"vendor-{policy}"
    fetch_started = time.monotonic()
    fetch(base, head, policy, vendor)
    fetch_seconds = time.monotonic() - fetch_started
    check_started = time.monotonic()
    command = [
        "docker", "run", "--rm", "--user", host_user(), "--network", "none", *SANDBOX_OPTS,
        "--cpus", str(os.cpu_count() or 2), "--memory", "8g", "--pids-limit", "4096",
        "-v", f"{base}:/base:ro", "-v", f"{head}:/head:ro", "-v", f"{out}:/out",
        "-v", f"{vendor}:/vendor:ro",
        *prototype_opt_mount(), *prototype_runner_mount(), *prototype_action_verifier_overlay(), *bridge_limits(), *replay_env(policy),
        "-e", f"PROOFCI_REPLAY_IMAGE={os.environ.get('IMAGE_DIGEST') or os.environ['IMAGE']}",
        "-e", f"PROOFCI_REPLAY_BASE={os.environ.get('BASE_SHA', '')}",
        "-e", f"PROOFCI_REPLAY_HEAD={os.environ.get('HEAD_SHA', '')}",
        os.environ["IMAGE"], "check", "--base", "/base", "--head", "/head", "--vendor", "/vendor",
        "--policy", policy, "--report", "/out/report.json", "--summary", "/out/summary.md",
    ]
    status = subprocess.run(command).returncode
    check_seconds = time.monotonic() - check_started
    (out / "host-timing.json").write_text(json.dumps({
        "schema": "proofci-action-host-timing-v1",
        "fetch_seconds": round(fetch_seconds, 3),
        "check_seconds": round(check_seconds, 3),
        "fetch_check_seconds": round(fetch_seconds + check_seconds, 3),
    }))
    report = out / "report.json"
    return status, (json.loads(report.read_text()) if report.exists() else None)


MAX_REVIEW_PAGES = 50


def fetch_reviews(number, token):
    """Every review of the pull request, oldest first (follows pagination).
    None if they cannot all be read, in which case nothing counts as approved."""
    url = f"{os.environ['API_URL']}/repos/{os.environ['REPOSITORY']}/pulls/{number}/reviews?per_page=100"
    reviews = []
    for _ in range(MAX_REVIEW_PAGES):
        request = urllib.request.Request(url, headers={
            "Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json"})
        try:
            with urllib.request.urlopen(request, timeout=30) as response:
                reviews += json.load(response)
                links = response.headers.get("Link", "") if hasattr(response, "headers") else ""
        except OSError as error:
            print(f"::warning::could not read reviews: {error}")
            return None
        match = re.search(r'<([^>]+)>;\s*rel="next"', links or "")
        if not match:
            return reviews
        url = match.group(1)
    print("::warning::too many reviews to read; not treating any as an approval")
    return None


def approved_on(head_sha, approvers):
    """Login of a reviewer who may approve policy changes and approved
    exactly `head_sha`, or None. `approvers` comes from the protected base
    policy: None means any owner, member or collaborator other than the
    author; an empty list means policy changes cannot be approved in a PR."""
    if approvers is not None and not approvers:
        return None
    number, token = os.environ.get("PR_NUMBER"), os.environ.get("GH_TOKEN")
    if not number or not token:
        return None
    reviews = fetch_reviews(number, token)
    if reviews is None:
        return None
    latest = {}
    for review in reviews:  # chronological; keep each reviewer's latest decision
        if review.get("state") in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED"):
            latest[review["user"]["login"]] = review
    author = (os.environ.get("PR_AUTHOR") or "").lower()
    for login, review in latest.items():
        if review["state"] != "APPROVED" or review.get("commit_id") != head_sha or login.lower() == author:
            continue
        if approvers is None:
            if review.get("author_association") in TRUSTED_ASSOCIATIONS:
                return login
        elif login.lower() in approvers:
            return login
    return None


def main():
    rel = os.environ.get("PROOFCI_PATH") or "."
    base = subdir(WORK / "base", rel)
    head = subdir(WORK / "head", rel)
    policy = os.environ.get("PROOFCI_POLICY", "base")
    out = fresh_output_dir(policy)
    status, report = run_image(base, head, policy, out)
    approver = os.environ.get("PROOFCI_APPROVER")
    if report is None:
        report = {
            "passed": False, "policy_changes": [], "policy_source": policy,
            "guarantees": [], "notes": [
                "ProofCI did not produce a report; inspect the job summary for the infrastructure error."
            ], "error": True,
        }
        (out / "report.json").write_text(json.dumps(report))
    if status == 0 and report.get("passed") is not True:
        print("::error::The verifier exited successfully without a passing report.")
        status = 2
    summary = out / "summary.md"
    text = summary.read_text() if summary.exists() else "## ProofCI\n\nNo report was produced.\n"
    if report and report["policy_changes"] and policy != "head":
        allowed = report.get("policy_approvers")
        if allowed is not None and not allowed:
            text += ("\nThis repository's policy cannot be changed in a pull request (`policy.approvers` is "
                     "empty); change it with a commit to the protected branch.\n")
        else:
            who = ", ".join(f"@{a}" for a in allowed) if allowed else "a maintainer other than the author"
            text += (f"\nTo accept the policy change, {who} approves this pull request on the "
                     "current commit and someone re-runs this job.\n")
    if approver and policy == "head":
        text += f"\nPolicy change approved by @{approver} on `{os.environ['HEAD_SHA'][:12]}`.\n"
    step_summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if step_summary:
        with open(step_summary, "a") as handle:
            handle.write(text)
    with open(os.environ["GITHUB_OUTPUT"], "a") as handle:
        handle.write(f"passed={'true' if status == 0 else 'false'}\n")
        handle.write(f"report={workspace_path(out / 'report.json')}\n")
        handle.write(f"report-dir={workspace_path(out)}\n")
    sys.exit(status)


if __name__ == "__main__":
    main()
