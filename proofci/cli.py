"""`python -m proofci check --base BASE --head HEAD`

Exit status: 0 every required guarantee is verified and the policy is
unchanged (or approved); 1 a guarantee is not verified or the policy changed
without approval; 2 configuration or infrastructure error; 3 (`fetch` only)
dependencies could not be downloaded.
"""

import argparse
import json
import os
import sys
import tempfile
from pathlib import Path

from . import check as check_mod
from . import manifest, replay as replay_mod, sandbox, typescript
from .summary import markdown


def trusted_replay_context():
    """Validated runner-owned facts from the environment, or why they cannot be used."""
    base = os.environ.get("PROOFCI_REPLAY_BASE")
    head = os.environ.get("PROOFCI_REPLAY_HEAD")
    image = os.environ.get("PROOFCI_REPLAY_IMAGE")
    if not (base and head and image):
        return None, None
    context = {
        "base": base, "head": head, "image": image,
        "path": os.environ.get("PROOFCI_REPLAY_PATH") or ".",
        "policy": os.environ.get("PROOFCI_REPLAY_POLICY") or "base",
        "image_provenance": os.environ.get("PROOFCI_REPLAY_IMAGE_PROVENANCE") or "unknown",
    }
    try:
        return replay_mod.validate_context(context), None
    except replay_mod.ReplayError as error:
        return None, str(error)


def attach_replay_commands(data):
    """Add the single copyable replay command when the runner recorded its pins.

    The command is additive report data, but it is derived only from validated
    structured fields: exact commit object names, a validated image reference,
    the action's repository path and policy choice, and a replay payload that
    itself validates. A malformed or missing pin means no command, never a
    best-effort shell string.
    """
    context, error = trusted_replay_context()
    if error:
        data["replay_context_error"] = error
        return data
    if context is None:
        return data
    data["replay_context"] = context
    for item in data.get("reproductions") or []:
        token = item.get("payload")
        if not token:
            continue
        try:
            item["command"] = replay_mod.command_for(token, context)
        except replay_mod.ReplayError as error:
            item["command_error"] = f"the embedded replay payload is invalid: {error}"
    return data


def main(argv=None):
    parser = argparse.ArgumentParser(prog="proofci")
    sub = parser.add_subparsers(dest="command", required=True)
    c = sub.add_parser("check", help="verify guarantees of a candidate commit")
    c.add_argument("--base", type=Path, required=True, help="checkout holding the protected policy")
    c.add_argument("--head", type=Path, required=True, help="checkout of the candidate commit")
    c.add_argument("--policy", choices=("base", "head"), default="base",
                   help="use the candidate's own policy (only after a maintainer approved it)")
    c.add_argument("--report", type=Path, help="write the JSON report here")
    c.add_argument("--summary", type=Path, help="write a Markdown summary here")
    c.add_argument("--work-dir", type=Path)
    c.add_argument("--vendor", type=Path, help="crates.io dependencies downloaded by `proofci fetch`")
    c.add_argument("--bridge-timeout", type=int, help="seconds one TypeScript function's bridge proof may take (default 120)")
    c.add_argument("--bridge-budget", type=int, help="seconds all bridge proofs together may take (default 900)")
    c.add_argument("--fetch", action="store_true",
                   help="download crates.io dependencies first (needs network; for local use)")
    c.add_argument("--prepared", nargs="?", const="auto", default=None,
                   help="evaluate the prepared-proof bundle at the standard path (or an explicit path) as experimental advisory evidence; the full proof gate stays authoritative")
    f = sub.add_parser("fetch", help="download the candidate's crates.io dependencies (needs network)")
    f.add_argument("--base", type=Path, required=True)
    f.add_argument("--head", type=Path, required=True)
    f.add_argument("--policy", choices=("base", "head"), default="base")
    f.add_argument("--out", type=Path, required=True, help="directory to vendor the dependencies into")
    d = sub.add_parser("dev", help="rebuild the proofs quickly and show Lean's messages (for authors)")
    d.add_argument("--repo", type=Path, default=Path("."), help="checkout with proofci.yaml")
    d.add_argument("--work-dir", type=Path, default=Path("/tmp/proofci-dev"))
    d.add_argument("--vendor", type=Path, help="crates.io dependencies downloaded by `proofci fetch`")
    d.add_argument("--judge", action="store_true", help="also run the comparator on each guarantee")
    d.add_argument("--show", action="store_true", help="print the translated Lean, the code proofs talk about")
    d.add_argument("--json", action="store_true", help="print one machine-readable JSON document")
    s = sub.add_parser("scan", help="TypeScript: list which exported functions translate and why others don't")
    s.add_argument("--repo", type=Path, default=Path("."), help="checkout (proofci.yaml optional; its package is used)")
    s.add_argument("--package", type=str, default=".", help="package directory when there is no proofci.yaml")
    s.add_argument("--vendor", type=Path, help="packages installed by `proofci fetch`")
    s.add_argument("--report", type=Path, help="also write the JSON document here")
    s.add_argument("--work-dir", type=Path)
    s.add_argument("--json", action="store_true",
                   help="print the JSON document (the default; kept for symmetry with `dev`/`gaps`)")
    r = sub.add_parser("replay", help="replay one embedded TypeScript behaviour difference exactly")
    r.add_argument("--base", type=Path, required=True, help="checkout of the pinned protected base commit")
    r.add_argument("--head", type=Path, required=True, help="checkout of the pinned candidate commit")
    r.add_argument("--vendor", type=Path, help="dependencies installed by `proofci fetch`")
    r.add_argument("--payload", required=True, help="the report's copy-safe replay payload")
    r.add_argument("--report", type=Path, help="write the replay verdict JSON here")
    r.add_argument("--work-dir", type=Path)
    l = sub.add_parser("local", help="run the CI check on a repo in the toolchain image and print JSON")
    l.add_argument("--repo", type=Path, default=Path("."), help="git checkout of the candidate (uncommitted changes count)")
    l.add_argument("--base", default=None,
                   help="git ref holding the protected policy "
                        "(default: the merge-base of HEAD with the remote's default branch)")
    l.add_argument("--policy", choices=("base", "head"), default="base",
                   help="use the working tree's own policy (local iteration only; CI still reads the base)")
    l.add_argument("--image", default=os.environ.get("PROOFCI_IMAGE") or "proofci-toolchain:dev",
                   help="toolchain image (default $PROOFCI_IMAGE or proofci-toolchain:dev)")
    l.add_argument("--scan", action="store_true",
                   help="only translate: which exported functions are supported, and why others aren't")
    l.add_argument("--package", type=str, default=None,
                   help="with --scan: package directory when there is no proofci.yaml")
    l.add_argument("--json", action="store_true",
                   help="JSON report to stdout; the human summary goes to stderr")
    l.add_argument("--fetch", action="store_true", help="install dependencies first (needs network)")
    l.add_argument("--head", default=None, help="with --replay: pinned candidate git ref (default: HEAD)")
    l.add_argument("--path", default=None,
                   help="repository-relative directory holding proofci.yaml (the form pinned replay commands use)")
    l.add_argument("--replay", default=None,
                   help="replay one report payload instead of running the check; requires pinned revisions")
    l.add_argument("--prepared", action="store_true",
                   help="evaluate the standard prepared-proof bundle as experimental advisory evidence; the full proof gate stays authoritative")
    i = sub.add_parser("init", help="TypeScript: scaffold proofci.yaml, Contract.lean, Proofs.lean and the CI workflow")
    i.add_argument("--repo", type=Path, default=Path("."), help="checkout to scaffold (proofci.yaml optional; its package is used)")
    i.add_argument("--package", type=str, default=".", help="package directory when there is no proofci.yaml")
    i.add_argument("--targets", type=str,
                   help="comma-separated file::fn targets (default: the top-ranked translated, called functions)")
    i.add_argument("--limit", type=int, default=3, help="how many ranked candidates to target without --targets")
    i.add_argument("--vendor", type=Path, help="packages installed by `proofci fetch`")
    i.add_argument("--work-dir", type=Path)
    i.add_argument("--json", action="store_true",
                   help="print the JSON document to stdout; the human summary stays on stderr")
    pr = sub.add_parser("prepare", help="install the toolchain if needed and export a prepared-proof bundle")
    pr.add_argument("--repo", type=Path, default=Path("."), help="checkout with proofci.yaml")
    pr.add_argument("--image", default=None, help="toolchain image (default $PROOFCI_IMAGE or proofci-toolchain:dev)")
    pr.add_argument("--setup", choices=("auto", "pull", "build", "none"), default="auto",
                    help="install the pinned toolchain by verified pull or local build (default: auto)")
    pr.add_argument("--out", type=Path, help="bundle path inside the repository (default <lean>/prepared-proof.tar.gz)")
    pr.add_argument("--work-dir", type=Path, help="directory under which per-invocation preparation staging is created (default: user cache)")
    pr.add_argument("--vendor", type=Path, help="existing dependency cache to read (default: user cache); --fetch uses isolated staging instead of modifying it")
    pr.add_argument("--fetch", action="store_true", help="install locked dependencies first (needs network)")
    pr.add_argument("--json", action="store_true", help="print the machine-readable preparation result")
    pe = sub.add_parser("prepare-export", help=argparse.SUPPRESS)
    pe.add_argument("--repo", type=Path, required=True)
    pe.add_argument("--work-dir", type=Path, required=True)
    pe.add_argument("--out", type=Path)
    pe.add_argument("--vendor", type=Path)
    pe.add_argument("--allow-external-out", action="store_true", help=argparse.SUPPRESS)
    pe.add_argument("--digest-exclude", action="append", default=[], help=argparse.SUPPRESS)
    g = sub.add_parser("gaps", help="aggregate proofci/gaps.jsonl logs from one or more repos into a ranked table")
    g.add_argument("files", nargs="*", type=Path,
                   help="gaps.jsonl files, one per repo (default: proofci/gaps.jsonl)")
    g.add_argument("--json", action="store_true", help="print the ranked rows as JSON instead of a table")
    args = parser.parse_args(argv)

    if args.command == "prepare":
        from . import prepare_host
        try:
            return prepare_host.run(args.repo, args.image, args.setup, args.out, args.work_dir,
                                    args.vendor, args.fetch, args.json)
        except (check_mod.ConfigError, prepare_host.SetupError, manifest.ManifestError, ValueError) as error:
            action = getattr(error, "action", None)
            print(f"proofci: {error}", file=sys.stderr)
            if action:
                print(f"next: {action}", file=sys.stderr)
            return 2

    if args.command == "prepare-export":
        from . import prepared
        try:
            digest_exclude = [args.repo.resolve() / entry for entry in args.digest_exclude]
            result = prepared.prepare_export(args.repo, args.work_dir, args.out, args.vendor,
                                             allow_external_out=args.allow_external_out,
                                             digest_exclude=digest_exclude)
            print(json.dumps(result, sort_keys=True))
            return 0
        except prepared.PreparedError as error:
            result = {
                "schema": "proofci-prepare-v1", "ok": False,
                "diagnostics": [error.diagnostic(), *error.diagnostics],
                "error": error.message,
            }
            print(json.dumps(result, sort_keys=True))
            print(f"proofci: {error.message}", file=sys.stderr)
            if error.action:
                print(f"next: {error.action}", file=sys.stderr)
            return error.status
        except (check_mod.ConfigError, manifest.ManifestError, FileNotFoundError, ValueError) as error:
            result = {"schema": "proofci-prepare-v1", "ok": False,
                      "diagnostics": [prepared.diagnostic(
                          prepared.TOOLCHAIN_SETUP_FAILED, "toolchain-setup-failure", str(error),
                          action="fix the repository or toolchain setup, then run `proofci prepare --repo . --json`")],
                      "error": str(error)}
            print(json.dumps(result, sort_keys=True))
            print(f"proofci: {error}", file=sys.stderr)
            return 2

    if args.command == "gaps":
        from . import gaps
        return gaps.run(args.files, as_json=args.json)

    if args.command == "local":
        from . import local
        try:
            if args.scan and args.replay:
                raise check_mod.ConfigError("--replay cannot be combined with --scan")
            return local.run(args.repo, args.base, args.policy, args.image, args.scan, args.fetch,
                             package=args.package, replay=args.replay, head_ref=args.head, path=args.path,
                             prepared=args.prepared)
        except (check_mod.ConfigError, manifest.ManifestError, FileNotFoundError, ValueError,
                replay_mod.ReplayError) as error:
            print(f"proofci: {error}", file=sys.stderr)
            return 2

    if args.command == "replay":
        try:
            payload = replay_mod.decode(args.payload)
            with tempfile.TemporaryDirectory(prefix="proofci-replay-", dir=args.work_dir) as tmp:
                result = replay_mod.run(args.base.resolve(), args.head.resolve(),
                                        args.vendor.resolve() if args.vendor else None,
                                        Path(tmp), payload)
            document = json.dumps(result, indent=2)
            print(document)
            if args.report:
                args.report.write_text(document + "\n")
        except (check_mod.ConfigError, manifest.ManifestError, sandbox.SandboxUnavailable,
                FileNotFoundError, ValueError, replay_mod.ReplayError) as error:
            print(f"proofci: {error}", file=sys.stderr)
            return 2
        if result["status"] == "reproduced":
            return 0
        return 1 if result["status"] in ("not-reproduced", "diverges-differently") else 2

    if args.command == "scan":
        try:
            checkout = args.repo.resolve()
            try:
                active = check_mod.load_manifest(checkout)
            except (check_mod.ConfigError, manifest.ManifestError):
                active = None
            if active and active.language != "typescript":
                raise check_mod.ConfigError("scan lists supported functions of a TypeScript package; "
                                          "this repository's proofci.yaml is for Rust")
            package = active.crate if active else args.package
            with tempfile.TemporaryDirectory(prefix="proofci-scan-", dir=args.work_dir) as tmp:
                outcome = typescript.probe(
                    checkout, package, Path(tmp),
                    assumes=active.assumes if active else (), effects=active.effects if active else (),
                    vendor_dir=args.vendor.resolve() if args.vendor else None)
        except (check_mod.ConfigError, manifest.ManifestError, sandbox.SandboxUnavailable,
                check_mod.extract.Unsupported, FileNotFoundError, ValueError) as error:
            print(f"proofci: {error}", file=sys.stderr)
            return 2
        document = json.dumps({"version": 1, **outcome}, indent=2)
        print(document)
        if args.report:
            try:
                args.report.write_text(document + "\n")
            except OSError as error:
                print(f"proofci: could not write {error.filename}: {error.strerror}", file=sys.stderr)
                return 2
        return 0

    if args.command == "init":
        from . import init
        try:
            return init.run(args.repo, args.package, targets=args.targets, limit=args.limit,
                            as_json=args.json, vendor=args.vendor, work_dir=args.work_dir)
        except (check_mod.ConfigError, manifest.ManifestError, sandbox.SandboxUnavailable,
                check_mod.extract.Unsupported, FileNotFoundError, ValueError) as error:
            print(f"proofci: {error}", file=sys.stderr)
            return 2

    if args.command == "dev":
        from . import dev
        try:
            return dev.run(args.repo, args.work_dir.resolve(),
                           args.vendor.resolve() if args.vendor else None, args.judge, args.show, args.json)
        except (check_mod.ConfigError, manifest.ManifestError, sandbox.SandboxUnavailable,
                FileNotFoundError, ValueError) as error:
            print(f"proofci: {error}", file=sys.stderr)
            return 2

    if args.command == "fetch":
        try:
            check_mod.fetch(args.base.resolve(), args.head.resolve(), args.out.resolve(), args.policy)
        except (check_mod.ConfigError, manifest.ManifestError, sandbox.SandboxUnavailable,
                FileNotFoundError, ValueError) as error:
            print(f"proofci: {error}", file=sys.stderr)
            return 2
        except check_mod.extract.FetchError as error:
            print(f"proofci: {error}", file=sys.stderr)
            return 3
        except check_mod.extract.Unsupported as error:
            # Reported by `check`, which marks the guarantees unsupported.
            print(f"proofci: {error}", file=sys.stderr)
        return 0

    try:
        vendor = args.vendor.resolve() if args.vendor else None
        if args.fetch:
            vendor = Path(tempfile.mkdtemp(prefix="proofci-vendor-"))
            try:
                check_mod.fetch(args.base.resolve(), args.head.resolve(), vendor, args.policy)
            except check_mod.extract.FetchError as error:
                print(f"proofci: {error}", file=sys.stderr)
                return 2
            except check_mod.extract.Unsupported as error:
                print(f"proofci: {error}", file=sys.stderr)
        report = check_mod.check(args.base.resolve(), args.head.resolve(), args.policy, args.work_dir,
                                 vendor_dir=vendor, bridge_timeout=args.bridge_timeout,
                                 bridge_budget=args.bridge_budget, prepared=args.prepared)
    except (check_mod.ConfigError, manifest.ManifestError, sandbox.SandboxUnavailable,
            FileNotFoundError, ValueError) as error:
        print(f"proofci: {error}", file=sys.stderr)
        if args.summary:
            args.summary.write_text(f"## ProofCI\n\n**Error:** {error}\n")
        return 2
    context, _context_error = trusted_replay_context()
    data = attach_replay_commands(report.to_json())
    approved = args.policy == "head" and os.environ.get("PROOFCI_POLICY_APPROVED") == "1"
    data["policy_approved"] = approved
    render_context = {"policy": args.policy, "policy_approved": approved}
    if context is not None:
        render_context.update(context)
    text = markdown(data, render_context)
    print(text)
    try:
        if args.report:
            args.report.write_text(json.dumps(data, indent=2) + "\n")
        if args.summary:
            args.summary.write_text(text)
    except OSError as error:
        # The verdict is above; say why it could not be kept (usually a path that
        # only exists on the host, when running in Docker).
        print(f"proofci: could not write {error.filename}: {error.strerror}. "
              "Inside Docker, write to a mounted directory such as /out.", file=sys.stderr)
        return 2
    if any(o.status == check_mod.ERROR for o in report.outcomes):
        return 2
    return 0 if report.passed else 1
