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
from pathlib import Path


def __getattr__(name):
    """Load the command implementation modules only when their command runs.

    `capabilities` must answer quickly on a clean machine. Importing the proof
    pipeline eagerly costs tens of milliseconds (and pulls in the TOML/YAML
    stack) before the parser can even dispatch, so these compatibility aliases
    are lazy. Tests and callers can still patch `cli.check_mod` or
    `cli.typescript`: reading the attribute performs and caches the import.
    """
    if name == "check_mod":
        from . import check as module
    elif name == "markdown":
        from .summary import markdown as module
    elif name == "manifest":
        from . import manifest as module
    elif name == "next_actions":
        from . import next_actions as module
    elif name == "sandbox":
        from . import sandbox as module
    elif name == "typescript":
        from . import typescript as module
    elif name == "replay_mod":
        from . import replay as module
    else:
        raise AttributeError(name)
    globals()[name] = module
    return module


def _implementation(name):
    """A command module, respecting test doubles installed on this module."""
    return getattr(sys.modules[__name__], name)


def trusted_replay_context():
    """Validated runner-owned facts from the environment, or why they cannot be used."""
    replay_mod = _implementation("replay_mod")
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
    next_actions = _implementation("next_actions")
    replay_mod = _implementation("replay_mod")
    data.pop("replay_context", None)
    data.pop("replay_context_error", None)
    for item in data.get("reproductions") or []:
        item.pop("command", None)
        item.pop("command_error", None)
    context, error = trusted_replay_context()
    if error:
        data["replay_context_error"] = error
        return next_actions.attach(data)
    if context is None:
        return next_actions.attach(data)
    data["replay_context"] = context
    for item in data.get("reproductions") or []:
        token = item.get("payload")
        if not token:
            continue
        try:
            item["command"] = replay_mod.command_for(token, context)
        except replay_mod.ReplayError as error:
            item["command_error"] = f"the embedded replay payload is invalid: {error}"
    return next_actions.attach(data)


def build_parser():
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
    c.add_argument("--json", action="store_true",
                   help="print the JSON report to stdout (as --report writes it); the Markdown summary goes to stderr")
    f = sub.add_parser("fetch", help="download the candidate's crates.io dependencies (needs network)")
    f.add_argument("--base", type=Path, required=True)
    f.add_argument("--head", type=Path, required=True)
    f.add_argument("--policy", choices=("base", "head"), default="base")
    f.add_argument("--out", type=Path, required=True, help="directory to vendor the dependencies into")
    f.add_argument("--json", action="store_true", help="print one machine-readable status document")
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
    r.add_argument("--json", action="store_true",
                   help="print the replay verdict JSON (the default; kept for symmetry with `dev`/`gaps`)")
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
    i = sub.add_parser("init", help="scaffold proofci.yaml, Contract.lean, Proofs.lean and the CI workflow")
    i.add_argument("--repo", type=Path, default=Path("."), help="checkout to scaffold (proofci.yaml optional; its package is used)")
    i.add_argument("--package", type=str, default=None, help="TypeScript package directory when there is no proofci.yaml")
    i.add_argument("--crate", type=str, default=None, help="Rust library crate directory (selects Rust explicitly)")
    i.add_argument("--targets", type=str,
                   help="comma-separated targets (TypeScript file::fn; Rust crate::function, required for Rust)")
    i.add_argument("--limit", type=int, default=3, help="TypeScript: how many ranked candidates to target without --targets")
    i.add_argument("--vendor", type=Path, help="packages installed by `proofci fetch`")
    i.add_argument("--work-dir", type=Path)
    i.add_argument("--preview", action="store_true",
                   help="validate and print the planned scaffold without writing anything")
    i.add_argument("--json", action="store_true",
                   help="print the JSON document to stdout; the human summary stays on stderr")
    su = sub.add_parser("suggest", help="ranked advisory Lean guarantee candidates from translated TypeScript signatures")
    su.add_argument("--repo", type=Path, default=Path("."), help="checkout (proofci.yaml optional; its targets are used)")
    su.add_argument("--target", action="append", default=[],
                    help="TypeScript target file.ts::function; repeat or comma-separate (uses proofci.yaml targets without it)")
    su.add_argument("--vendor", type=Path, help="packages installed by `proofci fetch`")
    su.add_argument("--work-dir", type=Path)
    su.add_argument("--json", action="store_true", help="print the machine-readable advisory document")
    ex = sub.add_parser("explain", help="explain a check report or statically inspect a repo's guarantees")
    ex.add_argument("target", nargs="?", help="target, guarantee, function, or theorem to focus on")
    ex.add_argument("--repo", type=Path, default=Path("."), help="checkout with proofci.yaml (used without --report)")
    ex.add_argument("--report", type=Path, help="JSON report written by `proofci check` or printed by `proofci local`")
    ex.add_argument("--json", action="store_true", help="print the structured explanation as JSON")
    g = sub.add_parser("gaps", help="aggregate proofci/gaps.jsonl logs from one or more repos into a ranked table")
    g.add_argument("files", nargs="*", type=Path,
                   help="gaps.jsonl files, one per repo (default: proofci/gaps.jsonl)")
    g.add_argument("--json", action="store_true", help="print the ranked rows as JSON instead of a table")
    doc = sub.add_parser("doctor", help="read-only diagnostics for host, toolchain and repository readiness")
    doc.add_argument("--repo", type=Path, default=None, help="repository checkout to inspect (host-only when omitted)")
    doc.add_argument("--image", default=None,
                     help="toolchain image reference to inspect locally (default $PROOFCI_IMAGE or proofci-toolchain:dev)")
    doc.add_argument("--json", action="store_true", help="print the machine-readable diagnostic document")
    cap = sub.add_parser("capabilities", help="list machine-readable language, construct and command capabilities")
    cap.add_argument("--language", choices=("all", "typescript", "rust"), default="all")
    cap.add_argument("--category", choices=("all", "supported", "refused", "effect", "commands"), default="all")
    cap.add_argument("--query", default=None, help="case-insensitive construct, code or reason substring")
    cap.add_argument("--json", action="store_true", help="print the machine-readable capability document")
    sk = sub.add_parser("skill", help="print the agent skill (SKILL.md) that ships with this CLI, or install it")
    sk.add_argument("--reference", default=None, metavar="NAME",
                    help="print one reference document instead (e.g. commands, contracts, proving)")
    sk.add_argument("--install", type=Path, default=None, metavar="DIR",
                    help="write SKILL.md, constructs.json and reference/ into DIR/proofci (or DIR if it is named proofci)")
    sk.add_argument("--force", action="store_true", help="with --install: replace files whose content differs")
    sk.add_argument("--json", action="store_true", help="print a machine-readable document (the text, or what --install wrote)")
    m = sub.add_parser("mcp", help="serve the commands as Model Context Protocol tools over stdio (for coding agents)")
    m.add_argument("--root", action="append", type=Path, default=None, metavar="DIR",
                   help="directory tool paths must stay inside; repeatable (default: the working directory)")
    m.add_argument("--cache-dir", type=Path, default=None,
                   help="private directory for warm `dev` workspaces and scratch (default $PROOFCI_MCP_CACHE "
                        "or <tmp>/proofci-mcp-<uid>)")
    return parser


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.command == "doctor":
        from . import doctor
        return doctor.run(args.repo, image=args.image, as_json=args.json)

    if args.command == "capabilities":
        from . import capabilities
        try:
            return capabilities.run(args.language, args.category, args.query, as_json=args.json)
        except capabilities.CapabilitiesError as error:
            print(f"proofci: {error}", file=sys.stderr)
            return 2

    if args.command == "mcp":
        from . import mcp
        return mcp.serve_stdio(args.root, args.cache_dir)

    if args.command == "skill":
        from . import skill
        return skill.run(args.reference, args.install, force=args.force, as_json=args.json)

    if args.command == "gaps":
        from . import gaps
        return gaps.run(args.files, as_json=args.json)

    import tempfile

    check_mod = _implementation("check_mod")
    manifest = _implementation("manifest")
    replay_mod = _implementation("replay_mod")
    sandbox = _implementation("sandbox")
    typescript = _implementation("typescript")

    if args.command == "local":
        from . import local
        try:
            if args.scan and args.replay:
                raise check_mod.ConfigError("--replay cannot be combined with --scan")
            return local.run(args.repo, args.base, args.policy, args.image, args.scan, args.fetch,
                             package=args.package, replay=args.replay, head_ref=args.head, path=args.path)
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

    if args.command == "suggest":
        from . import suggest
        try:
            return suggest.run(args.repo, targets=args.target, as_json=args.json,
                               work_dir=args.work_dir, vendor=args.vendor)
        except (check_mod.ConfigError, manifest.ManifestError, sandbox.SandboxUnavailable,
                check_mod.extract.Unsupported, FileNotFoundError, ValueError) as error:
            print(f"proofci: {error}", file=sys.stderr)
            return 2

    if args.command == "explain":
        from . import explain
        try:
            return explain.run(args.target, repo=args.repo, report=args.report, as_json=args.json)
        except (OSError, ValueError) as error:
            print(f"proofci: {error}", file=sys.stderr)
            return 2

    if args.command == "init":
        from . import init
        try:
            return init.run(args.repo, args.package, targets=args.targets, limit=args.limit,
                            as_json=args.json, vendor=args.vendor, work_dir=args.work_dir,
                            crate=args.crate, preview=args.preview)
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
        def fetched(status, code, reason=None):
            if args.json:
                document = {"version": 1, "status": status, "out": str(args.out.resolve())}
                if reason is not None:
                    document["reason"] = reason
                print(json.dumps(document, indent=2))
            return code
        try:
            check_mod.fetch(args.base.resolve(), args.head.resolve(), args.out.resolve(), args.policy)
        except (check_mod.ConfigError, manifest.ManifestError, sandbox.SandboxUnavailable,
                FileNotFoundError, ValueError) as error:
            print(f"proofci: {error}", file=sys.stderr)
            return fetched("error", 2, str(error))
        except check_mod.extract.FetchError as error:
            print(f"proofci: {error}", file=sys.stderr)
            return fetched("download-failed", 3, str(error))
        except check_mod.extract.Unsupported as error:
            # Reported by `check`, which marks the guarantees unsupported.
            print(f"proofci: {error}", file=sys.stderr)
            return fetched("unsupported", 0, str(error))
        return fetched("fetched", 0)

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
                                 bridge_budget=args.bridge_budget)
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
    markdown_render = _implementation("markdown")
    text = markdown_render(data, render_context)
    if args.json:
        # Same document as --report; the human summary moves to stderr so
        # stdout parses as JSON, the convention of `local --json`.
        print(json.dumps(data, indent=2))
        print(text, file=sys.stderr)
    else:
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
