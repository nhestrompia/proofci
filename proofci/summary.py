"""Markdown summary for CI job pages and pull request comments."""

import copy
import hashlib
import json
import re

from . import replay as replay_mod

ICON = {"verified": "✅", "unproven": "❌", "unsupported": "⛔", "contract-stale": "⚠️", "error": "💥"}
COMMENT_MARKER = "<!-- proofci-report-comment -->"
COMMENT_LIMIT = 60000


def comment_marker(path="."):
    if path in ("", "."):
        return COMMENT_MARKER
    digest = hashlib.sha256(path.encode()).hexdigest()[:12]
    return f"<!-- proofci-report-comment:{digest} -->"


def _translator(report):
    return ("ProofCI's TypeScript translator" if report.get("language") == "typescript"
            else "the pinned Charon/Aeneas toolchain")


BRIDGE_ICON = {"proved": "✅", "tested": "🧪", "failed": "❌"}
BRIDGE_WORDS = {"proved": "proved", "tested": "tested, not proved", "failed": "failed"}
NOT_COMPARED = "not proved; not compared with Node"


def _uncompared(f):
    """A function no Node comparison ran on: its view is neither proved nor tested."""
    return f.get("status") == "tested" and bool(f.get("not_compared"))


def _bridge_words(f):
    if _uncompared(f):
        return f"{NOT_COMPARED}: {f['not_compared']}"
    return BRIDGE_WORDS[f["status"]]


def _node_cell(f):
    if f.get("node_cases") is None:
        return ""
    return f"{f['node_cases']}" if f["node_cases"] else "0 — not compared"


def _functions(report):
    """TypeScript: how each function's Lean view relates to JavaScript."""
    functions = report.get("functions") or []
    if not functions:
        return []
    count = {s: sum(f["status"] == s for f in functions) for s in BRIDGE_WORDS}
    uncompared = sum(_uncompared(f) for f in functions)
    lines = ["", "### Does the Lean view match JavaScript?", "",
             f"{count['proved']} proved, {count['tested'] - uncompared} tested but not proved, "
             + (f"{uncompared} neither proved nor compared with Node, " if uncompared else "")
             + f"{count['failed']} failed, "
             f"of {len(functions)} function{'s' if len(functions) != 1 else ''}.", "",
             "| | Function | Status | Why | Node comparisons | Seconds |", "|---|---|---|---|---|---|"]
    for f in functions:
        why = _comment_text(f["reason"] or "")[:300]
        seconds = "" if f.get("seconds") is None else f["seconds"]
        icon = "⚠️" if _uncompared(f) else BRIDGE_ICON[f["status"]]
        lines.append(f"| {icon} | `{_table(f['function'])}` | {_table(_comment_text(_bridge_words(f)))} | {why} | "
                     f"{_node_cell(f)} | {seconds} |")
    for f in functions:
        if f.get("assumptions"):
            lines.append(f"> `{f['function']}` relies on: "
                         + "; ".join(_comment_text(a) for a in f["assumptions"]))
        for w in f.get("warnings") or []:
            lines.append(f"> ⚠️ {w}")
    if count["tested"] > uncompared:
        lines += ["", "**Tested, not proved** means the guarantee holds of the Lean view, and that the view matches what "
                  "JavaScript does has been tested on generated inputs but not proved for that function. A repository can "
                  "refuse such functions with `require_bridge` in `proofci.yaml`."]
    if uncompared:
        lines += ["", "**Not compared with Node** means neither the bridge nor the comparison with Node ran on that "
                  "function: the guarantee holds of the Lean view only, and nothing checked that the view matches "
                  "what JavaScript does. A repository can refuse such functions with `require_bridge` in "
                  "`proofci.yaml`."]
    return lines


def _downgrades(report):
    """Functions proved on the base branch that are not proved in this pull request."""
    downgrades = report.get("downgrades") or []
    stale = report.get("stale_accepts") or []
    if not downgrades:
        return (["", "Accepted under `accept_downgrades` but not a downgrade here — stale entries a "
                 "maintainer may want to remove: " + ", ".join(f"`{f}`" for f in stale)] if stale else [])
    lines = ["", "### Proved on the base branch, not proved now", "",
             "| | Function | On the base | In this pull request | Accepted | Why |",
             "|---|---|---|---|---|---|"]
    for d in downgrades:
        here = next((f for f in report.get("functions") or [] if f["function"] == d["function"]), {})
        now = (NOT_COMPARED if d["now"] == "tested" and _uncompared(here)
               else "tested, not proved" if d["now"] == "tested" else d["now"])
        why = _comment_text(d["reason"] or "")[:300]
        lines.append(f"| {'✅' if d['accepted'] else '⛔'} | `{_table(d['function'])}` | {d['was']} | {now} | "
                     f"{'yes' if d['accepted'] else 'no'} | {why} |")
    if stale:
        lines += ["", "Accepted under `accept_downgrades` but not a downgrade here — stale entries a "
                  "maintainer may want to remove: " + ", ".join(f"`{f}`" for f in stale)]
    unaccepted = [d for d in downgrades if not d["accepted"]]
    if unaccepted:
        lines += ["", "A maintainer accepts a downgrade by listing the function under `accept_downgrades` in "
                  "`proofci.yaml`; that is a policy change and is approved the same way. The pull request's "
                  "own `accept_downgrades` does not count."]
    return lines


def _behavior(report):
    """Functions whose behaviour differs from the protected base, or could not be compared."""
    entries = report.get("behavior") or []
    if not entries:
        return []
    lines = ["", "### Behaviour changes against the base", "",
             "Every target that already existed on the protected base — each pre-existing "
             "function that now calls a new target, and every export of a module the pull "
             "request affected — was run in Node, base version against the pull request's, "
             "on the same generated inputs.", "",
             "| | Function | Result | Accepted |",
             "|---|---|---|---|"]
    for b in entries:
        what = (f"{b['count']} input{'s' if b['count'] != 1 else ''} differ"
                if b.get("compared")
                else "not compared" if b.get("skipped") else "could not be compared")
        if b.get("broad"):
            what += (f" — tested on {b['tested']} generated inputs, not proved"
                     if b.get("compared") and b.get("tested")
                     else " — not proved")
        if b.get("for"):
            what += f" — calls the new `{b['for']}`"
        # A broad entry only blocks when `behavior: block` is in force.
        soft = b.get("skipped") or (b.get("broad") and not b.get("blocking", True))
        mark = "✅" if b["accepted"] else "⚠️" if soft else "⛔"
        accepted = "yes" if b["accepted"] else "—" if soft else "no"
        lines.append(f"| {mark} | `{b['function']}` | {what} | {accepted} |")
    for b in entries:
        if b.get("compared"):
            lines += ["", f"Inputs where `{b['function']}` differs"
                     + (f" (tested on {b['tested']} generated inputs, not proved):"
                        if b.get("broad") and b.get("tested") else ":")]
            if b.get("broad") and not b.get("blocking", True):
                lines.append("- reported for review; it does not block the pull request")
            lines += [f"- `{d}`" for d in b["differences"]]
            if b["count"] > len(b["differences"]):
                lines.append(f"- … and {b['count'] - len(b['differences'])} more")
        elif b.get("skipped"):
            lines += ["", f"`{b['function']}` was not compared: {b['reason']} — this does not block"]
        else:
            lines += ["", f"`{b['function']}` could not be compared: {b['reason']}"]
    if any(not b["accepted"] and not b.get("skipped") and b.get("blocking", True) for b in entries):
        lines += ["", "A maintainer marks an intended change by listing the function under `accept_changes` in "
                  "`proofci.yaml`; that is a policy change and is approved the same way. An entry marks the "
                  "one change it was added for: the pull request's own `accept_changes` does not count until "
                  "the policy change is approved, and an entry carried over from the base is stale — it is "
                  "reported but never applies."]
    return lines


def _approval(report, trusted_context=None):
    """Approval is runner attestation, never a claim carried by the untrusted report."""
    return bool(trusted_context and trusted_context.get("policy_approved"))


def _policy_source(report, trusted_context=None):
    """The policy the runner actually used; report claims are only a fallback."""
    policy = (trusted_context or {}).get("policy")
    return policy if policy in ("base", "head") else report.get("policy_source", "base")


def _reviewer_summary(report, trusted_context=None):
    """The first screen a reviewer needs: rule, verdict, evidence and blocker."""
    guarantees = report.get("guarantees") or []
    required = [g for g in guarantees if g.get("required")]
    lines = ["", "### Reviewer summary", ""]
    source = _policy_source(report, trusted_context)
    lines.append(f"- **Protected rule:** {len(required)} required guarantee{'s' if len(required) != 1 else ''} "
                 f"from the `{source}` policy.")
    first = next((g for g in required if g.get("status") != "verified"), None)
    if first:
        claim = first.get("claim") or "no plain-English claim recorded"
        lines.append(f"  - first relevant guarantee: `{first.get('target')}/{first.get('guarantee')}` — {claim}")
    elif not report.get("passed"):
        behavior_block = next((b for b in report.get("behavior") or []
                               if b.get("infrastructure")
                               or (not b.get("accepted") and not b.get("skipped") and b.get("blocking", True))), None)
        downgrade_block = next((d for d in report.get("downgrades") or [] if not d.get("accepted")), None)
        mutant_block = next((m for m in report.get("mutants") or [] if m.get("blocking")), None)
        if behavior_block:
            detail = ("the comparison could not run" if not behavior_block.get("compared")
                      else "its behaviour differs from the protected base")
            lines.append(f"  - first relevant rule: behaviour compatibility — `{behavior_block.get('function')}`: {detail}.")
        elif downgrade_block:
            lines.append(f"  - first relevant rule: no unapproved proof downgrade — `{downgrade_block.get('function')}`.")
        elif mutant_block:
            lines.append(f"  - first relevant rule: the protected base mutant `{mutant_block.get('mutant')}` must still be killed.")
        elif report.get("invalid_contract"):
            lines.append("  - first relevant rule: every approved guarantee needs a plain-English `/--` claim.")
        elif report.get("policy_changes") and source != "head":
            lines.append("  - first relevant rule: policy and contract changes need trusted maintainer approval.")
    elif required:
        first = required[0]
        claim = first.get("claim") or "no plain-English claim recorded"
        lines.append(f"  - first protected guarantee: `{first.get('target')}/{first.get('guarantee')}` — {claim}")
    if report.get("policy_changes"):
        if source != "head":
            policy_note = "are not approved until a maintainer approves them."
        elif _approval(report, trusted_context):
            policy_note = "are approved for this run by the trusted runner."
        else:
            policy_note = ("were evaluated with the pull request's own policy, but this run carries no "
                           "trusted maintainer-approval attestation.")
        lines.append("  - the pull request changes the policy or contract; those changes " + policy_note)
    if report.get("passed"):
        lines.append("- **Candidate verdict:** passed.")
        lines.append("- **Blocking reason:** none.")
    else:
        lines.append("- **Candidate verdict:** blocked.")
        verdict = _verdict(report, trusted_context)
        reason = verdict.split("—", 1)[1].strip() if "—" in verdict else verdict
        lines.append(f"- **Blocking reason:** {reason}")
    counts = {status: sum(g.get("status") == status for g in guarantees)
              for status in ("verified", "unproven", "unsupported", "contract-stale", "error")}
    counted = sum(counts.values())
    detail = ", ".join(f"{n} {k}" for k, n in counts.items() if n) or "none"
    lines.append(f"- **Guarantees:** {detail}, of {len(guarantees)}"
                 + ("." if counted == len(guarantees) else f" ({len(guarantees) - counted} without a recognized status)."))
    functions = report.get("functions") or []
    if functions:
        proved = sum(f.get("status") == "proved" for f in functions)
        tested = sum(f.get("status") == "tested" and not _uncompared(f) for f in functions)
        neither = sum(_uncompared(f) for f in functions)
        failed = sum(f.get("status") == "failed" for f in functions)
        lines.append(f"- **Proof/bridge status:** {proved} proved, {tested} tested but not proved, "
                     f"{neither} neither proved nor compared, {failed} failed.")
    behavior = report.get("behavior") or []
    totals = report.get("behavior_summary")
    if isinstance(totals, dict) and isinstance(totals.get("required"), dict):
        lines.append("- **Base comparisons:** " + _comparison_totals_text(totals))
    elif behavior:
        compared = sum(bool(b.get("compared")) for b in behavior)
        differ = sum(bool(b.get("compared")) and bool(b.get("differences")) for b in behavior)
        notcompared = sum(not b.get("compared") for b in behavior)
        inputs = sum(b.get("tested") for b in behavior
                     if b.get("compared") and isinstance(b.get("tested"), int) and not isinstance(b.get("tested"), bool))
        suffix = f" across {inputs} generated input case{'s' if inputs != 1 else ''}" if inputs else ""
        lines.append(f"- **Base comparison records:** {compared} compared, {differ} differ, "
                     f"{notcompared} not compared{suffix}.")
    assumptions = sorted({x for g in guarantees for key in ("assumes", "assumed", "hypotheses", "effects")
                          for x in (g.get(key) or []) if isinstance(x, str)}
                         | {x for f in functions for x in (f.get("assumptions") or []) if isinstance(x, str)})
    if assumptions:
        shown = ", ".join(f"`{a}`" for a in assumptions[:5])
        more = f", and {len(assumptions) - 5} more" if len(assumptions) > 5 else ""
        lines.append(f"- **Assumptions:** {shown}{more}.")
    else:
        lines.append("- **Assumptions:** none recorded.")
    if report.get("disagreements"):
        lines.append("- **Model diagnostic:** ProofCI's Lean view and Node disagree, so the model is incomplete; "
                     "do not treat this as candidate misconduct. Report it with the first disagreement in Details.")
    elif any(g.get("infrastructure") for g in guarantees):
        lines.append("- **Infrastructure diagnostic:** tooling failed before judgment; re-run the job or inspect the "
                     "infrastructure error in Details. This is not a proof failure in the candidate.")
    elif any(g.get("status") == "unproven" for g in required):
        diagnostics = report.get("proof_diagnostics") or {}
        causal = diagnostics.get("causal_failure") or diagnostics.get("first_failure") or {}
        if causal.get("role") == "helper" and causal.get("name"):
            affected = causal.get("affected_guarantees") or []
            suffix = ("; affected: " + ", ".join(f"`{_inline(item, 120)}`" for item in affected[:3])
                      + (f", and {len(affected) - 3} more" if len(affected) > 3 else "")) if affected else ""
            lines.append(f"- **Proof diagnostic:** proof helper `{_inline(causal['name'])}` failed at "
                         f"`{_location(causal)}`{suffix}. Open Details for Lean's goal state.")
        elif causal.get("role") == "guarantee-proof" and causal.get("name"):
            lines.append(f"- **Proof diagnostic:** protected proof `{_inline(causal['name'])}` failed at "
                         f"`{_location(causal)}`. Open Details for Lean's goal state.")
        elif causal.get("file"):
            lines.append(f"- **Proof diagnostic:** the proof build failed at `{_location(causal)}`; no exact declaration "
                         "attribution is available. Open Details for Lean's file, line, goal state, and any fix-it hint.")
        else:
            lines.append("- **Proof diagnostic:** a protected statement is not proved. Open Details for Lean's file, line, "
                         "goal state, and any fix-it hint.")
    return lines + [""]


def _count(value):
    return value if isinstance(value, int) and not isinstance(value, bool) and value >= 0 else 0


def _phase_status(value):
    return value if value in ("complete", "partial", "not-run", "disabled") else "unknown"


def _comparison_totals_text(totals):
    """Exact lane counts; legacy reports use the older entry-derived fallback."""
    required = totals.get("required") if isinstance(totals.get("required"), dict) else {}
    broad = totals.get("broad") if isinstance(totals.get("broad"), dict) else {}
    required_compared = _count(required.get("compared"))
    required_differ = _count(required.get("differ"))
    broad_compared = _count(broad.get("compared"))
    broad_differ = _count(broad.get("differ"))
    aggregate = totals.get("total") if isinstance(totals.get("total"), dict) else {}
    total = _count(aggregate.get("compared")) if "compared" in aggregate else required_compared + broad_compared
    total_differ = _count(aggregate.get("differ")) if "differ" in aggregate else required_differ + broad_differ
    parts = []
    required_status = _phase_status(required.get("status"))
    if required_status != "not-run" or required_compared or _count(required.get("records")):
        parts.append(
            f"required phase {required_compared} completed "
            f"({_count(required.get('same'))} same, {required_differ} differ), "
            f"{_count(required.get('not_compared'))} not compared, {required_status}")
    else:
        parts.append("required phase not run")
    broad_status = _phase_status(broad.get("status"))
    if broad_status not in ("disabled", "not-run") or broad_compared or _count(broad.get("exports")):
        exports = _count(broad.get("exports"))
        denominator = f" of {exports} enumerated exports" if exports else ""
        parts.append(
            f"broad sweep {broad_compared}{denominator} completed "
            f"({_count(broad.get('same'))} same, {broad_differ} differ), "
            f"{_count(broad.get('skipped'))} skipped, {broad_status}")
    else:
        parts.append(f"broad sweep {broad_status.replace('-', ' ')}")
    plural = "s" if total != 1 else ""
    return (f"{total} completed comparison{plural} in total, {total_differ} differ — "
            + "; ".join(parts) + ".")


def _next_actions(report):
    """A short human view of the machine-readable next actions."""
    actions = report.get("next_actions") or []
    if report.get("passed") or not isinstance(actions, list) or not actions:
        return []
    lines = ["", "### Next actions", ""]
    rendered = 0
    for item in actions[:3]:
        if not isinstance(item, dict):
            continue
        code = item.get("code")
        if code == "proof-failed":
            subject = _inline(item.get("guarantee") or "guarantee")
            location = ""
            if item.get("file"):
                location = " at `" + _location(item) + "`"
            cause = item.get("proof_cause") or {}
            if cause.get("name") and cause.get("kind") != "direct-proof-failure":
                text = (f"- Proof `{subject}`: the failure is attributed to `{_inline(cause.get('name'))}`"
                        f"{location}. Run `proofci dev --repo . --json` and fix the reported goal; "
                        "do not weaken the contract.")
            else:
                text = (f"- Proof `{subject}`: run `proofci dev --repo . --json` and fix the reported goal"
                        f"{location}; do not weaken the contract.")
        elif code == "behavior-differs":
            function = _inline(item.get("function") or "function")
            replay = item.get("replay") or {}
            if replay.get("state") == "command":
                first = "run the validated replay command below, then"
            elif replay.get("state") == "payload":
                first = "inspect the replay payload in the report artifact, then"
            else:
                first = "inspect the recorded input difference, then"
            text = (f"- Behaviour `{function}`: {first} restore the base behavior or leave the change "
                    "for maintainer approval through `accept_changes`.")
        elif code == "behavior-uncompared":
            function = _inline(item.get("function") or "function")
            text = (f"- Behaviour `{function}`: inspect the comparison reason in Details. Missing comparison "
                    "evidence is not a behavior difference. Make the function comparable if comparison is required.")
        elif code == "unsupported":
            subject = _inline(item.get("guarantee") or item.get("function") or "guarantee")
            text = (f"- Unsupported construct `{subject}`: apply the hint in Details or remove the construct; "
                    "do not weaken the contract.")
        elif code == "model-disagreement":
            text = ("- Model disagreement: report the first disagreement in Details as a ProofCI model problem; "
                    "it is not evidence of candidate misconduct.")
        elif code == "infrastructure-error":
            text = ("- Infrastructure: rerun the job. If the error repeats, report the evidence in Details; "
                    "this is not a proof failure in the candidate.")
        else:
            continue
        lines.append(text)
        rendered += 1
    remaining = len(actions) - rendered
    omitted = _count(report.get("next_actions_truncated"))
    parts = []
    if remaining:
        parts.append(f"{remaining} more bounded next action{'s are' if remaining != 1 else ' is'} in the report JSON")
    if omitted:
        parts.append(f"{omitted} further derived action{'s were' if omitted != 1 else ' was'} omitted by the report bound")
    if parts:
        lines.append("- " + " and ".join(parts) + ".")
    return lines


def _reproductions(report, trusted_context=None):
    entries = report.get("reproductions") or []
    if not entries:
        return []
    lines = ["", "### Reproduce a concrete TypeScript difference", ""]
    ready = next((e for e in entries if e.get("payload")), None)
    context = trusted_context
    command = None
    error = None
    pinned = context and all(context.get(key) for key in ("base", "head", "image"))
    if ready and pinned:
        try:
            command = replay_mod.command_for(ready["payload"], context)
        except replay_mod.ReplayError as exc:
            error = str(exc)
    elif ready:
        error = "the runner did not supply a complete trusted replay context"
    if command:
        context = replay_mod.validate_context(context)
        if context["image_provenance"] == "verified":
            image_words = "uses the same provenance-verified toolchain image"
        elif context["image_provenance"] == "override":
            image_words = ("uses the workflow-supplied toolchain image reference exactly as configured; an `image` input "
                           "bypasses ProofCI's provenance check and need not be immutable, so only run it if you trust that override")
        else:
            image_words = "uses the toolchain image recorded by the runner"
        policy_words = (" The original run used the candidate's head policy, so the command preserves that "
                        "dependency/policy choice; the replay comparison itself is still between the two pinned revisions."
                        if context["policy"] == "head" else "")
        lines += [
            "Run this once from a fresh clone of this repository, at its default branch. It checks out the "
            "pinned base and candidate revisions (fetching a missing pull-request object if needed), installs "
            f"only lockfile-pinned dependencies, {image_words}, and replays the recorded input (plus the "
            "recorded effect trace for async code) with networking disabled during the comparison:"
            + policy_words, "", "```sh", command, "```", "",
            "Exit status 0 means the exact recorded outcomes and async effect traces reproduced. The command "
            "prints JSON with both observed outcomes; it does not execute the replay payload itself — the "
            "payload is data decoded inside the sandboxed comparison harness."]
    else:
        first = entries[0]
        lines.append(error or first.get("error") or
                     "This report was produced outside a pinned CI runner, so no single copyable replay command was embedded.")
    failed = [e for e in entries if e.get("error") or e.get("command_error")]
    for item in failed[:3]:
        lines.append(f"- `{item['function']}`: {item.get('error') or item.get('command_error')}")
    if len(entries) > 1:
        lines.append(f"- {len(entries)} behaviour differences carry replay evidence; the report artifact contains each payload.")
    return lines


def _inline(value, limit=160):
    """Bounded text safe to place inside inline code in a job summary."""
    text = re.sub(r"\s+", " ", str(value or "")).strip().replace("\x00", "")
    text = text.replace("`", "'")
    return text if len(text) <= limit else text[:limit - 1] + "…"


def _location(entry):
    file = _inline(entry.get("file") or "Proofs.lean", 120)
    line = entry.get("line")
    return f"{file}:{line}" if line is not None else file


def _same_failure(left, right):
    if not left or not right:
        return False
    keys = ("name", "kind", "file", "line", "column", "round")
    return all(left.get(key) == right.get(key) for key in keys)


def _first_error_line(entry):
    message = str(entry.get("message") or "").strip()
    return message.splitlines()[0] if message else ""


def _goal_evidence(label, goal):
    return ["", label, "", "```lean", _fence_text(goal).strip()[:1600], "```"]


def _proof_maintenance(report):
    """Proof-build evidence: earliest failure plus only evidenced dependencies."""
    diagnostics = report.get("proof_diagnostics") or {}
    earliest = diagnostics.get("first_failure")
    causal = diagnostics.get("causal_failure")
    if not earliest and not causal:
        return []
    subject = earliest or causal
    files = {item.get("file") for item in (diagnostics.get("failures") or [])}
    files.update(item.get("file") for item in (earliest, causal) if item)
    files.discard(None)
    if files and files != {"Proofs.lean"}:
        basis = ("Locations refer to the submitted proof files (`Proofs.lean` and `Proofs/**`); "
                 "removals in `Proofs.lean` are blanked so later retries keep those coordinates.")
    else:
        basis = ("Locations refer to the submitted `Proofs.lean`; removals are blanked so later retries "
                 "keep those coordinates.")
    lines = ["", "### Proof maintenance", "", basis]
    role = subject.get("role")
    name = subject.get("name")
    location = _location(subject)
    if role == "helper" and name:
        lines.append(f"Earliest failing proof helper: `{_inline(name)}` at `{location}`.")
    elif role == "guarantee-proof" and name:
        lines.append(f"Earliest failing protected proof: `{_inline(name)}` at `{location}`.")
    else:
        lines.append(f"Earliest proof build failure: `{location}`; no exact declaration attribution is available.")
    affected = subject.get("affected_guarantees") or []
    if affected:
        lines.append("Affected guarantee" + ("s" if len(affected) != 1 else "") + ": "
                     + ", ".join(f"`{_inline(item, 120)}`" for item in affected[:8])
                     + (f", and {len(affected) - 8} more" if len(affected) > 8 else ""))
        if role != "guarantee-proof":
            lines.append("Attribution: exact for the listed dependency edges only — Lean reports those "
                         "unknown names; no broader causation is inferred.")
    else:
        lines.append("Lean's diagnostics do not establish that any protected guarantee depends on this failure.")
    if subject.get("goal"):
        lines += _goal_evidence("Lean goal at the earliest failure:", subject["goal"])
    elif _first_error_line(subject):
        lines += ["", "Lean error at the earliest failure:", "", "```",
                  _fence_text(_first_error_line(subject))[:1000], "```"]

    if causal and not _same_failure(subject, causal):
        lines.append("")
        causal_name = causal.get("name")
        causal_location = _location(causal)
        if causal.get("role") == "helper" and causal_name:
            lines.append(f"Blocked-guarantee evidence: proof helper `{_inline(causal_name)}` failed at "
                         f"`{causal_location}`.")
        elif causal.get("role") == "guarantee-proof" and causal_name:
            lines.append(f"Blocked-guarantee evidence: protected proof `{_inline(causal_name)}` failed at "
                         f"`{causal_location}`.")
        else:
            lines.append(f"Blocked-guarantee evidence is limited to a build failure at `{causal_location}`.")
        causal_affected = causal.get("affected_guarantees") or []
        if causal_affected:
            lines.append("Evidenced affected guarantee" + ("s" if len(causal_affected) != 1 else "") + ": "
                         + ", ".join(f"`{_inline(item, 120)}`" for item in causal_affected[:8])
                         + (f", and {len(causal_affected) - 8} more" if len(causal_affected) > 8 else ""))
            if causal.get("role") != "guarantee-proof":
                lines.append("Attribution: exact for the listed dependency edges only — Lean reports those "
                             "unknown names; no broader causation is inferred.")
        chains = causal.get("dependency_chains") or []
        if chains:
            lines.append("Dependency chains below are evidence, not inference: arrows run from the removed declaration "
                         "to the declaration whose Lean diagnostic reported its unknown name.")
            for item in chains[:4]:
                chain = " → ".join(f"`{_inline(part, 120)}`" for part in (item.get("chain") or [])[:6])
                lines.append(f"- {chain} — `{_inline(item.get('guarantee'), 120)}`")
            if len(chains) > 4:
                lines.append(f"- {len(chains) - 4} further evidenced chains omitted.")
        if causal.get("goal"):
            lines += _goal_evidence("Lean goal at the evidenced failure:", causal["goal"])
        elif _first_error_line(causal):
            lines += ["", "Lean error at the evidenced failure:", "", "```",
                      _fence_text(_first_error_line(causal))[:1000], "```"]
    if diagnostics.get("truncated_failures"):
        lines.append(f"Further proof failures omitted: {diagnostics['truncated_failures']}.")
    return lines


def _proof_cause_note(g):
    cause = g.get("proof_cause") or {}
    if not cause:
        return []
    location = _location(cause)
    if cause.get("kind") == "helper-failure":
        text = f"**Proof maintenance cause:** helper `{_inline(cause.get('name'))}` failed at `{location}`"
    elif cause.get("kind") == "direct-proof-failure":
        text = f"**Proof failure:** this protected theorem's own proof fails at `{location}`"
    else:
        text = f"**Proof build cause:** failure at `{location}`"
    if cause.get("attribution") == "exact" and cause.get("kind") != "direct-proof-failure":
        text += " — exact attribution from Lean's unknown-identifier diagnostic."
    elif cause.get("attribution") != "exact":
        text += " — file-level evidence only; exact dependency attribution is unavailable."
    lines = [text]
    chain = cause.get("dependency_chain") or []
    if len(chain) > 1:
        shown = " → ".join(f"`{_inline(part, 120)}`" for part in chain[:6])
        if len(chain) > 6:
            shown += " → …"
        lines.append("Dependency evidence: " + shown + ".")
    if cause.get("goal"):
        lines += _goal_evidence("Lean goal at the cited failure:", cause["goal"])
    return lines + [""]

def _reason(g):
    lines = ["```", _fence_text(g["reason"]).strip()[:4000], "```"]
    if g.get("hint"):
        lines += ["", "**How to fix:** " + g["hint"].strip()[:1000]]
    return lines


def _status(g):
    """How a guarantee's status reads in the report: an unjudged guarantee
    caused by a tool failure is an infrastructure failure, not unsupported
    code."""
    return "infrastructure failure" if g.get("infrastructure") else g["status"]


def _table(value):
    return str(value).replace("|", r"\|")


def _claims(report):
    """Per guarantee: the claim in plain words, what it rests on, and -- when an
    approved change reworded it -- the claim it replaces."""
    lines = ["", "### What each guarantee says", ""]
    for g in report["guarantees"]:
        claim = g.get("claim") or "*(the contract gives this theorem no `/--` doc comment)*"
        scope = (f", of the Lean view only — not compared with Node: {_comment_text(g['not_compared'])}"
                 if g.get("bridge") == "tested" and g.get("not_compared") else "")
        lines.append(f"- {ICON.get(g['status'], '')} `{g['target']}/{g['guarantee']}` — **{_status(g)}**{scope}: {claim}")
        if g.get("statement_view"):
            terms = "TypeScript" if report.get("language") == "typescript" else "Rust"
            view, prefix = g["statement_view"], "raw Lean: "
            if view.startswith(prefix):
                lines.append(f"  - the statement (Lean, shown as written): `{view[len(prefix):]}`")
            else:
                lines.append(f"  - the statement (in {terms} terms): `{view}`")
        if g.get("previous_claim") is not None and g["previous_claim"] != claim:
            lines.append(f"  - before this change it claimed: {g['previous_claim'] or '*(nothing)*'}")
        if g.get("scope") == "example":
            lines.append("  - scope: **example** — checks one fixed input only, not the general case")
        if g.get("inputs") == "integers":
            lines.append("  - inputs: **integers** — covers integer-valued inputs only; a fractional "
                         "call argument is outside this guarantee")
        if g.get("excluded"):
            lines.append("  - excludes: " + ", ".join(f"**{e}**" for e in g["excluded"])
                         + " — the hypotheses rule out these inputs, so the guarantee never covers them")
        rests = []
        if g.get("hypotheses"):
            rests.append("the hypotheses " + ", ".join(f"`{h}`" for h in g["hypotheses"]))
        for m in g.get("assumes") or []:
            rests.append(f"the trusted model of `{m}`")
        for c in g.get("assumed") or []:
            rests.append(f"the outside call `{c}`")
        if g.get("effects"):
            rests.append("the outside calls listed below")
        if g.get("bridge") == "tested" and g.get("not_compared"):
            rests.append("a Lean view neither proved to match JavaScript nor compared with Node")
        elif g.get("bridge") == "tested":
            cases = g.get("node_cases")
            rests.append("a Lean view tested against Node"
                         + (f" on {cases} agreeing case{'s' if cases != 1 else ''}" if cases else "")
                         + " but not proved to match JavaScript")
        if rests:
            lines.append("  - relies on " + "; ".join(rests))
        for w in g.get("strength") or []:
            lines.append(f"  - strength: {w}")
    return lines


def _quality(report, compact=False):
    """Compact, auditable contract-quality evidence.

    This section stays deliberately small: the JSON report carries the complete
    per-signal evidence, while the job/comment view only points at the rows that
    need review. In particular it must not crowd out proof goals in the bounded
    pull-request comment.
    """
    block = report.get("contract_quality") or {}
    rows = block.get("guarantees") or []
    if not rows:
        return []
    counts = block.get("counts") or {}
    order = ("strong", "adequate", "weak", "vacuous")
    total = ", ".join(f"{counts.get(grade, 0)} {grade}" for grade in order)
    lines = ["", "### Contract quality", "",
             f"{total}. Exact grade signals are in the JSON report."]
    if compact:
        return lines
    shown = rows[:5]
    for row in shown:
        name = f"{row.get('target')}/{row.get('guarantee')}"
        why = _comment_text(row.get("explanation") or "")[:180]
        lines.append(f"- `{_table(name)}` — **{row.get('grade')}**: {why}")
    if len(rows) > len(shown):
        lines.append(f"- … and {len(rows) - len(shown)} more in the JSON report")
    if any(row.get("grade") == "vacuous" for row in rows):
        lines.append("`vacuous` means the statement cannot constrain the implementation as written.")
    return lines


_MUTANT_RESULT = {
    "killed": "killed",
    "survived": "survived — the proofs still build",
    "equivalent": "equivalent, ignored",
    "invalid": "mutant-invalid",
    "skipped": "skipped",
    "error": "could not be checked (infrastructure)",
}


def _mutants(report):
    entries = report.get("mutants") or []
    if not entries:
        return []
    counts = report.get("mutant_counts") or {}
    lines = ["", "### Committed mutants", "",
             "Each buggy version of a target committed under `mutants/` was translated, checked "
             "in Node to differ from the code on a generated input, and the proofs were built "
             "against it: " + ", ".join(f"{n} {k}" for k, n in counts.items() if n) + ".", "",
             "| | Mutant | Changed line | Result | Origin |",
             "|---|---|---|---|---|"]
    for m in entries:
        bad = m.get("blocking")
        mark = "❌" if bad else "⚠️" if m["outcome"] in ("survived", "invalid", "skipped") else "✅"
        line = f"`{m['ts']}`: `{m['src']}`" if m.get("ts") and m.get("src") else (f"`{m['ts']}`" if m.get("ts") else "")
        result = _MUTANT_RESULT.get(m["outcome"], m["outcome"])
        if m.get("killed_by"):
            result += " by " + ", ".join(f"`{t}`" for t in m["killed_by"])
        elif m.get("reason") and m["outcome"] != "survived":
            result += ": " + " ".join(str(m["reason"]).split())[:300].replace("|", "\\|")
        origin = "protected base" if m["origin"] == "base" else "this pull request"
        lines.append(f"| {mark} | `{m['mutant']}` | {line} | {result} | {origin} |")
    if any(m.get("blocking") for m in entries):
        lines += ["", "A mutant on the protected base must still exist and still be killed; a check "
                  "that could not run blocks rather than passes."]
    return lines


def _weak(report):
    """Verified guarantees that let a planted defect through."""
    return [e["guarantee"] for e in report.get("escapes") or []]


def _verdict(report, trusted_context=None):
    if report.get("error"):
        return "**Result: blocked** — ProofCI could not produce a report; see the job summary for the error."
    required = [g for g in report["guarantees"] if g["required"]]
    weak = _weak(report)
    if report["passed"]:
        verdict = f"**Result: passed** — all {len(required)} required guarantees verified."
        if report.get("first_adoption") and _approval(report, trusted_context):
            verdict += " (First adoption approved.)"
        elif report.get("first_adoption"):
            verdict += " (First adoption evaluated with the candidate policy; maintainer approval is not attested.)"
        if weak:
            plural = len(weak) > 1
            verdict += (f" But {len(weak)} verified guarantee{'s' if plural else ''} let a planted bug "
                        f"through ({', '.join(f'`{g}`' for g in weak)}): see the strength notes — "
                        "set `require_strength` in `proofci.yaml` to block on this.")
        example = [g for g in report["guarantees"] if g.get("scope") == "example"]
        if example:
            plural = len(example) > 1
            scoped = ", ".join(f"`{g['target']}/{g['guarantee']}`" for g in example)
            verdict += (f" {len(example)} guarantee{'s' if plural else ''} "
                        f"({scoped}) check "
                        "one fixed input only: see the scope labels — set `require_general` in "
                        "`proofci.yaml` to block on this.")
        integers = [g for g in report["guarantees"] if g.get("inputs") == "integers"]
        if integers:
            plural = len(integers) > 1
            verdict += (f" {len(integers)} guarantee{'s' if plural else ''} cover integer inputs "
                        "only: see the inputs labels — set `require_fractional` in `proofci.yaml` "
                        "to block on this.")
        stale = report.get("stale_accepts") or []
        if stale:
            verdict += (" `accept_downgrades` lists " + ", ".join(f"`{f}`" for f in stale)
                        + ", not a downgrade here — a stale entry a maintainer may remove.")
        stale_changes = report.get("stale_changes") or []
        if stale_changes:
            verdict += (" `accept_changes` lists " + ", ".join(f"`{f}`" for f in stale_changes)
                        + " — carried over from the base, so it does not apply to this pull request.")
        return verdict
    reasons = []
    if report["policy_changes"] and _policy_source(report, trusted_context) != "head":
        reasons.append("this is a first adoption — the whole contract needs maintainer approval"
                       if report.get("first_adoption")
                       else "the policy change waits for maintainer approval")
    if report.get("invalid_contract"):
        reasons.append("the approved contract is missing `/--` doc comments on new guarantees")
    bad = sum(g["status"] != "verified" for g in required)
    if bad:
        reasons.append(f"{bad} of {len(required)} required guarantees not verified")
    if not required:
        reasons.append("the policy lists no required guarantees")
    if weak:
        plural = len(weak) > 1
        reasons.append(f"{len(weak)} verified guarantee{'s' if plural else ''} "
                       f"({', '.join(f'`{g}`' for g in weak)}) let a planted bug through"
                       + (" — `require_strength` is set" if report.get("require_strength") else ""))
    example = [g for g in report["guarantees"] if g.get("scope") == "example"]
    if example and report.get("require_general"):
        plural = len(example) > 1
        scoped = ", ".join(f"`{g['target']}/{g['guarantee']}`" for g in example)
        reasons.append(f"{len(example)} guarantee{'s' if plural else ''} "
                       f"({scoped}) check one fixed input only — `require_general` is set")
    proved = [d["function"] for d in report.get("downgrades") or []
              if not d["accepted"] and d["was"] == "proved"]
    unknown = [d["function"] for d in report.get("downgrades") or []
               if not d["accepted"] and d["was"] != "proved"]
    if proved:
        plural = len(proved) > 1
        reasons.append(" and ".join(f"`{f}`" for f in proved)
                       + (" were" if plural else " was")
                       + " proved on the base branch and "
                       + ("are" if plural else "is") + " not now")
    if unknown:
        plural = len(unknown) > 1
        reasons.append(" and ".join(f"`{f}`" for f in unknown)
                       + " may have been proved on the base branch — the base could not be checked — and "
                       + ("are" if plural else "is") + " not proved now")
    behaviour = [b for b in report.get("behavior") or []
                 if not b["accepted"] and b.get("blocking", True)]
    differ = [b["function"] for b in behaviour if b.get("compared")]
    if differ:
        plural = len(differ) > 1
        reasons.append((f"{len(differ)} functions behave" if plural else f"`{differ[0]}` behaves")
                       + (" differently from the base: " + " and ".join(f"`{f}`" for f in differ)
                          if plural else " differently from the base"))
    uncomparable = [b["function"] for b in behaviour
                    if not b.get("compared") and not b.get("skipped")]
    if uncomparable:
        reasons.append("the behaviour comparison could not run for "
                       + " and ".join(f"`{f}`" for f in uncomparable))
    if report.get("require_fractional"):
        integers = [g for g in report["guarantees"] if g.get("inputs") == "integers"]
        if integers:
            plural = len(integers) > 1
            reasons.append(f"{len(integers)} guarantee{'s' if plural else ''} cover integer inputs "
                           "only — `require_fractional` is set")
    held = [m["mutant"] for m in report.get("mutants") or []
            if m.get("blocking") and m["outcome"] not in ("error", "skipped")]
    if held:
        reasons.append("the protected base's committed mutant" + ("s " if len(held) > 1 else " ")
                       + " and ".join(f"`{k}`" for k in held)
                       + (" are" if len(held) > 1 else " is") + " no longer killed")
    untried = [m["mutant"] for m in report.get("mutants") or []
               if m.get("blocking") and m["outcome"] == "skipped"]
    if untried:
        reasons.append("the mutation budget ran out before the protected base's committed mutant"
                       + ("s " if len(untried) > 1 else " ") + " and ".join(f"`{k}`" for k in untried)
                       + (" were" if len(untried) > 1 else " was")
                       + " tried — raise `PROOFCI_MUTATION_BUDGET`")
    crashed = [m["mutant"] for m in report.get("mutants") or [] if m["outcome"] == "error"]
    if crashed:
        reasons.append("the committed mutant check could not run for "
                       + " and ".join(f"`{k}`" for k in crashed))
    verdict = "**Result: blocked** — " + "; ".join(reasons) + "."
    stale = report.get("stale_accepts") or []
    if stale:
        verdict += (" `accept_downgrades` lists " + ", ".join(f"`{f}`" for f in stale)
                    + ", not a downgrade here — a stale entry a maintainer may remove.")
    stale_changes = report.get("stale_changes") or []
    if stale_changes:
        verdict += (" `accept_changes` lists " + ", ".join(f"`{f}`" for f in stale_changes)
                    + " — carried over from the base, so it does not apply to this pull request.")
    return verdict


def _enum_text(value):
    """Render one machine enum as words after comment sanitization."""
    return _comment_text(value).replace("\\_", " ")


def _delta_value(value):
    """Render a policy value in JSON spelling, with untrusted text made inert."""
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, (list, dict)) or value is None:
        return _comment_text(json.dumps(value, sort_keys=True, separators=(",", ":")))
    return _comment_text(value)


def _delta_row(item):
    gid = f"`{_table(item.get('target') or '')}/{_table(item.get('guarantee') or '')}`"
    theorem = f"`{_table(item.get('theorem') or '')}`"
    claim = _comment_text(item.get("claim") or "")[:180] or "—"
    status = _comment_text(item.get("status") or "not checked")
    return gid, theorem, claim, status


def _assurance_delta(report):
    """The compact base-vs-PR assurance posture, using only structured report data."""
    delta = report.get("assurance_delta") or {}
    if not delta:
        return []
    # PR-comment sanitization escapes underscores in every ordinary string;
    # this field is an enum, not prose, so recognise its escaped form too.
    status = str(delta.get("status") or "baseline_unavailable").replace("\\_", "_")
    heading = {
        "compared": "Compared with the protected base.",
        "initial_adoption": "Initial adoption: the base has no ProofCI baseline, so every guarantee is new.",
        "not_compared": "The pull request has no valid proofci.yaml, so the guarantee delta was not compared.",
        "baseline_unavailable": "No base baseline was available; the guarantee delta was not compared.",
    }.get(status, "No base baseline was available; the guarantee delta was not compared.")
    lines = ["", "### Assurance delta", "", heading, ""]
    if status in ("baseline_unavailable", "not_compared"):
        # The rest of the report already carries the current run's verification,
        # bridge and mutation facts. Without a base there is no delta to compare,
        # so keep the PR comment compact instead of repeating them as zero rows.
        message = ("The pull request has no valid proofci.yaml; guarantee delta not compared."
                   if status == "not_compared" else "No base baseline available; delta not compared.")
        return ["", "### Assurance delta", "", message, ""]
    guarantees = delta.get("guarantees") or {}
    added, removed, modified = guarantees.get("added") or [], guarantees.get("removed") or [], guarantees.get("modified") or []
    lines.append(f"- **Guarantees:** {len(added)} added, {len(removed)} removed, "
                 f"{len(modified)} modified, {guarantees.get('unchanged', 0)} unchanged.")
    verification = delta.get("verification") or {}
    if verification:
        lines.append("- **Verification:** " + ", ".join(f"{name.replace('_', '-')} {count}"
                                                        for name, count in verification.items()) + ".")
    bridges = delta.get("bridges") or {}
    lines.append(f"- **Bridge:** {bridges.get('proved', 0)} proved, {bridges.get('tested', 0)} tested, "
                 f"{bridges.get('failed', 0)} failed, {bridges.get('not_compared', 0)} not compared.")
    policy = delta.get("policy") or {}
    lines.append(f"- **Policy posture:** {_enum_text(policy.get('posture') or 'not compared')}.")
    mutation = delta.get("mutation") or {}
    lines.append(f"- **Mutation strength:** {mutation.get('killed', 0)} killed, "
                 f"{mutation.get('survived', 0)} survived, {mutation.get('escaped', 0)} escaped, "
                 f"{mutation.get('not_run', 0)} not run.")

    def table(title, rows, extra_column=None):
        if not rows:
            return []
        out = ["", f"#### {title}", "", "| Guarantee | Theorem | Status | Claim |",
               "|---|---|---|---|"]
        for item in rows[:10]:
            gid, theorem, claim, state = _delta_row(item)
            if extra_column:
                state = _enum_text(item.get(extra_column) or state)
            out.append(f"| {gid} | {theorem} | {state} | {claim} |")
        if len(rows) > 10:
            out.append(f"| … | … | … | {len(rows) - 10} more not shown in this summary |")
        return out

    lines += table("Added guarantees", added)
    lines += table("Removed guarantees — review carefully", removed)
    lines += table("Modified guarantees", modified, "change")

    downgrades = bridges.get("downgrades") or []
    if downgrades:
        lines += ["", "#### Bridge downgrades", "", "| Function | Base | Pull request | Accepted |",
                  "|---|---|---|---|"]
        for item in downgrades[:10]:
            lines.append(f"| `{_table(item.get('function') or '')}` | {_comment_text(item.get('was') or '')} | "
                         f"{_comment_text(item.get('now') or '')} | {'yes' if item.get('accepted') else 'no'} |")
        if len(downgrades) > 10:
            lines.append(f"| … | … | … | {len(downgrades) - 10} more not shown |")
    details = policy.get("details") or []
    if details:
        lines += ["", "#### Policy changes relevant to assurance", "", "| Setting | Base | Pull request | Direction |",
                  "|---|---|---|---|"]
        for item in details[:12]:
            base = _delta_value(item.get("base"))
            head = _delta_value(item.get("head"))
            lines.append(f"| `{_table(item.get('field') or '')}` | {base} | {head} | "
                         f"{_enum_text(item.get('direction') or 'changed')} |")
        if len(details) > 12:
            lines.append(f"| … | … | … | {len(details) - 12} more not shown |")
    return lines + [""]

def markdown(report, trusted_context=None, compact_quality=False):
    lines = ["## ProofCI", "", _verdict(report, trusted_context), ""]
    lines += _reviewer_summary(report, trusted_context)
    lines += _next_actions(report)
    lines += _assurance_delta(report)
    lines += _reproductions(report, trusted_context)
    if report.get("first_adoption"):
        approved = _approval(report, trusted_context)
        lines.append("### First adoption " + ("(approved)" if approved else "(needs maintainer approval)"))
        lines.append("")
        lines.append("The base branch has no `proofci.yaml`: this pull request introduces ProofCI. Every "
                     "target and guarantee was checked as new — the contract needs a /-- doc comment on "
                     "each and all of them were tested against planted defects. Approving this pull "
                     "request accepts the whole contract, after which re-running the job uses it.")
        lines.append("")
    if report["policy_changes"]:
        approved = _approval(report, trusted_context)
        lines.append("### Policy changes " + ("(approved)" if approved else "(need maintainer approval)"))
        lines.append("")
        lines += [f"- {change}" for change in report["policy_changes"]]
        lines.append("")
        if not approved and not report.get("first_adoption"):
            lines.append("Guarantees below were checked against the protected policy of the base branch.")
            lines.append("")
    lines += ["| | Guarantee | Claim | Function | Theorem | Required | Status |",
              "|---|---|---|---|---|---|---|"]
    for g in report["guarantees"]:
        claim = (g.get("claim") or "*(no plain-English claim)*").replace("|", "\\|").replace("\n", " ")[:500]
        lines.append(
            f"| {ICON.get(g['status'], '')} | `{_table(g['target'])}/{_table(g['guarantee'])}` | {claim} | "
            f"`{_table(g['function'])}` | `{_table(g['theorem'])}` | "
            f"{'yes' if g['required'] else 'no'} | {_status(g)} |")
    lines += _claims(report)
    lines += _quality(report, compact=compact_quality)
    lines += _proof_maintenance(report)
    lines += _functions(report)
    lines += _downgrades(report)
    lines += _behavior(report)
    lines += _mutants(report)
    details = [g for g in report["guarantees"] if g["reason"]]
    reasons = {(g["reason"], g.get("hint")) for g in details}
    if (details and len(reasons) == 1 and len(details) == len(report["guarantees"])
            and not any(g.get("proof_cause") for g in details)):
        lines += ["", "### Details", "", "All guarantees: " + details[0]["status"], ""] + _reason(details[0])
    elif details:
        lines += ["", "### Details", ""]
        for g in details:
            lines.append(f"<details><summary><code>{g['target']}/{g['guarantee']}</code>: {_status(g)}</summary>")
            if g.get("statement"):
                lines += ["", "The protected statement:", "", "```lean", g["statement"], "```"]
            lines += [""] + _proof_cause_note(g) + _reason(g) + ["", "</details>"]
    assumed = sorted({m for g in report["guarantees"] if g["status"] == "verified" for m in g.get("assumes", [])})
    if assumed:
        lines += ["", "### Trusted models", "",
                  "Some verified guarantees rely on ProofCI's models of these library functions "
                  "(checked against `rustc`, see SECURITY.md):", ""]
        lines += [f"- `{m}`" for m in assumed]
    outside = sorted({c for g in report["guarantees"] if g["status"] == "verified" for c in g.get("assumed", [])})
    if outside:
        lines += ["", "### Assumed outside calls", "",
                  "These proofs hold only if each function below has this type and gives the same "
                  "result for the same arguments. ProofCI didn't check that code:", ""]
        lines += [f"- `{c}`" for c in outside]
    awaited = [g for g in report["guarantees"] if g["status"] == "verified" and g.get("effects") is not None]
    if awaited:
        lines += ["", "### Outside effects", "",
                  "These guarantees are about `async` code. Each holds for every answer the listed outside "
                  "calls could give, and for every history of them, and no answer is assumed unless the "
                  "contract states it as a hypothesis. ProofCI didn't check the code behind these calls:", ""]
        for g in awaited:
            lines.append(f"- `{g['target']}/{g['guarantee']}`: "
                         + (", ".join(f"`{e}`" for e in g["effects"]) if g["effects"] else "no outside calls"))
            narrowed = [e for e in g["effects"] if ", assumed to answer " in e]
            if narrowed:
                lines.append("  - the published types of these calls say `any`; the policy narrows them, and the proof "
                             "**assumes** each answers with the narrowed type: "
                             + ", ".join(f"`{e.split(': ', 1)[0]}` ({e.split(', assumed to answer ', 1)[1]})" for e in narrowed))
            lines.append("  - " + (
                "relied on arguments not being changed by other code while a call is pending, "
                "through: " + ", ".join(f"`{a}`" for a in g["arguments_stable"])
                if g["arguments_stable"] else
                "did not rely on arguments staying unchanged while a call is pending"))
            if g.get("constants_stable"):
                lines.append("  - read these exported module-level tables after an `await`; nothing in the program changes "
                             "them, and the proof assumes no code outside it does: "
                             + ", ".join(f"`{c}`" for c in g["constants_stable"]))
    warned = [g for g in report["guarantees"] if g.get("warnings")]
    if warned:
        lines += ["", "### Contract warnings", "",
                  "These statements may not constrain the code as intended. Review the contract:", ""]
        for g in warned:
            lines += [f"- `{g['target']}/{g['guarantee']}`: {w}" for w in g["warnings"]]
    if report.get("notes"):
        lines += ["", "### Notes", ""]
        lines += [f"- {note}" for note in report["notes"]]
    lines += ["", "Verified means the Lean kernel (and nanoda) accepted a proof of the exact protected "
              f"statement about the code as translated by {_translator(report)}. "
              "It covers only the listed guarantees."]
    if report.get("functions"):
        lines += ["", "For TypeScript, the table above says how far that translation is trusted: *proved* functions "
                  "have a checked theorem that the Lean view means what the code means under ProofCI's model of "
                  "JavaScript; *tested, not proved* ones are only compared with Node, on the number of cases shown; "
                  "*not compared with Node* ones are neither."]
    timings = report.get("timings_seconds") or {}
    if timings:
        lines += ["", "Timings: " + ", ".join(f"{k} {v}s" for k, v in timings.items())]
    return "\n".join(lines) + "\n"


def _comment_text(value):
    """Make report-controlled text inert while retaining the report layout."""
    value = str(value).replace("\r", "").replace("\x00", "")
    value = value.replace("proofci-report-comment", "proofci-report-text")
    value = re.sub(r"\s+", " ", value)
    value = re.sub(r"@", "@\u200b", value)
    value = value.replace("<", "&lt;").replace(">", "&gt;")
    value = value.replace("`", "\\`").replace("*", "\\*").replace("_", "\\_")
    value = value.replace("#", "\\#").replace(":", "\\:")
    value = value.replace("[", "\\[").replace("]", "\\]").replace("|", "\\|")
    return value


def _code_text(value):
    value = str(value).replace("\x00", "")
    value = value.replace("proofci-report-comment", "proofci-report-text")
    value = re.sub(r"\s+", " ", value)
    return value.replace("`", "'")


def _fence_text(value):
    value = str(value).replace("\r", "").replace("\x00", "")
    value = value.replace("proofci-report-comment", "proofci-report-text")
    return re.sub(r"`{3,}", lambda match: "'" * len(match.group()), value)


_CODE_KEYS = {
    "assumes", "assumed", "effects", "function", "guarantee", "hypotheses",
    "statement", "statement_view", "target", "theorem",
}
_FENCE_KEYS = {"reason", "goal"}
# Machine fields are never rendered verbatim. They must survive comment
# sanitization byte-for-byte so the renderer can validate them and derive the
# shell command itself.
_MACHINE_KEYS = {"payload", "base", "head", "image", "path", "policy", "image_provenance"}


def _sanitize_mutant(entry):
    # Mutant entries render in a table: every string stays on one line and inert.
    return {name: ([_code_text(v) for v in item] if isinstance(item, list)
                   else _code_text(item).replace("|", "\\|") if isinstance(item, str) else item)
            for name, item in entry.items()}


def _sanitize(value, key=None):
    if isinstance(value, dict):
        return {name: ([_sanitize_mutant(m) for m in item] if name == "mutants" and isinstance(item, list)
                       else _sanitize(item, name)) for name, item in value.items()}
    if isinstance(value, list):
        return [_sanitize(item, key) for item in value]
    if isinstance(value, str):
        if key in _MACHINE_KEYS:
            return value
        if key in _FENCE_KEYS:
            return _fence_text(value)
        return _code_text(value) if key in _CODE_KEYS else _comment_text(value)
    return value


def comment(report, summary_url, marker=COMMENT_MARKER, trusted_context=None):
    """Render a bounded, non-mentioning comment from an untrusted report.

    `trusted_context` is runner-supplied data (pins, path, policy and approval
    attestation). Even without it, replay commands are rebuilt from validated
    structured fields; a report-supplied command string is never echoed.
    """
    safe = _sanitize(copy.deepcopy(report))
    text = markdown(safe, trusted_context, compact_quality=True)
    _, _, text = text.partition("\n\n")
    first, _, rest = text.partition("\n")
    text = (first + f" {marker}\n\n"
            f"[Full ProofCI details are in the job summary.]({summary_url})\n" + rest)
    if len(text) <= COMMENT_LIMIT:
        return text
    suffix = "\n\n_Report truncated; see the job summary for full details._\n"
    return text[:COMMENT_LIMIT - len(suffix)].rsplit("\n", 1)[0] + suffix
