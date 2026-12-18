"""Bounded agent-facing next actions derived from check evidence.

The actions are additive report data. They point back at evidence already in
the report; they do not infer causality, execute anything, or manufacture a
command. A replay command appears only when the trusted runner context already
attached one to the matching reproduction entry.
"""

import re

from . import lean

MAX_ACTIONS = 8
MAX_MESSAGE = 1200
MAX_EVIDENCE = 4000
MAX_GOAL = 4000
MAX_DIFFERENCES = 3
MAX_ITEMS = 5


def _bounded(value, limit=MAX_MESSAGE):
    if value is None:
        return None
    text = str(value).replace("\x00", "")
    return text if len(text) <= limit else text[:limit - 1] + "…"


def _first_line(value, limit=MAX_MESSAGE):
    text = re.sub(r"\s+", " ", str(value or "")).strip()
    return _bounded(text, limit) or ""


def _strings(values, limit=MAX_ITEMS, each=MAX_MESSAGE):
    return [_bounded(item, each) for item in (values or []) if isinstance(item, str)][:limit]


def _guarantee_name(g):
    target, guarantee = g.get("target"), g.get("guarantee")
    if target and guarantee:
        return f"{target}/{guarantee}"
    return guarantee or target or "guarantee"


def _proof_cause(cause):
    if not isinstance(cause, dict):
        return None
    result = {key: _bounded(cause.get(key), 300) for key in ("kind", "name", "attribution", "reported_as")
              if cause.get(key) is not None}
    if cause.get("file") is not None:
        result["file"] = _bounded(cause.get("file"), 300)
    for key in ("line", "column", "round"):
        if cause.get(key) is not None:
            result[key] = cause.get(key)
    if cause.get("goal"):
        result["goal"] = _bounded(cause.get("goal"), MAX_GOAL)
    if cause.get("dependency_chain"):
        result["dependency_chain"] = _strings(cause.get("dependency_chain"), limit=MAX_ITEMS, each=300)
    if cause.get("affected_guarantees"):
        result["affected_guarantees"] = _strings(cause.get("affected_guarantees"))
    if cause.get("dependency_chains"):
        chains = []
        for chain in cause.get("dependency_chains")[:2]:
            names = chain.get("chain") if isinstance(chain, dict) else chain
            chains.append(_strings(names, limit=MAX_ITEMS, each=300))
        result["dependency_chains"] = chains
    return result or None


def _proof_action(g):
    """One action for an unproven guarantee, with only observed proof evidence."""
    cause = g.get("proof_cause") or {}
    errors = g.get("errors") or []
    first_error = errors[0] if errors and isinstance(errors[0], dict) else {}
    reason = g.get("reason") or ""
    message = cause.get("message") or first_error.get("message") or reason
    goal = cause.get("goal") or first_error.get("goal") or lean.proof_goal(reason)
    file = cause.get("file") or first_error.get("file")
    line = cause.get("line") if cause.get("line") is not None else first_error.get("line")
    column = cause.get("column") if cause.get("column") is not None else first_error.get("column")
    action = {
        "code": "proof-failed",
        "category": "proof-failure",
        "blocking": bool(g.get("required", True)),
        "message": _first_line(message or "the protected proof does not check"),
        "action": "run `proofci dev --repo . --json` and fix the reported proof goal; do not weaken the contract",
        "target": _bounded(g.get("target"), 300),
        "guarantee": _guarantee_name(g),
        "guarantee_id": _bounded(g.get("guarantee"), 300),
        "function": _bounded(g.get("function"), 300),
        "theorem": _bounded(g.get("theorem"), 300),
    }
    if file is not None:
        action["file"] = _bounded(file, 300)
    if line is not None:
        action["line"] = line
    if column is not None:
        action["column"] = column
    if file is not None:
        action["line_basis"] = lean.proof_line_basis(file)
    if goal:
        action["goal"] = _bounded(goal, MAX_GOAL)
    obligation = {}
    for key in ("statement", "statement_view"):
        if g.get(key):
            obligation[key] = _bounded(g.get(key), MAX_GOAL)
    if g.get("hypotheses"):
        obligation["hypotheses"] = _strings(g.get("hypotheses"))
    if obligation:
        action["obligation"] = obligation
    cause_public = _proof_cause(cause)
    if cause_public:
        action["proof_cause"] = cause_public
    if reason:
        action["evidence"] = _bounded(reason, MAX_EVIDENCE)
    return {key: value for key, value in action.items() if value is not None}


def _reproduction_for(function, reproductions):
    for index, item in enumerate(reproductions or []):
        if item.get("function") == function:
            return index, item
    return None, {}


def _replay_evidence(function, reproductions):
    index, item = _reproduction_for(function, reproductions)
    if index is None:
        return {"state": "unavailable"}
    invalid = item.get("error") or item.get("command_error")
    replay = {
        "state": ("command" if item.get("command") and not invalid else
                  "payload" if item.get("payload") and not invalid else "unavailable"),
        "reproduction_index": index,
    }
    # The payload already lives in reproductions[index]. Do not duplicate it
    # here; the command, when present, is the validated command generated from
    # runner-owned pins rather than report-supplied shell text.
    if replay["state"] == "command":
        replay["command"] = item["command"]
    for key in ("input", "baseOutcome", "headOutcome", "error", "command_error"):
        if item.get(key):
            replay[key] = _bounded(item.get(key), MAX_EVIDENCE)
    minimization = item.get("minimization")
    if isinstance(minimization, dict):
        replay["minimization"] = {
            key: minimization[key]
            for key in ("minimized", "shrink_steps", "failure_class", "timed_out", "budget_exhausted")
            if key in minimization
        }
    return replay


def _behavior_difference(entry, reproductions):
    count = entry.get("count") if isinstance(entry.get("count"), int) else len(entry.get("differences") or [])
    replay = _replay_evidence(entry.get("function"), reproductions)
    if replay.get("state") == "command":
        instruction = ("run the validated replay command, then restore the base behavior or leave the change "
                       "for maintainer approval through `accept_changes`")
    elif replay.get("state") == "payload":
        instruction = ("inspect the replay payload in the referenced reproduction entry, then restore the base "
                       "behavior or leave the change for maintainer approval through `accept_changes`")
    else:
        instruction = ("inspect the recorded input difference, then restore the base behavior or leave the "
                       "change for maintainer approval through `accept_changes`")
    action = {
        "code": "behavior-differs",
        "category": "behavior-change",
        "blocking": bool(entry.get("blocking", True)),
        "message": _first_line((entry.get("differences") or [f"{count} inputs differ from the base"])[0]),
        "action": instruction,
        "function": _bounded(entry.get("function"), 300),
        "count": count,
        "differences": _strings(entry.get("differences"), limit=MAX_DIFFERENCES, each=MAX_MESSAGE),
        "accepted": bool(entry.get("accepted")),
        "broad": bool(entry.get("broad")),
        "replay": replay,
    }
    if isinstance(entry.get("tested"), int) and not isinstance(entry.get("tested"), bool):
        action["tested"] = entry["tested"]
    if entry.get("for"):
        action["for"] = _bounded(entry.get("for"), 300)
    return {key: value for key, value in action.items() if value is not None}


def _behavior_uncompared(entry):
    reason = entry.get("reason") or "the behavior comparison did not finish"
    return {
        "code": "behavior-uncompared",
        "category": "behavior-uncompared",
        "blocking": bool(entry.get("blocking", True)),
        "message": _first_line(reason),
        "action": ("inspect the reported reason and make the function comparable if comparison is required; "
                   "missing comparison evidence is not a behavior difference"),
        "function": _bounded(entry.get("function"), 300),
        "accepted": bool(entry.get("accepted")),
        "broad": bool(entry.get("broad")),
        "evidence": _bounded(reason, MAX_EVIDENCE),
    }


def _model_action(disagreements):
    first = disagreements[0]
    return {
        "code": "model-disagreement",
        "category": "model-limit",
        "blocking": True,
        "message": "ProofCI's Lean view and Node disagree; the model is incomplete",
        "action": "report the model disagreement with the first disagreement as evidence; do not treat it as candidate misconduct",
        "disagreement_count": len(disagreements),
        "evidence": _bounded(first, MAX_EVIDENCE),
    }


def _unsupported_action(g):
    reason = g.get("reason") or "the construct is outside the supported model"
    hint = g.get("hint")
    instruction = ("apply the translator hint or remove the unsupported construct; do not weaken the contract"
                   if hint else
                   "remove the unsupported construct or model it explicitly in the protected policy; do not weaken the contract")
    action = {
        "code": "unsupported",
        "category": "unsupported",
        "blocking": bool(g.get("required", True)),
        "message": _first_line(reason),
        "action": instruction,
        "target": _bounded(g.get("target"), 300),
        "guarantee": _guarantee_name(g),
        "guarantee_id": _bounded(g.get("guarantee"), 300),
        "function": _bounded(g.get("function"), 300),
        "theorem": _bounded(g.get("theorem"), 300),
        "evidence": _bounded(reason, MAX_EVIDENCE),
    }
    if hint:
        action["hint"] = _bounded(hint, MAX_EVIDENCE)
    return {key: value for key, value in action.items() if value is not None}


def _infrastructure_actions(report):
    """Infrastructure evidence grouped by exact repeated reason and source."""
    grouped = {}
    for g in report.get("guarantees") or []:
        if not (g.get("infrastructure") or g.get("status") == "error"):
            continue
        reason = g.get("reason") or "tooling failed before judgment"
        key = ("guarantee", reason)
        group = grouped.setdefault(key, {"subjects": [], "blocking": False})
        subject = _guarantee_name(g)
        if subject not in group["subjects"]:
            group["subjects"].append(subject)
        group["blocking"] = group["blocking"] or bool(g.get("required", True))
    for b in report.get("behavior") or []:
        if not b.get("infrastructure"):
            continue
        reason = b.get("reason") or "the behavior comparison infrastructure failed"
        key = ("behavior", reason)
        group = grouped.setdefault(key, {"subjects": [], "blocking": False})
        subject = b.get("function") or "behavior comparison"
        if subject not in group["subjects"]:
            group["subjects"].append(subject)
        # Report.passed always blocks on behavior infrastructure failures.
        group["blocking"] = True
    actions = []
    for (source, reason), group in sorted(grouped.items(), key=lambda item: (item[0][0], item[0][1])):
        subjects = group["subjects"]
        actions.append({
            "code": "infrastructure-error",
            "category": "infrastructure",
            "blocking": group["blocking"],
            "message": _first_line(reason or "tooling failed before judgment"),
            "action": "rerun the job; if the error repeats, report it with this evidence instead of changing the proof or code",
            "source": source,
            "subjects": [_bounded(subject, 300) for subject in subjects[:MAX_ITEMS]],
            "subject_count": len(subjects),
            "evidence": _bounded(reason, MAX_EVIDENCE),
        })
    return actions


def for_report(report):
    """Return `(actions, truncated_count)` derived from a report dictionary."""
    actions = []
    disagreements = report.get("disagreements") or []
    if disagreements:
        actions.append(_model_action(disagreements))
    actions += _infrastructure_actions(report)

    reproductions = report.get("reproductions") or []
    behavior_seen = set()
    for entry in report.get("behavior") or []:
        if entry.get("infrastructure"):
            continue
        differs = entry.get("compared") and entry.get("differences") and not entry.get("accepted") and entry.get("blocking", True)
        uncompared = (not entry.get("compared") and not entry.get("skipped") and not entry.get("accepted")
                      and entry.get("blocking", True))
        key = ("differs" if differs else "uncompared", entry.get("function"))
        if not (differs or uncompared) or key in behavior_seen:
            continue
        behavior_seen.add(key)
        actions.append(_behavior_difference(entry, reproductions) if differs else _behavior_uncompared(entry))

    for g in report.get("guarantees") or []:
        if g.get("status") == "unproven":
            actions.append(_proof_action(g))

    for g in report.get("guarantees") or []:
        model_refusal = report.get("disagreements") and "disagrees with Node" in (g.get("reason") or "")
        if g.get("status") == "unsupported" and not g.get("infrastructure") and not model_refusal:
            actions.append(_unsupported_action(g))

    # Preserve diagnostic order within each group before applying either display limit.
    actions.sort(key=lambda action: not action["blocking"])
    return actions[:MAX_ACTIONS], max(0, len(actions) - MAX_ACTIONS)


def attach(report):
    """Replace a report dictionary's next-action fields with bounded evidence."""
    actions, truncated = for_report(report)
    report["next_actions"] = actions
    report["next_actions_truncated"] = truncated
    return report
