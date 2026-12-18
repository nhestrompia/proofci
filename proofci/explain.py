"""`proofci explain`: structured diagnostics for agents and humans.

Two read-only modes: explain a check report exactly as evidence stands, or
inspect an adoption's manifest/contract/proof files before any verifier run.
The bridge wording is intentionally precise: `tested` is differential evidence
from Node, never a formal bridge proof.
"""

import json
import re
import sys
from collections import Counter
from pathlib import Path

from . import check as check_mod
from . import contract, manifest as manifest_mod, quality


class ExplainError(ValueError):
    pass


def _compact(text, limit=700):
    text = re.sub(r"\s+", " ", str(text or "")).strip()
    return text if len(text) <= limit else text[:limit - 1] + "…"


def _matches(entry, needle):
    if not needle:
        return True
    needle = str(needle)
    values = {
        str(entry.get("target") or ""),
        str(entry.get("guarantee") or ""),
        str(entry.get("function") or ""),
        str(entry.get("theorem") or ""),
        f"{entry.get('target')}/{entry.get('guarantee')}",
    }
    return needle in values or any(value.endswith("." + needle) for value in values if value)


def _bridge_status(entry, report):
    status = entry.get("bridge")
    if status is None:
        function = next((f for f in (report or {}).get("functions") or []
                         if f.get("function") == entry.get("function")), {})
        status = function.get("status")
    meaning = {
        "proved": "formal bridge proof: the Lean view is proved to match JavaScript under ProofCI's model",
        "tested": "differential evidence only: Node comparisons ran, but this is not a formal bridge proof",
        "failed": "the bridge proof failed; there is no formal connection to JavaScript",
    }.get(status, "bridge status unknown or unavailable")
    required = (report or {}).get("require_bridge", False)
    function = entry.get("function")
    required_here = required is True or (isinstance(required, list) and function in required)
    return {
        "status": status or "unknown",
        "meaning": meaning,
        "formal": status == "proved",
        "differential": status == "tested",
        "require_bridge": bool(required_here),
        "node_cases": entry.get("node_cases"),
        "not_compared": entry.get("not_compared"),
    }


def _mutation_for(entry, report, quality_row):
    signals = (quality_row or {}).get("signals") or {}
    escapes = [e for e in (report or {}).get("escapes") or [] if e.get("theorem") == entry.get("theorem")]
    return {
        "tested": signals.get("mutants_tested", 0),
        "killed": signals.get("mutants_killed", 0),
        "survived": signals.get("mutants_survived", 0),
        "mutation_not_run": bool(signals.get("mutation_not_run")),
        "escapes": [{"guarantee": e.get("guarantee"), "accepts": e.get("accepts") or [],
                      "defects": e.get("defects") or []} for e in escapes],
    }


def explain_report_document(report, target=None):
    if not isinstance(report, dict) or "guarantees" not in report or not isinstance(report.get("guarantees"), list):
        raise ExplainError("malformed report JSON: expected an object with a guarantees list")
    enriched = quality.attach(report)
    rows = [g for g in enriched.get("guarantees") or [] if _matches(g, target)]
    if target and not rows:
        raise ExplainError(f"target `{target}` does not match a guarantee, function, or theorem in the report")
    functions = [f for f in enriched.get("functions") or [] if any(g.get("function") == f.get("function") for g in rows)]
    quality_rows = {(q.get("target"), q.get("guarantee"), q.get("theorem")): q
                    for q in (enriched.get("contract_quality") or {}).get("guarantees") or []}
    explained = []
    for entry in rows:
        q = entry.get("quality") or quality_rows.get((entry.get("target"), entry.get("guarantee"), entry.get("theorem"))) or {}
        proof = {
            "theorem": entry.get("theorem"),
            "claim": entry.get("claim"),
            "statement": entry.get("statement"),
            "statement_view": entry.get("statement_view"),
            "hypotheses": entry.get("hypotheses") or [],
            "errors": entry.get("errors") or [],
            "proof_cause": entry.get("proof_cause"),
        }
        evidence = {
            "reason": entry.get("reason") or "",
            "hint": entry.get("hint"),
            "warnings": entry.get("warnings") or [],
            "strength": entry.get("strength") or [],
            "scope": entry.get("scope") or "general",
            "inputs": entry.get("inputs"),
            "excluded": entry.get("excluded") or [],
        }
        explained.append({
            "target": entry.get("target"),
            "guarantee": entry.get("guarantee"),
            "function": entry.get("function"),
            "theorem": entry.get("theorem"),
            "required": bool(entry.get("required")),
            "status": entry.get("status"),
            "infrastructure": bool(entry.get("infrastructure")),
            "bridge": _bridge_status(entry, report),
            "quality": q,
            "proof": proof,
            "mutation": _mutation_for(entry, report, q),
            "assumptions": {
                "models": entry.get("assumes") or [],
                "outside_calls": entry.get("assumed") or [],
                "effects": entry.get("effects") or [],
                "arguments_stable": entry.get("arguments_stable") or [],
                "constants_stable": entry.get("constants_stable") or [],
            },
            "evidence": evidence,
        })
    status_counts = Counter(g.get("status") or "unknown" for g in rows)
    grade_counts = Counter((g.get("quality") or {}).get("grade", "unknown") for g in rows)
    action_functions = {g.get("function") for g in rows}
    action_theorems = {g.get("theorem") for g in rows}
    actions = []
    for action in enriched.get("next_actions") or []:
        if not target or action.get("function") in action_functions or action.get("theorem") in action_theorems:
            actions.append(action)
    behavior = [b for b in enriched.get("behavior") or []
                if not target or b.get("function") in action_functions]
    reproductions = [r for r in enriched.get("reproductions") or []
                     if not target or r.get("function") in action_functions]
    disagreements = [d for d in enriched.get("disagreements") or []
                     if not target or any(function and function in str(d) for function in action_functions)]
    return {
        "version": 1,
        "mode": "report",
        "target_filter": target,
        "summary": {
            "passed": bool(enriched.get("passed")),
            "language": enriched.get("language"),
            "policy_source": enriched.get("policy_source"),
            "guarantees": len(rows),
            "status_counts": dict(status_counts),
            "contract_quality_counts": dict(grade_counts),
            "bridge_summary": enriched.get("bridge_summary") or {},
            "mutant_counts": enriched.get("mutant_counts") or {},
            "example_scope": sum(g.get("scope") == "example" for g in rows),
            "vacuous": sum((g.get("quality") or {}).get("grade") == "vacuous" for g in rows),
        },
        "policy": {
            "require_bridge": enriched.get("require_bridge", False),
            "require_general": enriched.get("require_general", False),
            "require_strength": enriched.get("require_strength", False),
            "require_fractional": enriched.get("require_fractional", False),
        },
        "guarantees": explained,
        "functions": functions,
        "behavior": behavior,
        "disagreements": disagreements,
        "reproductions": reproductions,
        "notes": enriched.get("notes") or [],
        "next_actions": actions,
        "next_actions_truncated": enriched.get("next_actions_truncated", 0),
    }


def _theorem_lookup(theorems, name):
    if name in theorems:
        return name, theorems[name]
    matches = [key for key in theorems if key.rsplit(".", 1)[-1] == str(name).rsplit(".", 1)[-1]]
    if len(matches) == 1:
        return matches[0], theorems[matches[0]]
    return name, None


def explain_repo_document(repo, target=None):
    checkout = Path(repo).resolve()
    if not checkout.is_dir():
        raise ExplainError(f"repository {checkout} does not exist")
    path = checkout / manifest_mod.MANIFEST_NAME
    if not path.is_file() or path.is_symlink():
        raise ExplainError(f"{manifest_mod.MANIFEST_NAME} not found in {checkout}")
    try:
        active = check_mod.load_manifest(checkout)
    except (check_mod.ConfigError, manifest_mod.ManifestError) as error:
        raise ExplainError(str(error)) from None
    files = contract.read_repo_files(checkout, active.lean)
    contract_text = files.get("Contract.lean", "")
    proofs_text = files.get("ProofsAll.lean", "")
    theorems = contract.theorems(contract_text)
    placeholders = contract.proof_placeholders(proofs_text)
    rows = []
    matched = 0
    for manifest_target in active.targets:
        for guarantee in manifest_target.guarantees:
            base = {"target": manifest_target.id, "guarantee": guarantee.id,
                    "function": manifest_target.function, "theorem": guarantee.theorem}
            if not _matches(base, target):
                continue
            matched += 1
            qualified, item = _theorem_lookup(theorems, guarantee.theorem)
            statement = (item or {}).get("statement", "")
            q = quality.assess_guarantee(
                {"theorem": qualified, "statement": statement, "language": active.language, "status": "not-run"},
                proofs_text=proofs_text, contract_text=contract_text, language=active.language)
            leaf = str(guarantee.theorem).rsplit(".", 1)[-1]
            theorem_markers = placeholders["theorems"].get(qualified) or placeholders["theorems"].get(leaf) or []
            rows.append({
                **base,
                "required": bool(guarantee.required),
                "contract": {
                    "present": item is not None,
                    "qualified_theorem": qualified if item else guarantee.theorem,
                    "claim": (item or {}).get("claim"),
                    "statement": statement,
                    "hypotheses": (item or {}).get("hypotheses") or [],
                },
                "proof": {
                    "file": f"{active.lean}/Proofs.lean",
                    "placeholder": bool(theorem_markers or placeholders["axioms"]),
                    "placeholder_markers": theorem_markers,
                    "axioms": placeholders["axioms"],
                    "present": bool(proofs_text.strip()),
                },
                "quality": q,
            })
    if target and not matched:
        raise ExplainError(f"target `{target}` does not match a target, guarantee, function, or theorem in proofci.yaml")
    counts = Counter(row["quality"]["grade"] for row in rows)
    missing_contract = sum(not row["contract"]["present"] for row in rows)
    placeholder_proofs = sum(row["proof"]["placeholder"] for row in rows)
    commands = []
    if rows:
        commands.append(f"proofci local --repo {checkout} --json")
    if missing_contract or placeholders["present"]:
        commands.append(f"proofci suggest --repo {checkout}" + (f" --target {target}" if target else "") + " --json")
    commands.append(f"proofci dev --repo {checkout} --json")
    return {
        "version": 1,
        "mode": "repo",
        "repo": str(checkout),
        "target_filter": target,
        "language": active.language,
        "package_or_crate": active.crate,
        "policy": {
            "require_bridge": list(active.require_bridge) if isinstance(active.require_bridge, tuple) else active.require_bridge,
            "require_general": active.require_general,
            "require_strength": active.require_strength,
            "require_fractional": active.require_fractional,
            "behavior": active.behavior,
        },
        "summary": {
            "configured_targets": len(active.targets),
            "guarantees": len(rows),
            "contract_quality_counts": dict(counts),
            "missing_contract_theorems": missing_contract,
            "placeholder_proofs": placeholder_proofs,
            "contract_file": f"{active.lean}/Contract.lean",
            "proofs_file": f"{active.lean}/Proofs.lean",
        },
        "guarantees": rows,
        "next_commands": commands,
    }


def _human_report(document):
    summary = document["summary"]
    lines = ["proofci explain — verification report", ""]
    lines.append(f"result: {'passed' if summary['passed'] else 'blocked/failed'}; "
                 f"{summary['guarantees']} guarantee(s); statuses "
                 + (", ".join(f"{k}={v}" for k, v in sorted(summary["status_counts"].items())) or "none"))
    lines.append("contract quality: "
                 + (", ".join(f"{k}={v}" for k, v in sorted(summary["contract_quality_counts"].items())) or "none"))
    lines.append("")
    for g in document["guarantees"]:
        lines.append(f"{g['target']}/{g['guarantee']} — {g['status']} — quality {g['quality'].get('grade', 'unknown')}")
        lines.append(f"  function: {g['function']}; theorem: {g['theorem']}")
        bridge = g["bridge"]
        lines.append(f"  bridge: {bridge['status']} — {bridge['meaning']}"
                     + (" (required by policy)" if bridge.get("require_bridge") else ""))
        if bridge.get("node_cases") is not None:
            lines.append(f"  Node cases: {bridge['node_cases']}")
        lines.append(f"  quality evidence: {g['quality'].get('explanation', 'no explanation')}")
        mutation = g["mutation"]
        lines.append(f"  mutation: tested={mutation['tested']} killed={mutation['killed']} survived={mutation['survived']}"
                     + (" (not run)" if mutation["mutation_not_run"] else ""))
        if g["evidence"].get("scope") == "example":
            lines.append("  scope: example — fixed input only, not the general case")
        if g["evidence"].get("reason"):
            lines.append("  reason: " + _compact(g["evidence"]["reason"]))
        for item in g["evidence"].get("strength") or []:
            lines.append("  strength: " + _compact(item))
        assumptions = g["assumptions"]
        if assumptions["models"] or assumptions["outside_calls"] or assumptions["effects"]:
            lines.append("  assumptions/dependencies:")
            for value in assumptions["models"]:
                lines.append(f"    model: {value}")
            for value in assumptions["outside_calls"]:
                lines.append(f"    outside call: {_compact(value, 240)}")
            for value in assumptions["effects"]:
                lines.append(f"    effect: {_compact(value, 240)}")
        lines.append("")
    if document.get("disagreements"):
        lines += ["", "model counterexamples (the Lean view and Node differ — report as a model problem):"]
        for item in document["disagreements"][:3]:
            lines.append(f"  - {_compact(item, 300)}")
    differences = [b for b in document.get("behavior") or [] if b.get("differences")]
    if differences:
        lines += ["", "behaviour counterexamples against the base:"]
        for row in differences[:3]:
            lines.append(f"  - {row.get('function')}: {_compact((row.get('differences') or [''])[0], 240)}")
    if document.get("next_actions"):
        lines.append("next actions:")
        for action in document["next_actions"]:
            lines.append(f"  - [{action.get('code')}] {action.get('action')}")
    else:
        lines.append("next actions: none recorded in the report")
    return "\n".join(lines) + "\n"


def _human_repo(document):
    lines = [f"proofci explain — static adoption inspection of {document['repo']}", ""]
    summary = document["summary"]
    lines.append(f"configured: {summary['configured_targets']} target(s), {summary['guarantees']} guarantee(s); "
                 f"quality " + ", ".join(f"{k}={v}" for k, v in sorted(summary["contract_quality_counts"].items())))
    policy = document["policy"]
    lines.append(f"policy: require_bridge={policy['require_bridge']}, require_general={policy['require_general']}, "
                 f"require_strength={policy['require_strength']}, behavior={policy['behavior']}")
    lines.append("")
    for row in document["guarantees"]:
        lines.append(f"{row['target']}/{row['guarantee']} — quality {row['quality']['grade']}")
        lines.append(f"  function: {row['function']}; theorem: {row['theorem']}")
        if row["contract"]["present"]:
            lines.append("  contract: present" + (f" — {row['contract']['claim']}" if row["contract"].get("claim") else ""))
            lines.append("  statement: " + _compact(row["contract"]["statement"], 300))
        else:
            lines.append("  contract: MISSING — the theorem is not in Contract.lean")
        if row["proof"]["placeholder"]:
            lines.append("  proof: placeholder (`sorry`/`admit`/axiom) detected")
        elif row["proof"]["present"]:
            lines.append("  proof: no placeholder detected statically (not yet verified)")
        else:
            lines.append("  proof: missing or empty")
        lines.append("  quality evidence: " + row["quality"]["explanation"])
        lines.append("")
    lines.append("next commands:")
    for command in document.get("next_commands") or []:
        lines.append(f"  - {command}")
    return "\n".join(lines) + "\n"


def run(target=None, repo=".", report=None, as_json=False, out=None, err=None):
    out = sys.stdout if out is None else out
    err = sys.stderr if err is None else err
    try:
        if report is not None:
            path = Path(report)
            if not path.is_file():
                raise ExplainError(f"report {path} does not exist")
            try:
                data = json.loads(path.read_text())
            except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
                raise ExplainError(f"malformed report JSON in {path}: {error}") from None
            document = explain_report_document(data, target)
        else:
            document = explain_repo_document(repo, target)
    except ExplainError as error:
        print(f"proofci: {error}", file=err)
        return 2
    if as_json:
        print(json.dumps(document, indent=2), file=out)
    else:
        text = _human_report(document) if document["mode"] == "report" else _human_repo(document)
        print(text, file=out, end="")
    return 0
