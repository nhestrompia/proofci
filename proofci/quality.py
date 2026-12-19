"""Transparent contract-quality assessment.

The grade is deliberately evidence-based rather than a score: every result
carries the exact signals that produced it. `strong` does not mean "probably
good"; it means the statement is general and non-vacuous, the bridge is formal,
and at least one behavioural mutant was rejected. `weak` often means missing
evidence rather than a bad contract — the signals say which one it is.
"""

import copy
import re
from collections import Counter

from . import claims, contract

GRADES = ("strong", "adequate", "weak", "vacuous")

_FALSE_STATEMENT = re.compile(r"(?:^|\btheorem\s+[^\s(:{\[]+[^:]*):\s*False\b")
_FALSE_OR_CONTRADICTION = re.compile(r"(?:\bFalse\b|(?:^|[^\w])(?:0\s*=\s*1|1\s*=\s*0)(?:[^\w]|$))\s*→")
_HYP_FALSE = re.compile(r"\(\s*[^():]+\s*:\s*(?:False|0\s*=\s*1|1\s*=\s*0)\s*\)")


def _space(text):
    return re.sub(r"\s+", " ", str(text or "")).strip()


def _conclusion(statement):
    """The proposition after the theorem's outer type ascription, best effort."""
    text = _space(statement)
    if not text:
        return ""
    # claims.theorems keeps `theorem name (binders) : proposition`. Scan for the
    # top-level colon rather than splitting inside binder types.
    depth = 0
    for i, char in enumerate(text):
        if char in "([{⟨⦃":
            depth += 1
        elif char in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif char == ":" and depth == 0:
            return text[i + 1:].strip()
    return text


def _strip_theorem(statement):
    text = _space(statement)
    return re.sub(r"^theorem\s+[^\s(:{\[]+\s*", "", text, count=1)


def _split_top_level(text, operators):
    parts = []
    depth = 0
    start = 0
    i = 0
    while i < len(text):
        char = text[i]
        if char in "([{⟨⦃":
            depth += 1
        elif char in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            matched = next((op for op in operators if text.startswith(op, i)), None)
            if matched:
                parts.append(text[start:i].strip())
                i += len(matched)
                start = i
                continue
        i += 1
    parts.append(text[start:].strip())
    return [part for part in parts if part]


def _is_reflexive_clause(clause):
    clean = _space(clause)
    while clean.startswith("(") and clean.endswith(")"):
        depth = 0
        wrapped = True
        for i, char in enumerate(clean):
            if char in "([{⟨⦃":
                depth += 1
            elif char in ")]}⟩⦄":
                depth -= 1
                if depth == 0 and i < len(clean) - 1:
                    wrapped = False
                    break
        if not wrapped:
            break
        clean = clean[1:-1].strip()
    # Strip leading quantifiers (`∀ x, ...` / `∃ x, ...`) on the clause.
    clean = re.sub(r"^(?:∀|forall|∃|exists)\s+[^,]+,\s*", "", clean)
    depth = 0
    for i, char in enumerate(clean):
        if char in "([{⟨⦃":
            depth += 1
        elif char in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif char == "=" and depth == 0:
            prev = clean[i - 1] if i > 0 else ""
            nxt = clean[i + 1] if i + 1 < len(clean) else ""
            if prev in ":!<>=" or nxt in ">=":
                continue
            left, right = clean[:i].strip(), clean[i + 1:].strip()
            if left and left == right:
                return True
    return False


def _same_expression_equality(text):
    """Syntactic whole-expression `expr = expr` in the proposition or WP postcondition."""
    clean = _space(text)
    targets = [clean]
    for match in re.finditer(r"⦃[^⦄]*?=>\s*(.*?)⦄", clean):
        targets.append(match.group(1).strip())
    for target in targets:
        for clause in _split_top_level(target, (" ∧ ", " ∨ ", " → ", " ↔ ")):
            if _is_reflexive_clause(clause):
                return True
    return False


def _reflexive_implication(text):
    clean = _space(text).strip("() ")
    if "→" not in clean:
        return False
    parts = [p.strip("() ") for p in clean.split("→")]
    return len(parts) >= 2 and any(parts[i] and parts[i] == parts[i + 1] for i in range(len(parts) - 1))


def statement_signals(statement):
    """Vacuity/triviality signals visible in one Lean theorem statement."""
    text = _space(statement)
    bare = _strip_theorem(statement)
    conclusion = _conclusion(statement)
    whole = conclusion or bare
    hypotheses = []
    try:
        # `claims` expects the theorem prefix; report rows already include it,
        # while static contract rows produced by the parser do too.
        parsed = claims.theorems(text if text.startswith("theorem") else "theorem probe " + text)
        hypotheses = next(iter(parsed.values()), {}).get("hypotheses", [])
    except Exception:
        hypotheses = []
    signals = {
        "false_placeholder": bool(re.fullmatch(r"False", whole)),
        "trivial_true": bool(re.fullmatch(r"True", whole)),
        "reflexive_equality": _same_expression_equality(whole),
        "reflexive_implication": _reflexive_implication(whole),
        "vacuous_implication": bool(_FALSE_OR_CONTRADICTION.search(text)),
        "vacuous_hypothesis": bool(_HYP_FALSE.search(text) or any(
            re.search(r"\bFalse\b|(?:^|[^\w])(?:0\s*=\s*1|1\s*=\s*0)(?:[^\w]|$)", h)
            for h in hypotheses)),
        "postcondition_true_literal": bool("⦃" in whole and re.search(r"=>\s*True\s*⦄", whole)),
    }
    signals["trivial_or_vacuous"] = any(
        signals[key] for key in (
            "false_placeholder", "trivial_true", "reflexive_equality",
            "reflexive_implication", "vacuous_implication", "vacuous_hypothesis",
            "postcondition_true_literal"))
    return signals


def _int_value(value):
    return value if isinstance(value, int) and not isinstance(value, bool) else None


def _mutation_evidence(entry, report):
    """Merge structured per-guarantee fields with report-level mutation evidence."""
    function = entry.get("function")
    theorem = entry.get("theorem")
    tested = _int_value(entry.get("mutants_tested"))
    killed = _int_value(entry.get("mutants_killed"))
    survived = _int_value(entry.get("mutants_survived"))
    if tested or killed or survived:
        return {
            "tested": tested or 0, "killed": killed or 0, "survived": survived or 0,
            "structured": True,
        }

    committed_tested = committed_killed = committed_survived = 0
    for mutant in (report or {}).get("mutants") or []:
        if mutant.get("function") != function:
            continue
        outcome = mutant.get("outcome")
        if outcome not in ("killed", "survived"):
            continue
        committed_tested += 1
        if outcome == "survived":
            committed_survived += 1
        else:
            killers = mutant.get("killed_by")
            # A committed mutant is attributed when possible; without attribution
            # it is function-level evidence, so count it rather than discard it.
            # When another theorem is the recorded killer, the mutant survived
            # this guarantee even though the function-level proof set rejected it.
            if not theorem or not isinstance(killers, list) or theorem in killers or not killers:
                committed_killed += 1
            else:
                committed_survived += 1

    escape = next((e for e in (report or {}).get("escapes") or [] if e.get("theorem") == theorem), None)
    # Committed mutants are already counted from report.mutants; escape rows repeat
    # them with a mutant key. Only keyless defects are the seeded mutation sweep.
    planted_survived = (sum(1 for defect in escape.get("defects") or [] if not defect.get("mutant"))
                        if escape else 0)
    strength = "\n".join(entry.get("strength") or [])
    planted_zero = "planted 0 defects" in strength
    exercised = "mutation check" in strength or bool(escape)

    total_tested = committed_tested + planted_survived
    return {
        "tested": total_tested,
        "killed": committed_killed,
        "survived": committed_survived + planted_survived,
        "structured": False,
        "committed_tested": committed_tested,
        "planted_zero": planted_zero,
        "planted_evidence": exercised,
    }


def _has_differential(entry):
    cases = _int_value(entry.get("node_cases")) or 0
    return entry.get("bridge") == "tested" or cases > 0


def _proof_placeholder(theorem, proofs_text):
    if not proofs_text:
        return False, []
    found = contract.proof_placeholders(proofs_text)
    names = []
    if theorem in found["theorems"]:
        names += found["theorems"][theorem]
    # Unqualified contract names are often restated under a namespace or inside
    # a section; match the leaf when there is exactly one plausible declaration.
    leaf = str(theorem or "").rsplit(".", 1)[-1]
    for name, markers in found["theorems"].items():
        if name != theorem and name.rsplit(".", 1)[-1] == leaf:
            names += markers
    if found["axioms"]:
        names += [f"axiom {name}" for name in found["axioms"]]
    return bool(names), sorted(set(names))


def assess_guarantee(entry, report=None, proofs_text=None, contract_text=None, language=None):
    """Assess one guarantee row or static manifest/contract entry.

    `entry` may be a report guarantee (`statement`, `scope`, `bridge`,
    mutation fields) or a smaller static mapping with `theorem` and `statement`.
    The result is JSON-serializable and every grade-defining fact is present in
    `signals`.
    """
    entry = dict(entry or {})
    theorem = entry.get("theorem")
    statement = entry.get("statement")
    if not statement and contract_text and theorem:
        statement = contract.theorems(contract_text).get(theorem, {}).get("statement", "")
    syntax = statement_signals(statement)
    mutation = _mutation_evidence(entry, report or {})
    language = language or (report or {}).get("language") or entry.get("language")
    bridge = entry.get("bridge")
    formal_bridge = bridge == "proved" or language == "rust"
    differential = _has_differential(entry)
    status = entry.get("status")
    verification_blocking = status in ("unproven", "unsupported", "contract-stale", "error")
    placeholder, placeholder_markers = _proof_placeholder(theorem, proofs_text or "")
    reported_vacuous = bool(entry.get("vacuous")) or any(
        "vacuous" in str(item).lower() and ("unsatisfiable" in str(item).lower() or "never hold" in str(item).lower())
        for item in [entry.get("reason"), *(entry.get("strength") or [])])

    scope_example = entry.get("scope") == "example"
    universal = not scope_example
    mutation_not_run = mutation["tested"] == 0 and not mutation.get("planted_evidence")
    zero_killed = mutation["tested"] > 0 and mutation["killed"] == 0

    signals = dict(syntax)
    signals.update({
        "reported_vacuous": reported_vacuous,
        "scope": entry.get("scope") or "general",
        "example_scope": scope_example,
        "universally_quantified": universal,
        "bridge": bridge or ("formal-extraction" if language == "rust" else "unknown"),
        "formal_bridge": bool(formal_bridge),
        "differential_evidence": bool(differential),
        "mutants_tested": mutation["tested"],
        "mutants_killed": mutation["killed"],
        "mutants_survived": mutation["survived"],
        "mutation_not_run": bool(mutation_not_run),
        "zero_mutants_killed": bool(zero_killed),
        "proof_placeholder": bool(placeholder),
        "verification_status": status or "not-run",
        "verification_blocking": bool(verification_blocking),
        "non_trivial_statement": not syntax["trivial_or_vacuous"] and bool(statement),
    })
    if placeholder_markers:
        signals["proof_placeholder_markers"] = placeholder_markers
    if mutation.get("committed_tested"):
        signals["committed_mutants_tested"] = mutation["committed_tested"]
    if mutation.get("planted_zero"):
        signals["planted_zero_defects"] = True

    reasons = []
    vacuous = signals["trivial_or_vacuous"] or reported_vacuous
    if vacuous:
        grade = "vacuous"
        if signals["false_placeholder"]:
            reasons.append("the statement is the `False` onboarding placeholder")
        if signals["trivial_true"]:
            reasons.append("the proposition is literally `True`")
        if signals["reflexive_equality"]:
            reasons.append("the proposition contains a reflexive `x = x` shape")
        if signals["postcondition_true_literal"]:
            reasons.append("the postcondition is literally `True`")
        if signals["reflexive_implication"]:
            reasons.append("the proposition has a reflexive `P → P` shape")
        if signals["vacuous_implication"] or signals["vacuous_hypothesis"]:
            reasons.append("a hypothesis or implication is impossible to satisfy")
        if reported_vacuous:
            reasons.append("the verifier reported vacuity or an unsatisfiable hypothesis")
    elif scope_example or zero_killed or placeholder:
        grade = "weak"
        if scope_example:
            reasons.append("the guarantee checks one fixed example input, not the general case")
        if zero_killed:
            reasons.append("behavioural mutation testing ran but killed 0 mutants")
        if placeholder:
            reasons.append("the proof still contains `sorry`/`admit` or an axiom placeholder")
    else:
        evidence = (formal_bridge or differential) and not verification_blocking
        if universal and signals["non_trivial_statement"] and formal_bridge and not verification_blocking and mutation["killed"] > 0:
            grade = "strong"
            reasons.append("general non-vacuous statement, formal bridge, and behavioural mutants killed")
        elif universal and signals["non_trivial_statement"] and evidence and (mutation["killed"] > 0 or mutation_not_run):
            grade = "adequate"
            if mutation_not_run:
                reasons.append("general non-vacuous statement with verification evidence; mutation evidence has not run")
            else:
                reasons.append("general non-vacuous statement with verification evidence and mutant kills")
        else:
            grade = "weak"
            if not signals["non_trivial_statement"]:
                reasons.append("no non-trivial contract statement was available to assess")
            elif not universal:
                reasons.append("the statement is not universal")
            elif verification_blocking:
                reasons.append("the guarantee did not verify, so its bridge/mutation evidence cannot support a higher grade")
            elif not evidence:
                reasons.append("there is neither a formal bridge nor differential evidence yet")
            else:
                reasons.append("there is no behavioural mutation evidence yet")

    severity = "error" if grade == "vacuous" and (
        signals["false_placeholder"] or signals["vacuous_implication"] or signals["vacuous_hypothesis"] or reported_vacuous
    ) else "warn" if grade in ("vacuous", "weak") else "info"
    return {
        "grade": grade,
        "severity": severity,
        "signals": signals,
        "explanation": "; ".join(reasons),
    }


def summarize_report(report, proofs_text=None):
    """Return per-guarantee assessments and grade counts for a report mapping."""
    assessments = []
    for entry in (report or {}).get("guarantees") or []:
        assessments.append({
            "target": entry.get("target"),
            "guarantee": entry.get("guarantee"),
            "theorem": entry.get("theorem"),
            "function": entry.get("function"),
            **assess_guarantee(entry, report=report, proofs_text=proofs_text),
        })
    counts = Counter(item["grade"] for item in assessments)
    return {
        "counts": {grade: counts.get(grade, 0) for grade in GRADES},
        "guarantees": assessments,
    }


def attach(report, proofs_text=None):
    """Attach compact quality data to a report dictionary and return it.

    The input is copied: report construction stays free of surprising mutation,
    while callers that need the additive field can use the returned object.
    """
    result = copy.deepcopy(report or {})
    quality = summarize_report(result, proofs_text=proofs_text)

    # A report produced by `check` already carries quality assessed while the
    # proof text was still available. `explain --report` intentionally does not
    # serialize or reconstruct that proof text, so preserve those embedded
    # signals instead of downgrading them to missing-evidence assessments.
    # Older reports (or hand-written fixtures) simply have no embedded rows and
    # are assessed from the evidence they do carry.
    embedded = {}
    for entry in result.get("guarantees") or []:
        q = entry.get("quality")
        if isinstance(q, dict) and q.get("grade") in GRADES and isinstance(q.get("signals"), dict):
            embedded[(entry.get("target"), entry.get("guarantee"), entry.get("theorem"))] = q
    for row in (result.get("contract_quality") or {}).get("guarantees") or []:
        key = (row.get("target"), row.get("guarantee"), row.get("theorem"))
        if key not in embedded and row.get("grade") in GRADES and isinstance(row.get("signals"), dict):
            embedded[key] = row
    if embedded:
        for item in quality["guarantees"]:
            key = (item.get("target"), item.get("guarantee"), item.get("theorem"))
            prior = embedded.get(key)
            if prior:
                for field in ("grade", "severity", "signals", "explanation"):
                    if field in prior:
                        item[field] = copy.deepcopy(prior[field])
        counts = Counter(item["grade"] for item in quality["guarantees"])
        quality["counts"] = {grade: counts.get(grade, 0) for grade in GRADES}

    by_key = {(item.get("target"), item.get("guarantee"), item.get("theorem")): item
              for item in quality["guarantees"]}
    for entry in result.get("guarantees") or []:
        item = by_key.get((entry.get("target"), entry.get("guarantee"), entry.get("theorem")))
        if item:
            entry["quality"] = {
                "grade": item["grade"], "severity": item["severity"],
                "signals": item["signals"], "explanation": item["explanation"],
            }
    result["contract_quality"] = quality
    return result
