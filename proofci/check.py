"""Check a candidate commit against the protected policy of a base commit.

Inputs are two checkouts: `base` (trusted, e.g. the PR's target branch) and
`head` (the candidate). By default the policy -- `proofci.yaml` and the
contract -- is read from `base`; only the Rust code and the proofs come from
`head`. A pull request therefore cannot weaken its own requirements: any
policy change is reported and blocks until it is approved, in which case the
caller re-runs with `policy="head"`.
"""

import collections
import hashlib
import itertools
import json
import math
import os
import re
import shutil
import struct
import tempfile
import threading
import time
from concurrent.futures import Future, ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

from . import (bridge, claims, contract, extract, lean, manifest as manifest_mod, mutants as mutants_mod,
              mutation, next_actions, quality, replay as replay_mod, resources, statements, typescript)

VERIFIED = "verified"
UNPROVEN = "unproven"
UNSUPPORTED = "unsupported"
CONTRACT_STALE = "contract-stale"
ERROR = "error"

PARALLEL_JUDGES = int(os.environ.get("PROOFCI_PARALLEL_JUDGES") or max(1, resources.effective_cpus() // 2))
PIPELINE_WORKERS = int(os.environ.get("PROOFCI_PIPELINE_WORKERS") or min(4, resources.effective_cpus()))


def _timed_call(fn, *args, **kwargs):
    started = time.monotonic()
    try:
        return fn(*args, **kwargs), round(time.monotonic() - started, 1), None
    except Exception as error:
        return None, round(time.monotonic() - started, 1), error


class ConfigError(Exception):
    """The repository is not configured for ProofCI."""


@dataclass
class Outcome:
    target: str
    guarantee: str
    function: str
    theorem: str
    required: bool
    status: str
    reason: str = ""
    assumes: list = field(default_factory=list)    # ProofCI models the function relies on
    warnings: list = field(default_factory=list)   # contract shape warnings
    strength: list = field(default_factory=list)   # contract-strength signals (vacuity, unconstraining)
    assumed: list = field(default_factory=list)    # outside calls the proof rests on
    effects: list = None            # `async` code only: the effects the proof ranges over
    arguments_stable: list = None   # `async` code only: reads that rest on arguments staying unchanged
    constants_stable: list = None   # `async` code only: exported tables read after an `await`, assumed unchanged by code outside the program
    bridge: str = None              # TypeScript only: how the function's view relates to JavaScript (proved, tested or failed)
    node_cases: int = None          # TypeScript only: Node comparisons that ran and agreed for the function
    not_compared: str = None        # TypeScript only: why no Node comparison ran for the function, when none did
    hint: str = None                # TypeScript only: the smallest rewrite the translator accepts, when unsupported
    claim: str = None               # the /-- doc comment on the contract theorem: what it says in plain words
    previous_claim: str = None      # the claim the base contract stated, when an approved change reworded it
    statement: str = None           # the contract theorem's statement, in one line
    hypotheses: list = None         # named hypotheses of the contract theorem: what it only holds under
    statement_view: str = None      # the statement rendered in source-like syntax, or raw Lean when unfaithful
    scope: str = None               # "example" when the statement applies the function to fixed arguments only
    inputs: str = None              # "integers" when the generated inputs are safe integers only (Js.Num)
    excluded: list = None           # boundary inputs a hypothesis rules out, as "name = value"
    mutants_tested: int = 0         # conclusive behavioural mutants judged against this theorem
    mutants_killed: int = 0         # of those, rejected by this theorem
    mutants_survived: int = 0       # of those, still accepted by this theorem
    infrastructure: bool = False    # the guarantee is unjudged because tooling failed, not because of the code
    proof_cause: dict = None        # the proof-build failure this guarantee was attributed to, when known


@dataclass
class Report:
    outcomes: list = field(default_factory=list)
    policy_source: str = "base"
    language: str = "rust"
    policy_changes: list = field(default_factory=list)
    policy_approvers: object = None   # from the protected base policy
    invalid_contract: bool = False    # an approved contract is missing required /-- doc comments
    notes: list = field(default_factory=list)
    timings: dict = field(default_factory=dict)
    functions: list = field(default_factory=list)   # TypeScript only: one bridge.FunctionStatus per translated function
    disagreements: list = field(default_factory=list)  # TypeScript only: inputs where Node and the Lean view differ
    downgrades: list = field(default_factory=list)  # TypeScript only: proved on the base branch, not proved now
    stale_accepts: list = field(default_factory=list)  # `accept_downgrades` entries that are no downgrade here
    stale_changes: list = field(default_factory=list)  # `accept_changes` entries carried over from the base — not honoured
    first_adoption: bool = False  # the base checkout has no proofci.yaml at all: the change introduces ProofCI
    escapes: list = field(default_factory=list)      # TypeScript only: verified guarantees a planted defect escaped
    mutants: list = field(default_factory=list)      # TypeScript only: committed mutants and what became of each
    behavior: list = field(default_factory=list)     # TypeScript only: functions behaving differently from the base
    behavior_summary: dict = None                     # TypeScript only: exact required/broad comparison totals
    reproductions: list = field(default_factory=list)  # TypeScript only: exact replay evidence for behaviour differences
    counterexample_minimization: dict = field(default_factory=dict)  # TypeScript model disagreements: shrink metadata by function
    strength_required: bool = False                  # from the policy's `require_strength`: escapes block
    general_required: bool = False                   # from the policy's `require_general`: example-scope guarantees block
    fractional_required: bool = False                   # from the policy's `require_fractional`: integer-modelled guarantees block
    bridge_required: object = False                      # from the policy's `require_bridge`: functions needing a formal bridge
    proofs_text: str = ""                               # candidate proof text, for transparent quality evidence only
    proof_diagnostics: dict = None                    # proof-build failure attribution, when proofs do not elaborate
    assurance_context: dict = None                  # internal base/head manifest and contract facts used by to_json

    @property
    def passed(self):
        required = [o for o in self.outcomes if o.required]
        policy_ok = not self.policy_changes or self.policy_source == "head"
        return (policy_ok and not self.invalid_contract and bool(required)
                and all(o.status == VERIFIED for o in required)
                and all(d["accepted"] for d in self.downgrades)
                # An infrastructure failure blocks and is never waived:
                # `accept_changes` can mark a real behaviour difference, not a
                # check that never ran.
                and all(not b.get("infrastructure")
                        and (b["accepted"] or b.get("skipped") or not b.get("blocking", True))
                        for b in self.behavior)
                and (not self.escapes or not self.strength_required)
                # A protected base mutant must still be killed, and a check
                # that crashed is never a pass.
                and not any(m.get("blocking") for m in self.mutants)
                and not (self.general_required and any(o.scope == "example" for o in self.outcomes))
                and not (self.fractional_required and any(o.inputs == "integers" for o in self.outcomes)))

    def to_json(self):
        guarantees = [o.__dict__ | {"errors": lean.structured_errors(o.reason)} for o in self.outcomes]
        raw = {
            "version": 1,
            "passed": self.passed,
            "language": self.language,
            "policy_source": self.policy_source,
            "policy_changes": self.policy_changes,
            "invalid_contract": self.invalid_contract,
            "policy_approvers": None if self.policy_approvers is None else list(self.policy_approvers),
            "guarantees": guarantees,
            "assurance_delta": assurance_delta(self, guarantees),
            "disagreements": self.disagreements,
            "functions": [f.entry() for f in self.functions],
            "bridge_summary": {status: sum(f.status == status for f in self.functions)
                               for status in (bridge.PROVED, bridge.TESTED, bridge.FAILED)},
            "downgrades": self.downgrades,
            "stale_accepts": self.stale_accepts,
            "stale_changes": self.stale_changes,
            "first_adoption": self.first_adoption,
            "escapes": self.escapes,
            "mutants": self.mutants,
            "mutant_counts": mutants_mod.counts(self.mutants),
            "behavior": self.behavior,
            "behavior_summary": self.behavior_summary,
            "reproductions": self.reproductions,
            "require_strength": self.strength_required,
            "require_general": self.general_required,
            "require_fractional": self.fractional_required,
            "require_bridge": list(self.bridge_required) if isinstance(self.bridge_required, tuple) else self.bridge_required,
            "proof_diagnostics": self.proof_diagnostics,
            "notes": self.notes,
            "timings_seconds": self.timings,
        }
        data = next_actions.attach(raw)
        if self.counterexample_minimization:
            data["counterexample_minimization"] = self.counterexample_minimization
        return quality.attach(data, proofs_text=self.proofs_text)


def _split_gid(gid):
    target, _, guarantee = gid.rpartition("/")
    return target, guarantee


def _normal_require_bridge(value):
    if isinstance(value, list):
        return False if not value else sorted(value)
    return value


def _policy_delta(base_summary, head_summary):
    """A deliberately conservative comparison of assurance-relevant policy fields.

    Proof shape is not something a diff can decide, so only enforcement posture is
    directional here. Unknown semantic changes are reported as ``changed`` rather
    than pretending a theorem diff proves strengthening or weakening.
    """
    if not base_summary or not head_summary:
        return {"posture": "not_compared", "details": []}
    details = []

    def add(field, base, head, direction):
        details.append({"field": field, "base": base, "head": head, "direction": direction})

    for field in ("require_strength", "require_general", "require_fractional"):
        before, after = bool(base_summary.get(field)), bool(head_summary.get(field))
        if before != after:
            add(field, before, after, "tightened" if after else "relaxed")

    before, after = (_normal_require_bridge(base_summary.get("require_bridge")),
                     _normal_require_bridge(head_summary.get("require_bridge")))
    if before != after:
        # `True` means every function, so it is stricter than any list.
        if after is True and before is not True:
            direction = "tightened"
        elif before is True and after is not True:
            direction = "relaxed"
        elif before is False and after:
            direction = "tightened"
        elif before and after is False:
            direction = "relaxed"
        elif isinstance(before, list) and isinstance(after, list) and set(after) > set(before):
            direction = "tightened"
        elif isinstance(before, list) and isinstance(after, list) and set(after) < set(before):
            direction = "relaxed"
        else:
            direction = "changed"
        add("require_bridge", before, after, direction)

    before, after = base_summary.get("behavior", "report"), head_summary.get("behavior", "report")
    if before != after:
        order = {"report": 0, "block": 1}
        add("behavior", before, after, "tightened" if order.get(after, 0) > order.get(before, 0) else "relaxed")

    for field in ("accept_downgrades", "accept_changes"):
        before, after = set(base_summary.get(field) or ()), set(head_summary.get(field) or ())
        if before != after:
            added, removed = sorted(after - before), sorted(before - after)
            if added and removed:
                direction = "mixed"
            elif added:
                direction = "relaxed"
            else:
                direction = "tightened"
            add(field, sorted(before), sorted(after), direction)

    directions = {d["direction"] for d in details}
    if not details:
        posture = "unchanged"
    elif directions == {"tightened"}:
        posture = "tightened"
    elif directions == {"relaxed"}:
        posture = "relaxed"
    elif directions <= {"tightened", "relaxed"}:
        posture = "mixed"
    elif directions == {"changed"}:
        posture = "changed"
    else:
        posture = "mixed"
    return {"posture": posture, "details": details}


def assurance_delta(report, guarantees):
    """Structured base-vs-PR assurance comparison, deterministic and additive.

    The comparison uses only facts already produced by the check. It never infers
    that a changed proposition is logically stronger or weaker: theorem and
    statement diffs are labelled ``changed`` unless their enforcement direction is
    explicit (for example required becoming optional).
    """
    context = report.assurance_context or {}
    base_summary = context.get("base")
    head_summary = context.get("head")
    first_adoption = bool(report.first_adoption or context.get("first_adoption"))
    if first_adoption:
        status = "initial_adoption"
    elif base_summary and not head_summary:
        status = "not_compared"
    elif not base_summary or not head_summary:
        status = "baseline_unavailable"
    else:
        status = "compared"

    # A first-adoption run may internally use an empty synthetic manifest to
    # enforce the candidate's policy. It is still not evidence about a base:
    # every head guarantee is new, and policy posture stays uncompared.
    base_items = {} if first_adoption else (base_summary or {}).get("guarantees") or {}
    head_items = (head_summary or {}).get("guarantees") or {}
    outcomes = {f"{g.get('target')}/{g.get('guarantee')}": g for g in guarantees}
    added, removed, modified = [], [], []
    unchanged = 0

    def base_entry(gid, spec):
        target, guarantee = _split_gid(gid)
        return {"target": target, "guarantee": guarantee, "function": spec.get("function"),
                "theorem": spec.get("theorem"), "required": bool(spec.get("required"))}

    for gid in sorted(head_items):
        head = head_items[gid]
        outcome = outcomes.get(gid) or {}
        if gid not in base_items:
            item = base_entry(gid, head)
            item.update({"status": outcome.get("status"), "claim": outcome.get("claim")})
            added.append(item)
            continue
        base = base_items[gid]
        kinds = []
        if base.get("theorem") != head.get("theorem"):
            kinds.append("theorem_changed")
        if bool(base.get("required")) != bool(head.get("required")):
            kinds.append("required_changed" if head.get("required") else "optional_changed")
        base_contract = (context.get("base_contract") or {}).get(base.get("theorem")) or {}
        head_contract = (context.get("head_contract") or {}).get(head.get("theorem")) or {}
        if (base_contract.get("statement") is not None and head_contract.get("statement") is not None
                and base_contract.get("statement") != head_contract.get("statement")):
            kinds.append("statement_changed")
        if (base_contract.get("claim") is not None and head_contract.get("claim") is not None
                and base_contract.get("claim") != head_contract.get("claim")):
            kinds.append("claim_changed")
        if outcome.get("previous_claim") is not None and outcome.get("previous_claim") != outcome.get("claim"):
            if "claim_changed" not in kinds:
                kinds.append("claim_changed")
        if not kinds:
            unchanged += 1
            continue
        direction = "changed"
        if kinds == ["required_changed"]:
            direction = "strengthened_enforcement"
        elif kinds == ["optional_changed"]:
            direction = "weakened_enforcement"
        item = base_entry(gid, head)
        item.update({
            "base_theorem": base.get("theorem"), "base_required": bool(base.get("required")),
            "change": direction, "kinds": sorted(set(kinds)), "status": outcome.get("status"),
            "claim": outcome.get("claim"), "previous_claim": outcome.get("previous_claim"),
        })
        modified.append(item)

    for gid in sorted(set(base_items) - set(head_items)):
        removed.append(base_entry(gid, base_items[gid]))

    counted = {}
    for outcome in guarantees:
        key = str(outcome.get("status") or "unknown").replace("-", "_")
        counted[key] = counted.get(key, 0) + 1
    verification = {key: counted.pop(key, 0) for key in ("verified", "unproven", "unsupported")}
    verification.update({key: counted[key] for key in sorted(counted)})

    functions = [f.entry() if hasattr(f, "entry") else f for f in report.functions]
    bridges = {name: sum(f.get("status") == name for f in functions) for name in ("proved", "tested", "failed")}
    bridges["not_compared"] = sum(f.get("status") == "tested" and bool(f.get("not_compared")) for f in functions)
    # `not_compared` is a more precise state than `tested`: neither the bridge
    # proof nor the Node comparison ran. Keep the posture counts disjoint.
    bridges["tested"] -= bridges["not_compared"]
    bridges["downgrades"] = [
        {"function": d.get("function"), "was": d.get("was"), "now": d.get("now"), "accepted": bool(d.get("accepted"))}
        for d in sorted(report.downgrades, key=lambda d: d.get("function") or "")
    ]

    mutant_counts = mutants_mod.counts(report.mutants) if hasattr(report, "mutants") else {}
    mutation_summary = {
        "killed": mutant_counts.get("killed", 0),
        "survived": mutant_counts.get("survived", 0),
        "escaped": len(report.escapes or []),
        "not_run": sum(mutant_counts.get(name, 0) for name in ("skipped", "error", "invalid")),
    }
    if report.language != "typescript":
        mutation_summary["not_run"] = len(guarantees)

    return {
        "status": status,
        "guarantees": {
            "added": added,
            "removed": removed,
            "modified": modified,
            "unchanged": unchanged,
        },
        "verification": verification,
        "bridges": bridges,
        "policy": ({"posture": "not_compared", "details": []} if first_adoption
                   else _policy_delta(base_summary, head_summary)),
        "mutation": mutation_summary,
    }


UNKNOWN_PROOF_REFERENCE = re.compile(r"\bunknown\s+(?:identifier|constant)\s+`([^`]+)`", re.I)
LOCATION_HEAD = re.compile(r"^\S+\.lean:\d+:\d+:\s*")
PROOF_FAILURE_LIMIT = 20
PROOF_ROOT_LIMIT = 5
PROOF_CHAIN_LIMIT = 8


def _report_name(name):
    return re.sub(r"\s+", " ", str(name)).strip().replace("`", "'")[:160]


def _diagnostic_heads(entry):
    """Only the first lines of Lean diagnostics, never goal/continuation prose."""
    heads = []
    for error in entry.get("errors") or []:
        message = str(error.get("message") or "")
        if message:
            head = message.splitlines()[0]
            if error.get("file") and error.get("line") is not None:
                location = f"{error['file']}:{error['line']}"
                if error.get("column") is not None:
                    location += f":{error['column']}"
                head = f"{location}: {head}"
            heads.append(head)
    if heads:
        return heads
    lines = str(entry.get("message") or "").splitlines()
    located = [line for line in lines if LOCATION_HEAD.match(line)]
    return located or lines[:1]


def _unknown_proof_references(entry):
    found = []
    for head in _diagnostic_heads(entry):
        for match in UNKNOWN_PROOF_REFERENCE.finditer(head):
            if match.group(1) not in found:
                found.append(match.group(1))
    return found


def _canonical_entry_name(entry):
    """The fully qualified declaration name collected from the submitted file."""
    name = entry.get("name") or ""
    return name[len("_root_."):] if name.startswith("_root_.") else name


def _reference_resolution_candidates(reference, namespace):
    """Lean's namespace lookup candidates for a written name, innermost first.

    `Proofs.lean` collection stores declaration names fully qualified. A
    reference is therefore never compared by suffix: `helper` in `namespace A`
    can mean `A.helper` or root `helper`, but never `A.B.helper`. `_root_`
    explicitly selects the root candidate and disables namespace expansion.
    """
    if reference.startswith("_root_."):
        return [reference[len("_root_."):]]
    parts = [part for part in (namespace or "").split(".") if part]
    candidates = []
    for length in range(len(parts), -1, -1):
        prefix = ".".join(parts[:length])
        candidate = f"{prefix}.{reference}" if prefix else reference
        if candidate not in candidates:
            candidates.append(candidate)
    return candidates


def _resolve_proof_reference(reference, entry, entries, declarations_by_name=None):
    """Resolve an unknown name to one unambiguous declaration removed earlier.

    Resolution compares only complete effective names in Lean's lexical
    namespace lookup order. An inner candidate shadows an outer one; duplicate
    declarations of the same effective name remain ambiguous and are file-level
    evidence rather than a speculative exact edge.
    """
    round_index = entry.get("round") or 0
    if declarations_by_name is None:
        declarations_by_name = {}
        for target in entries:
            name = _canonical_entry_name(target)
            if name:
                declarations_by_name.setdefault(name, []).append(target)
    candidates = _reference_resolution_candidates(reference, entry.get("namespace"))
    for candidate in candidates:
        matches = [target for target in declarations_by_name.get(candidate, [])
                   if target is not entry and (target.get("round") or 0) < round_index]
        if len(matches) > 1:
            return None
        if len(matches) == 1:
            return matches[0]
    return None


def _public_proof_failure(entry):
    result = {key: entry.get(key) for key in
              ("name", "local_name", "namespace", "kind", "role", "file", "line", "column", "round",
               "message", "goal", "errors", "references", "caused_by", "causality",
               "unresolved_references", "dependency_chain")
              if entry.get(key) is not None}
    result["line_basis"] = lean.proof_line_basis(result.get("file"))
    return result


def _proof_cause_public(entry, affected, exact, affected_proofs=(), chains=()):
    result = _public_proof_failure(entry)
    result["affected_guarantees"] = affected
    if affected_proofs:
        result["affected_proofs"] = list(affected_proofs)
    if chains:
        result["dependency_chains"] = chains[:PROOF_CHAIN_LIMIT]
    result["attribution"] = "exact" if exact else "file-level"
    for key in ("errors", "references"):
        result.pop(key, None)
    return result


def proof_failure_diagnostics(entries, outcomes):
    """Proof-build diagnostics whose dependency edges come only from Lean's
    own unknown-name diagnostic lines.

    Removals happen in strict rounds, and an edge is accepted only when it
    points to an unambiguous, correctly qualified declaration removed in an
    earlier round. The graph is therefore acyclic and can be reported without
    cycle-breaking or speculative short-name matching.
    """
    entries = [dict(entry) for entry in entries]
    if not entries:
        return None
    theorem_outcomes = {o.theorem: o for o in outcomes}
    outcome_order = {o.theorem: index for index, o in enumerate(outcomes)}
    by_order = {}
    for order, entry in enumerate(entries):
        entry["_order"] = order
        by_order[order] = entry

    declarations_by_name = {}
    for entry in entries:
        canonical = _canonical_entry_name(entry)
        if canonical:
            declarations_by_name.setdefault(canonical, []).append(entry)

    for entry in entries:
        name = entry.get("name")
        entry["role"] = ("file" if name is None or entry.get("kind") in ("file", "command")
                         else "guarantee-proof" if name in theorem_outcomes else "helper")
        resolved, unresolved, targets = [], [], []
        references = [] if entry["role"] == "file" else _unknown_proof_references(entry)
        for reference in references:
            target = _resolve_proof_reference(reference, entry, entries, declarations_by_name)
            if target is None:
                unresolved.append(reference)
            else:
                target_name = _canonical_entry_name(target)
                if target_name not in resolved:
                    resolved.append(target_name)
                    targets.append(target)
        if resolved:
            entry["references"] = resolved
            entry["caused_by"] = resolved[0]
            entry["causality"] = "secondary"
            entry["_reference_orders"] = [target["_order"] for target in targets]
        else:
            entry["causality"] = "unknown" if entry["role"] == "file" else "primary"
            if unresolved:
                entry["unresolved_references"] = unresolved

    # One child adjacency is the graph's single structural source. Affected
    # guarantees are propagated backwards over it; every displayed chain is
    # then found forward over the same edges, on demand, rather than through a
    # parallel first-parent chain plus a recursive descendant search.
    children = {}
    for entry in entries:
        for parent in entry.get("_reference_orders") or []:
            children.setdefault(parent, []).append(entry["_order"])

    def entry_sort_key(entry):
        return (entry.get("round") or 0,
                entry.get("line") if entry.get("line") is not None else 10**9,
                entry["_order"])

    ordered = sorted(entries, key=entry_sort_key)
    order_rank = {entry["_order"]: index for index, entry in enumerate(ordered)}

    theorem_entries = {entry.get("name"): entry for entry in entries if entry.get("role") == "guarantee-proof"}
    affected_by_order = {
        entry["_order"]: ({entry["name"]} if entry.get("role") == "guarantee-proof" else set())
        for entry in entries
    }
    for entry in sorted(entries, key=entry_sort_key, reverse=True):
        for parent in entry.get("_reference_orders") or []:
            affected_by_order[parent].update(affected_by_order[entry["_order"]])

    path_memo = {}

    def path_between(root, target):
        """One evidenced path root→target, using only the shared child edges."""
        key = (root["_order"], target["_order"])
        if key in path_memo:
            return path_memo[key]
        if root is target:
            path_memo[key] = [root]
            return path_memo[key]
        wanted = target["_order"]
        parents = {root["_order"]: None}
        queue = collections.deque([root["_order"]])
        found = False
        while queue and not found:
            current = queue.popleft()
            for child in children.get(current, []):
                if child in parents:
                    continue
                parents[child] = current
                if child == wanted:
                    found = True
                    break
                queue.append(child)
        if not found:
            path_memo[key] = None
            return None
        chain = []
        current = wanted
        while current is not None:
            chain.append(by_order[current])
            current = parents[current]
        path_memo[key] = list(reversed(chain))
        return path_memo[key]

    def ordered_theorems(theorems):
        return sorted(theorems, key=lambda theorem: outcome_order.get(theorem, len(outcome_order)))

    def guarantee_ids(theorems):
        return [f"{theorem_outcomes[theorem].target}/{theorem_outcomes[theorem].guarantee}"
                for theorem in theorems if theorem in theorem_outcomes]

    root_entries = [entry for entry in entries if entry.get("causality") in ("primary", "unknown")]
    root_public_by_order = {}

    def public_root(root):
        cached = root_public_by_order.get(root["_order"])
        if cached is not None:
            return cached
        theorems = ordered_theorems(affected_by_order[root["_order"]])
        affected = guarantee_ids(theorems)
        chains = []
        for theorem in theorems:
            target_entry = theorem_entries.get(theorem)
            if target_entry is None:
                continue
            chain = path_between(root, target_entry)
            if chain and len(chain) > 1:
                outcome = theorem_outcomes[theorem]
                chains.append({"guarantee": f"{outcome.target}/{outcome.guarantee}", "proof": theorem,
                               "chain": [_canonical_entry_name(item) for item in chain]})
        exact = bool(affected) and root.get("role") != "file"
        public = _proof_cause_public(root, affected, exact, theorems, chains)
        root_public_by_order[root["_order"]] = public
        return public

    roots_by_theorem = {}
    for root in root_entries:
        for theorem in affected_by_order[root["_order"]]:
            roots_by_theorem.setdefault(theorem, []).append(root)
    for roots in roots_by_theorem.values():
        roots.sort(key=lambda entry: order_rank[entry["_order"]])

    root_causes = [public_root(root) for root in root_entries[:PROOF_ROOT_LIMIT]]

    earliest_entry = next((entry for entry in ordered if entry.get("role") == "helper"), ordered[0])
    first = (public_root(earliest_entry) if earliest_entry.get("causality") in ("primary", "unknown")
             else None)
    if first is None:
        earliest_theorems = ordered_theorems(affected_by_order[earliest_entry["_order"]])
        earliest_ids = guarantee_ids(earliest_theorems)
        first = _proof_cause_public(earliest_entry, earliest_ids,
                                    bool(earliest_ids) and earliest_entry.get("role") != "file",
                                    earliest_theorems)
    causal_root = next((root for root in root_entries if affected_by_order[root["_order"]]), None)
    causal = public_root(causal_root) if causal_root is not None else None

    for entry in entries:
        if entry.get("role") != "guarantee-proof" or entry.get("name") not in theorem_outcomes:
            continue
        roots = roots_by_theorem.get(entry["name"])
        if not roots:
            continue
        outcome = theorem_outcomes[entry["name"]]
        root = roots[0]
        chain = path_between(root, entry) or [entry]
        if root is entry:
            kind = "direct-proof-failure"
        elif root.get("role") == "helper":
            kind = "helper-failure"
        else:
            kind = "proof-dependency-failure"
        chain_names = [_canonical_entry_name(item) for item in chain]
        if len(chain_names) > 1:
            entry["dependency_chain"] = chain_names
        cause = {
            "kind": kind, "name": root.get("name"), "file": root.get("file"),
            "line": root.get("line"), "column": root.get("column"), "round": root.get("round"),
            "goal": root.get("goal"), "message": (root.get("message") or "")[:1000] or None,
            "attribution": "exact", "line_basis": lean.proof_line_basis(root.get("file")),
        }
        if len(chain_names) > 1:
            cause["dependency_chain"] = chain_names
        if root is not entry:
            heads = _diagnostic_heads(entry)
            cause["reported_as"] = heads[0] if heads else None
        outcome.proof_cause = {key: value for key, value in cause.items() if value is not None}

    return {
        "first_failure": first,
        "causal_failure": causal,
        "root_causes": root_causes,
        "failures": [_public_proof_failure(entry) for entry in entries[:PROOF_FAILURE_LIMIT]],
        "truncated_failures": max(0, len(entries) - PROOF_FAILURE_LIMIT),
        "truncated_root_causes": max(0, len(root_entries) - PROOF_ROOT_LIMIT),
    }

def load_manifest(checkout: Path):
    path = checkout / manifest_mod.MANIFEST_NAME
    if not path.is_file() or path.is_symlink():
        raise ConfigError(f"{manifest_mod.MANIFEST_NAME} not found in {checkout}")
    return manifest_mod.parse(path.read_bytes())


def _manifest_or_none(checkout: Path):
    """The checkout's manifest, or None when there is genuinely no file: no
    regular file, no symlink, nothing. Anything present but unreadable or
    invalid (a symlink, a directory, bad YAML) still raises, so a pull request
    cannot pose as a first adoption by corrupting the policy's file."""
    path = checkout / manifest_mod.MANIFEST_NAME
    if path.exists() or path.is_symlink():
        return load_manifest(checkout)
    return None


def _tree_digest(checkout: Path, lean_dir: str, module: str):
    root = checkout / lean_dir
    files = [root / f"{module}.lean"]
    if (root / module).is_dir():
        files += sorted((root / module).rglob("*.lean"))
    digest = hashlib.sha256()
    for path in files:
        if path.is_file():
            digest.update(str(path.relative_to(root)).encode() + b"\0" + path.read_bytes() + b"\0")
        else:
            digest.update(str(path.relative_to(root)).encode() + b"\0<missing>\0")
    return digest.hexdigest()


def mutation_suspects(verified, base_statements, head_statements):
    """The guarantees the planted-defect sweep exercises. PROOFCI_MUTATION_FULL
    sweeps everything; otherwise only statements that changed against the
    trusted contract. A first adoption passes an empty base map, so every
    verified guarantee counts as new and gets swept — line mutants and the
    trivial implementations alike — with no env flag."""
    if mutation.FULL:
        return verified
    return [o for o in verified
            if base_statements.get(o.theorem, {}).get("statement")
            != head_statements.get(o.theorem, {}).get("statement")]


def policy_changes(base_checkout, base, head_checkout, head):
    """Human-readable list of differences between the base and head policy."""
    if head is None:
        return ["proofci.yaml was removed or is invalid in the pull request"]
    changes = []
    old, new = base.summary(), head.summary()
    for key in ("language", "crate", "lean"):
        if old[key] != new[key]:
            changes.append(f"`{key}` changed from `{old[key]}` to `{new[key]}`")
    if old["approvers"] != new["approvers"]:
        changes.append("`policy.approvers` changed")
    for gid, spec in old["guarantees"].items():
        if gid not in new["guarantees"]:
            changes.append(f"guarantee `{gid}` was removed")
        elif new["guarantees"][gid] != spec:
            after = new["guarantees"][gid]
            if spec["required"] and not after["required"]:
                changes.append(f"guarantee `{gid}` was made optional")
            else:
                changes.append(f"guarantee `{gid}` changed")
    for gid in new["guarantees"]:
        if gid not in old["guarantees"]:
            changes.append(f"guarantee `{gid}` was added")
    for call, signature in old["assumes"].items():
        if call not in new["assumes"]:
            changes.append(f"the assumed call `{call}` was removed")
        elif new["assumes"][call] != signature:
            changes.append(f"the assumed call `{call}` changed its signature")
    for call in new["assumes"]:
        if call not in old["assumes"]:
            changes.append(f"the call `{call}` was assumed")
    # Outside operations are what a proof about `async` code may lean on, so every difference
    # counts, in either direction: a looser signature or a different `kind` changes the claim.
    for effect_id, entry in old["effects"].items():
        if effect_id not in new["effects"]:
            changes.append(f"effect `{effect_id}` was removed")
        elif new["effects"][effect_id] != entry:
            changes.append(f"effect `{effect_id}` changed")
    for effect_id in new["effects"]:
        if effect_id not in old["effects"]:
            changes.append(f"effect `{effect_id}` was added")
    if old["require_bridge"] != new["require_bridge"]:
        changes.append(f"`require_bridge` changed from `{old['require_bridge']}` to `{new['require_bridge']}`")
    if old["accept_downgrades"] != new["accept_downgrades"]:
        added = ", ".join(f"`{f}`" for f in sorted(set(new["accept_downgrades"]) - set(old["accept_downgrades"])))
        removed = ", ".join(f"`{f}`" for f in sorted(set(old["accept_downgrades"]) - set(new["accept_downgrades"])))
        changes.append(f"`accept_downgrades` changed (added: {added or 'none'}; removed: {removed or 'none'})")
    if old["require_strength"] != new["require_strength"]:
        changes.append(f"`require_strength` changed from `{old['require_strength']}` to `{new['require_strength']}`")
    if old["require_general"] != new["require_general"]:
        changes.append(f"`require_general` changed from `{old['require_general']}` to `{new['require_general']}`")
    if old["accept_changes"] != new["accept_changes"]:
        added = ", ".join(f"`{f}`" for f in sorted(set(new["accept_changes"]) - set(old["accept_changes"])))
        removed = ", ".join(f"`{f}`" for f in sorted(set(old["accept_changes"]) - set(new["accept_changes"])))
        changes.append(f"`accept_changes` changed (added: {added or 'none'}; removed: {removed or 'none'})")
    if old["require_fractional"] != new["require_fractional"]:
        changes.append(f"`require_fractional` changed from `{old['require_fractional']}` to `{new['require_fractional']}`")
    if old.get("behavior", "report") != new.get("behavior", "report"):
        changes.append(f"`behavior` changed from `{old.get('behavior', 'report')}` to `{new.get('behavior', 'report')}`")
    if _tree_digest(base_checkout, base.lean, "Contract") != _tree_digest(head_checkout, head.lean, "Contract"):
        changes.append(f"the contract `{head.contract}` changed")
    changes += mutants_mod.policy_changes(mutants_mod.discover(base_checkout, base.lean),
                                          mutants_mod.discover(head_checkout, head.lean))
    return changes



def check(base_checkout: Path, head_checkout: Path, policy="base", work_dir=None, vendor_dir=None,
          bridge_timeout=None, bridge_budget=None):
    pools = []
    try:
        return _check_impl(base_checkout, head_checkout, policy=policy, work_dir=work_dir,
                           vendor_dir=vendor_dir, bridge_timeout=bridge_timeout,
                           bridge_budget=bridge_budget, pool_registry=pools)
    finally:
        for pool in pools:
            pool.shutdown(wait=True)


def _check_impl(base_checkout: Path, head_checkout: Path, policy="base", work_dir=None, vendor_dir=None,
                bridge_timeout=None, bridge_budget=None, pool_registry=None):
    if pool_registry is None:
        pool_registry = []
    started = time.monotonic()
    report = Report(policy_source=policy)
    base = _manifest_or_none(base_checkout)
    try:
        head = load_manifest(head_checkout)
    except (ConfigError, manifest_mod.ManifestError):
        head = None
    report.first_adoption = base is None
    if report.first_adoption:
        # First adoption: the protected branch has no proofci.yaml at all, so
        # there is no policy to protect. The candidate's manifest is used and
        # every target and guarantee counts as new -- the same checks an
        # approved policy change runs (a /-- claim on every guarantee, the
        # mutation/strength sweep) apply to all of them. The run is reported
        # as a policy change, so it blocks until a maintainer approves the
        # whole contract, and re-running with policy="head" after approval is
        # what accepts it. This stays fail-closed: it only exists when the
        # base has no manifest file at all, so it cannot be reached from a
        # repository that already adopted ProofCI (deleting or renaming the
        # manifest in the pull request is reported as a policy change, and a
        # base symlink or unreadable file is an error, not an adoption).
        if head is None:
            raise ConfigError(f"{manifest_mod.MANIFEST_NAME} not found in {head_checkout}")
        report.policy_changes = [
            "first adoption: this pull request introduces `proofci.yaml` and the contract — "
            "every guarantee is new and the whole contract needs approval"]
        # The manifest's own approver list isn't trusted yet — a pull request
        # could name an approver it controls. Only a trusted maintainer (an
        # owner, member or collaborator other than the author) accepts a first
        # adoption; `policy.approvers` takes effect once the manifest is merged.
        report.policy_approvers = None
        report.language = head.language
        base = manifest_mod.Manifest("", "proofci", ())
    else:
        report.policy_changes = policy_changes(base_checkout, base, head_checkout, head)
        report.policy_approvers = base.approvers
        report.language = base.language
    if policy == "head" or report.first_adoption:
        if head is None:
            raise ConfigError("the candidate has no valid proofci.yaml")
        active, policy_checkout = head, head_checkout
    else:
        active, policy_checkout = base, base_checkout
    report.strength_required = getattr(active, "require_strength", False)
    report.general_required = getattr(active, "require_general", False)
    report.fractional_required = getattr(active, "require_fractional", False)
    report.bridge_required = getattr(active, "require_bridge", False)
    try:
        report.proofs_text = contract.read_repo_files(head_checkout, active.lean).get("ProofsAll.lean", "")
    except OSError:
        report.proofs_text = ""

    def contract_facts(checkout, manifest):
        try:
            return claims.theorems(_contract_text(checkout, manifest.lean))
        except (OSError, UnicodeDecodeError):
            return {}

    report.assurance_context = {
        "first_adoption": report.first_adoption,
        # First adoption uses an empty synthetic manifest to run the candidate's
        # checks, but it is not a baseline: never compare policy or contracts
        # against defaults ProofCI invented.
        "base": None if report.first_adoption else (base.summary() if base is not None else None),
        "head": head.summary() if head is not None else None,
        "base_contract": {} if report.first_adoption else (contract_facts(base_checkout, base) if base is not None else {}),
        "head_contract": contract_facts(head_checkout, head) if head is not None else {},
    }

    outcomes = {}
    for target, guarantee in active.guarantees():
        outcomes[guarantee.theorem] = Outcome(
            target.id, guarantee.id, target.function, guarantee.theorem, guarantee.required, ERROR)
    report.outcomes = list(outcomes.values())

    # What the contract says in plain words: the /-- doc comment on each theorem.
    stated = claims.theorems(_contract_text(policy_checkout, active.lean))
    for o in report.outcomes:
        info = stated.get(o.theorem)
        if info is None:
            continue
        o.claim, o.statement, o.hypotheses = info["claim"], info["statement"], info["hypotheses"]
        if o.statement:
            try:
                o.statement_view = statements.render(o.statement, o.function, report.language)
            except Exception:
                o.statement_view = None
        if not o.claim:
            o.warnings.append(f"the contract gives `{o.theorem}` no `/--` doc comment, so the report "
                              "cannot say in plain words what it claims")

    if policy == "head" or report.first_adoption:
        # An approved policy change -- and a first adoption, where every
        # guarantee is new -- is the only moment a claim can appear, change or
        # disappear: every new guarantee must state one, and an existing claim
        # may not be dropped. A theorem that never had one keeps working but is
        # warned about above -- the report shows where the claim is missing.
        base_theorems = {f"{t.id}/{g.id}": g.theorem for t, g in base.guarantees()}
        base_stated = claims.theorems(_contract_text(base_checkout, base.lean))
        for o in report.outcomes:
            gid = f"{o.target}/{o.guarantee}"
            old = base_stated.get(base_theorems.get(gid) or "")
            if old and old["claim"] != o.claim:
                o.previous_claim = old["claim"]
            if o.claim:
                continue
            if gid not in base_theorems:
                why = "it is a new guarantee"
            elif old and old["claim"]:
                why = "the previous contract stated one"
            else:
                continue
            o.status, o.reason = CONTRACT_STALE, (
                f"the contract gives `{o.theorem}` no `/--` doc comment, and {why}; the claim "
                "is what the human reading the result sees. Write a `/-- ... -/` comment "
                "above the theorem.")
            # `passed` only inspects required guarantees; the contract itself is
            # invalid, so an advisory guarantee must block the run the same way.
            report.invalid_contract = True

    def mark(status, reason, only=None):
        for o in report.outcomes:
            if only is None or o.theorem in only:
                o.status, o.reason = status, reason

    with tempfile.TemporaryDirectory(prefix="proofci-", dir=work_dir) as tmp:
        work = Path(tmp)
        # 1. Trusted translation of the candidate's Rust code: only what the
        # target functions reach. If that fails, find out which targets
        # reach untranslatable code and translate the others without them.
        t0 = time.monotonic()
        functions = sorted({o.function for o in report.outcomes})
        attempts = itertools.count(1)

        def translate(paths, opaque=()):
            sub = work / f"translate-{next(attempts)}"
            sub.mkdir()
            return extract.extract(head_checkout, active.crate, sub, start_from=paths,
                                   vendor_dir=vendor_dir, opaque=opaque)

        extraction, failures = None, {}
        infrastructure_failures = set()
        if active.language == "typescript":
            try:
                extraction = typescript.extract(head_checkout, active.crate, work, functions, policy_checkout, active.assumes, vendor_dir, active.effects)
                failures = extraction.failures
                # Every target failed means no Lean translation at all; the
                # extraction still stands because the behaviour check's broad
                # layer (every export of a changed module) needs its file list.
                if functions and len(failures) == len(functions):
                    extraction = None
            except extract.InfrastructureFailure as error:
                failures = dict.fromkeys(functions, str(error))
                infrastructure_failures.update(functions)
            except extract.Unsupported as error:
                failures = dict.fromkeys(functions, str(error))
        else:
            try:
                extraction = translate(functions)
            except extract.InfrastructureFailure as error:
                failures = dict.fromkeys(functions, str(error))
                infrastructure_failures.update(functions)
            except extract.Unsupported as error:
                if len(functions) > 1:
                    for function in functions:
                        try:
                            translate([function])
                        except extract.InfrastructureFailure as single:
                            failures[function] = str(single)
                            infrastructure_failures.add(function)
                        except extract.Unsupported as single:
                            failures[function] = str(single)
                if failures and len(failures) < len(functions):
                    # Keep the failing functions as bare declarations so the
                    # contract still elaborates and the other targets are judged.
                    try:
                        extraction = translate(functions, opaque=sorted(failures))
                    except extract.Unsupported:
                        extraction = None
                if extraction is None and len(failures) != len(functions):
                    failures = dict.fromkeys(functions, str(error))
        for o in report.outcomes:
            if o.function in failures:
                if o.function in infrastructure_failures:
                    o.status, o.reason, o.infrastructure = ERROR, failures[o.function], True
                else:
                    o.status, (o.reason, o.hint) = UNSUPPORTED, typescript.split_hint(failures[o.function])
        report.timings["extract"] = round(time.monotonic() - t0, 1)
        if extraction is None:
            return report
        pending = [o for o in report.outcomes if o.status == ERROR and not o.infrastructure]
        pipeline_pool = ThreadPoolExecutor(max_workers=max(1, PIPELINE_WORKERS))
        pool_registry.append(pipeline_pool)
        critical_pool = ThreadPoolExecutor(max_workers=max(1, PARALLEL_JUDGES))
        pool_registry.append(critical_pool)
        behavior_future = None
        bridge_future = None
        differential_future = None
        vacuity_future = None
        speculative_first_future = None
        speculative_first_theorems = None

        def shutdown_pipeline():
            pipeline_pool.shutdown(wait=True)
            critical_pool.shutdown(wait=True)

        challenge_export_future = Future()
        challenge_export_theorems = ()

        def current_challenge_export(theorems):
            if not set(theorems).issubset(challenge_export_theorems):
                return None
            try:
                return challenge_export_future.result()
            except Exception:
                return None

        def make_judges(workspace):
            proof_runs = itertools.count(1)

            def judge(theorems, proofs_from=None, prebuilt_input_digest=None):
                reuse_cache = prebuilt_input_digest is not None and proofs_from is not None
                if reuse_cache:
                    # `proofs_from` is the one proof-built tree whose exact
                    # inputs were observed successfully in this verifier run.
                    # Export reuse is read-only, so concurrent judges can share
                    # it directly; if reuse is not valid, the comparator falls
                    # back to a fresh ordinary workspace rather than compiling
                    # into the shared tree.
                    solution_ws = proofs_from
                else:
                    solution_ws = lean.clone(workspace, work / f"judge-{next(proof_runs)}", proofs_from=proofs_from)
                return lean.comparator(
                    solution_ws, theorems, controller_ws=workspace,
                    challenge_export=lambda: current_challenge_export(theorems),
                    prebuilt_input_digest=prebuilt_input_digest if reuse_cache else None,
                    read_only_solution_cache=reuse_cache)

            def judge_each(items, proofs_from, prebuilt_input_digest=None):
                with ThreadPoolExecutor(max_workers=min(len(items), PARALLEL_JUDGES)) as pool:
                    names = [[o.theorem] for o in items]
                    for o, single in zip(items, list(pool.map(
                            lambda n: judge(n, proofs_from, prebuilt_input_digest), names))):
                        o.status = VERIFIED if single.accepted else UNPROVEN
                        o.reason = single.reason

            return judge, judge_each

        if active.language == "typescript":
            literals = _literals(report.outcomes)
            live_functions = [f for f in functions if f not in failures]
            behavior_future = pipeline_pool.submit(
                _timed_call, typescript.equivalence,
                base_checkout, active.crate, base.crate or active.crate, work, extraction,
                functions, literals=literals, vendor_dir=vendor_dir,
                block=getattr(active, "behavior", "report") == "block",
                skip=sorted({f"{active.lean}/{mutants_mod.DIR}",
                             f"{(head or active).lean}/{mutants_mod.DIR}"}))
            bridge_future = pipeline_pool.submit(
                _timed_call, bridge.run, extraction, work, live_functions,
                bridge_timeout, bridge_budget)

        # 2. Workspace: extracted model + protected contract + candidate proofs.
        model_ws = lean.assemble(work / "lean", extraction.lean_file, extraction.module,
                                 policy_checkout / active.lean, head_checkout / active.lean)
        ws = model_ws
        if active.language == "typescript":
            detail = {}
            func_warnings = _function_warnings(head_checkout, active.crate, extraction, functions, failures)
            differential_witness_ready = threading.Event()
            translation_ready = threading.Event()

            def run_differential():
                try:
                    return typescript.differential(
                        head_checkout, active.crate, work, model_ws, extraction, detail=detail,
                        literals=literals, witness_ready=differential_witness_ready,
                        model_ready=translation_ready)
                finally:
                    # Unblock the vacuity lane even when input generation itself
                    # crashes; missing witness files make that lane a no-op and the
                    # differential future remains the authoritative error report.
                    differential_witness_ready.set()

            # Node input generation does not need the compiled Lean model. Let it
            # overlap the translation build; the replay inside `differential`
            # waits for `translation_ready` before reading the workspace.
            differential_future = pipeline_pool.submit(_timed_call, run_differential)
            prebuild_started = time.monotonic()
            try:
                problem = lean.build_translation(model_ws)
            finally:
                translation_ready.set()
        else:
            prebuild_started = time.monotonic()
            problem = lean.build_translation(model_ws)
        contract_prebuild_seconds = round(time.monotonic() - prebuild_started, 1)
        if problem:
            reason = "ProofCI translated this code but the result does not compile; please report it:\n" + problem
            for o in pending:
                o.status, o.reason = UNSUPPORTED, reason
            shutdown_pipeline()
            return report

        # The comparator establishes statements without requiring proofs to
        # import the contract. Once the translated model is built, copy that
        # clean state for proof builds before the contract build starts
        # writing `.lake` here; proof compilation and the contract build can
        # then occupy independent lanes instead of forming a serial chain.
        proof_base = lean.clone(model_ws, work / "lean-proof-base")
        judge, judge_each = make_judges(proof_base)
        model_names = {f"{extraction.crate_name}.{name}": path for path, name in (extraction.modelled or [])}
        lean_names = extraction.names or {}
        contract_checks = [(o.theorem, lean_names.get(o.function, lean_function(o.function))) for o in pending]
        contract_build_finished = threading.Event()
        contract_build_succeeded = threading.Event()

        def build_contract_then_export():
            try:
                export_result = None
                try:
                    lean.build_contract(ws)
                    contract_build_succeeded.set()
                finally:
                    contract_build_finished.set()
                if contract_checks:
                    export_result = lean.export_module(
                        ws, "Contract", challenge_export_theorems, work / "contract.export")
                challenge_export_future.set_result(export_result)
            except BaseException as error:
                if not challenge_export_future.done():
                    challenge_export_future.set_exception(error)
                raise

        def audit_after_contract(checks):
            contract_build_finished.wait()
            if not contract_build_succeeded.is_set():
                return {}, 0.0
            started_audit = time.monotonic()
            return lean.audit(ws, checks, list(model_names)), round(time.monotonic() - started_audit, 1)

        if active.language == "typescript":
            vacuity_outcomes = list(pending)

            def vacuity_after_dependencies():
                contract_build_finished.wait()
                if not contract_build_succeeded.is_set():
                    return None
                # The witness files are complete when Node exits, while the
                # authoritative model-vs-Node replay is still running. Vacuity
                # checking is advisory and uses only those immutable trusted
                # inputs, so it can overlap the replay; a later disagreement or
                # infrastructure result is still what decides whether its
                # findings are used at all.
                differential_witness_ready.wait()
                inputs_file = work / "differential" / "inputs.json"
                witness = json.loads(inputs_file.read_text()) if inputs_file.is_file() else {}
                ts_file = work / "differential" / "inputs-ts.json"
                ts_inputs = json.loads(ts_file.read_text()) if ts_file.is_file() else {}
                checks = [(o.theorem, witness[o.function][:60]) for o in vacuity_outcomes
                          if witness.get(o.function)]
                if not checks:
                    return None
                started_vacuity = time.monotonic()
                return (lean.vacuity(ws, checks), witness, ts_inputs,
                        round(time.monotonic() - started_vacuity, 1))

        challenge_export_theorems = tuple(theorem for theorem, _ in contract_checks)
        contract_future = pipeline_pool.submit(_timed_call, build_contract_then_export)
        if (ws.root / "Proofs.lean").is_file() and contract_checks:
            speculative_first_theorems = [theorem for theorem, _ in contract_checks]
            speculative_first_future = critical_pool.submit(
                _timed_call, judge, speculative_first_theorems)
        if active.language == "typescript":
            vacuity_future = pipeline_pool.submit(_timed_call, vacuity_after_dependencies)
        audit_future = pipeline_pool.submit(_timed_call, audit_after_contract, contract_checks)

        if active.language == "typescript":
            differential_result, _, differential_error = differential_future.result()
            if differential_error is not None:
                shutdown_pipeline()
                raise differential_error
            disagreements, notes, infra = differential_result
            report.notes += notes
            if infra:
                reason = ("the comparison with Node did not run — a ProofCI infrastructure "
                          f"failure, not a disagreement: {infra}")
                for o in pending:
                    o.status, o.reason, o.infrastructure = UNSUPPORTED, reason, True
                report.functions = [bridge.FunctionStatus(f, bridge.FAILED, reason,
                                                          warnings=func_warnings.get(f, []))
                                    for f in functions if f not in failures]
                _attach(report)
                shutdown_pipeline()
                return report
            if disagreements:
                report.disagreements = disagreements
                report.counterexample_minimization = detail.get("minimization", {})
                reason = ("ProofCI's model of this code disagrees with Node, so a proof about it would mean "
                          "nothing; please report it. First disagreement: " + disagreements[0])
                for o in pending:
                    o.status, o.reason = UNSUPPORTED, reason
                differ = set(detail.get("differ", []))
                report.functions = [bridge.FunctionStatus(
                    f, bridge.FAILED, reason if f in differ or not differ else
                    "not checked: the model of another function disagrees with Node, which blocks the whole check",
                    warnings=func_warnings.get(f, []))
                    for f in functions if f not in failures]
                _attach(report)
                shutdown_pipeline()
                return report

            # 2b. Refactor equivalence: a function that existed on the protected base
            # must behave the same — existence is checked on the base source, not the
            # base manifest, so first adoption is covered too. Base and PR versions run
            # in Node on the same generated inputs; every differing input is reported
            # and needs `accept_changes`.
            t0 = time.monotonic()
            if report.language == "typescript":
                try:
                    equivalence_result, equivalence_seconds, equivalence_error = behavior_future.result()
                    if equivalence_error is not None:
                        raise equivalence_error
                    report.behavior, eq_notes = equivalence_result
                    try:
                        artifact = json.loads((work / "equivalence" / "result.json").read_text())
                        report.behavior_summary = artifact.get("comparison")
                    except (OSError, ValueError):
                        report.behavior_summary = None
                except Exception as error:
                    # The behaviour check crashing is infrastructure, not a
                    # pass: every target is uncompared, which blocks, and the
                    # report still exists to say so.
                    report.behavior = [
                        {"function": t, "compared": False, "infrastructure": True,
                         "reason": f"the behaviour check failed to run: {error}"}
                        for t in functions]
                    # With no targets there is still the broad layer to crash:
                    # under `behavior: block` an unwaivable entry says so; in
                    # report mode it is only a note.
                    if not report.behavior and getattr(active, "behavior", "report") == "block":
                        report.behavior = [
                            {"function": "behaviour check", "compared": False,
                             "infrastructure": True,
                             "reason": f"the behaviour check failed to run: {error}"}]
                    eq_notes = ["the behaviour check failed before producing results"]
                report.notes += eq_notes
                # An `accept_changes` entry marks the one change it was added for: only
                # entries this pull request itself adds count, and only once that policy
                # change is approved. Every entry on the base is stale — the change it
                # marked already shipped — and is reported, never honoured.
                added = set((head.accept_changes if head else ()) or ()) - set(base.accept_changes or ())
                accepted_changes = added if policy == "head" else set()
                report.stale_changes = sorted(set(base.accept_changes or ()))
                for entry in report.behavior:
                    entry["accepted"] = entry["function"] in accepted_changes
                # Exact replay evidence is additive report data: compressed JSON,
                # never executable content. Keep every entry small enough to paste
                # into one PR comment command; oversized evidence is still visible
                # in `behavior` but says why no command was embedded.
                for entry in report.behavior:
                    evidence = (entry.get("evidence") or [None])[0]
                    if not (entry.get("compared") and entry.get("differences") and evidence):
                        continue
                    try:
                        payload = replay_mod.payload_for(entry["function"], evidence, extraction, active.crate,
                                             (base.crate if base else None) or active.crate)
                        replay_mod.validate(payload)
                        token = replay_mod.encode(payload)
                        if len(token) > replay_mod.MAX_TOKEN // 2:
                            raise replay_mod.ReplayError("the recorded input or effect trace is too large for a copyable command")
                        reproduction = {
                            "function": entry["function"], "payload": token,
                            "input": evidence.get("inputText"), "baseOutcome": evidence.get("baseOutcome"),
                            "headOutcome": evidence.get("headOutcome")}
                        if isinstance(evidence.get("minimization"), dict):
                            reproduction["minimization"] = evidence["minimization"]
                        report.reproductions.append(reproduction)
                    except Exception as error:
                        report.reproductions.append({
                            "function": entry["function"], "error": "exact replay evidence could not be embedded: "
                            + str(error), "input": evidence.get("inputText"),
                            "baseOutcome": evidence.get("baseOutcome"), "headOutcome": evidence.get("headOutcome")})
            report.timings["equivalence"] = equivalence_seconds

            for o in report.outcomes:
                if _integer_inputs((extraction.signatures or {}).get(o.function)):
                    o.inputs = "integers"

            # 3. The bridge: is the view the same as the JavaScript semantics, or only tested against Node?
            bridge_results, bridge_seconds, bridge_error = bridge_future.result()
            if bridge_error is not None:
                shutdown_pipeline()
                raise bridge_error
            report.functions = _bridge(report, extraction, active, work, [f for f in functions if f not in failures],
                                       bridge_timeout, bridge_budget, detail, results=bridge_results)
            for status in report.functions:
                status.warnings = func_warnings.get(status.function, [])
            pending = [o for o in pending if o.status == ERROR and not o.infrastructure]
            report.timings["bridge"] = bridge_seconds
            # 3b. The ratchet: a function proved on the base branch must not silently drop to
            # tested, unsupported, failed or removed. The base side is re-derived below.
            t0 = time.monotonic()
            budget = (None if bridge_budget is None
                      else max(0, bridge_budget - report.timings["bridge"]))
            report.downgrades, report.stale_accepts = _ratchet(
                report, base_checkout, head_checkout, base, active, work, functions,
                failures, vendor_dir, bridge_timeout, budget)
            if report.downgrades:
                report.timings["ratchet"] = round(time.monotonic() - t0, 1)
        if not (ws.root / "Proofs.lean").is_file():
            mark(UNPROVEN, f"no proofs found at `{active.proofs}`", only={o.theorem for o in pending})
            shutdown_pipeline()
            return report

        # 3. The contract must still elaborate against the new code.
        _, contract_build_seconds, contract_build_error = contract_future.result()
        audit_payload, _, audit_error = audit_future.result()
        audit = audit_payload[0] if audit_payload else None
        audit_execution_seconds = audit_payload[1] if audit_payload else 0.0
        contract_error = contract_build_error or audit_error
        contract_seconds = round(contract_prebuild_seconds + contract_build_seconds + audit_execution_seconds, 1)
        if contract_error is not None and not isinstance(contract_error, lean.ContractError):
            shutdown_pipeline()
            raise contract_error
        if contract_error is not None:
            error = contract_error
            contract_src = _contract_text(policy_checkout, active.lean)
            for o in pending:
                sig = (extraction.signatures or {}).get(o.function) or {}
                if sig.get("dbl") and "Js.Num" in claims.theorems(contract_src).get(o.theorem, {}).get("statement", ""):
                    o.status, o.reason = CONTRACT_STALE, (
                        f"`{o.function}` now needs binary64 numbers because of {sig['dbl']}; "
                        f"restate the contract on `Js.Dbl`")
                else:
                    o.status, o.reason = CONTRACT_STALE, (
                        "the protected contract no longer elaborates against this code; "
                        "a maintainer must update it:\n" + str(error))
            report.timings["contract"] = contract_seconds
            shutdown_pipeline()
            return report
        report.timings["contract"] = contract_seconds

        candidates = []
        for o in pending:
            item = audit[o.theorem]
            o.assumes = [model_names[n] for n in item.get("models", []) if n in model_names]
            if extraction.assumed:
                o.assumed = [f"{call}: {extraction.assumptions[call]}" for call in extraction.assumed.get(o.function, [])]
            if extraction.effects is not None and o.function in extraction.effects:
                o.effects = [f"{e}: {extraction.effect_text[e]}" for e in extraction.effects[o.function]]
                o.arguments_stable = list(extraction.arguments_relied.get(o.function, []))
                o.constants_stable = list((extraction.constants_relied or {}).get(o.function, []))
            if item.get("unsatisfiable_hypothesis"):
                o.status, o.reason = CONTRACT_STALE, (
                    f"a hypothesis of `{o.theorem}` can never hold ({item['unsatisfiable_hypothesis']}), "
                    f"so the statement is vacuous: it would prove for any version of `{o.function}`")
            elif not item["function_found"]:
                o.status, o.reason = UNSUPPORTED, f"`{o.function}` is not in the translated code"
            elif item["kind"] != "theorem":
                o.status, o.reason = CONTRACT_STALE, f"`{o.theorem}` is not a theorem in the contract"
            elif not item["conclusion_mentions_function"]:
                o.status, o.reason = CONTRACT_STALE, _no_conclusion_reason(o)
            elif set(item["function_axioms"]) - set(lean.PERMITTED_AXIOMS):
                extra = sorted(set(item["function_axioms"]) - set(lean.PERMITTED_AXIOMS))
                o.status, o.reason = UNSUPPORTED, (
                    f"`{o.function}` depends on code without a verified model: " + ", ".join(extra))
            else:
                candidates.append(o)
            if item.get("hypothesis_mentions_function"):
                o.warnings.append(f"a hypothesis of `{o.theorem}` mentions `{o.function}`, so the statement "
                                  "may assume what it should prove")
            if item.get("trivial_conclusion"):
                o.warnings.append(f"the conclusion of `{o.theorem}` is trivially true")
            if item.get("post_ignores_result"):
                o.warnings.append(f"the postcondition of `{o.theorem}` does not depend on the result, "
                                  "so it only restates facts about the inputs")
            if item.get("example_only"):
                o.scope = "example"
        for status in report.functions:
            per_function = [o for o in report.outcomes if o.function == status.function]
            if per_function and all(o.scope == "example" for o in per_function):
                status.warnings.append(
                    f"every guarantee for `{status.function.split('::')[-1]}` checks one fixed input "
                    "only; none covers the general case")

        first_proof_future = None
        first_proof_theorems = [o.theorem for o in candidates]
        if candidates:
            if speculative_first_future is not None:
                first_proof_future = speculative_first_future
                first_proof_theorems = speculative_first_theorems
            else:
                first_proof_future = pipeline_pool.submit(_timed_call, judge, first_proof_theorems)

        # 3b. Hypothesis witnesses (TypeScript): the comparison with Node
        #     already generated inputs of the right types. If the hypotheses
        #     of a guarantee hold on none of them, it may be vacuous: warn.
        if active.language == "typescript":
            inputs_file = work / "differential" / "inputs.json"
            witness = json.loads(inputs_file.read_text()) if inputs_file.is_file() else {}
            ts_file = work / "differential" / "inputs-ts.json"
            ts_inputs = json.loads(ts_file.read_text()) if ts_file.is_file() else {}
            checks = [(o.theorem, witness[o.function][:60]) for o in pending if witness.get(o.function)]
            vacuity_payload = None
            if vacuity_future is not None:
                vacuity_payload, _, vacuity_error = vacuity_future.result()
                if vacuity_error is not None:
                    shutdown_pipeline()
                    raise vacuity_error
            elif checks:
                t0 = time.monotonic()
                vacuity_payload = (lean.vacuity(ws, checks), witness, ts_inputs,
                                   round(time.monotonic() - t0, 1))
            if vacuity_payload is not None:
                vacuity_result, witness, ts_inputs, vacuity_execution_seconds = vacuity_payload
                verdicts, vacuity_errors = vacuity_result
                report.timings["vacuity"] = vacuity_execution_seconds
                for theorem in sorted(vacuity_errors):
                    report.notes.append(f"the hypothesis-witness check could not run for `{theorem}`: "
                                        f"{vacuity_errors[theorem]}")
                for o in pending:
                    results = verdicts.get(o.theorem, [])
                    excluded = _excluded_inputs(o, results, ts_inputs.get(o.function),
                                                witness.get(o.function))
                    if excluded:
                        o.excluded = sorted(excluded)
                        o.warnings.append(
                            f"the hypotheses of `{o.theorem}` exclude "
                            + ", ".join(f"`{e}`" for e in o.excluded)
                            + " — inputs the comparison can never satisfy")
                    # The warning is evidence-based: every generated input must
                    # decidably fail. An input the check "could not decide" may
                    # satisfy the hypotheses for all it knows, so it vetoes the
                    # warning rather than counting as failure evidence; a genuinely
                    # contradictory hypothesis is reported by the contract audit.
                    if (results and all(v["result"] == "unsatisfied" for v in results)):
                        first = next((i for i, v in enumerate(results) if v["result"] == "unsatisfied"), 0)
                        example = (ts_inputs.get(o.function) or [])[first] \
                            if first < len(ts_inputs.get(o.function) or []) else None
                        if example and len(example) > 200:
                            example = example[:200] + "…"
                        detail = f"; e.g. input {example} fails `{results[first].get('hypothesis', '?')}`" \
                            if example else f"; e.g. `{results[first].get('hypothesis', '?')}` fails"
                        o.strength.append(
                            f"no input satisfying the hypotheses of `{o.theorem}` was found among "
                            f"the {len(results)} generated inputs{detail}, so the comparison never "
                            "exercised the guarantee's conclusion")
                    elif (results and all(v["result"] in ("unknown", "unchecked") for v in results)):
                        # Not a strength finding: the tooling could not check, which says
                        # nothing about the guarantee. A note, so it can never block a
                        # pull request the way a genuine escape does.
                        report.notes.append(
                            f"the hypotheses of `{o.theorem}` ({o.target}/{o.guarantee}) could not "
                            f"be checked against any of the {len(results)} generated inputs")

        # 4. Judge the proofs. `ws` has only built trusted code; proof code
        # only ever runs in disposable copies of it.
        #   a. The comparator judges the proofs as submitted. If it accepts,
        #      every candidate is verified (the common case: one proof build).
        #   b. Otherwise, remove declarations that do not elaborate, judge what
        #      remains, and if that is rejected too, judge each theorem alone
        #      (in parallel) to attribute the failure.
        if first_proof_future is not None:
            first, first_proof_seconds, first_proof_error = first_proof_future.result()
            if first_proof_error is not None:
                shutdown_pipeline()
                raise first_proof_error
            candidate_theorems = [o.theorem for o in candidates]
            if first and not first.accepted and set(first_proof_theorems or ()) != set(candidate_theorems):
                retry_started = time.monotonic()
                first = judge(candidate_theorems)
                first_proof_seconds = round(first_proof_seconds + time.monotonic() - retry_started, 1)
        elif candidates:
            first_started = time.monotonic()
            first = judge([o.theorem for o in candidates])
            first_proof_seconds = round(time.monotonic() - first_started, 1)
        else:
            first, first_proof_seconds = None, 0.0
        proof_extra_started = time.monotonic()
        clean_proofs = None  # the Proofs build without failing declarations, when they had any
        prebuilt_input_digest = None
        if first and first.accepted:
            for o in candidates:
                o.status, o.reason = VERIFIED, ""
            candidates = []
        if candidates:
            trial = lean.clone(ws, work / "proofs-build")
            proof_entries = []
            removed = lean.build_proofs(
                trial, diagnostics=proof_entries,
                initial_evidence=first.proof_build_evidence if first is not None else None)
            if removed is not None:
                prebuilt_input_digest = lean.proof_input_digest(trial)
            if proof_entries:
                report.proof_diagnostics = proof_failure_diagnostics(proof_entries, report.outcomes)
            if removed:
                clean_proofs = trial
            if removed is None:
                for o in candidates:
                    o.status, o.reason = UNPROVEN, "the proofs do not build (see the job log)"
                candidates = []
            else:
                for o in list(candidates):
                    if o.theorem in removed:
                        o.status, o.reason = UNPROVEN, "the proof does not check:\n" + removed[o.theorem]
                        candidates.remove(o)
                if removed:
                    names = sorted(removed)
                    shown = ", ".join(f"`{_report_name(name)}`" for name in names[:PROOF_FAILURE_LIMIT])
                    more = f", and {len(names) - PROOF_FAILURE_LIMIT} more" if len(names) > PROOF_FAILURE_LIMIT else ""
                    report.notes.append("removed failing declarations from Proofs.lean: " + shown + more)
            if candidates and not removed:
                # The proofs build as submitted, so the first verdict stands
                # for the set; judge each theorem to attribute it.
                if len(candidates) == 1:
                    candidates[0].status, candidates[0].reason = UNPROVEN, first.reason
                else:
                    judge_each(candidates, trial, prebuilt_input_digest)
            elif candidates:
                verdict = judge([o.theorem for o in candidates], trial, prebuilt_input_digest)
                if verdict.accepted:
                    for o in candidates:
                        o.status, o.reason = VERIFIED, ""
                elif len(candidates) == 1:
                    candidates[0].status, candidates[0].reason = UNPROVEN, verdict.reason
                else:
                    judge_each(candidates, trial, prebuilt_input_digest)
        report.timings["proofs"] = round(first_proof_seconds + time.monotonic() - proof_extra_started, 1)

        # 5. Does a verified guarantee constrain the function it names? Plant
        #    small defects in the view; a proof that still builds against a
        #    mutant that changes observable behaviour does not rule out that
        #    behaviour: warn, don't fail (it may sit on paths the guarantee
        #    never meant to cover). Needs the generated inputs, so this is
        #    TypeScript-only.
        t0 = time.monotonic()
        verified = [o for o in report.outcomes if o.status == VERIFIED]
        inputs_file = work / "differential" / "inputs.json"
        inputs = (json.loads(inputs_file.read_text()) if active.language == "typescript"
                  and inputs_file.is_file() else {})
        deadline = time.monotonic() + mutation.BUDGET
        committed_escapes = {}
        if verified and active.language == "typescript" and extraction is not None:
            # Committed mutants run first, on the shared mutation budget.
            chosen = mutants_mod.active(
                {} if report.first_adoption else mutants_mod.discover(base_checkout, base.lean),
                mutants_mod.discover(head_checkout, head.lean) if head is not None else {},
                "head" if report.first_adoption else policy)
            if chosen:
                by_function = {}
                for o in verified:
                    by_function.setdefault(o.function, []).append(o.theorem)
                ctx = mutants_mod.Context(
                    head_checkout=head_checkout, base_checkout=None if report.first_adoption else base_checkout,
                    package_rel=active.crate, base_package_rel=base.crate, work=work / "committed-mutants",
                    ws=ws, extraction=extraction, functions=functions, verified=by_function,
                    policy_checkout=policy_checkout, assumes=active.assumes, effects=active.effects,
                    vendor_dir=vendor_dir, proofs_from=clean_proofs, jobs=PARALLEL_JUDGES,
                    literals=_literals(report.outcomes))
                ctx.work.mkdir()
                report.mutants = mutants_mod.run(chosen, ctx, deadline)
                for m in report.mutants:
                    if m["outcome"] == mutants_mod.SURVIVED:
                        m["plain"] = mutants_mod.plain(m)
                        m["kind"] = "committed"
                        for o in verified:
                            if o.function == m["function"]:
                                committed_escapes.setdefault(o.theorem, []).append(m)
                tally = mutants_mod.counts(report.mutants)
                report.notes.append("committed mutants: " + ", ".join(
                    f"{n} {k}" for k, n in tally.items() if n))
        if verified and inputs and mutation.BUDGET > 0:
            module_text = (ws.root / f"{ws.crate_module}.lean").read_text()
            # Default: sweep only guarantees whose statement is new or changed
            # against the trusted contract — a human has to re-judge those
            # anyway, and an unchanged contract on unchanged code replants the
            # same defects. PROOFCI_MUTATION_FULL sweeps everything.
            # Compare the two checkouts' contracts (under `policy="head"` the
            # trusted copy is the head one, so this still finds what changed);
            # comments are masked so comment-only edits don't trigger a sweep.
            # On a first adoption every guarantee counts as new, so the base
            # has no trusted contract to compare statements against.
            base_statements = ({} if report.first_adoption
                               else claims.theorems(_contract_text(base_checkout, base.lean)))
            head_statements = claims.theorems(_contract_text(head_checkout, active.lean))
            suspects = mutation_suspects(verified, base_statements, head_statements)
            escaped, planted = {}, {}
            if suspects:
                defs = {o.function: lean_names.get(o.function, lean_function(o.function)) for o in suspects}
                skipped = []
                planted_details = {}
                escaped, planted = mutation.check(ws, work, module_text, inputs, defs,
                                                  PARALLEL_JUDGES, suspects, verified,
                                                  sigs=extraction.signatures,
                                                  deadline=deadline, skipped=skipped,
                                                  details=planted_details)
                for function, count in sorted(collections.Counter(skipped).items()):
                    report.notes.append(f"the mutation budget (PROOFCI_MUTATION_BUDGET) ran out "
                                        f"before {count} planted defects in `{function}` were tried")
            for o in suspects:
                if not inputs.get(o.function):
                    o.strength.append(
                        f"the mutation check could not exercise `{o.theorem}`: the comparison with "
                        f"Node generated no inputs for `{o.function}`")
                elif not planted.get(o.function) and not any(
                        m["function"] == o.function and m["outcome"] == mutants_mod.KILLED
                        for m in report.mutants):
                    o.strength.append(
                        f"the mutation check planted 0 defects in `{o.function}` (no mutation "
                        f"operator matched the translated code), so `{o.theorem}` was not "
                        "exercised against planted bugs")
                short = o.function.split("::")[-1]
                for m in escaped.get(o.theorem, []):
                    o.strength.append(
                        f"`{o.theorem}` still verifies with a planted defect in `{o.function}`; "
                        f"it would also pass if `{short}` {m['plain']} — tighten it, "
                        "or confirm this path is meant to be uncovered")
            for theorem, found in escaped.items():
                committed_escapes.setdefault(theorem, [])[:0] = found
            total = sum(planted.values())
            if total:
                report.notes.append(f"planted {total} defects in the translated code to test the "
                                    "verified guarantees")
        for o in verified:
            # Structured evidence feeds contract quality directly. Committed
            # mutants and the planted sweep both count; only conclusive
            # behavioural mutants do. A mutant killed only by another theorem
            # is tested here, but survived rather than killed for this theorem.
            for m in report.mutants:
                if m.get("function") != o.function or m.get("outcome") not in (mutants_mod.KILLED, mutants_mod.SURVIVED):
                    continue
                o.mutants_tested += 1
                killers = m.get("killed_by")
                if m.get("outcome") == mutants_mod.SURVIVED:
                    o.mutants_survived += 1
                elif not isinstance(killers, list) or not killers or o.theorem in killers:
                    o.mutants_killed += 1
                else:
                    # Another theorem rejected it. For this theorem's quality
                    # evidence it is still a survivor: the mutant is exactly a
                    # behavioural defect this statement did not constrain.
                    o.mutants_survived += 1
            planted_row = planted_details.get((o.function, o.theorem)) if "planted_details" in locals() else None
            if planted_row:
                o.mutants_tested += planted_row["tested"]
                o.mutants_killed += planted_row["killed"]
                o.mutants_survived += planted_row["survived"]
            short = o.function.split("::")[-1]
            for m in committed_escapes.get(o.theorem, []):
                if m.get("outcome") == mutants_mod.SURVIVED:
                    o.strength.append(
                        f"`{o.theorem}` still verifies with the committed mutant `{m['name']}` of "
                        f"`{o.function}`; it would also pass if `{short}` {m['plain']} — tighten it, "
                        "or confirm this path is meant to be uncovered")
        report.escapes = [{"guarantee": f"{o.target}/{o.guarantee}", "theorem": o.theorem,
                           "function": o.function,
                           "accepts": [f"`{o.function.split('::')[-1]}` {m['plain']}"
                                      for m in committed_escapes[o.theorem]],
                           "defects": [{"kind": m.get("kind", "committed"), "line": m.get("line"),
                                        "ts": m["ts"], "src": m["src"],
                                        "desc": m.get("desc", f"committed mutant `{m.get('name')}`")}
                                       | ({"mutant": m["mutant"]} if m.get("mutant") else {})
                                       for m in committed_escapes[o.theorem]]}
                          for o in verified if o.theorem in committed_escapes]
        report.timings["mutation"] = round(time.monotonic() - t0, 1)
        shutdown_pipeline()
    if active.language == "typescript":
        for o in report.outcomes:
            if o.status == UNPROVEN and o.reason and not o.reason.startswith("no proofs found"):
                o.reason += ("\nIf the code changed, its translation changed with it. Compare "
                             "`proofci dev --show` with the proof: either the proof needs to follow the code, "
                             "or the change broke what the guarantee says.")
    report.timings["total"] = round(time.monotonic() - started, 1)
    return report


LITERAL_NUMBER = re.compile(r"(?<![\w.])(-?\d{1,15})(?![\w.])")
LITERAL_STRING = re.compile(r'"([^"\\]{0,80})"')
MAX_LITERALS = 16


def _literals(outcomes):
    """Numbers and strings named in each function's contract statements — the
    literals a hypothesis may pin down (`offset = 20`, `query.tag = "a"`), fed
    to the input generator so such hypotheses actually get exercised."""
    literals = {}
    for o in outcomes:
        if not o.statement:
            continue
        entry = literals.setdefault(o.function, {"numbers": [], "strings": []})
        for value in LITERAL_NUMBER.findall(o.statement):
            if len(entry["numbers"]) < MAX_LITERALS and int(value) not in entry["numbers"]:
                entry["numbers"].append(int(value))
        for value in LITERAL_STRING.findall(o.statement):
            if len(entry["strings"]) < MAX_LITERALS and value not in entry["strings"]:
                entry["strings"].append(value)
    return literals


def _integer_inputs(signature):
    """Whether the signature's inputs are generated as safe integers only (`Js.Num`):
    a `number` — or a generic instantiated at `number` — anywhere in the parameter
    types. `double`-modelled inputs don't count: those already cover fractions."""
    found = False

    def has(node):
        nonlocal found
        if isinstance(node, dict):
            if node.get("kind") in ("number", "generic"):
                found = True
            else:
                for key, value in node.items():
                    # `declared` is the generic type's pre-substitution template: for `Box<string>`
                    # it still holds the generic placeholder while the input itself is a string.
                    if key != "declared":
                        has(value)
        elif isinstance(node, list):
            for item in node:
                has(item)

    for param in (signature or {}).get("params", []):
        has(param)
    return found


# The boundary values the input generator always draws first (differential.mjs
# `edgeValues`, plus the safe-integer extremes). A hypothesis ruling one of them
# out is labelled — a precondition like `d ≠ 0` is legitimate, but the report
# should say what inputs the guarantee never covers rather than let a spec
# quietly exclude a production input (the Silo case).
BOUNDARY_VALUES = (0, 1, -1, 0.5, "", "a", False, True, None,
                   9007199254740991, -9007199254740991, [], {})


def _dbl_value(lean):
    """The TypeScript spelling of a `(Js.Dbl.lit 0x…)` argument, or None.
    inputs-ts.json serializes NaN and ±Infinity as null; the Lean literal keeps
    the real bits, so an excluded double is labelled with the value it was."""
    if not isinstance(lean, str):
        return None
    m = re.fullmatch(r"\(?\s*Js\.Dbl\.lit 0x([0-9a-fA-F]+)\s*\)?", lean)
    if not m:
        return None
    value = struct.unpack(">d", int(m.group(1), 16).to_bytes(8, "big"))[0]
    if math.isnan(value):
        return "NaN"
    if math.isinf(value):
        return "Infinity" if value > 0 else "-Infinity"
    return "0" if value == 0 else repr(value)


def _excluded_inputs(o, results, inputs, lean_inputs=None):
    """`name = value` pairs a hypothesis of `o.theorem` rules out on the
    generated boundary inputs. `results` parallels `inputs` (the JS argument
    vectors); an `unsatisfied` verdict names the hypothesis that failed, and
    the input binders it mentions give the excluded argument's position.
    `lean_inputs` is the Lean spelling of the same cases (inputs.json), used
    to tell `null` from the non-finite doubles it serializes as."""
    if not results or not inputs or not o.statement:
        return []
    binders = claims.arguments(o.statement)
    if not binders:
        return []
    positions = {name: i for i, name in enumerate(binders)}
    excluded = set()
    for i, verdict in enumerate(results):
        if i >= len(inputs) or verdict.get("result") != "unsatisfied":
            continue
        hypothesis = verdict.get("hypothesis") or ""
        mentioned = [name for name in binders
                     if re.search(rf"(?<![\w.]){re.escape(name)}(?![\w'])", hypothesis)]
        # Only a hypothesis over one input attributes the exclusion to it; a
        # joint condition (`amount * rate ≤ …`) pins the pair, not a value.
        if len(mentioned) != 1:
            continue
        name = mentioned[0]
        args = inputs[i]
        if isinstance(args, str):
            # inputs-ts.json stores each case as a JSON-encoded string
            try:
                args = json.loads(args)
            except json.JSONDecodeError:
                continue
        if not isinstance(args, list) or positions[name] >= len(args):
            continue
        value = args[positions[name]]
        if value is None:
            lean_args = (lean_inputs or [])
            lean = lean_args[i][positions[name]] \
                if i < len(lean_args) and positions[name] < len(lean_args[i]) else None
            dbl = _dbl_value(lean)
            if dbl is not None:
                # Non-finite boundary inputs a finiteness hypothesis rules out.
                excluded.add(f"{name} = {dbl}")
            elif lean == "none":
                # The optional's nothing value — `null` or `undefined` in the
                # signature, `none` on the Lean side.
                excluded.add(f"{name} = none")
            elif lean is None or "Dbl.lit" not in lean:
                excluded.add(f"{name} = null")
        elif any(value == boundary and type(value) is type(boundary)
                 for boundary in BOUNDARY_VALUES):
            excluded.add(f"{name} = {json.dumps(value)}")
    return sorted(excluded)


def _no_conclusion_reason(o):
    """Why `∀ r, f x = ok r → P r` is rejected and which shapes are accepted."""
    return (f"the conclusion of `{o.theorem}` does not mention `{o.function}`, "
            "so it would not constrain the implementation. A shape like "
            f"`∀ r, {o.function} x = ok r → P r` puts the call in a hypothesis and the "
            "`∀`/`→` telescope into binders — the conclusion is just `P r`. "
            "State the guarantee so the function appears in the conclusion: "
            f"`{o.function} x ⦃ r => P r ⦄` (total correctness), "
            f"`{o.function} x = ok <expr>` (a spec equation), "
            f"`¬∃ r, {o.function} x = ok r ∧ P r`, or `{o.function} x ≠ ok <bad>` "
            "(the last two are satisfied by an always-fail implementation — "
            "pair them with a guarantee that it returns ok). "
            "Write the real statement in the contract file (`Contract.lean`)")


def _contract_text(checkout: Path, lean_dir: str):
    """The contract's Lean sources as one text (Contract.lean plus Contract/**)."""
    root = checkout / lean_dir
    files = [root / "Contract.lean"]
    if (root / "Contract").is_dir():
        files += sorted((root / "Contract").rglob("*.lean"))
    return "\n".join(p.read_text() for p in files if p.is_file())


def _attach(report):
    """Record on each guarantee how its function's view stands."""
    by_function = {f.function: f for f in report.functions}
    for f in report.functions:
        f.guarantees = [f"{o.target}/{o.guarantee}" for o in report.outcomes if o.function == f.function]
    for o in report.outcomes:
        if o.function in by_function:
            o.bridge = by_function[o.function].status
            o.node_cases = by_function[o.function].node_cases
            o.not_compared = by_function[o.function].not_compared or None


def _function_warnings(head_checkout, package_rel, extraction, functions, failures):
    """Per-function trust notes a human should see next to the bridge status:
    an export nothing else in the package imports or calls (a proof about a
    copy covers dead code), and a non-exported target — Node generated no
    inputs for it, so the strength checks could not exercise it. Conservative:
    the scanner only warns on certainty, so a missing entry means unknown."""
    live = [f for f in functions if f not in failures]
    warned = {f: [] for f in live}
    for f in typescript.uncalled(head_checkout, package_rel, live):
        warned[f].append(f"nothing in the repository calls `{f.rsplit('::', 1)[-1]}`; "
                         "these guarantees don't cover shipped code")
    for f in live:
        if not (extraction.signatures or {}).get(f, {}).get("exported", True):
            warned[f].append(f"`{f.rsplit('::', 1)[-1]}` is not exported, so the comparison with "
                             "Node generated no inputs for it — the strength checks could not "
                             "exercise it")
    return {f: w for f, w in warned.items() if w}


def _assumptions(extraction, function):
    """What a function's view rests on besides its own code: assumed outside calls and the
    declared effects (and services) it uses, in words."""
    found = [f"assumed outside call `{call}`: {(extraction.assumptions or {}).get(call, '')}".rstrip(": ")
             for call in (getattr(extraction, "assumed", None) or {}).get(function, [])]
    services = {s.get("id") for s in getattr(extraction, "service_list", None) or []}
    texts = getattr(extraction, "effect_text", None) or {}
    for e in (getattr(extraction, "effects", None) or {}).get(function, []):
        kind = "service" if e in services else "effect"
        found.append(f"declared {kind} `{e}`" + (f": {texts[e]}" if e in texts else ""))
    return found


def _not_compared(cases, skipped):
    """Why a function with no agreeing Node comparison compared nothing."""
    if skipped:
        return skipped
    if cases.get("failed"):
        return (f"none of its {cases['failed']} generated inputs could be written in the model "
                "(they left the safe-integer model)")
    if cases.get("skipped"):
        return "every case produced an unmodelled Node outcome"
    return "no input was generated for it"


def _node_evidence(statuses, detail, extraction):
    """Record on each function how many Node comparisons ran for it, why none did, and what
    it assumes — the report never calls a function compared with Node when none ran."""
    cases = (detail or {}).get("cases") or {}
    skipped = (detail or {}).get("skipped") or {}
    for status in statuses:
        status.assumptions = _assumptions(extraction, status.function)
        status.node = cases.get(status.function)
        if status.node is None and detail is not None:
            status.node = dict.fromkeys(("agree", "differ", "failed", "skipped"), 0)
        if status.node is not None and not status.node.get("agree"):
            status.not_compared = _not_compared(status.node, skipped.get(status.function))


def _bridge(report, extraction, active, work, functions, timeout, budget, detail=None, results=None):
    """Bridge every translated function and block the guarantees that depend on one whose status the
    policy doesn't accept. Returns the per-function statuses."""
    if results is None:
        results = bridge.run(extraction, work, functions, timeout, budget)
    _node_evidence([results[f] for f in functions], detail, extraction)
    for f in functions:
        status = results[f]
        refused = None
        if status.status == bridge.FAILED:
            refused = status.reason
        elif status.status == bridge.TESTED and active.bridge_required(f):
            node = (f"Its view is not proved to match JavaScript and was not compared with Node: {status.not_compared}."
                    if status.not_compared else
                    "Its view is only tested against Node"
                    + (f" ({status.node_cases} agreeing cases)" if status.node_cases is not None else "")
                    + ", not proved to match JavaScript.")
            refused = ("`require_bridge` is set in proofci.yaml, and the bridge theorem for this function did not check "
                       f"({status.reason}). " + node)
        if refused:
            for o in report.outcomes:
                if o.function == f and o.status == ERROR:
                    o.status, o.reason = UNSUPPORTED, refused
    ordered = [results[f] for f in functions]
    report.functions = ordered
    _attach(report)
    return ordered


# Dependency declarations and manager config a pull request can rewrite to change what
# the base re-check sees; any of them changing makes a non-proved base result inconclusive.
_DEP_FILES = ("package.json", "package-lock.json", "npm-shrinkwrap.json", "yarn.lock",
              "pnpm-lock.yaml", "pnpm-workspace.yaml") + tuple(sorted(typescript.CONFIG_FILES))

# Bridge reasons that mean the check never reached a verdict, which is no evidence either way.
_INCOMPLETE = ("time budget", "did not finish", "could not be run", "out of memory",
               "is not installed", "generator failed")


def _incomplete(reason):
    return any(m in (reason or "") for m in _INCOMPLETE)


def _deps_changed(base_checkout, head_checkout, package_rel):
    """Any dependency file changed between the base and head checkouts, in the package
    directory or an ancestor of it — the vendored install reads the nearest lockfile and
    manager config at or above the package (see typescript.find_lockfile/CONFIG_FILES)."""
    root = base_checkout.resolve()
    directory = (root / package_rel).resolve()
    while root in (directory, *directory.parents):
        rel = directory.relative_to(root)
        for name in _DEP_FILES:
            old, new = directory / name, head_checkout / rel / name
            if old.is_file() != new.is_file() or (old.is_file() and old.read_bytes() != new.read_bytes()):
                return True
        if directory == root:
            break
        directory = directory.parent
    return False


def _base_statuses(base_checkout, base, work, functions, vendor_dir, timeout, budget, now,
                   deps_changed):
    """Bridge status of each of `functions` on the base checkout, re-derived with the same
    toolchain. `proved`, `tested` or `failed` are verdicts; "not proved" only for a function
    whose file does not exist on the base, or — when the pull request left the dependency
    files untouched — for one the base could not translate, which could not have been proved
    there either. Everything else is "unknown": a base result the pull request's vendored
    dependencies or budget could influence, or one that never reached a verdict, can hide a
    proved function, so it blocks like a downgrade. The comparison with Node is skipped on
    purpose: it can only turn a status into `failed`, never into or out of `proved`."""
    sub = work / "base-check"
    sub.mkdir(exist_ok=True)
    missing = {f for f in functions
               if not (base_checkout / base.crate / f.rsplit("::", 1)[0]).is_file()}
    todo = [f for f in functions if f not in missing]
    statuses = dict.fromkeys(missing, "not proved")
    if not todo:
        return statuses
    try:
        extraction = typescript.extract(base_checkout, base.crate, sub, todo, base_checkout,
                                        base.assumes, vendor_dir, base.effects)
    except Exception:
        statuses.update(dict.fromkeys(todo, "unknown"))
        return statuses
    inconclusive = "unknown" if deps_changed else "not proved"
    statuses.update(dict.fromkeys(extraction.failures, inconclusive))
    todo = [f for f in todo if f not in extraction.failures]
    if not todo:
        return statuses

    inputs = sub / "inputs"
    inputs.mkdir(exist_ok=True)
    files, reasons = bridge.generate(extraction, todo, inputs)
    statuses.update(dict.fromkeys(reasons, inconclusive))
    for function, name in files.items():
        head_file = work / "bridge" / name
        if head_file.is_file() and head_file.read_bytes() == (inputs / name).read_bytes():
            # Byte-identical bridge input: the base result is the head result. A finished
            # head run means the function was not proved on the base either; a head run
            # that timed out is inconclusive, and re-checking it can only time out again.
            statuses[function] = "not proved" if not _incomplete(now[function][1]) else "unknown"
    todo = [f for f in files if f not in statuses]
    results = bridge.run(extraction, sub, todo, timeout, budget) if todo else {}
    for function, status in results.items():
        if status.status != bridge.PROVED and (deps_changed or _incomplete(status.reason)):
            statuses[function] = "unknown"
        else:
            statuses[function] = status.status
    return statuses


def _downgrades(now, was, accepted):
    """One entry per function not proved here that was proved on the base (or whose base
    status could not be determined — fail closed). `now` maps function -> (status, reason)."""
    out = []
    for function in sorted(now):
        status, reason = now[function]
        if status == bridge.PROVED:
            continue
        if was.get(function) == bridge.PROVED:
            out.append({"function": function, "was": bridge.PROVED, "now": status,
                        "reason": reason or "the bridge no longer proves this function",
                        "accepted": function in accepted})
        elif was.get(function) == "unknown":
            out.append({"function": function, "was": "unknown", "now": status,
                        "reason": "the base branch could not be checked, so whether this function "
                                  "was proved there is unknown", "accepted": function in accepted})
    return out


def _ratchet(report, base_checkout, head_checkout, base, active, work, functions, failures,
             vendor_dir, bridge_timeout, bridge_budget):
    """Downgrades of functions the base branch had proved (see `_downgrades`).

    Only functions still named by a target are compared: a function whose target was removed
    is a policy change, judged like every other one. The base statuses come from re-running
    the same toolchain on the base checkout — trusted inputs, never the pull request's view
    of them — and only for the functions that could be a downgrade."""
    tracked = {t.function for t in base.targets} & set(functions)
    now = {}
    for status in report.functions:
        if status.function in tracked:
            now[status.function] = (status.status, status.reason)
    for function, reason in failures.items():
        if function in tracked:
            head, _ = typescript.split_hint(reason)
            now[function] = ("unsupported", head.strip())
    for function in tracked - set(now):
        now[function] = ("removed", "the function is not in the pull request's code")
    todo = sorted(f for f, (status, _) in now.items() if status != bridge.PROVED)
    accepted = set(active.accept_downgrades or ())
    if not todo:
        return [], sorted(accepted)
    deps_changed = _deps_changed(base_checkout, head_checkout, base.crate)
    was = _base_statuses(base_checkout, base, work, todo, vendor_dir, bridge_timeout,
                         bridge_budget, now, deps_changed)
    downgrades = _downgrades({f: now[f] for f in todo}, was, accepted)
    return downgrades, sorted(accepted - {d["function"] for d in downgrades})


def fetch(base_checkout: Path, head_checkout: Path, vendor_dir: Path, policy="base"):
    """Vendor the candidate's crates.io dependencies (the step with network)."""
    active = (_manifest_or_none(head_checkout) if policy == "head"
              else _manifest_or_none(base_checkout) or _manifest_or_none(head_checkout))
    if active is None:
        raise ConfigError(f"{manifest_mod.MANIFEST_NAME} not found in {head_checkout}")
    if active.language == "typescript":
        # Package declarations are installed for the type checker; no package code runs.
        # The base's packages go under `base/` too — a pull request that upgrades a
        # dependency must not have the base compared under the upgraded package.
        with tempfile.TemporaryDirectory(prefix="proofci-fetch-", dir=vendor_dir) as tmp:
            tmp = Path(tmp)

            def install_base():
                try:
                    base = _manifest_or_none(base_checkout)
                    typescript.install(base_checkout, (base or active).crate, vendor_dir / "base", tmp / "base")
                except Exception:
                    shutil.rmtree(vendor_dir / "base", ignore_errors=True)
                    (vendor_dir / "base").mkdir(parents=True, exist_ok=True)
                    (vendor_dir / "base" / typescript.INDEX).write_text(json.dumps({"error": "dependencies could not be installed"}))

            with ThreadPoolExecutor(max_workers=2, thread_name_prefix="proofci-fetch") as installs:
                head_install = installs.submit(typescript.install, head_checkout, active.crate, vendor_dir, tmp)
                base_install = installs.submit(install_base)
                head_install.result()
                base_install.result()
        return
    with tempfile.TemporaryDirectory(prefix="proofci-fetch-") as tmp:
        extract.fetch(head_checkout, active.crate, vendor_dir, Path(tmp))


def lean_function(rust_path: str):
    """`ledger::calculate_fee` -> `ledger.calculate_fee` (Aeneas naming)."""
    return ".".join(rust_path.split("::"))

