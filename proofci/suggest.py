"""`proofci suggest`: ranked, advisory guarantee candidates.

The command never edits an adoption. It reads the translator's type/signature
metadata and proposes theorem statements in the exact shapes the contract
checker accepts. The statements are hypotheses about intent, not truth: domain
preconditions especially must be reviewed before a human or agent adopts one.
"""

import json
import re
import sys
import tempfile
from pathlib import Path

from . import check as check_mod
from . import init as init_mod
from . import manifest as manifest_mod
from . import typescript

STRENGTH_ORDER = {"high": 0, "medium": 1, "low": 2}
MAX_DEFAULT_TARGETS = 20

_IDENTIFIER = re.compile(r"^[A-Za-z_$][A-Za-z0-9_$]*$")
_TS_TARGET = re.compile(r"^(?!/)(?!.*\.\.)[A-Za-z0-9_./-]+\.(?:ts|tsx|mts|cts)::[A-Za-z_$][A-Za-z0-9_$]*$")
_LEAN_RESERVED = {
    "abbrev", "axiom", "by", "constant", "def", "end", "example", "in", "inductive",
    "instance", "namespace", "opaque", "open", "section", "structure", "theorem", "where",
}
_NONNEGATIVE_NAMES = (
    "amount", "balance", "cost", "fee", "price", "qty", "quantity", "subtotal",
    "total", "value", "cents", "satoshis", "principal",
)
_BPS_NAMES = ("bps", "basispoints", "basis_points")
_VALIDATION_NAMES = ("valid", "validate", "isvalid", "is_valid", "eligible", "allowed", "can", "is", "has")
_FILTER_NAMES = ("filter", "select", "take", "drop", "unique", "dedup")
_IDEMPOTENT_NAMES = ("trim", "normalize", "normalise", "canonical", "sort", "unique", "dedup", "clamp")
_LENGTH_NAMES = ("map", "sort", "reverse", "rotate")
_SUM_NAMES = ("sum", "total", "subtotal", "accumulate")
_FINANCIAL_NAMES = ("fee", "tax", "amount", "total", "price", "cost", "balance", "payout", "refund", "transfer")
_CONSERVATION_FIELD_NAMES = ("from", "to", "source", "destination", "balance", "available", "credit", "debit", "amount", "total", "quantity", "qty")
_ID_FIELD = re.compile(r"(^id$|(^|[A-Z_])id$|_id$|uuid|key)", re.I)


def _desc(node):
    """Signature descriptors are direct in current metadata; older fixtures nest them."""
    if isinstance(node, dict) and "kind" not in node and isinstance(node.get("type"), dict):
        return node["type"]
    return node if isinstance(node, dict) else {}


def _kind(node):
    return _desc(node).get("kind")


def _qualified(name):
    if not name:
        return None
    if name.startswith("_root_."):
        return name
    return "_root_." + name if "." in name else name


def lean_type(node):
    """The Lean type of a signature descriptor, or None when no safe suggestion shape is known."""
    node = _desc(node)
    kind = node.get("kind")
    if kind == "number":
        return "Js.Num"
    if kind == "bigint":
        return "Int"
    if kind == "boolean":
        return "Bool"
    if kind == "string":
        return "Js.Str"
    if kind == "double":
        return "Js.Dbl"
    if kind == "array":
        inner = lean_type(node.get("item"))
        return f"(List {inner})" if inner else None
    if kind == "optional":
        inner = lean_type(node.get("inner"))
        return f"(Option {inner})" if inner else None
    if kind in ("record", "enum", "tagged", "recursive"):
        return _qualified(node.get("lean"))
    if kind in ("unit", "void"):
        return "Unit"
    return None


def _canonical(node):
    """Shape key with names/provenance removed, for input/output type equality."""
    node = _desc(node)
    if not node:
        return None
    keep = {}
    for key, value in node.items():
        if key in ("declared", "args", "params"):
            continue
        if isinstance(value, dict):
            keep[key] = _canonical(value)
        elif isinstance(value, list):
            keep[key] = [_canonical(item) if isinstance(item, dict) else item for item in value]
        else:
            keep[key] = value
    return keep


def _same_type(left, right):
    return _canonical(left) == _canonical(right)


def _matching_bracket(text, open_at):
    pairs = {"(": ")", "[": "]", "{": "}"}
    opening = text[open_at]
    closing = pairs[opening]
    depth = 0
    quote = None
    escape = False
    for index in range(open_at, len(text)):
        char = text[index]
        if quote:
            if escape:
                escape = False
            elif char == "\\":
                escape = True
            elif char == quote:
                quote = None
            continue
        if char in ('"', "'", "`"):
            quote = char
        elif char == opening:
            depth += 1
        elif char == closing:
            depth -= 1
            if depth == 0:
                return index
    return -1


def _split_top(text, separator=","):
    parts, start, depth = [], 0, 0
    quote = None
    escape = False
    for index, char in enumerate(text):
        if quote:
            if escape:
                escape = False
            elif char == "\\":
                escape = True
            elif char == quote:
                quote = None
            continue
        if char in ('"', "'", "`"):
            quote = char
        elif char in "([{<":
            depth += 1
        elif char in ")]}>":
            depth = max(0, depth - 1)
        elif char == separator and depth == 0:
            parts.append(text[start:index])
            start = index + 1
    parts.append(text[start:])
    return parts


def _top_level_colon(text):
    depth = 0
    for index, char in enumerate(text):
        if char in "([{<":
            depth += 1
        elif char in ")]}>":
            depth = max(0, depth - 1)
        elif char == ":" and depth == 0:
            return index
    return -1


def _lean_identifier(name, fallback):
    name = re.sub(r"[^A-Za-z0-9_']", "_", name or "")
    if not name or not re.match(r"^[A-Za-z_]", name) or name in _LEAN_RESERVED:
        name = fallback
    return name


def parameter_names(source_text, function_name, count):
    """Best-effort simple parameter names from TypeScript source.

    Lean theorem binders are positional, so these names need only be readable;
    destructured/rest/unsupported shapes fall back to type-based names.
    """
    found = []
    if source_text and function_name:
        # Both `export function f(...)` and `export const f = (...) =>` put the
        # first parenthesized list directly after the function's name/equals.
        pattern = re.compile(
            rf"export\s+(?:async\s+)?(?:function\s+{re.escape(function_name)}\s*|"
            rf"const\s+{re.escape(function_name)}\s*=\s*(?:async\s*)?)\(")
        match = pattern.search(source_text)
        if match:
            open_at = match.end() - 1
            close_at = _matching_bracket(source_text, open_at)
            if close_at > open_at:
                for raw in _split_top(source_text[open_at + 1:close_at]):
                    item = raw.strip()
                    if not item or item.startswith("...") or item.startswith(("{", "[")):
                        found.append(None)
                        continue
                    colon = _top_level_colon(item)
                    head = item[:colon if colon >= 0 else None].strip()
                    head = head.split("=", 1)[0].strip().rstrip("?").strip()
                    found.append(head if _IDENTIFIER.fullmatch(head) else None)
    if len(found) < count:
        found += [None] * (count - len(found))
    return found[:count]


def _fallback_name(node, index, taken):
    kind = _kind(node)
    if kind == "array":
        base = "xs"
    elif kind == "record":
        base = "input"
    elif kind == "string":
        base = "s"
    elif kind == "boolean":
        base = "flag"
    elif kind == "optional":
        base = "opt"
    else:
        base = "x"
    candidate = base if index == 0 or base not in taken else f"{base}{index + 1}"
    while candidate in taken:
        candidate += "_"
    return candidate


def _params(signature, source_text=None):
    raw = [_desc(p) for p in (signature or {}).get("params") or []]
    names = parameter_names(source_text, (signature or {}).get("name"), len(raw))
    taken = set()
    params = []
    for index, node in enumerate(raw):
        fallback = _fallback_name(node, index, taken)
        name = _lean_identifier(names[index] or "", fallback)
        if name in taken:
            name = fallback
        suffix = 2
        while name in taken:
            name = f"{fallback}{suffix}"
            suffix += 1
        taken.add(name)
        params.append({"name": name, "desc": node, "kind": _kind(node), "type": lean_type(node)})
    return params


def _snake(name):
    return init_mod._snake(name or "target")


def _function_term(signature):
    return _qualified((signature or {}).get("lean") or (signature or {}).get("name") or "target")


def _value_expr(node, var):
    kind = _kind(node)
    if kind == "number":
        return f"{var}.val"
    if kind == "bigint":
        return var
    return None


def _numeric(node):
    return _kind(node) in ("number", "bigint")


def _optional_inner(node):
    node = _desc(node)
    return _desc(node.get("inner")) if node.get("kind") == "optional" else node


def _record_fields(node):
    node = _desc(node)
    return node.get("fields") or [] if node.get("kind") == "record" else []


def _field_access(var, field):
    return f"{var}.{field.get('lean') or field.get('name')}"


def _field_value(var, field):
    return _value_expr(field.get("type"), _field_access(var, field))


def _sum_expr(terms):
    if not terms:
        return None
    result = terms[0]
    for term in terms[1:]:
        result = f"{result} + {term}"
    return result


def _norm_name(name):
    return re.sub(r"[^a-z0-9]", "", (name or "").lower())


def _is_bps(name):
    compact = _norm_name(name)
    return any(marker in compact for marker in _BPS_NAMES)


def _is_nonnegative_named(name):
    compact = _norm_name(name)
    return any(marker in compact for marker in _NONNEGATIVE_NAMES) or _is_bps(name)


def _domain_hypotheses(params, start=0):
    hypotheses = []
    index = start
    for param in params:
        if not _numeric(param["desc"]) or not _is_nonnegative_named(param["name"]):
            continue
        value = _value_expr(param["desc"], param["name"])
        condition = f"0 ≤ {value}"
        if _is_bps(param["name"]):
            condition += f" ∧ {value} ≤ 10000"
        hypotheses.append((f"hdomain{index}", condition))
        index += 1
    return hypotheses


def _doc(text):
    return " ".join(str(text).replace("-/", "- /").split())


def _theorem(signature, suffix, title, params, hypotheses, body):
    base = _snake((signature or {}).get("name"))
    theorem = re.sub(r"[^A-Za-z0-9_']", "", f"{base}_{suffix}")
    if not re.match(r"^[A-Za-z_]", theorem):
        theorem = "spec_" + theorem
    binders = "".join(f" ({p['name']} : {p['type']})" for p in params)
    binders += "".join(f" ({name} : {condition})" for name, condition in hypotheses)
    contract = (f"/-- {_doc(title)} -/\n"
                f"theorem {theorem}{binders} :\n"
                f"    {body} := by sorry\n")
    return theorem, contract


def _slop(body):
    if re.search(r"(?:^|:\s*)False\b", body):
        return True
    if re.fullmatch(r"True", body.strip()):
        return True
    return bool(re.search(r"\b([A-Za-z_][\w']*)\s*=\s*\1\b", body))


def _candidate(signature, params, hypotheses, suffix, title, category, strength, rationale, body, catches):
    if not body or _slop(body) or _function_term(signature) not in body:
        return None
    theorem, contract = _theorem(signature, suffix, title, params, hypotheses, body)
    fn = _function_term(signature)
    binders = "".join(f" ({p['name']} : {p['type']})" for p in params)
    binders += "".join(f" ({name} : {condition})" for name, condition in hypotheses)
    # Keep the sketch in the exact statement shape; only the tactic block is a
    # starting point. A bare `theorem name := by` would not even elaborate.
    sketch = (f"-- Restate `{theorem}` exactly in Proofs.lean (Proofs.lean must not import Contract).\n"
              f"theorem {theorem}{binders} :\n"
              f"    {body} := by\n"
              f"  unfold {fn}\n"
              f"  step*\n"
              f"  -- finish arithmetic/list/record side conditions with omega, simp, or the project's lemmas")
    return {
        "id": theorem,
        "title": title,
        "category": category,
        "strength": strength,
        "rationale": rationale,
        "contract_lean": contract,
        "proof_sketch_lean": sketch,
        "likely_catches": catches,
        "advisory": True,
    }


def _call(signature, params, first_args=None):
    args = params if first_args is None else first_args
    suffix = "" if not args else " " + " ".join(p["name"] for p in args)
    return _function_term(signature) + suffix


def _totality(signature, params):
    hypotheses = _domain_hypotheses(params)
    body = f"∃ r, {_call(signature, params)} = ok r"
    return _candidate(
        signature, params, hypotheses, "total", "Returns successfully on the reviewed valid domain",
        "totality", "medium" if hypotheses else "low",
        "A total-correctness companion: it rules out throw/fail paths while leaving the exact result to stronger guarantees.",
        body,
        ["an accidental throw or failure on valid inputs", "a guard inverted so valid inputs are rejected",
         "overflow/division paths that silently become errors"])


def _numeric_candidates(signature, params, result):
    out = []
    fn_name = _norm_name((signature or {}).get("name"))
    value = _value_expr(result, "r")
    if not value:
        return out
    numeric_params = [p for p in params if _numeric(p["desc"])]
    arrays = [p for p in params if p["kind"] == "array" and _kind(p["desc"].get("item")) == "number"]

    if arrays and any(marker in fn_name for marker in _SUM_NAMES):
        xs = arrays[0]
        hypotheses = [
            ("hnonneg", f"∀ x ∈ {xs['name']}, 0 ≤ x.val"),
            ("hbound", f"Js.total {xs['name']} ≤ 9007199254740991"),
        ]
        body = f"{_call(signature, params)} ⦃ r => r.val = Js.total {xs['name']} ⦄"
        cand = _candidate(
            signature, params, hypotheses, "exact_total", "The result is the exact total of the input amounts",
            "conservation", "high",
            "For a sum/total function this pins the result to ProofCI's exact list total instead of merely bounding it.",
            body,
            ["dropping or duplicating an element", "an off-by-one in accumulation", "integer-sign or overflow mistakes"])
        if cand:
            out.append(cand)

    if "clamp" in fn_name and len(numeric_params) >= 3:
        value_p, low_p, high_p = numeric_params[:3]
        lo, hi = _value_expr(low_p["desc"], low_p["name"]), _value_expr(high_p["desc"], high_p["name"])
        hypotheses = [("horder", f"{lo} ≤ {hi}")]
        body = f"{_call(signature, params)} ⦃ r => {lo} ≤ {value} ∧ {value} ≤ {hi} ⦄"
        cand = _candidate(
            signature, params, hypotheses, "bounded", "The clamped result stays inside the inclusive bounds",
            "bounds", "high",
            "A clamp is defined by its lower/upper envelope; this catches swapped comparisons and off-by-one boundary defects.",
            body,
            ["swapped min/max calls", "strict/non-strict boundary mistakes", "an off-by-one boundary defect", "returning the input outside the limits"])
        if cand:
            out.append(cand)

    financial = any(marker in fn_name for marker in _FINANCIAL_NAMES)
    domain = list(_domain_hypotheses(params))
    used = {name for name, _condition in domain}
    for index, array in enumerate(arrays):
        # A nonnegative-total candidate is plainly false when the inputs may be
        # negative. Put that domain review in the theorem instead of emitting a
        # universal statement the correct implementation immediately violates.
        name = f"hitems{index}"
        while name in used:
            name += "_"
        used.add(name)
        domain.append((name, f"∀ x ∈ {array['name']}, 0 ≤ x.val"))
    if financial or domain:
        strength = "high" if financial else "medium" if domain else "low"
        body = f"{_call(signature, params)} ⦃ r => 0 ≤ {value} ⦄"
        cand = _candidate(
            signature, params, domain, "nonnegative", "The computed numeric result is non-negative on the valid domain",
            "bounds", strength,
            "Fees, balances, totals and many arithmetic decision helpers must not create negative money or counts.",
            body,
            ["a sign inversion", "subtraction in the wrong order", "an off-by-one or rounding defect that crosses zero"])
        if cand:
            out.append(cand)
    return out


def _array_candidates(signature, params, result):
    out = []
    if _kind(result) != "array":
        return out
    arrays = [p for p in params if p["kind"] == "array"]
    if not arrays:
        return out
    xs = arrays[0]
    fn_name = _norm_name((signature or {}).get("name"))
    exact = any(marker in fn_name for marker in _LENGTH_NAMES)
    filtered = any(marker in fn_name for marker in _FILTER_NAMES)
    relation = "=" if exact else "≤"
    strength = "medium" if exact or filtered else "low"
    body = f"{_call(signature, params)} ⦃ r => r.length {relation} {xs['name']}.length ⦄"
    title = ("The output has exactly the input length" if exact else "The output never grows beyond the input length")
    cand = _candidate(
        signature, params, [], "length", title,
        "bounds", strength,
        "Array-transforming code often has a cardinality invariant even when elementwise behaviour needs a separate proof.",
        body,
        ["dropping the first/last element", "duplicating elements", "an off-by-one in slice/take/map logic"])
    if cand:
        out.append(cand)
    return out


def _record_match(params, result):
    core = _optional_inner(result)
    if _kind(core) != "record":
        return None, core
    for param in params:
        if param["kind"] == "record" and param["desc"].get("lean") == core.get("lean"):
            return param, core
    return None, core


def _record_candidates(signature, params, result):
    out = []
    input_record, core = _record_match(params, result)
    if input_record is None:
        return out
    optional_output = _kind(result) == "optional"
    fields = _record_fields(core)

    def output_eq(expr):
        if optional_output:
            return f"∀ out, r = some out → {expr('out')}"
        return expr("r")

    identifiers = [f for f in fields if _ID_FIELD.search(str(f.get("name") or ""))]
    if identifiers:
        field = identifiers[0]
        access = _field_access(input_record["name"], field)
        body = f"{_call(signature, params)} ⦃ r => {output_eq(lambda out: f'{_field_access(out, field)} = {access}')} ⦄"
        cand = _candidate(
            signature, params, [], "preserves_id", f"The transformation preserves `{field.get('name')}`",
            "field-preservation", "medium",
            "Identifier/key fields usually name the object being transformed and must not be rewritten accidentally.",
            body,
            ["returning a default/empty record", "copying the wrong record", "mutating or dropping the identity field"])
        if cand:
            out.append(cand)

    numeric_fields = []
    for field in fields:
        if (_numeric(field.get("type"))
                and any(marker in _norm_name(str(field.get("name") or "")) for marker in _CONSERVATION_FIELD_NAMES)):
            numeric_fields.append(field)
    if len(numeric_fields) >= 2:
        before = _sum_expr([_field_value(input_record["name"], f) for f in numeric_fields])
        def after(out):
            return f"{_sum_expr([_field_value(out, f) for f in numeric_fields])} = {before}"
        body = f"{_call(signature, params)} ⦃ r => {output_eq(after)} ⦄"
        cand = _candidate(
            signature, params, [], "conserves_fields", "The transformation conserves the record's numeric total",
            "conservation", "medium",
            "When the numeric fields are partitions of one quantity, their sum is a defect-catching conservation law.",
            body,
            ["adding instead of subtracting", "crediting/debiting only one side", "losing value in rounding or branching"])
        if cand:
            out.append(cand)
    return out


def _optional_candidates(signature, params, result):
    if _kind(result) != "optional":
        return []
    hypotheses = []
    amount = next((p for p in params if _numeric(p["desc"]) and "amount" in _norm_name(p["name"])), None)
    input_record, _ = _record_match(params, result)
    if amount is not None:
        amount_value = _value_expr(amount["desc"], amount["name"])
        hypotheses.append(("hpositive", f"0 < {amount_value}"))
        if input_record is not None:
            cover = next((f for f in _record_fields(input_record["desc"])
                          if _numeric(f.get("type")) and _norm_name(f.get("name")) in
                          {"from", "balance", "available", "source", "sender"}), None)
            if cover is not None:
                hypotheses.append(("hcover", f"{amount_value} ≤ {_field_value(input_record['name'], cover)}"))
    strength = "medium" if len(hypotheses) >= 2 else "low"
    body = f"{_call(signature, params)} ⦃ r => ∃ v, r = some v ⦄"
    cand = _candidate(
        signature, params, hypotheses, "present", "A valid input produces a value rather than absence",
        "output-present", strength,
        "Optional-returning code needs a positive companion guarantee: absence-only properties also pass when every input is rejected.",
        body,
        ["an inverted validity guard", "rejecting every input", "off-by-one balance/threshold checks"])
    return [cand] if cand else []


def _boolean_candidates(signature, params, result):
    if _kind(result) != "boolean":
        return []
    fn_name = _norm_name((signature or {}).get("name"))
    validation = any(marker in fn_name for marker in _VALIDATION_NAMES)
    optional_param = next((p for p in params if p["kind"] == "optional"), None)
    if optional_param is not None:
        body = f"{_call(signature, params)} ⦃ r => r = true → ∃ v, {optional_param['name']} = some v ⦄"
        return [c for c in [_candidate(
            signature, params, [], "true_needs_value", "A true verdict requires the optional input to be present",
            "guard-invariant", "medium" if validation else "low",
            "This pins the soundness direction of a presence/null guard rather than merely saying true means true.",
            body,
            ["treating null/undefined as valid", "an inverted presence check", "dropping a required-field validation"])] if c]
    for param in params:
        if param["kind"] != "record":
            continue
        optional_field = next((f for f in _record_fields(param["desc"]) if _kind(f.get("type")) == "optional"), None)
        if optional_field is not None:
            access = _field_access(param["name"], optional_field)
            body = f"{_call(signature, params)} ⦃ r => r = true → ∃ v, {access} = some v ⦄"
            return [c for c in [_candidate(
                signature, params, [], "true_needs_field", f"A true verdict requires `{optional_field.get('name')}` to be present",
                "guard-invariant", "medium" if validation else "low",
                "The positive boolean verdict is tied to the required field being present, catching missing guard logic.",
                body,
                ["accepting a record with a missing required field", "an inverted null check"])] if c]
    numeric = next((p for p in params if _numeric(p["desc"])), None)
    if validation and numeric is not None:
        value = _value_expr(numeric["desc"], numeric["name"])
        body = f"{_call(signature, params)} ⦃ r => r = true → 0 ≤ {value} ⦄"
        return [c for c in [_candidate(
            signature, params, [], "true_sound", "A true verdict implies the numeric input is in the reviewed valid domain",
            "guard-invariant", "low",
            "A validation predicate should not accept values outside the domain it claims to validate.",
            body,
            ["an inverted comparison", "accepting negative amounts", "dropping the domain guard"])] if c]
    return []


def _idempotency_candidate(signature, params, result):
    # Idempotency is a `T → T` law. A result that merely shares the first
    # argument's type while other inputs remain is not idempotency — feeding the
    # result back as that input would usually be meaningless. Even for unary
    # same-type functions, only normalizing/sorting/deduplicating names make the
    # law a plausible candidate rather than a repeatedly false accusation.
    if len(params) != 1 or not _same_type(params[0]["desc"], result):
        return []
    if not any(marker in _norm_name((signature or {}).get("name")) for marker in _IDEMPOTENT_NAMES):
        return []
    rest = params[1:]
    inner_call = _function_term(signature) + " r1" + (" " + " ".join(p["name"] for p in rest) if rest else "")
    body = f"{_call(signature, params)} ⦃ r1 => {inner_call} ⦃ r2 => r2 = r1 ⦄ ⦄"
    cand = _candidate(
        signature, params, [], "idempotent", "Applying the transformation twice changes nothing further",
        "determinism", "low",
        "For a same-type normalizing transformation, idempotency catches state/order-dependent behaviour.",
        body,
        ["appending instead of replacing", "trimming/normalizing only one layer", "ordering-dependent transformations"])
    return [cand] if cand else []


def _async_candidates(signature, params, result):
    out = []
    call = _call(signature, params)
    prefix = ("∀ (o : Proofci.Effects.world.Oracle) (hist : Proofci.Effects.world.Hist),\n"
              f"      Js.Eff.Spec ({call}) o hist fun r hist' =>")
    body = prefix + "\n        ∃ v, r = Js.Settled.fulfilled v"
    cand = _candidate(
        signature, params, [], "settles", "The asynchronous program settles successfully for every outside-world answer",
        "totality", "medium",
        "Async/effectful code can fail through a throw, defect, rejection, or outside effect; requiring a fulfilled settlement rules those out on the reviewed domain.",
        body,
        ["an unhandled promise rejection", "a typed failure escaping on valid input", "dropping an error handler"])
    if cand:
        out.append(cand)
    value_desc = _desc(result.get("value")) if _kind(result) == "effect" else result
    value = _value_expr(value_desc, "v")
    if value:
        body = prefix + f"\n        ∃ v, r = Js.Settled.fulfilled v ∧ 0 ≤ {value}"
        cand = _candidate(
            signature, params, [], "settles_nonnegative", "The asynchronous result settles to a non-negative number",
            "bounds", "low",
            "This combines async error-freedom with the numeric lower bound; review whether negative results are truly invalid.",
            body,
            ["a sign inversion in awaited arithmetic", "an unhandled rejection", "rounding across zero"])
        if cand:
            out.append(cand)
    return out


def suggest_for_signature(target, signature, source_text=None):
    """Ranked candidates for one translated signature.

    Unsupported/too-opaque types yield explanatory notes rather than malformed Lean.
    The result never contains `True`, reflexive equalities, or the `False` scaffold.
    """
    signature = dict(signature or {})
    params = _params(signature, source_text)
    result = _desc(signature.get("result"))
    notes = []
    unsupported = [p["name"] for p in params if not p["type"]]
    result_type = lean_type(_desc(result.get("value")) if _kind(result) == "effect" else result)
    if unsupported:
        notes.append("parameters with opaque or unsupported types were not usable in suggestions: " + ", ".join(unsupported))
    if not result_type:
        notes.append("the result type is too opaque for a useful non-vacuous shape")
    if unsupported or not result_type:
        return {"target": target, "signature": signature, "candidates": [], "notes": notes}

    # Binders use the type shape even when a parameter name was opaque-fallback; all
    # types needed by the proposition are present now.
    for p in params:
        if not p["type"]:
            return {"target": target, "signature": signature, "candidates": [], "notes": notes + ["unsupported parameter type"]}

    if signature.get("async") or _kind(result) == "effect":
        candidates = _async_candidates(signature, params, result)
    else:
        candidates = [_totality(signature, params)]
        candidates += _numeric_candidates(signature, params, result)
        candidates += _array_candidates(signature, params, result)
        candidates += _optional_candidates(signature, params, result)
        candidates += _record_candidates(signature, params, result)
        candidates += _boolean_candidates(signature, params, result)
        candidates += _idempotency_candidate(signature, params, result)
    candidates = [c for c in candidates if c]
    candidates.sort(key=lambda c: (STRENGTH_ORDER.get(c["strength"], 9), c["category"], c["id"]))
    for rank, candidate in enumerate(candidates, 1):
        candidate["rank"] = rank
    if not candidates:
        notes.append("no non-vacuous candidate shape fit this signature; write a domain-specific guarantee")
    return {
        "target": target,
        "function": target,
        "lean_name": signature.get("lean"),
        "signature": signature,
        "candidates": candidates,
        "notes": notes,
    }


def _rename_candidate(candidate, old, new):
    """Rename a theorem inside the two executable text blocks, never prose."""
    pattern = re.compile(rf"(?<![\w']){re.escape(old)}(?![\w'])")
    renamed = dict(candidate, id=new)
    for key in ("contract_lean", "proof_sketch_lean"):
        renamed[key] = pattern.sub(new, renamed[key])
    return renamed


def _dedupe_candidate_names(rows):
    """Theorem names live in one contract namespace even when two files export
    functions with the same leaf name. Keep the common one-part name for the
    first target and deterministically qualify later collisions."""
    seen = set()
    for row in rows:
        target = row.get("target") or ""
        file_stem = target.split("::", 1)[0].rsplit("/", 1)[-1].split(".", 1)[0]
        stem = re.sub(r"[^a-z0-9_']", "", _snake(file_stem)).strip("_")
        candidates = []
        for candidate in row.get("candidates") or []:
            original = candidate["id"]
            chosen = original
            if chosen in seen:
                qualified = f"{stem}_{original}" if stem else original
                chosen = qualified
                suffix = 2
                while chosen in seen:
                    chosen = f"{qualified}_{suffix}"
                    suffix += 1
                candidate = _rename_candidate(candidate, original, chosen)
            seen.add(chosen)
            candidates.append(candidate)
        row["candidates"] = candidates
    return rows


def _flatten_targets(values):
    found = []
    for value in values or []:
        for item in str(value).split(","):
            item = item.strip()
            if item:
                found.append(item)
    return found


def _source_text(checkout, package_rel, target):
    try:
        file, _ = target.split("::", 1)
        root = (checkout / package_rel).resolve()
        path = (root / file).resolve()
        if path != root and root not in path.parents:
            return None
        return path.read_text(errors="replace") if path.is_file() else None
    except (OSError, ValueError):
        return None


def scan_signatures(checkout, package_rel, work_dir=None, assumes=(), effects=(), vendor=None):
    """Run the real scan once and return its signature map."""
    with tempfile.TemporaryDirectory(prefix="proofci-suggest-", dir=work_dir) as tmp:
        outcome = typescript.probe(checkout, package_rel, Path(tmp), assumes=assumes, effects=effects,
                                   vendor_dir=vendor.resolve() if vendor else None)
    signatures = dict(outcome.get("signatures") or {})
    # Tests and older cached scan documents may carry the object on each row.
    for entry in outcome.get("functions") or []:
        if entry.get("signature") and entry.get("function") not in signatures:
            signatures[entry["function"]] = entry["signature"]
    return outcome, signatures


def build_document(repo, targets=None, work_dir=None, vendor=None):
    """Build the advisory document; raises ConfigError/ManifestError for bad input."""
    checkout = Path(repo).resolve()
    if not checkout.is_dir():
        raise check_mod.ConfigError(f"repository {checkout} does not exist")
    manifest_path = checkout / manifest_mod.MANIFEST_NAME
    active = check_mod.load_manifest(checkout) if manifest_path.exists() or manifest_path.is_symlink() else None
    requested = _flatten_targets(targets)
    for target in requested:
        if not _TS_TARGET.fullmatch(target):
            raise check_mod.ConfigError(f"target `{target}` must look like `file.ts::function`")
    if active and active.language != "typescript":
        return {
            "version": 1, "advisory": True, "read_only": True, "repo": str(checkout),
            "targets": [], "skipped": [{"target": target.function, "reason": "suggest currently reads translated TypeScript signatures; Rust signatures are not inspected"} for target in active.targets],
            "notes": ["no TypeScript targets are configured in this repository"],
            "next": ["write Rust guarantees from the crate's own specification; see docs/writing-proofs.md"],
        }
    package_rel = active.crate if active else "."
    outcome, signatures = scan_signatures(
        checkout, package_rel, work_dir=work_dir,
        assumes=active.assumes if active else (), effects=active.effects if active else (), vendor=vendor)
    if requested:
        chosen = requested
    elif active:
        chosen = [target.function for target in active.targets]
    else:
        chosen = [entry.get("function") for entry in outcome.get("functions") or []
                  if entry.get("translated") and entry.get("function") in signatures][:MAX_DEFAULT_TARGETS]

    chosen = list(dict.fromkeys(chosen))
    rows, skipped = [], []
    for target in chosen:
        entry = next((e for e in outcome.get("functions") or [] if e.get("function") == target), None)
        signature = signatures.get(target)
        if signature is None:
            reason = "the scan did not produce translated signature metadata for this target"
            if entry and entry.get("reason"):
                reason = entry["reason"] + (f" ({entry['hint']})" if entry.get("hint") else "")
            elif entry and entry.get("skipped"):
                reason = "the scan did not reach this target's file"
            skipped.append({"target": target, "reason": reason})
            continue
        rows.append(suggest_for_signature(target, signature, _source_text(checkout, package_rel, target)))
    notes = []
    if not chosen:
        notes.append("no targets found: pass --target file.ts::function, or adopt targets in proofci.yaml first")
    elif not rows and skipped:
        notes.append("no target produced usable translated signatures")
    document = {
        "version": 1,
        "advisory": True,
        "read_only": True,
        "repo": str(checkout),
        "package": package_rel,
        "module": outcome.get("module"),
        "targets": _dedupe_candidate_names(rows),
        "skipped": skipped,
        "notes": notes,
        "next": [
            "review every domain precondition before adopting a candidate",
            "copy selected `contract_lean` blocks into proofci/Contract.lean and adjust the claim/preconditions",
            "restate each theorem exactly in proofci/Proofs.lean and iterate with `proofci dev --repo . --json`",
            "run `proofci local --repo . --json` before opening the pull request",
        ],
    }
    return document


def human(document):
    lines = ["proofci suggest — advisory only; no files were modified", ""]
    for note in document.get("notes") or []:
        lines += ["note: " + note, ""]
    for row in document.get("targets") or []:
        lines.append(f"target `{row['target']}`")
        for note in row.get("notes") or []:
            lines.append(f"  note: {note}")
        if not row.get("candidates"):
            lines.append("  no candidates")
        for candidate in row.get("candidates") or []:
            lines += [
                f"  {candidate['rank']}. [{candidate['strength']}] {candidate['title']} ({candidate['category']})",
                f"     why: {candidate['rationale']}",
                "     likely catches: " + "; ".join(candidate["likely_catches"]),
                "     contract:",
                *[("       " + line) for line in candidate["contract_lean"].rstrip().splitlines()],
            ]
        lines.append("")
    for item in document.get("skipped") or []:
        lines.append(f"skipped `{item.get('target')}`: {item.get('reason')}")
    if document.get("skipped"):
        lines.append("")
    lines += ["next:", *[f"  - {item}" for item in document.get("next") or []]]
    return "\n".join(lines) + "\n"


def run(repo, targets=None, as_json=False, work_dir=None, vendor=None, out=None, err=None):
    out = sys.stdout if out is None else out
    err = sys.stderr if err is None else err
    document = build_document(repo, targets=targets, work_dir=work_dir, vendor=vendor)
    if as_json:
        print(json.dumps(document, indent=2), file=out)
    else:
        print(human(document), file=out, end="")
    return 0
