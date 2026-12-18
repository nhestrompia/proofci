"""Read-only inspection of ProofCI contract and proof files.

`claims.py` is the checker-facing parser: it reads only protected text and
never evaluates Lean. This module is the small public-shaped layer used by the
advisory commands (`suggest`/`explain`) and by contract-quality assessment. It
keeps the same trust boundary: no reflection, no execution, only syntax-shaped
evidence with positions in the files.
"""

import re
from pathlib import Path

from . import claims

AXIOM_NAME = re.compile(r"(?<![\w'.])axiom\s+([^\s(:{\[]+)")
PLACEHOLDER = re.compile(r"\b(?:sorry|admit)\b")


def theorems(text):
    """`{qualified theorem: {claim, statement, hypotheses}}` in contract text."""
    return claims.theorems(text or "")


def theorem_names(text):
    return sorted(theorems(text))


def _declaration_spans(text):
    """Approximate top-level declaration spans `(name, start, end)`.

    Comments and literals are masked first so a commented-out theorem does not
    count. The end is the next declaration keyword at the same textual level;
    for the diagnostics this module produces (placeholder present/absent) this
    line-oriented approximation is exact for ProofCI's proof-file convention of
    one top-level declaration after another.
    """
    masked = claims._mask(text or "")
    matches = list(re.finditer(
        r"(?<![\w'.])(?:private |protected |noncomputable |partial )*(?:theorem|axiom)\s+[^\s(:{\[]+",
        masked))
    spans = []
    for index, match in enumerate(matches):
        name = match.group(0).split()[-1]
        end = matches[index + 1].start() if index + 1 < len(matches) else len(masked)
        spans.append((name, match.start(), end))
    return spans


def proof_placeholders(text):
    """Placeholder evidence in a proof file.

    Returns `{"theorems": {name: ["sorry", ...]}, "axioms": [name, ...],
    "present": bool}`. `sorry`/`admit` inside comments or string literals is
    ignored. An `axiom` declaration is a proof placeholder for ProofCI's purposes
    even though it is not an unfinished tactic block: it introduces unproved
    assumptions outside the audited contract.
    """
    masked = claims._mask(text or "")
    theorem_hits = {}
    axiom_hits = []
    for name, start, end in _declaration_spans(text):
        head = masked[start:end]
        if re.match(r"\s*axiom\b", head):
            axiom_hits.append(name)
            continue
        found = sorted(set(m.group(0) for m in PLACEHOLDER.finditer(head)))
        if found:
            theorem_hits[name] = found
    # The span scanner can miss an axiom whose name is followed immediately by a
    # type ascription because axiom declarations are rare in proof files. Keep a
    # direct masked pass as a conservative net; duplicate names are harmless.
    for match in AXIOM_NAME.finditer(masked):
        if match.group(1) not in axiom_hits:
            axiom_hits.append(match.group(1))
    return {
        "theorems": theorem_hits,
        "axioms": sorted(axiom_hits),
        "present": bool(theorem_hits or axiom_hits),
    }


def read_repo_files(repo, lean_dir="proofci"):
    """Read Contract.lean/Proofs.lean plus nested proof modules if present."""
    root = Path(repo) / lean_dir
    files = {}
    for name in ("Contract.lean", "Proofs.lean"):
        path = root / name
        if path.is_file() and not path.is_symlink():
            files[name] = path.read_text(errors="replace")
    proofs_extra = []
    proof_tree = root / "Proofs"
    if proof_tree.is_dir() and not proof_tree.is_symlink():
        for path in sorted(proof_tree.rglob("*.lean")):
            if path.is_file() and not path.is_symlink():
                proofs_extra.append((str(path.relative_to(root)), path.read_text(errors="replace")))
    if proofs_extra:
        files["Proofs/*"] = "\n".join(text for _, text in proofs_extra)
        files["ProofsAll.lean"] = files.get("Proofs.lean", "") + "\n" + files["Proofs/*"]
    else:
        files["ProofsAll.lean"] = files.get("Proofs.lean", "")
    return files
