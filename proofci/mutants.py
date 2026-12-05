"""Committed mutants: buggy versions of a target function that the agent who
wrote its proofs commits next to them, at
`<lean dir>/mutants/<module path>/<function>/<name>.ts`. Each file is a full
replacement of the module source in which only the named function differs.

Per mutant: splice its version of the function into the pull request's module
(`typescript/mutant.mjs` refuses one that touches anything else), translate the
result with the normal fail-closed translator, check in Node that it differs
from the code on a generated input, swap its Lean view into a disposable clone
of the workspace and build the pull request's proofs against it. Proofs that
fail kill the mutant; proofs that still build let it survive (an escape).

Mutants are read from both sides: one on the protected base must still exist
and still be killed — removing or editing it is a policy change."""

import json
import shutil
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path, PurePosixPath

from . import extract, lean, mutation, sandbox, typescript

DIR = "mutants"
SUFFIXES = (".ts", ".tsx", ".mts", ".cts")
KILLED, SURVIVED, EQUIVALENT, INVALID, SKIPPED, ERROR = (
    "killed", "survived", "equivalent", "invalid", "skipped", "error")
OUTCOMES = (KILLED, SURVIVED, EQUIVALENT, INVALID, SKIPPED, ERROR)
INVALID_CODE = "mutant-invalid"


@dataclass
class Mutant:
    key: str          # `src/text.ts::take/off-by-one`
    function: str     # `src/text.ts::take`
    name: str         # `off-by-one`
    path: str         # repository path of the file
    text: str = None  # None when the file is not a usable mutant
    problem: str = None
    origin: str = "head"


def discover(checkout: Path, lean_dir: str):
    """{key: Mutant} for every file under `<lean dir>/mutants/`."""
    root = Path(checkout) / lean_dir / DIR
    found = {}
    if root.is_symlink():
        found[f"{lean_dir}/{DIR}"] = Mutant(f"{lean_dir}/{DIR}", "", "", f"{lean_dir}/{DIR}",
                                            problem="the mutants directory is a symlink")
        return found
    if not root.is_dir():
        return found
    for path in sorted(root.rglob("*")):
        if path.is_dir() and not path.is_symlink():
            continue
        parts = path.relative_to(root).parts
        repo_path = f"{lean_dir}/{DIR}/" + "/".join(parts)
        name = PurePosixPath(parts[-1])
        if len(parts) < 3 or name.suffix not in SUFFIXES:
            found[repo_path] = Mutant(repo_path, "", "", repo_path, problem=(
                f"not a mutant: expected `{lean_dir}/{DIR}/<module path>/<function>/<name>.ts`"))
            continue
        function = "/".join(parts[:-2]) + "::" + parts[-2]
        key = f"{function}/{name.stem}"
        mutant = Mutant(key, function, name.stem, repo_path)
        if path.is_symlink() or not path.is_file():
            mutant.problem = "the mutant is not a regular file"
        else:
            try:
                mutant.text = path.read_text()
            except (OSError, UnicodeDecodeError) as error:
                mutant.problem = f"the mutant could not be read: {error}"
        found[key] = mutant
    return found


def policy_changes(base_mutants, head_mutants):
    """Removing or editing a mutant the protected base has weakens the check."""
    changes = []
    for key, mutant in base_mutants.items():
        if key not in head_mutants:
            changes.append(f"committed mutant `{key}` was removed")
        elif (head_mutants[key].text, head_mutants[key].problem) != (mutant.text, mutant.problem):
            changes.append(f"committed mutant `{key}` changed")
    return changes


def active(base_mutants, head_mutants, policy="base"):
    """The mutants this run checks, base-origin first. Under the protected
    policy every base mutant runs as the base has it — removed or edited ones
    included — plus the ones the pull request adds; under an approved policy
    the pull request's set runs. A mutant identical on both sides is a base
    mutant either way."""
    chosen = []
    if policy == "head":
        for key, m in head_mutants.items():
            b = base_mutants.get(key)
            same = b is not None and (b.text, b.problem) == (m.text, m.problem)
            chosen.append(Mutant(**{**m.__dict__, "origin": "base" if same else "head"}))
    else:
        chosen += [Mutant(**{**m.__dict__, "origin": "base"}) for m in base_mutants.values()]
        chosen += [Mutant(**{**m.__dict__, "origin": "head"})
                   for key, m in head_mutants.items() if key not in base_mutants]
    return sorted(chosen, key=lambda m: (m.origin != "base", m.key))


@dataclass
class Context:
    head_checkout: Path
    base_checkout: Path
    package_rel: str
    base_package_rel: str
    work: Path
    ws: object                 # the trusted workspace (translation + contract)
    extraction: object         # the pull request's extraction
    functions: list            # every target, translated together as in the run
    verified: dict             # function -> [verified theorems]
    policy_checkout: Path
    assumes: tuple = ()
    effects: tuple = ()
    vendor_dir: Path = None
    proofs_from: object = None  # workspace whose Proofs build clean, when the submitted ones don't
    literals: dict = None       # contract-named literals per function, for the input generator
    jobs: int = 1
    challenge_export: object = None  # immutable exported contract the comparator may reuse


def _entry(m, outcome, reason="", **extra):
    entry = {"mutant": m.key, "function": m.function, "name": m.name, "file": m.path,
             "origin": m.origin, "outcome": outcome, "reason": reason}
    if outcome == INVALID:
        entry["code"] = INVALID_CODE
    if outcome == ERROR:
        entry["infrastructure"] = True
    entry.update(extra)
    # A base mutant must still be killed; a crash never counts as a pass.
    # A base mutant left untried for budget is unchecked, so it blocks too.
    entry["blocking"] = outcome == ERROR or (
        m.origin == "base" and (outcome in (SURVIVED, EQUIVALENT, INVALID) or entry.get("budget", False)))
    return entry


def _splice(m, ctx, sub, reference: Path, deadline=None):
    """Run mutant.mjs: (result dict, error text)."""
    target = ctx.head_checkout / ctx.package_rel / m.function.split("::")[0]
    if not reference.is_file():
        return {"ok": False, "reason": "the module it was written against does not exist"}, None
    if not target.is_file():
        return {"ok": False, "reason": "the module no longer exists"}, None
    files = sub / "splice"
    files.mkdir()
    (files / "reference.ts").write_text(reference.read_text())
    (files / "mutant.ts").write_text(m.text)
    (files / "target.ts").write_text(target.read_text())
    config = files / "config.json"
    config.write_text(json.dumps({
        "reference": str(files / "reference.ts"), "mutant": str(files / "mutant.ts"),
        "target": str(files / "target.ts"), "name": m.function.split("::")[1],
        "file": target.name, "out": str(files / "spliced.ts"),
        # A base mutant was checked when it was added: later edits elsewhere in
        # the module don't invalidate it.
        "strict": m.origin != "base"}))
    program = typescript.support_dir() / "mutant.mjs"
    done = sandbox.run(["node", str(program), str(config)], readable=[program.parent],
                       writable=[files], cwd=files, timeout=60, deadline=deadline)
    if done.status != 0 or done.timed_out:
        return None, f"checking the mutant's source failed: {done.output[-1500:]}"
    result = json.loads(done.output.splitlines()[-1])
    if result.get("ok"):
        result["source"] = (files / "spliced.ts").read_text()
    return result, None


def _one(m, ctx, index, deadline):
    if m.problem:
        return _entry(m, INVALID, m.problem)
    if m.function not in ctx.functions:
        return _entry(m, INVALID, f"`{m.function}` is not a target in proofci.yaml")
    if not ctx.verified.get(m.function):
        return _entry(m, SKIPPED, f"no verified guarantee of `{m.function}` to test it against")
    if deadline - time.monotonic() <= 0:
        return _entry(m, SKIPPED, "the mutation budget ran out first; raise PROOFCI_MUTATION_BUDGET",
                      budget=True)
    sub = ctx.work / f"committed-{index}"
    sub.mkdir()
    file = m.function.split("::")[0]
    base_side = m.origin == "base" and ctx.base_checkout is not None
    reference = ((ctx.base_checkout / ctx.base_package_rel) if base_side
                 else (ctx.head_checkout / ctx.package_rel)) / file
    spliced, crash = _splice(m, ctx, sub, reference, deadline=deadline)
    if crash:
        return _entry(m, ERROR, crash)
    if not spliced["ok"]:
        return _entry(m, INVALID, spliced["reason"])
    where = {"ts": f"{file}:{spliced['line']}", "src": spliced["text"]}

    code = typescript.stage(ctx.head_checkout, sub / "code", exclude=ctx.vendor_dir)
    (code / ctx.package_rel / file).write_text(spliced["source"])
    (sub / "extract").mkdir()
    try:
        extraction = typescript.extract(code, ctx.package_rel, sub / "extract", ctx.functions,
                                        ctx.policy_checkout, ctx.assumes, ctx.vendor_dir, ctx.effects,
                                        deadline=deadline)
    except extract.InfrastructureFailure as error:
        return _entry(m, ERROR, str(error).split("\n")[0], **where)
    except extract.Unsupported as error:
        return _entry(m, INVALID, "the translator refused the mutant: " + str(error).split("\n")[0], **where)
    if m.function in extraction.failures:
        return _entry(m, INVALID, "the translator refused the mutant: "
                      + extraction.failures[m.function].split("\n")[0], **where)

    # Equivalent mutants prove nothing: the mutant must differ from the code
    # on at least one generated input, run in Node.
    (sub / "node").mkdir()
    head = ctx.extraction
    entries, _ = typescript.equivalence(
        head.checkout, ctx.package_rel, ctx.package_rel, sub / "node", extraction, [m.function],
        literals=ctx.literals, broad=False,
        base_prepared=(head.checkout, list(getattr(head, "binds", ()) or ())),
        deadline=deadline)
    compared = next((e for e in entries if e["function"] == m.function), None)
    if compared is None:
        return _entry(m, EQUIVALENT, "behaves like the code on every generated input", **where)
    if not compared.get("compared"):
        reason = compared.get("reason", "")
        if "could not run" in reason:
            return _entry(m, ERROR, reason, **where)
        return _entry(m, INVALID, f"it cannot be compared with the code in Node: {reason}", **where)

    if deadline - time.monotonic() <= 0:
        return _entry(m, SKIPPED, "the mutation budget ran out first; raise PROOFCI_MUTATION_BUDGET",
                      budget=True, **where)
    copy = lean.clone(ctx.ws, sub / "lean", proofs_from=ctx.proofs_from)
    shutil.copyfile(extraction.lean_file, copy.root / f"{copy.crate_module}.lean")
    left = max(30, int(deadline - time.monotonic()))
    contract = lean._lake(copy, ["build", "Contract"], timeout=left, deadline=deadline)
    if contract.timed_out:
        detail = f": {contract.output}" if getattr(contract, "queued", False) or getattr(contract, "deadline_exceeded", False) else ""
        return _entry(m, ERROR, "building the contract against the mutant timed out" + detail, **where)
    if deadline - time.monotonic() <= 0:
        return _entry(m, SKIPPED, "the mutation budget ran out first; raise PROOFCI_MUTATION_BUDGET",
                      budget=True, **where)
    if contract.status != 0:
        return _entry(m, INVALID, "the contract does not elaborate against the mutant's translation "
                      "(a type or the number mode changed): " + lean._errors(contract.output)[:600], **where)
    rejected = mutation.rejected_by(ctx.ws, copy, ctx.verified[m.function], sub / "judge",
                                    max(30, int(deadline - time.monotonic())), deadline=deadline,
                                    challenge_export=ctx.challenge_export)
    if rejected is None:
        return _entry(m, ERROR, "the proofs could not be judged against the mutant "
                      "(timeout, tooling error, or a failure outside any declaration)", **where)
    if not rejected:
        return _entry(m, SURVIVED, "every verified guarantee of the function still holds against it",
                      **where)
    return _entry(m, KILLED, "", killed_by=rejected, **where)


def run(chosen, ctx, deadline):
    """One report entry per mutant, in `chosen` order."""
    def guarded(item):
        index, m = item
        try:
            return _one(m, ctx, index, deadline)
        except Exception as error:  # a crash is infrastructure, never a pass
            return _entry(m, ERROR, f"checking the mutant crashed: {type(error).__name__}: {error}")
    with ThreadPoolExecutor(max_workers=max(1, ctx.jobs)) as pool:
        return list(pool.map(guarded, enumerate(chosen)))


def counts(entries):
    return {outcome: sum(e["outcome"] == outcome for e in entries) for outcome in OUTCOMES}


def plain(entry):
    """Completes `it would also pass if <function> ...`, in TypeScript."""
    where = ""
    if entry.get("ts"):
        file, _, n = entry["ts"].rpartition(":")
        where = f" — `{entry['src']}` on {file} line {n}" if entry.get("src") else f" on {file} line {n}"
    return f"were the committed mutant `{entry['name']}`{where}"
