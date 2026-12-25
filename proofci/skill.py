"""`proofci skill`: the agent skill that ships with this CLI.

The skill (`SKILL.md`, `reference/*.md`, `constructs.json`) is packaged with
the CLI rather than fetched, so the text an agent reads always describes the
commands and the translator subset of the version it runs:

    proofci skill                         # print SKILL.md
    proofci skill --reference commands    # print reference/commands.md
    proofci skill --install .claude/skills  # write .claude/skills/proofci/...

`--install` never replaces a file whose content differs unless `--force` is
given, never writes through a symlink, and reports every file it touched.
"""

import json
import site
import sys
from pathlib import Path

from . import __version__

SKILL_NAME = "proofci"
_HERE = Path(__file__).resolve().parent
# Same lookup order as `capabilities` uses for constructs.json: the checkout,
# the toolchain image's install location, then an installed wheel's data files.
SKILL_CANDIDATES = (
    _HERE.parent / "docs" / "skills" / SKILL_NAME,
    Path("/opt/proofci/docs/skills") / SKILL_NAME,
    Path(sys.prefix) / "proofci-runtime" / "docs" / "skills" / SKILL_NAME,
    Path(site.getuserbase()) / "proofci-runtime" / "docs" / "skills" / SKILL_NAME,
)


class SkillError(Exception):
    """The packaged skill is missing, or an install would clobber a file."""


def _complete(root: Path):
    return (root / "SKILL.md").is_file() and (root / "reference").is_dir()


def skill_dir():
    for candidate in SKILL_CANDIDATES:
        if _complete(candidate):
            return candidate
    raise SkillError("the ProofCI skill is not installed next to this CLI "
                     "(expected docs/skills/proofci with SKILL.md and reference/)")


def files(root=None):
    """The skill's files, relative to its directory, in a stable order."""
    root = root or skill_dir()
    names = ["SKILL.md"]
    if (root / "constructs.json").is_file():
        names.append("constructs.json")
    names += sorted(f"reference/{p.name}" for p in (root / "reference").glob("*.md") if p.is_file())
    return names


def references(root=None):
    root = root or skill_dir()
    return sorted(p.stem for p in (root / "reference").glob("*.md") if p.is_file())


def read(reference=None):
    """SKILL.md, or one reference document by name (`commands` or `commands.md`)."""
    root = skill_dir()
    if reference is None:
        return "SKILL.md", (root / "SKILL.md").read_text()
    name = reference[:-3] if reference.endswith(".md") else reference
    available = references(root)
    if name not in available:
        raise SkillError(f"no reference named {reference!r}; available: {', '.join(available)}")
    return f"reference/{name}.md", (root / "reference" / f"{name}.md").read_text()


def install_target(directory: Path):
    """`DIR` is a skills directory (the skill goes in `DIR/proofci/`) unless it is
    already named `proofci`, in which case the files go directly into it."""
    directory = Path(directory)
    return directory if directory.name == SKILL_NAME else directory / SKILL_NAME


def _symlink_within(target: Path, dest: Path):
    """The first symlink on the way from `dest` up to `target` (inclusive);
    links above the target (e.g. macOS's /tmp) are the user's own layout."""
    path = dest
    while True:
        if path.is_symlink():
            return path
        if path == target or path == path.parent:
            return None
        path = path.parent


def install(directory: Path, force=False):
    """Copy the packaged skill into `directory`. Plans every file first and
    writes nothing when any would clobber a different file (without `force`)
    or sit behind a symlink."""
    source = skill_dir()
    target = install_target(directory)
    plan, conflicts = [], []
    for relative in files(source):
        dest = target / relative
        wanted = (source / relative).read_bytes()
        linked = _symlink_within(target, dest)
        if linked is not None:
            conflicts.append({"path": str(dest), "action": "refused",
                              "reason": f"{linked} is a symlink"})
            continue
        if dest.exists() and not dest.is_file():
            conflicts.append({"path": str(dest), "action": "refused", "reason": "not a regular file"})
            continue
        if dest.is_file():
            if dest.read_bytes() == wanted:
                plan.append((dest, None, "unchanged"))
            elif force:
                plan.append((dest, wanted, "overwritten"))
            else:
                conflicts.append({"path": str(dest), "action": "refused",
                                  "reason": "exists with different content (use --force to replace it)"})
        else:
            plan.append((dest, wanted, "written"))
    if conflicts:
        return {"target": str(target), "files": conflicts + [
            {"path": str(dest), "action": "skipped"} for dest, _, _ in plan], "ok": False}
    done = []
    for dest, data, action in plan:
        if data is not None:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
        done.append({"path": str(dest), "action": action})
    return {"target": str(target), "files": done, "ok": True}


def document(reference=None):
    name, text = read(reference)
    return {"version": 1, "proofci_version": __version__, "source": str(skill_dir()),
            "name": name, "references": references(), "text": text}


def run(reference=None, install_dir=None, force=False, as_json=False, out=print,
        err=lambda text: print(text, file=sys.stderr)):
    try:
        if install_dir is not None:
            if reference is not None:
                raise SkillError("--reference and --install cannot be combined")
            outcome = install(Path(install_dir), force=force)
            if as_json:
                out(json.dumps({"version": 1, "proofci_version": __version__,
                                "source": str(skill_dir()), **outcome}, indent=2))
            else:
                for entry in outcome["files"]:
                    reason = f" ({entry['reason']})" if entry.get("reason") else ""
                    err(f"{entry['action']}: {entry['path']}{reason}")
                if not outcome["ok"]:
                    err("proofci: nothing was written")
            return 0 if outcome["ok"] else 1
        if as_json:
            out(json.dumps(document(reference), indent=2))
        else:
            _name, text = read(reference)
            out(text.rstrip("\n"))
        return 0
    except (SkillError, OSError) as error:
        err(f"proofci: {error}")
        return 2


__all__ = ["SkillError", "skill_dir", "files", "references", "read", "install", "document", "run"]
