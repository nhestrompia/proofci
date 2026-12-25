"""`proofci capabilities`: machine-readable discovery for coding agents.

The TypeScript construct tables come from the checked-in authoritative
`docs/skills/proofci/constructs.json`; the Effect surface is derived from the
translator's own `typescript/effect.mjs` tables rather than restated here.
The command is local and read-only: no Docker startup, no repository scan and
no dependency installation.
"""

import argparse
import json
import re
import site
import sys
from pathlib import Path

LANGUAGES = ("typescript", "rust")
CONSTRUCTS_RELATIVE = "docs/skills/proofci/constructs.json"
EFFECT_RELATIVE = "typescript/effect.mjs"
CONSTRUCTS_CANDIDATES = (
    Path(__file__).resolve().parent.parent / "docs" / "skills" / "proofci" / "constructs.json",
    Path(__file__).resolve().parent / "constructs.json",
    Path("/opt/proofci/docs/skills/proofci/constructs.json"),
    Path(sys.prefix) / "proofci-runtime" / "docs" / "skills" / "proofci" / "constructs.json",
    Path(sys.prefix) / "proofci-runtime" / "constructs.json",
    Path(site.getuserbase()) / "proofci-runtime" / "docs" / "skills" / "proofci" / "constructs.json",
    Path(site.getuserbase()) / "proofci-runtime" / "constructs.json",
)
EFFECT_CANDIDATES = (
    Path(__file__).resolve().parent.parent / "typescript" / "effect.mjs",
    Path(__file__).resolve().parent / "effect.mjs",
    Path(sys.prefix) / "proofci-runtime" / "typescript" / "effect.mjs",
    Path(site.getuserbase()) / "proofci-runtime" / "typescript" / "effect.mjs",
    Path("/opt/proofci/typescript/effect.mjs"),
)


class CapabilitiesError(ValueError):
    """Capability data is absent or malformed; discovery must fail closed."""


def _first_existing(candidates, label):
    for path in candidates:
        if path.is_file():
            return path
    raise CapabilitiesError(f"{label} was not found beside the checkout, package, or installed runtime resources")


def constructs_path():
    return _first_existing(CONSTRUCTS_CANDIDATES, "constructs.json")


def effect_path():
    return _first_existing(EFFECT_CANDIDATES, "typescript/effect.mjs")


def _json_data(value, depth=0):
    if depth > 8:
        return False
    if isinstance(value, str):
        return True
    if isinstance(value, list):
        return all(_json_data(item, depth + 1) for item in value)
    if isinstance(value, dict):
        return all(isinstance(key, str) and _json_data(item, depth + 1) for key, item in value.items())
    return False


def _entry(entry, required, optional, where):
    if not isinstance(entry, dict):
        raise CapabilitiesError(f"{where} is not an object")
    missing = [key for key in required if not isinstance(entry.get(key), str) or not entry.get(key)]
    if missing:
        raise CapabilitiesError(f"{where} is missing required string fields: {', '.join(missing)}")
    unknown = set(entry) - set(required) - set(optional)
    if unknown:
        raise CapabilitiesError(f"{where} has unknown fields: {', '.join(sorted(unknown))}")
    for key in optional:
        if key in entry and not _json_data(entry[key]):
            raise CapabilitiesError(f"{where}.{key} must be JSON data")
    return {key: entry[key] for key in ("construct", "bridge", "workaround", "reason", "code", "source", "files", "effects")
            if key in entry}


def load_constructs(path=None):
    path = Path(path) if path is not None else constructs_path()
    try:
        data = json.loads(path.read_text())
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
        raise CapabilitiesError(f"constructs.json cannot be read: {error}") from None
    if not isinstance(data, dict) or data.get("version") != 1:
        raise CapabilitiesError("constructs.json is malformed: expected an object with version 1")
    result = {}
    for key in ("supported", "refused"):
        entries = data.get(key)
        if not isinstance(entries, list):
            raise CapabilitiesError(f"constructs.json is malformed: {key} is not a list")
        required = ("construct", "source") if key == "supported" else ("construct", "reason", "code", "source")
        # `effects`: the policy entries a row rests on (a `decode:` schema), as proofci.yaml writes them.
        optional = ("bridge", "files", "effects") if key == "supported" else ("workaround", "files", "effects")
        result[key] = [_entry(entry, required, optional, f"{key}[{index}]") for index, entry in enumerate(entries)]
    return result


def _quoted_members(body):
    return sorted(re.findall(r'"([^"\n]+)"', body))


def _set_export(text, name):
    match = re.search(rf"export const {name} = new Set\(\[(.*?)\]\);", text, re.S)
    if not match:
        raise CapabilitiesError(f"typescript/effect.mjs is malformed: {name} was not found")
    members = _quoted_members(match.group(1))
    if not members:
        raise CapabilitiesError(f"typescript/effect.mjs is malformed: {name} is empty")
    return members


def load_effect(path=None):
    path = Path(path) if path is not None else effect_path()
    try:
        text = path.read_text()
    except (OSError, UnicodeDecodeError) as error:
        raise CapabilitiesError(f"typescript/effect.mjs cannot be read: {error}") from None
    producers = _set_export(text, "PRODUCERS")
    combinators = _set_export(text, "COMBINATORS")
    match = re.search(r"export const REFUSED = \{(.*?)\n\};", text, re.S)
    if not match:
        raise CapabilitiesError("typescript/effect.mjs is malformed: REFUSED was not found")
    categories = {}
    for member, kind in re.findall(r"([A-Za-z_$][A-Za-z0-9_$]*)\s*:\s*\"([A-Za-z]+)\"\s*,?", match.group(1)):
        categories.setdefault(kind, set()).add(member)
    if not categories:
        raise CapabilitiesError("typescript/effect.mjs is malformed: REFUSED is empty")
    return {
        "supported": {"producers": producers, "combinators": combinators},
        "refused": {kind: sorted(members) for kind, members in sorted(categories.items())},
    }


def command_metadata():
    """Live metadata from the argparse CLI, including each command's --json flag."""
    from . import cli
    parser = cli.build_parser()
    subcommands = next((action for action in parser._actions if isinstance(action, argparse._SubParsersAction)), None)
    if subcommands is None:
        raise CapabilitiesError("the proofci CLI exposes no subcommands")
    purposes = {action.dest: action.help or "" for action in subcommands._choices_actions}
    rows = []
    for name, subparser in subcommands.choices.items():
        rows.append({
            "name": name,
            "purpose": purposes.get(name, ""),
            "json": any("--json" in action.option_strings for action in subparser._actions),
        })
    return rows


def _matches(value, query):
    if isinstance(value, str):
        return query in value.lower()
    if isinstance(value, list):
        return any(_matches(item, query) for item in value)
    if isinstance(value, dict):
        return any(_matches(item, query) for item in value.values())
    return False


def _filtered(entries, query):
    if not query:
        return list(entries)
    needle = query.lower()
    return [entry for entry in entries if _matches(entry, needle)]


def _filtered_effect(effect, query):
    if not query:
        return effect
    needle = query.lower()
    producers = [member for member in effect["supported"]["producers"] if needle in member.lower()]
    combinators = [member for member in effect["supported"]["combinators"] if needle in member.lower()]
    refused = {}
    for kind, members in effect["refused"].items():
        if needle in kind.lower():
            refused[kind] = list(members)
        else:
            matched = [member for member in members if needle in member.lower()]
            if matched:
                refused[kind] = matched
    return {
        "supported": {"producers": producers, "combinators": combinators},
        "refused": refused,
    }


def document(language="all", category="all", query=None):
    constructs = load_constructs()
    effect = load_effect()
    result = {
        "version": 1,
        "languages": list(LANGUAGES),
        "sources": {
            "typescript_constructs": CONSTRUCTS_RELATIVE,
            "typescript_effect": EFFECT_RELATIVE,
        },
    }
    if query:
        result["query"] = query
    if category in ("all", "commands"):
        result["commands"] = _filtered(command_metadata(), query)
    if language in ("all", "typescript") and category in ("all", "supported", "refused", "effect"):
        typescript = {}
        if category in ("all", "supported"):
            typescript["supported"] = _filtered(constructs["supported"], query)
        if category in ("all", "refused"):
            typescript["refused"] = _filtered(constructs["refused"], query)
        if category in ("all", "effect"):
            typescript["effect"] = _filtered_effect(effect, query)
        result["typescript"] = typescript
    if language in ("all", "rust") and category == "all":
        result["rust"] = {
            "targeting": {
                "form": "crate::function",
                "selection": "explicit",
                "crate_shape": "one library crate",
            },
            "init_discovery": {
                "target_resolution": "path-form-only",
                "translation": "not-run",
            },
        }
    return result


def _human(data):
    lines = ["proofci capabilities (version 1)", "languages: " + ", ".join(data["languages"])]
    if data.get("query"):
        lines.append(f"query: {data['query']}")
    if "commands" in data:
        lines.append("commands:")
        for command in data["commands"]:
            suffix = " [--json]" if command["json"] else ""
            lines.append(f"  {command['name']}{suffix} — {command['purpose']}")
    typescript = data.get("typescript")
    if typescript:
        lines.append("typescript:")
        if "supported" in typescript:
            lines.append(f"  supported constructs ({len(typescript['supported'])}):")
            lines += [f"    - {entry['construct']}" for entry in typescript["supported"]]
        if "refused" in typescript:
            lines.append(f"  refused constructs ({len(typescript['refused'])}):")
            lines += [f"    - {entry['construct']} [{entry['code']}]" for entry in typescript["refused"]]
        if "effect" in typescript:
            effect = typescript["effect"]
            lines.append(f"  effect producers ({len(effect['supported']['producers'])}): "
                         + ", ".join(effect["supported"]["producers"]))
            lines.append(f"  effect combinators ({len(effect['supported']['combinators'])}): "
                         + ", ".join(effect["supported"]["combinators"]))
            lines.append("  refused effect categories: "
                         + ", ".join(f"{kind} ({len(members)})" for kind, members in effect["refused"].items()))
    if "rust" in data:
        target = data["rust"]["targeting"]
        lines.append("rust:")
        lines.append(f"  explicit `{target['form']}` targets in {target['crate_shape']}")
    return "\n".join(lines)


def run(language="all", category="all", query=None, as_json=False, out=print):
    data = document(language, category, query)
    if as_json:
        out(json.dumps(data, indent=2))
    else:
        out(_human(data))
    return 0
