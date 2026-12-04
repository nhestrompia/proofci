"""Conservatively select the smallest toolchain image closure both policies need.

The host cannot use the image's Python YAML parser before the image exists. This
scanner therefore recognizes only the simple top-level scalar form ProofCI's own
initializer writes. Anything ambiguous, malformed, duplicated, nested, missing,
or different between base and head selects the full image.
"""

import os
import re
import sys
from pathlib import Path

from run import subdir

LANGUAGES = {"rust", "typescript"}
KEY = re.compile(r"^(?:language|\"language\"|'language')\s*:\s*(.*?)\s*$")
POSSIBLE_KEY = re.compile(r"^\s*(?:language|\"language\"|'language')\s*:")
PLAIN = re.compile(r"^[A-Za-z]+$")


def scalar(text):
    text = text.strip()
    if not text:
        return None
    if text[0] == "'":
        match = re.fullmatch(r"'((?:[^']|'')+)'(?:\s+(?:#.*)?)?", text)
        return match.group(1).replace("''", "'") if match else None
    if text[0] == '"':
        match = re.fullmatch(r'"([A-Za-z]+)"(?:\s+(?:#.*)?)?', text)
        return match.group(1) if match else None
    text = re.split(r"\s+#", text, maxsplit=1)[0].strip()
    return text if PLAIN.fullmatch(text) else None


def manifest_language(path):
    try:
        lines = path.read_text(errors="replace").splitlines()
    except OSError:
        return None
    values = []
    unrecognized = False
    for line in lines:
        match = KEY.match(line)
        if match:
            values.append(scalar(match.group(1)))
        elif POSSIBLE_KEY.match(line) or line.startswith(("---", "...")):
            unrecognized = True
    if len(values) != 1 or unrecognized:
        return None if values or unrecognized else "rust"
    value = values[0]
    return value if value in LANGUAGES else None


def language_at(root, rel):
    return manifest_language(subdir(root, rel) / "proofci.yaml")


def main():
    rel = os.environ.get("PROOFCI_PATH") or "."
    base = language_at(Path(".proofci/base"), rel)
    head = language_at(Path(".proofci/head"), rel)
    variant = base if base is not None and base == head else "full"
    output = os.environ.get("GITHUB_OUTPUT")
    lines = [f"base={base or 'unknown'}", f"head={head or 'unknown'}", f"variant={variant}"]
    if output:
        with open(output, "a") as handle:
            handle.write("\n".join(lines) + "\n")
    print("toolchain image selection: " + ", ".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())
