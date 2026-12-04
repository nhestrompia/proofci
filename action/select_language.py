"""Conservatively select the smallest toolchain image closure both policies need.

The host cannot use the image's Python YAML parser before the image exists. It
also cannot install one: a missing parser, unreadable file, unsafe path, or any
ambiguous or unrepresentable manifest syntax selects the signed full image.
When PyYAML is already available, this scanner uses its safe loader with strict
size, depth, node, and key limits. Only a parseable top-level mapping receives
the ordinary manifest default (Rust); TypeScript is selected only from an
ordinary explicit scalar ``language: typescript``.
"""

import os
import stat
import sys
from pathlib import Path

from run import repository_path

LANGUAGES = {"rust", "typescript"}
MAX_MANIFEST_BYTES = 256 * 1024
MAX_YAML_NODES = 2_000
MAX_YAML_DEPTH = 64
MAX_SCALAR_CHARS = 8 * 1024
YAML_STR = "tag:yaml.org,2002:str"
YAML_SEQ = "tag:yaml.org,2002:seq"
YAML_MAP = "tag:yaml.org,2002:map"
YAML_SCALAR_TAGS = {
    "tag:yaml.org,2002:str",
    "tag:yaml.org,2002:null",
    "tag:yaml.org,2002:bool",
    "tag:yaml.org,2002:int",
    "tag:yaml.org,2002:float",
    "tag:yaml.org,2002:timestamp",
    "tag:yaml.org,2002:binary",
}
_UNCHECKED = object()
_yaml_module = _UNCHECKED


def _within(path, root):
    return path == root or root in path.parents


def _load_yaml():
    """Import PyYAML only when it is already installed outside the workspace.

    The untrusted checkouts are data. Removing the invocation workspace from the
    import path (and rejecting a module file beneath it) keeps a checkout-supplied
    ``yaml`` module or package from becoming part of the trusted host action.
    """
    global _yaml_module
    if _yaml_module is not _UNCHECKED:
        return _yaml_module
    try:
        workspace = Path.cwd().resolve()
    except OSError:
        _yaml_module = None
        return None
    original_path = sys.path[:]
    filtered_path = []
    for entry in original_path:
        try:
            location = Path(entry or ".").resolve()
        except (OSError, RuntimeError):
            continue
        if not _within(location, workspace):
            filtered_path.append(entry)
    try:
        sys.path[:] = filtered_path
        try:
            import yaml as module
        except Exception:
            module = None
    finally:
        sys.path[:] = original_path
    if module is not None:
        try:
            module_path = Path(getattr(module, "__file__", "")).resolve()
        except (OSError, RuntimeError):
            module = None
        else:
            if _within(module_path, workspace):
                module = None
    _yaml_module = module
    return module


def read_manifest_text(path):
    """A bounded UTF-8 manifest, opened as a regular file without following a leaf symlink."""
    nofollow = getattr(os, "O_NOFOLLOW", 0)
    if not nofollow:
        return None
    flags = os.O_RDONLY | nofollow | getattr(os, "O_CLOEXEC", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        descriptor = os.open(path, flags)
    except OSError:
        return None
    try:
        try:
            metadata = os.fstat(descriptor)
        except OSError:
            return None
        if not stat.S_ISREG(metadata.st_mode) or metadata.st_size == 0 or metadata.st_size > MAX_MANIFEST_BYTES:
            return None
        chunks = []
        total = 0
        try:
            while total <= MAX_MANIFEST_BYTES:
                chunk = os.read(descriptor, min(64 * 1024, MAX_MANIFEST_BYTES + 1 - total))
                if not chunk:
                    break
                chunks.append(chunk)
                total += len(chunk)
        except OSError:
            return None
        if total == 0 or total > MAX_MANIFEST_BYTES:
            return None
    finally:
        os.close(descriptor)
    try:
        return b"".join(chunks).decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        return None


def _bounded_loader(yaml):
    """A safe YAML loader that stops composition at the node budget."""

    class BoundedSafeLoader(yaml.SafeLoader):
        def __init__(self, stream):
            self.proofci_node_count = 0
            super().__init__(stream)

        def compose_node(self, parent, index):
            self.proofci_node_count += 1
            if self.proofci_node_count > MAX_YAML_NODES:
                raise yaml.YAMLError("proofci.yaml exceeds the YAML node limit")
            if getattr(self.peek_event(), "anchor", None) is not None:
                raise yaml.YAMLError("proofci.yaml uses an anchor or alias")
            return super().compose_node(parent, index)

    return BoundedSafeLoader


def _valid_yaml_tree(root, yaml):
    """Whether a composed YAML graph is small, acyclic, and representable here.

    Every mapping key must be an explicit string. That makes duplicate-key and
    merge-key rejection exact instead of depending on YAML's implicit typing of
    arbitrary key objects. Reusing a composed node is an alias; aliases are valid
    YAML but are not an ordinary explicit policy spelling, so they select full.
    """
    references = 0
    seen = set()
    stack = [(root, 1)]
    while stack:
        node, depth = stack.pop()
        references += 1
        if references > MAX_YAML_NODES or depth > MAX_YAML_DEPTH or id(node) in seen:
            return False
        seen.add(id(node))
        if isinstance(node, yaml.nodes.ScalarNode):
            if node.tag not in YAML_SCALAR_TAGS or len(node.value) > MAX_SCALAR_CHARS:
                return False
            continue
        if isinstance(node, yaml.nodes.SequenceNode):
            if node.tag != YAML_SEQ:
                return False
            stack.extend((child, depth + 1) for child in node.value)
            continue
        if isinstance(node, yaml.nodes.MappingNode):
            if node.tag != YAML_MAP:
                return False
            keys = set()
            for key_node, value_node in node.value:
                if not isinstance(key_node, yaml.nodes.ScalarNode):
                    return False
                if key_node.tag != YAML_STR or key_node.value == "<<":
                    return False
                if len(key_node.value) > MAX_SCALAR_CHARS or key_node.value in keys:
                    return False
                keys.add(key_node.value)
                stack.append((key_node, depth + 1))
                stack.append((value_node, depth + 1))
            continue
        return False
    return True


def manifest_language(path):
    """The statically determined manifest language, or None to select the full image."""
    text = read_manifest_text(path)
    if text is None:
        return None
    yaml = _load_yaml()
    if yaml is None:
        return None
    try:
        root = yaml.compose(text, Loader=_bounded_loader(yaml))
    except (yaml.YAMLError, RecursionError):
        return None
    if root is None or not isinstance(root, yaml.nodes.MappingNode):
        return None
    if not _valid_yaml_tree(root, yaml):
        return None
    for key_node, value_node in root.value:
        if key_node.value != "language":
            continue
        if not isinstance(value_node, yaml.nodes.ScalarNode) or value_node.tag != YAML_STR:
            return None
        if value_node.style not in (None, "'", '"'):
            return None
        return value_node.value if value_node.value in LANGUAGES else None
    return "rust"


def manifest_path(root, rel):
    """A checkout-contained manifest path, or None when the policy path is unsafe."""
    try:
        normalized = repository_path(rel)
    except SystemExit:
        return None
    try:
        root_real = root.resolve(strict=True)
    except (OSError, RuntimeError):
        return None
    if not root_real.is_dir():
        return None
    directory = root_real if normalized == "." else root_real / normalized
    try:
        resolved = directory.resolve(strict=True)
    except (OSError, RuntimeError):
        return None
    if resolved != directory or not _within(resolved, root_real) or not resolved.is_dir():
        return None
    return resolved / "proofci.yaml"


def language_at(root, rel):
    path = manifest_path(root, rel)
    return manifest_language(path) if path is not None else None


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
