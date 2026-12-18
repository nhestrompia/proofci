"""Conservative Rust crate discovery for `proofci init`.

This module answers adoption-time questions without running Charon or Aeneas:
whether a Cargo package has the one library target ProofCI's extractor can
consume, and whether the selected crate path is unambiguous and contained in
the repository. It deliberately does not parse Rust source. Target existence
and translation are checked afterwards by the real toolchain.
"""

import os
try:
    import tomllib
except ModuleNotFoundError:  # Python 3.10
    import tomli as tomllib
from dataclasses import dataclass
from pathlib import Path, PurePosixPath

from . import extract

SKIP_DIRS = {".git", "target", "node_modules"}


class DiscoveryError(Exception):
    """The Rust crate shape is missing, ambiguous, or outside init's scope."""


@dataclass(frozen=True)
class Crate:
    relative: str        # repository-relative package directory
    crate_name: str      # Rust crate name (`-` becomes `_`)
    module: str          # Lean module name Aeneas emits
    library: str         # crate-relative library source path


def relative_path(value, field="crate"):
    """A repository-relative POSIX path, with no escape or Windows separator."""
    if not isinstance(value, str) or not value:
        raise DiscoveryError(f"{field} must be a non-empty relative path")
    path = PurePosixPath(value)
    if path.is_absolute() or ".." in path.parts or "\\" in value:
        raise DiscoveryError(f"{field} must stay inside the repository: {value!r}")
    return str(path)


def _inside(checkout: Path, path: Path, what: str):
    resolved = path.resolve()
    if checkout not in (resolved, *resolved.parents):
        raise DiscoveryError(f"{what} resolves outside the repository: {path}")
    return resolved


def crate_dir(checkout: Path, crate_rel: str):
    """Resolve the package directory, refusing a symlinked path component."""
    crate_rel = relative_path(crate_rel)
    current = checkout.resolve()
    for part in PurePosixPath(crate_rel).parts:
        if part == ".":
            continue
        current = current / part
        if current.is_symlink():
            raise DiscoveryError(f"crate path {crate_rel!r} contains a symbolic link")
    directory = _inside(checkout.resolve(), checkout / crate_rel, "the crate")
    if not directory.is_dir():
        raise DiscoveryError(f"crate directory {crate_rel!r} does not exist")
    return directory


def _read_cargo(path: Path):
    if not path.is_file() or path.is_symlink():
        raise DiscoveryError(f"{path} is not a regular Cargo.toml")
    try:
        return tomllib.loads(path.read_text())
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as error:
        raise DiscoveryError(f"{path.name} cannot be read: {error}") from None


def _manifest_relative(value, what):
    if not isinstance(value, str) or not value:
        raise DiscoveryError(f"{what} must be a relative path inside the crate")
    path = PurePosixPath(value)
    if path.is_absolute() or ".." in path.parts or "\\" in value:
        raise DiscoveryError(f"{what} must stay inside the crate: {value!r}")
    return str(path)


def library_shape(data, crate_path: Path):
    """Validate the package shape ProofCI's extractor consumes.

    Returns `(package_name, library_path)`. Only shape is decided here; whether
    the code itself translates is intentionally left to the real toolchain.
    """
    package = data.get("package")
    if not isinstance(package, dict) or not isinstance(package.get("name"), str):
        if "workspace" in data:
            raise DiscoveryError("this is a Cargo workspace root; pass --crate naming one library member")
        raise DiscoveryError("Cargo.toml must define [package] with a name")
    lib = data.get("lib", {})
    if not isinstance(lib, dict):
        raise DiscoveryError("[lib] must be a table")
    if lib.get("proc-macro") is True:
        raise DiscoveryError("procedural macro crates are not supported as targets")
    package_name = package["name"]
    default_crate = package_name.replace("-", "_")
    if lib.get("name", default_crate) != default_crate:
        raise DiscoveryError("a custom [lib] name is not supported yet; use the package's crate name")
    crate_types = lib.get("crate-type")
    if crate_types is not None and not (isinstance(crate_types, list)
                                        and all(isinstance(item, str) for item in crate_types)
                                        and {"lib", "rlib"} & set(crate_types)):
        raise DiscoveryError("the library target must include the `lib` or `rlib` crate type")
    library = _manifest_relative(lib.get("path", "src/lib.rs"), "the library path")
    if not (crate_path / library).is_file() or (crate_path / library).is_symlink():
        if (crate_path / "src/main.rs").exists() or data.get("bin"):
            raise DiscoveryError("binary-only crates are not supported; init needs one library target")
        raise DiscoveryError(f"no library source found at {library}")
    if "patch" in data or "replace" in data:
        raise DiscoveryError("[patch] and [replace] sections are not supported yet")
    return package_name, library


def probe_cargo(path: Path):
    """Return the library shape of one Cargo.toml, or raise DiscoveryError."""
    return library_shape(_read_cargo(path), path.parent)


def find_libraries(checkout: Path):
    """Find unambiguous library-package candidates below a checkout.

    Returns `(candidates, problems)` as repository-relative paths and human
    readable rejection evidence. Workspace roots and binary-only packages are
    not candidates. Discovery never follows symbolic links.
    """
    checkout = checkout.resolve()
    candidates, problems = [], []
    for root, dirs, files in os.walk(checkout, followlinks=False):
        dirs[:] = [d for d in sorted(dirs)
                   if d not in SKIP_DIRS and not d.startswith(".") and not (Path(root) / d).is_symlink()]
        if "Cargo.toml" not in files:
            continue
        cargo = Path(root) / "Cargo.toml"
        rel = cargo.parent.relative_to(checkout).as_posix() or "."
        try:
            probe_cargo(cargo)
        except DiscoveryError as error:
            problems.append(f"{rel}: {error}")
        else:
            candidates.append(rel)
    return sorted(candidates), problems


def inspect_crate(checkout: Path, crate_rel: str, stage_dest: Path):
    """Validate and describe one library crate using the extractor's staging.

    Staging is deliberately reused rather than duplicated: workspace handling,
    path dependency rules, symlink refusal, size limits and unsupported Cargo
    features stay exactly the ones verification already enforces.
    """
    checkout = checkout.resolve()
    crate_rel = relative_path(crate_rel)
    directory = crate_dir(checkout, crate_rel)
    data = _read_cargo(directory / "Cargo.toml")
    package, library = library_shape(data, directory)
    staged = extract.stage(checkout, crate_rel, stage_dest)
    if staged.package != package:
        raise DiscoveryError("the Cargo package changed while it was being inspected")
    try:
        module = extract.lean_module_name(staged.crate_name)
    except extract.Unsupported as error:
        raise DiscoveryError(str(error)) from None
    return Crate(crate_rel, staged.crate_name, module, library)
