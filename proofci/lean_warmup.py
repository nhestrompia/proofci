"""Build the cache of ProofCI's immutable Lean runtime modules for a toolchain image."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from . import lean
from .sandbox import Result

MODEL = """import ProofciAsync
import ProofciSpecs

def proofciWarmup : Int := 0
"""


HEADER_SNAPSHOT_IMPORTS = {
    # TypeScript translations are emitted with one of these two exact import
    # headers by typescript/translate.mjs.
    "typescript": ["import Aeneas", "import ProofciJs"],
    "typescript-async": ["import Aeneas", "import ProofciJs", "import ProofciAsync"],
}


def trusted_build_runner(argv, *, readable, writable, cwd, env, timeout):
    """Run the image-build compiler directly; warmup inputs are generated trusted code.

    Docker image builds cannot rely on bubblewrap: hosted runners only enable the
    user-namespace sysctls after the image exists. At runtime the same compiler
    entry point still uses the sandboxed default runner.
    """
    try:
        done = subprocess.run(argv, cwd=cwd, env={**os.environ, **env}, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
        return Result(done.returncode, done.stdout[-4 * 1024 * 1024:].decode("utf-8", "replace"))
    except subprocess.TimeoutExpired as error:
        out = error.stdout or b""
        return Result(124, out[-4 * 1024 * 1024:].decode("utf-8", "replace"), True)


def build_cache(destination: Path):
    if destination.exists() and any(destination.iterdir()):
        raise FileExistsError(f"runtime cache is not empty: {destination}")
    destination.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="proofci-warmup-") as tmp:
        work = Path(tmp)
        model = work / "ProofciWarmup.lean"
        model.write_text(MODEL)
        contract = work / "contract"
        contract.mkdir()
        (contract / "Contract.lean").write_text("import ProofciWarmup\n")
        (contract / "Proofs.lean").write_text("")
        ws = lean.assemble(work / "ws", model, "ProofciWarmup", contract, contract)
        done = subprocess.run(["lake", "build", "ProofciWarmup"], cwd=ws.root,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if done.returncode != 0:
            raise RuntimeError("building the Lean runtime cache failed:\n" + done.stdout[-4000:])
        env = subprocess.run(["lake", "env"], cwd=ws.root,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        lean_path = next((line[len("LEAN_PATH="):] for line in env.stdout.splitlines()
                          if line.startswith("LEAN_PATH=")), "")
        build_lib = str(ws.root / ".lake" / "build" / "lib" / "lean")
        template = lean_path.replace(build_lib, "{build_lib}") if build_lib in lean_path else ""
        header_snapshots = {}
        build = ws.root / ".lake" / "build"
        for name, imports in HEADER_SNAPSHOT_IMPORTS.items():
            module = "ProofciHeader" + "".join(part.capitalize() for part in name.split("-"))
            source = ws.root / f"{module}.lean"
            source.write_text("\n".join(imports) + f"\n\ndef {module.lower()} : Nat := 0\n")
            snapshot = build / "ir" / f"{module}.snap"
            result = lean.build_module_direct(ws, module, snapshot_save=snapshot,
                                               lean_path=lean_path, runner=trusted_build_runner)
            if result is None or result.status != 0:
                raise RuntimeError(f"building the {name} Lean header snapshot failed:\n" +
                                   (result.output[-4000:] if result else "direct compiler unavailable"))
            target = destination / "build" / "headers" / f"{name}.snap"
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(snapshot, target)
            deps = snapshot.with_name(snapshot.name + ".deps")
            deps_text = deps.read_text().replace(str(ws.root / ".lake" / "build" / "lib" / "lean"),
                                                 "{build_lib}")
            target.with_name(target.name + ".deps").write_text(deps_text)
            header_snapshots[name] = {
                "imports": [line[len("import "):] for line in imports],
                "file": f"build/headers/{name}.snap",
            }
            source.unlink()

        artifacts = []
        for path in sorted(build.rglob("*")):
            if not path.is_file():
                continue
            relative = path.relative_to(build).as_posix()
            if not lean.runtime_artifact(relative):
                continue
            target = destination / "build" / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            if relative.endswith(".c") or relative.endswith(".ilean"):
                target.write_bytes(b"")
            else:
                shutil.copyfile(path, target)
            artifacts.append(relative)
        (destination / "manifest.json").write_text(json.dumps({
            "sources": lean.runtime_source_hashes(ws.root),
            "artifacts": artifacts,
            "lean_path_template": template,
            "header_snapshots": header_snapshots,
        }, indent=1))


def main(argv=None):
    args = sys.argv[1:] if argv is None else argv
    destination = Path(args[0]) if args else lean.RUNTIME_CACHE
    build_cache(destination)
    print(f"built Lean runtime cache at {destination}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
