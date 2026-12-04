"""Build the cache of ProofCI's immutable Lean runtime modules for a toolchain image."""

import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from . import lean

MODEL = """import ProofciAsync
import ProofciSpecs

def proofciWarmup : Int := 0
"""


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
        artifacts = []
        build = ws.root / ".lake" / "build"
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
        }, indent=1))


def main(argv=None):
    args = sys.argv[1:] if argv is None else argv
    destination = Path(args[0]) if args else lean.RUNTIME_CACHE
    build_cache(destination)
    print(f"built Lean runtime cache at {destination}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
