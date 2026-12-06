"""Content key for the narrow trusted inputs of the release-image build."""

import hashlib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
INPUTS = [
    "toolchain/Release.Dockerfile",
    "toolchain/bridge/lakefile.lean",
    "toolchain/bridge/install.sh",
    "toolchain/runtime_prune.py",
    "proofci/__init__.py",
    "proofci/claims.py",
    "proofci/lean.py",
    "proofci/lean_warmup.py",
    "proofci/resources.py",
    "proofci/sandbox.py",
    "proofci/lean/ProofciJs.lean",
    "proofci/lean/ProofciAsync.lean",
    "spike/core/Core.lean",
    "spike/core/F64.lean",
    "spike/core/ProofciJs.lean",
    "spike/core/ProofciAsync.lean",
    "spike/core/CoreAsync.lean",
    "spike/core/Spike/Rules.lean",
    "spike/core/Spike/LoopInd.lean",
    "spike/core/Spike/Safe.lean",
    "spike/core/Spike/Sim.lean",
    "spike/core/Spike/Tac.lean",
    "spike/core/Spike/ASim.lean",
]


def narrow_hash():
    digest = hashlib.sha256()
    for relative in INPUTS:
        digest.update(relative.encode())
        digest.update(b"\0")
        digest.update((ROOT / relative).read_bytes())
        digest.update(b"\0")
    return digest.hexdigest()[:16]


def main(argv):
    if len(argv) != 3:
        raise SystemExit("usage: release_cache_key.py TOOLCHAIN_HASH ARCH")
    print(f"release-buildx-{argv[1]}-{argv[2]}-{narrow_hash()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
