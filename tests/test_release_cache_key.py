"""The release-image cache key covers every expensive trusted input."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / ".github" / "scripts"))
import release_cache_key  # noqa: E402


class ReleaseCacheKey(unittest.TestCase):
    def test_narrow_inputs_match_the_runtime_build_stage(self):
        dockerfile = (ROOT / "toolchain" / "Release.Dockerfile").read_text()
        runtime_stage = dockerfile.split("AS runtime-build", 1)[1].rsplit("FROM ${BASE}", 1)[0]
        for relative in release_cache_key.INPUTS:
            if relative == "toolchain/Release.Dockerfile":
                continue
            self.assertIn(relative, runtime_stage)

    def test_key_is_scoped_to_the_toolchain_architecture_and_inputs(self):
        done = subprocess.run(
            [sys.executable, str(ROOT / ".github" / "scripts" / "release_cache_key.py"), "basehash", "amd64"],
            check=True, text=True, stdout=subprocess.PIPE)
        key = done.stdout.strip()
        self.assertTrue(key.startswith("release-buildx-basehash-amd64-"))
        self.assertEqual(len(key.rsplit("-", 1)[1]), 16)


if __name__ == "__main__":
    unittest.main()
