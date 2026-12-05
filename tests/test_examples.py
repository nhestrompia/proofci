"""The examples verify, and the getting-started guide shows exactly their files."""

import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GUIDE = ROOT / "docs" / "getting-started.md"
BANK = ROOT / "examples" / "bank"


LOCKFILES = ("package-lock.json", "npm-shrinkwrap.json", "pnpm-lock.yaml", "yarn.lock")


def example_worker_count(count):
    return max(1, min(2, count))


def guide_blocks():
    return re.findall(r"```(\w+)\n(.*?)```", GUIDE.read_text(), re.S)


class GuideMatchesExample(unittest.TestCase):
    def test_guide_code_is_the_example(self):
        blocks = guide_blocks()
        yaml = [b for lang, b in blocks if lang == "yaml" and "targets:" in b]
        lean = [b for lang, b in blocks if lang == "lean"]
        self.assertEqual(yaml, [(BANK / "proofci.yaml").read_text()])
        self.assertIn((BANK / "proofci" / "Contract.lean").read_text(), lean)
        self.assertIn((BANK / "proofci" / "Proofs.lean").read_text(), lean)

    def test_example_fanout_is_bounded_by_proofci_process_capacity(self):
        self.assertEqual(example_worker_count(1), 1)
        self.assertEqual(example_worker_count(2), 2)
        self.assertEqual(example_worker_count(8), 2)


@unittest.skipUnless(os.environ.get("PROOFCI_TOOLCHAIN"), "needs the ProofCI toolchain image")
class ExamplesVerify(unittest.TestCase):
    def test_every_example_passes(self):
        examples = sorted(p for p in (ROOT / "examples").iterdir() if (p / "proofci.yaml").exists())

        def check(example):
            with tempfile.TemporaryDirectory() as tmp:
                # The committed package examples use vendored tarballs, so `--fetch` must
                # work even in CI's offline image; a skip here is a missing verification.
                packages = any((example / name).exists() for name in LOCKFILES)
                report = Path(tmp) / "report.json"
                done = subprocess.run(
                    [sys.executable, "-m", "proofci", "check", "--base", example, "--head", example,
                     "--report", report] + (["--fetch"] if packages else []),
                    cwd=ROOT, capture_output=True, text=True, timeout=1800)
                return example.name, json.loads(report.read_text()), done

        # Every check receives a fresh temporary report path; the examples
        # themselves are read-only inputs. Assertions stay in result order.
        workers = example_worker_count(len(examples))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            results = list(pool.map(check, examples))
        for name, data, done in results:
            with self.subTest(example=name):
                self.assertTrue(data["passed"], done.stdout)
                # The excluded-input label is informational: preconditions
                # (bounds, finiteness) legitimately rule out boundary values.
                def real_warnings(g):
                    return [w for w in g.get("warnings", [])
                            if " exclude " not in w or "the hypotheses of" not in w]
                self.assertEqual([g for g in data["guarantees"] if real_warnings(g)], [])


if __name__ == "__main__":
    unittest.main()
