"""Run the pinned Test262 probe against ProofCI Core lowering and model.

The Node step only lowers fixed TypeScript operation wrappers and emits a Lean
replay file. The oracle is the fixed bit-exact data in typescript/test262/cases.json,
not Node. The Lean step is the semantic check.
"""

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MARKER = "PROOFCI_T262 "
CORE_DIR = Path("/opt/proofci/spike/core")
LOWER = CORE_DIR / "lower.mjs"


@unittest.skipUnless(os.environ.get("PROOFCI_TOOLCHAIN"), "needs the ProofCI toolchain image")
class Test262Conformance(unittest.TestCase):
    def test_pinned_rows_against_real_lowering_and_core(self):
        with tempfile.TemporaryDirectory() as tmp:
            env = dict(os.environ)
            env["PROOFCI_LOWER"] = str(LOWER)
            generate = subprocess.run(
                ["node", str(ROOT / "typescript/test262/run.mjs"), tmp],
                cwd=ROOT, env=env, text=True, capture_output=True, timeout=30)
            self.assertEqual(generate.returncode, 0, generate.stderr + generate.stdout)
            plan = json.loads(generate.stdout)
            self.assertEqual(plan["counts"], {"supported": 37, "unsupported": 6, "total": 43})
            replay = subprocess.run(
                ["lake", "env", "lean", plan["lean"]],
                cwd=CORE_DIR, text=True, capture_output=True, timeout=120)
            self.assertEqual(replay.returncode, 0, replay.stderr + replay.stdout)
            lines = [line for line in replay.stdout.splitlines() if line.startswith(MARKER)]
            replay_rows = json.loads(Path(plan["rows"]).read_text())
            rows = replay_rows["rows"]
            controls = replay_rows["controls"]
            self.assertEqual(len(lines), len(rows) + len(controls), replay.stdout)
            verdicts = {}
            for line in lines:
                kind, ident = line[len(MARKER):].split(" ", 1)
                verdicts[ident] = kind
            self.assertEqual(len(verdicts), len(rows) + len(controls), "duplicate row ids or a missing control")
            for row in rows:
                wanted = "pass" if row["status"] == "supported" else "unmodeled-" + row["coreOutcome"]
                self.assertEqual(verdicts.get(row["id"]), wanted,
                                 f"{row['id']}: expected {wanted}, got {verdicts.get(row['id'])}\n{replay.stdout}")
            for control in controls:
                self.assertEqual(verdicts.get(control["id"]), control["verdict"],
                                 f"{control['id']}: expected {control['verdict']}, got {verdicts.get(control['id'])}\n{replay.stdout}")


if __name__ == "__main__":
    unittest.main()
