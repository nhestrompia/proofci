"""A Node defect after a step the model refuses to compute is not agreement."""
import json
import os
import re
import shutil
import tempfile
import unittest
from pathlib import Path

from proofci import lean, typescript

ROOT = Path(__file__).resolve().parent.parent
EFFECT_TGZ = ROOT / "examples" / "ts-effect" / "effect-4.1.5.tgz"
BIGNUMBER_TGZ = ROOT / "examples" / "ts-money" / "bignumber.js-11.1.5.tgz"

PACKAGE = {"name": "ts-effect-dec", "private": True, "type": "module",
           "dependencies": {"bignumber.js": "file:./bignumber.js-11.1.5.tgz", "effect": "file:./effect-4.1.5.tgz"}}
LOCK = {"name": "ts-effect-dec", "lockfileVersion": 3, "requires": True, "packages": {
    "": {"name": "ts-effect-dec", "dependencies": PACKAGE["dependencies"]},
    "node_modules/bignumber.js": {
        "version": "11.1.5", "resolved": "file:bignumber.js-11.1.5.tgz", "license": "MIT",
        "integrity": "sha512-6WmzCNtUnfKpbozq+hOgWaZMMzORmYBwF1xZScyoIX3QRYWeKTtxxwDOW5tIz7C9BdjkIYHGTcelCLkXg0mndw=="},
    "node_modules/effect": {
        "version": "4.1.5", "resolved": "file:effect-4.1.5.tgz", "license": "MIT",
        "integrity": "sha512-yUMWGknPZR9bHGtY+AskbG12KBDEBph2AvOTHiELt8U7hnvprLa1EyquPIbqCiXzJCRzAja0l22jdOHFLteUZw=="}}}
TSCONFIG = {"compilerOptions": {"strict": True, "target": "ES2022", "module": "ESNext", "moduleResolution": "Bundler"}}
# Node computes `1^2000000` (one digit) and then dies (unless `x` is 1). The model refuses the power at
# `Js.Dec.MAX_DIGITS` (`|n| * size x` digits) and never reaches the defect.
SOURCE = """import * as Effect from "effect/Effect";
import BigNumber from "bignumber.js";

export const powThenDie = Effect.fn("powThenDie")(function* (x: BigNumber) {
  const one = new BigNumber(1).pow(2000000);
  if (one.isEqualTo(x)) {
    return "one";
  }
  return yield* Effect.die("boom");
});
"""


@unittest.skipUnless(os.environ.get("PROOFCI_TOOLCHAIN"), "needs the ProofCI toolchain image")
class EffectDefects(unittest.TestCase):
    def test_model_limit_before_a_node_defect_is_not_agreement(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            package = work / "repo" / "package"
            (package / "src").mkdir(parents=True)
            shutil.copy(EFFECT_TGZ, package)
            shutil.copy(BIGNUMBER_TGZ, package)
            (package / "package.json").write_text(json.dumps(PACKAGE))
            (package / "package-lock.json").write_text(json.dumps(LOCK))
            (package / "tsconfig.json").write_text(json.dumps(TSCONFIG))
            (package / "src/limit.ts").write_text(SOURCE)
            checkout = package.parent
            vendor = work / "vendor"
            (work / "install").mkdir()
            self.assertEqual(typescript.install(checkout, "package", vendor, work / "install"), ["package"])
            extraction = typescript.extract(checkout, "package", work, ["src/limit.ts::powThenDie"],
                                            vendor_dir=vendor)
            self.assertEqual(extraction.failures, {})
            (work / "lean-src").mkdir()
            (work / "lean-src/Contract.lean").write_text(f"import {extraction.module}\n")
            ws = lean.assemble(work / "lean", extraction.lean_file, extraction.module,
                               work / "lean-src", work / "lean-src")
            self.assertIsNone(lean.build_translation(ws))
            batch = work / "batch"
            batch.mkdir()
            differ, notes, infra = typescript.differential(checkout, "package", batch, ws,
                                                           extraction, cases=20, timeout=300, priority=False)
            self.assertIsNone(infra, notes)
            self.assertEqual(differ, [])
            summary = re.search(r"(\d+) results agree, (\d+) inputs left", notes[-1])
            self.assertIsNotNone(summary, notes)
            self.assertEqual(int(summary.group(1)), 0, notes[-1])
            self.assertEqual(int(summary.group(2)), 20, notes[-1])


if __name__ == "__main__":
    unittest.main()
