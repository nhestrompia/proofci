"""A behaviour-check crash is infrastructure, not a pass — also when the run
has no target entries to fall back on."""
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from proofci import check as check_mod  # noqa: E402
from proofci import lean as lean_mod  # noqa: E402
from proofci import manifest as manifest_mod  # noqa: E402
from proofci import typescript as ts_mod  # noqa: E402

MANIFEST = """
version: 1
language: typescript
package: .
lean: proofci
{extra}targets:
  - id: t
    function: src/a.ts::f
    guarantees:
      - id: g
        theorem: some_theorem
"""


class BehaviorCrash(unittest.TestCase):
    def check(self, extra=""):
        with tempfile.TemporaryDirectory() as tmp:
            base, head = Path(tmp) / "base", Path(tmp) / "head"
            for d in (base, head):
                d.mkdir()
                (d / "proofci.yaml").write_text(MANIFEST.format(extra=extra))
            ws_root = Path(tmp) / "leanws"
            ws_root.mkdir()
            (ws_root / "Proofs.lean").touch()
            extraction = SimpleNamespace(
                failures={}, signatures={}, checkout=head, lean_file="def model : Unit := ()",
                module="Model", binds=(), files={}, imports={}, effect_list=(),
                crate_name="Model", modelled=[], names={}, assumed={}, assumptions={},
                effects=None, effect_text={}, arguments_relied={}, constants_relied={})
            with mock.patch.object(ts_mod, "extract", return_value=extraction), \
                    mock.patch.object(lean_mod, "assemble", return_value=SimpleNamespace(
                        root=ws_root, crate_module="Model", theorems=[])), \
                    mock.patch.object(lean_mod, "build_translation_and_contract", return_value=(None, None)), \
                    mock.patch.object(lean_mod, "build_contract", return_value=None), \
                    mock.patch.object(lean_mod, "audit", return_value={}), \
                    mock.patch.object(ts_mod, "differential", return_value=([], [], None)), \
                    mock.patch.object(manifest_mod.Manifest, "guarantees", return_value=iter(())), \
                    mock.patch.object(ts_mod, "equivalence", side_effect=RuntimeError("boom")):
                return check_mod.check(base, head)

    def test_crash_with_no_targets_blocks_under_block(self):
        report = self.check("behavior: block\n")
        self.assertFalse(report.passed)
        entry, = report.behavior
        self.assertTrue(entry["infrastructure"])
        self.assertFalse(entry["compared"])
        self.assertIn("boom", entry["reason"])
        self.assertIn("failed before producing results", report.notes[0])

    def test_crash_with_no_targets_is_a_note_in_report_mode(self):
        report = self.check()
        self.assertFalse(report.behavior)
        self.assertIn("failed before producing results", report.notes[0])


if __name__ == "__main__":
    unittest.main()
