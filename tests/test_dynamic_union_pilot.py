import json
import unittest
from pathlib import Path

import yaml


ROOT = Path(__file__).resolve().parent.parent


class DynamicUnionPilotConfigTest(unittest.TestCase):
    def test_pilot_is_opt_in_and_separate_from_required_ci(self):
        pilot = yaml.safe_load((ROOT / ".github/workflows/dynamic-union-pilot.yml").read_text())
        condition = pilot["jobs"]["pilot"]["if"]
        self.assertIn("workflow_dispatch", condition)
        self.assertIn("dynamic-union-pilot", condition)
        self.assertLessEqual(pilot["jobs"]["pilot"]["timeout-minutes"], 15)
        self.assertNotIn(
            "dynamic-union-pilot",
            (ROOT / ".github/workflows/ci.yml").read_text(),
            "the required CI workflow must not run the advisory pilot",
        )

    def test_manifest_bounds_and_evidence_fixture_are_fixed(self):
        manifest = json.loads((ROOT / "tests/fixtures/dynamic-union-pilot/pilot.json").read_text())
        resources = manifest["resources"]
        self.assertLessEqual(resources["maxTargets"], 8)
        self.assertLessEqual(resources["maxCasesPerFunction"], 12)
        self.assertLessEqual(resources["nodeTimeoutMs"], 2000)
        self.assertLessEqual(resources["leanTimeoutSeconds"], 90)
        self.assertLessEqual(resources["dockerTimeoutSeconds"], 240)
        self.assertEqual(resources["dockerCpus"], "2")
        self.assertEqual(resources["dockerMemory"], "2g")
        self.assertIn("src/number.ts::toFloat", manifest["cases"])
        self.assertIn("src/number.ts::toInt", manifest["cases"])
        self.assertEqual(manifest["mutation"]["target"], "src/number.ts::toFloat")
        self.assertTrue((ROOT / "tests/fixtures/dynamic-union-pilot/LICENSE-common-stuff.md").exists())
        self.assertTrue((ROOT / "tests/fixtures/dynamic-union-pilot/LICENSE-remeda.md").exists())


if __name__ == "__main__":
    unittest.main()
