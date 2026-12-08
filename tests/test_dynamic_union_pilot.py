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
        self.assertTrue(manifest["mutation"]["required"])
        self.assertEqual(manifest["proof"], {"target": "src/number.ts::toFloat", "theorem": "toFloat_number_dynamic"})
        by_namespace = {module["namespace"]: module for module in manifest["modules"]}
        self.assertEqual(by_namespace["PilotNumber"]["expect"], {"typed": {"status": "refused", "code": "type-union"}, "dynamic": "translated"})
        self.assertEqual(by_namespace["PilotSlice"]["expect"]["dynamic"], "unsupported")
        self.assertEqual(by_namespace["PilotMissing"]["expect"]["typed"]["code"], "other")
        float_models = [case.get("model", "modeled") for case in manifest["cases"]["src/number.ts::toFloat"]]
        int_models = [case.get("model", "modeled") for case in manifest["cases"]["src/number.ts::toInt"]]
        self.assertEqual(float_models, ["modeled"] * 7 + ["unmodeled"] * 2)
        self.assertEqual(int_models, ["modeled"] * 4 + ["unmodeled"] * 2)
        self.assertTrue((ROOT / "tests/fixtures/dynamic-union-pilot/LICENSE-common-stuff.md").exists())
        self.assertTrue((ROOT / "tests/fixtures/dynamic-union-pilot/LICENSE-remeda.md").exists())

    def test_documented_subprocess_bounds_cover_every_lean_invocation(self):
        script = (ROOT / "typescript/dynamic-union-pilot-lean.sh").read_text()
        self.assertIn('timeout "$SECONDS_LIMIT" lean -o "$OUT/Dyn.olean"', script)
        self.assertIn('timeout "$SECONDS_LIMIT" lean -o "$OUT/$mod.olean"', script)
        self.assertIn('timeout "$SECONDS_LIMIT" lean "$file"', script)

    def test_repeated_run_ignores_older_dyn_timestamps_and_image_oleans(self):
        script = (ROOT / "typescript/dynamic-union-pilot-lean.sh").read_text()
        self.assertIn('SCRATCH=$(mktemp -d /tmp/dynamic-union-pilot.XXXXXX)', script)
        self.assertIn('OUT="$SCRATCH/olean"', script)
        self.assertIn('SRC="$SCRATCH/src"', script)
        self.assertIn('cp /src/spike/dynamic/Dyn.lean "$SRC/Dyn.lean"', script)
        self.assertIn('cp "$PILOT/$f" "$SRC/$f"', script)
        self.assertIn('cp /src/tests/fixtures/dynamic-union-pilot/proofs/PilotProofs.lean "$SRC/PilotProofs.lean"', script)
        self.assertNotIn('cp "$PILOT"/*.lean', script)
        self.assertNotIn('-ot Dyn.lean', script)
        self.assertNotIn('OUT="$PILOT/olean"', script)
        self.assertNotIn('rm -rf', script)
        self.assertNotIn('echo 0 >"$PILOT/dyn-build.status"', script)

    def test_docker_timeout_has_explicit_container_cleanup(self):
        harness = (ROOT / "typescript/dynamic-union-pilot.mjs").read_text()
        self.assertIn('"--name", container', harness)
        self.assertIn('spawnSync("docker", ["rm", "-f", container]', harness)
        self.assertNotIn('fs.rmSync(outDir, { recursive: true', harness)


if __name__ == "__main__":
    unittest.main()
