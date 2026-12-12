"""End-to-end replay evidence for Effect promise rejections carrying Error values."""

import copy
import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from proofci import replay, sandbox, typescript

ROOT = Path(__file__).resolve().parents[1]
DEPENDENCIES = ROOT / "typescript" / "node_modules"
TARGET = "src/effects.ts::f"

SIGNATURE = {
    TARGET: {
        "file": "src/effects.ts",
        "name": "f",
        "params": [{"kind": "string"}],
        "result": {
            "kind": "effect",
            "value": {"kind": "number"},
            "errors": [{
                "tag": "LoadError",
                "ctor": "LoadError",
                "lean": "LoadError",
                "fields": [
                    {"name": "message", "type": {"kind": "string"}},
                    {"name": "cause", "type": {"kind": "error"}},
                ],
            }],
        },
        "exported": True,
        "async": True,
    }
}

EFFECTS = [{
    "id": "getCount",
    "call": "src/world.ts::getCount",
    "kind": "read",
    "params": [{"kind": "string"}],
    "returns": {"kind": "number"},
}]


def _direct_run(argv, *, cwd, env=None, timeout=600, **kwargs):
    environment = os.environ.copy()
    environment.update(env or {})
    try:
        done = subprocess.run(argv, cwd=cwd, env=environment, capture_output=True, text=True, timeout=timeout)
        return sandbox.Result(done.returncode, done.stdout + done.stderr)
    except subprocess.TimeoutExpired as error:
        output = (error.stdout or "") + (error.stderr or "")
        if isinstance(output, bytes):
            output = output.decode("utf-8", "replace")
        return sandbox.Result(124, output, True)


def _write_project(root, source):
    (root / "src").mkdir(parents=True)
    (root / "package.json").write_text(json.dumps({"type": "module", "dependencies": {"effect": "4.1.5"}}))
    os.symlink(DEPENDENCIES, root / "node_modules")
    (root / "src" / "effects.ts").write_text(source)
    (root / "src" / "world.ts").write_text(
        'export async function getCount(id: string): Promise<number> { throw new Error("outside"); }\n'
    )


BASE_SOURCE = '''import { Effect } from "effect";
import { getCount } from "./world";
const operation = (id: string) => Effect.tryPromise({
  try: () => getCount(id),
  catch: u => ({ _tag: "LoadError", message: u instanceof Error ? u.message : "bad", cause: u })
});
export function f(id: string) {
  return Effect.as(Effect.orElseSucceed(operation(id), () => 0), 0);
}
'''

HEAD_SOURCE = '''import { Effect } from "effect";
import { getCount } from "./world";
export function f(id: string) {
  return Effect.gen(function* () {
    yield* Effect.tryPromise({
      try: () => getCount(id),
      catch: u => ({ _tag: "LoadError", message: u instanceof Error ? u.message : "bad", cause: u })
    });
    return 0;
  });
}
'''


@unittest.skipUnless(
    shutil.which("node") and (DEPENDENCIES / "effect").is_dir() and (DEPENDENCIES / "typescript").is_dir(),
    "the TypeScript comparison dependencies are not installed",
)
class EffectErrorReplayTests(unittest.TestCase):
    def test_rejection_error_data_and_a_synchronous_throw_replay_exactly(self):
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            base = work / "base"
            head = work / "head"
            _write_project(base, BASE_SOURCE)
            _write_project(head, HEAD_SOURCE)
            extraction = type("Extraction", (), {
                "checkout": head,
                "package": ".",
                "files": ["src/effects.ts", "src/world.ts"],
                "imports": {
                    "src/effects.ts": {"./world": str(head / "src" / "world.ts")},
                    "src/world.ts": {},
                },
                "signatures": SIGNATURE,
                "effect_list": EFFECTS,
                "effects": {TARGET: ["getCount"]},
                "service_list": [],
                "services": {},
                "assumed": {},
                "binds": [],
            })()
            initial = work / "initial"
            initial.mkdir()
            with mock.patch.object(sandbox, "run", side_effect=_direct_run):
                entries, _notes = typescript.equivalence(
                    base, ".", ".", initial, extraction, [TARGET], cases=30, broad=False)
            entry = next(item for item in entries if item["function"] == TARGET)
            self.assertTrue(entry.get("compared"), entries)
            evidence = entry["evidence"][0]
            answer = evidence["headTrace"][0]["answer"]
            reject = answer["reject"]
            self.assertEqual(reject.get("__proofciValue"), "error")
            self.assertEqual(reject["value"][0], answer["kind"])
            self.assertIsInstance(reject["value"][1], str)
            head_result = json.loads(evidence["headOutcome"])["result"]
            self.assertIn('"cause":{"name":', head_result)
            self.assertIn('"message":', head_result)

            made = replay.payload_for(TARGET, evidence, extraction, ".")
            token = replay.encode(made)
            decoded = replay.decode(token)
            with mock.patch.object(sandbox, "run", side_effect=_direct_run):
                exact = replay.run(base, head, None, work / "exact", decoded)
            self.assertEqual(exact["status"], "reproduced", exact)

            synchronous = copy.deepcopy(decoded)
            for key in ("baseTrace", "headTrace"):
                synchronous[key][0]["answer"]["sync"] = True
                synchronous[key][0]["turns"] = 0
            synchronous = replay.decode(replay.encode(synchronous))
            with mock.patch.object(sandbox, "run", side_effect=_direct_run):
                thrown = replay.run(base, head, None, work / "synchronous", synchronous)
            self.assertEqual(thrown["status"], "reproduced", thrown)


if __name__ == "__main__":
    unittest.main()
