"""Executable `Effect.promise`/`Effect.tryPromise` semantics against pinned Effect.

Runs inside the toolchain image:

    PROOFCI_TOOLCHAIN=1 python3 -m unittest tests.test_effect_promise_semantics -v
"""
import json
import os
import re
import shutil
import tempfile
import unittest
from pathlib import Path

from proofci import lean, typescript
from proofci.manifest import Effect

ROOT = Path(__file__).resolve().parent.parent
EFFECT_TGZ = ROOT / "examples" / "ts-effect" / "effect-4.1.5.tgz"

PACKAGE = {"name": "ts-effect-promise", "private": True, "type": "module",
           "dependencies": {"effect": "file:./effect-4.1.5.tgz"}}
LOCK = {"name": "ts-effect-promise", "lockfileVersion": 3, "requires": True, "packages": {
    "": {"name": "ts-effect-promise", "dependencies": PACKAGE["dependencies"]},
    "node_modules/effect": {
        "version": "4.1.5", "resolved": "file:effect-4.1.5.tgz", "license": "MIT",
        "integrity": "sha512-yUMWGknPZR9bHGtY+AskbG12KBDEBph2AvOTHiELt8U7hnvprLa1EyquPIbqCiXzJCRzAja0l22jdOHFLteUZw=="}}}
TSCONFIG = {"compilerOptions": {"strict": True, "target": "ES2022", "module": "ESNext", "moduleResolution": "Bundler"}}

WORLD = """export async function getCount(id: string): Promise<number> { throw new Error("outside"); }
export interface Stats { size: bigint }
export interface StatOptions { bigint: true }
export interface FileHandle { stat(options: StatOptions): Promise<Stats> }
export interface OpenMediaFile { readonly handle: FileHandle }
"""

SOURCE = """import { Effect, Schema } from "effect";
import { getCount } from "./world";
import type { OpenMediaFile } from "./world";
class LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}
class MediaFileStatError extends Schema.TaggedError<MediaFileStatError>()("MediaFileStatError", { path: Schema.String, cause: Schema.Defect() }) {
  override get message(): string {
    return `Failed to read metadata for media file '${this.path}'.`;
  }
}
export function once(id: string): Effect.Effect<number, LoadError> {
  return Effect.gen(function* () {
    const n = yield* Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: u instanceof Error ? u.message : "bad" }) });
    return n + 1;
  });
}
export function sequential(id: string): Effect.Effect<number, LoadError> {
  return Effect.gen(function* () {
    const a = yield* Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: "first" }) });
    const b = yield* Effect.tryPromise({ try: () => getCount(id + "b"), catch: u => new LoadError({ message: "second" }) });
    return a + b;
  });
}
export function constructedOnly(id: string): Effect.Effect<number, LoadError> {
  const pending = Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: "constructed" }) });
  if (id === "run") return pending;
  return Effect.succeed(0);
}
export function promiseDefect(id: string): Effect.Effect<number> {
  return Effect.promise(() => getCount(id));
}
export function mapperDefect(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => { if (u instanceof Error && u.message === "before mapper") throw new Error("mapper"); return new LoadError({ message: "mapped" }); } });
}
export function syncOperation(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: u instanceof Error ? u.message : "sync bad" }) });
}
export const statMediaFile = Effect.fn("statMediaFile")(function* (filePath: string, file: OpenMediaFile) {
  return yield* Effect.tryPromise({ try: () => file.handle.stat({ bigint: true }), catch: cause => new MediaFileStatError({ path: filePath, cause }) });
});
"""

TARGETS = [f"src/effects.ts::{name}" for name in
           ("statMediaFile", "once", "sequential", "constructedOnly", "promiseDefect", "mapperDefect", "syncOperation")]
EFFECTS = [
    Effect("getCount", "call", "src/world.ts::getCount", "(id: string): Promise<number>", "read"),
    Effect("stat", "method", "FileHandle#stat", "(options: StatOptions): Promise<Stats>", "read"),
]


def encoded_error(kind, message):
    return {"kind": kind, "reject": {"__proofciValue": "error", "value": [kind, message]}}


def effect_cases():
    handle = {"__proofciHandle": 100, "__class": "FileHandle"}
    return {
        "src/effects.ts::statMediaFile": [
            {"inputs": ["/tmp/a", {"handle": handle}],
             "trace": [{"id": "stat", "args": [handle, {"bigint": True}],
                        "answer": {"value": {"size": {"__proofciValue": "bigint", "value": "42"}}}, "turns": 0}]},
            {"inputs": ["/tmp/a", {"handle": handle}],
             "trace": [{"id": "stat", "args": [handle, {"bigint": True}],
                        "answer": {"kind": "Error", "reject": "stat failed"}, "turns": 0}]},
        ],
        "src/effects.ts::once": [
            {"inputs": ["a"], "trace": [{"id": "getCount", "args": ["a"], "answer": {"value": 3}, "turns": 0}]},
            {"inputs": ["bad"], "trace": [{"id": "getCount", "args": ["bad"], "answer": encoded_error("Error", "load failed"), "turns": 0}]},
        ],
        "src/effects.ts::sequential": [
            {"inputs": ["x"], "trace": [
                {"id": "getCount", "args": ["x"], "answer": {"value": 2}, "turns": 0},
                {"id": "getCount", "args": ["xb"], "answer": {"value": 5}, "turns": 1}]},
            {"inputs": ["x"], "trace": [
                {"id": "getCount", "args": ["x"], "answer": encoded_error("Error", "first failed"), "turns": 0}]},
        ],
        "src/effects.ts::constructedOnly": [
            {"inputs": ["skip"], "trace": []},
            {"inputs": ["run"], "trace": [{"id": "getCount", "args": ["run"], "answer": {"value": 9}, "turns": 0}]},
        ],
        "src/effects.ts::promiseDefect": [
            {"inputs": ["bad"], "trace": [{"id": "getCount", "args": ["bad"], "answer": encoded_error("TypeError", "promise rejected"), "turns": 0}]},
        ],
        "src/effects.ts::mapperDefect": [
            {"inputs": ["bad"], "trace": [{"id": "getCount", "args": ["bad"], "answer": encoded_error("Error", "before mapper"), "turns": 0}]},
        ],
        "src/effects.ts::syncOperation": [
            {"inputs": ["sync"], "trace": [{"id": "getCount", "args": ["sync"], "answer": {**encoded_error("Error", "sync throw"), "sync": True}, "turns": 0}]},
        ],
    }


@unittest.skipUnless(os.environ.get("PROOFCI_TOOLCHAIN"), "needs the ProofCI toolchain image")
class EffectPromiseSemantics(unittest.TestCase):
    def test_pinned_runtime_and_generated_lean_agree_on_scripted_worlds(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            package = work / "repo" / "package"
            (package / "src").mkdir(parents=True)
            shutil.copy(EFFECT_TGZ, package)
            (package / "package.json").write_text(json.dumps(PACKAGE))
            (package / "package-lock.json").write_text(json.dumps(LOCK))
            (package / "tsconfig.json").write_text(json.dumps(TSCONFIG))
            (package / "src/world.ts").write_text(WORLD)
            (package / "src/effects.ts").write_text(SOURCE)
            checkout = package.parent
            vendor = work / "vendor"
            (work / "install").mkdir()
            self.assertEqual(typescript.install(checkout, "package", vendor, work / "install"), ["package"])
            extraction = typescript.extract(checkout, "package", work, TARGETS,
                                            vendor_dir=vendor, effects=EFFECTS)
            self.assertEqual(extraction.failures, {})
            (work / "lean-src").mkdir()
            (work / "lean-src/Contract.lean").write_text(f"import {extraction.module}\n")
            ws = lean.assemble(work / "lean", extraction.lean_file, extraction.module,
                               work / "lean-src", work / "lean-src")
            self.assertIsNone(lean.build_translation(ws))
            batch = work / "batch"
            batch.mkdir()
            detail = {}
            differ, notes, infra = typescript.differential(checkout, "package", batch, ws,
                                                           extraction, cases=1, timeout=300, priority=False,
                                                           effect_cases=effect_cases(), detail=detail)
            self.assertIsNone(infra, notes)
            self.assertEqual(differ, [])
            summary = re.search(r"(\d+) results agree, (\d+) inputs left", notes[-1])
            self.assertIsNotNone(summary, notes)
            self.assertEqual((int(summary.group(1)), int(summary.group(2))), (11, 0), notes[-1])

            generated = (batch / "differential" / "Differential.lean").read_text()
            self.assertEqual(generated.count("Js.agreeAsync"), 9)
            self.assertEqual(generated.count("Js.agreeDefectAsync"), 2)
            self.assertIn("Js.Settled.failed (Proofci.Effects.Failure.LoadError", generated)
            self.assertIn("Proofci.Effects.Failure.MediaFileStatError", generated)
            # The first rejection in `sequential` has exactly one history event: the second
            # operation is not invoked after the typed failure.
            case_five = next(line for line in generated.splitlines() if 'Js.agreeAsync "5"' in line)
            self.assertIn("| [e0] =>", case_five)
            self.assertNotIn("| [e0, e1] =>", case_five)
            # Constructing an effect and not returning it records no operation at all.
            case_six = next(line for line in generated.splitlines() if 'Js.agreeAsync "6"' in line)
            self.assertIn("| [] => true", case_six)
            # A synchronous throw from the operation itself is still one recorded call;
            # `tryPromise` maps it onto the typed failure channel.
            case_ten = next(line for line in generated.splitlines() if 'Js.agreeAsync "10"' in line)
            self.assertIn("| [e0] =>", case_ten)
            self.assertIn("[115, 121, 110, 99, 32, 116, 104, 114, 111, 119]", case_ten)

            # Controlled negative: the same replay must reject a wrong outcome/mapping.  The
            # first successful `once` case returned 4; claiming 5 has to be a disagreement.
            negative = generated.replace("(some (Js.Settled.fulfilled (Js.lit (4))))",
                                         "(some (Js.Settled.fulfilled (Js.lit (5))))", 1)
            self.assertNotEqual(negative, generated)
            (ws.root / "Negative.lean").write_text(negative)
            replay = lean._lake(ws, ["env", "lean", "Negative.lean"], timeout=300)
            self.assertIn("PROOFCI_DIFF differ 2", replay.output, replay.output[-3000:])


if __name__ == "__main__":
    unittest.main()
