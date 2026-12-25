"""Executable Effect boundary semantics (phase 5) against pinned Effect.

`Effect.fromNullishOr`/`Effect.fromOption`, `Option` inputs and results, and
`Schema.decodeUnknownEffect`/`encodeEffect` on schemas a `decode:`/`encode:`
effects entry names. Each scripted case runs in Node against the pinned
effect 4.1.5 runtime and in the generated Lean, and the two must agree on the
outcome and the history: a present value, an absent one (`NoSuchElementError`
from the real runtime), a decode answered with a value, with a `SchemaError`,
and with a defect.

Runs inside the toolchain image:

    PROOFCI_TOOLCHAIN=1 python3 -m unittest tests.test_effect_boundary -v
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

PACKAGE = {"name": "ts-effect-boundary", "private": True, "type": "module",
           "dependencies": {"effect": "file:./effect-4.1.5.tgz"}}
LOCK = {"name": "ts-effect-boundary", "lockfileVersion": 3, "requires": True, "packages": {
    "": {"name": "ts-effect-boundary", "dependencies": PACKAGE["dependencies"]},
    "node_modules/effect": {
        "version": "4.1.5", "resolved": "file:effect-4.1.5.tgz", "license": "MIT",
        "integrity": "sha512-yUMWGknPZR9bHGtY+AskbG12KBDEBph2AvOTHiELt8U7hnvprLa1EyquPIbqCiXzJCRzAja0l22jdOHFLteUZw=="}}}
TSCONFIG = {"compilerOptions": {"strict": True, "target": "ES2022", "module": "ESNext", "moduleResolution": "Bundler"}}

# `Body` is not exported: the Node run must still find the constant the hooked
# `Schema` member is handed (the comparison emits it as `__proofci_Body`).
SOURCE = """import { Cause, Effect, Option, Schema } from "effect";
class LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}
const Body = Schema.Struct({ id: Schema.String, n: Schema.Number });
export function parse(raw: string): Effect.Effect<number, LoadError> {
  return Schema.decodeUnknownEffect(Body)(raw).pipe(
    Effect.map(b => b.n + 1),
    Effect.mapError(e => new LoadError({ message: "bad body" })));
}
export function parseOrZero(raw: string): Effect.Effect<number> {
  return Effect.gen(function* () {
    const body = yield* Schema.decodeUnknownEffect(Body)(raw);
    return body.n;
  }).pipe(Effect.catchTag("SchemaError", e => Effect.succeed(0)));
}
export function encodeId(b: { id: string; n: number }): Effect.Effect<string, Schema.SchemaError> {
  return Schema.encodeEffect(Body)(b).pipe(Effect.map(e => e.id));
}
export function need(x: number | undefined): Effect.Effect<number> {
  return Effect.gen(function* () {
    const v = yield* Effect.fromNullishOr(x);
    return v * 2;
  }).pipe(Effect.catchTag("NoSuchElementError", e => Effect.succeed(-1)));
}
export function needRaw(x: number | undefined): Effect.Effect<number, Cause.NoSuchElementError> {
  return Effect.fromNullishOr(x);
}
export function pick(o: Option.Option<number>): Effect.Effect<number, LoadError> {
  return Effect.fromOption(o).pipe(Effect.mapError(e => new LoadError({ message: "none" })));
}
export function wrap(x: number): Effect.Effect<Option.Option<number>> {
  return Effect.succeed(x > 0 ? Option.some(x) : Option.none());
}
"""

NAMES = ("parse", "parseOrZero", "encodeId", "need", "needRaw", "pick", "wrap")
TARGETS = [f"src/boundary.ts::{name}" for name in NAMES]
EFFECTS = [
    Effect("decodeBody", "decode", "src/boundary.ts::Body", "", "read"),
    Effect("encodeBody", "encode", "src/boundary.ts::Body", "", "read"),
]
UNDEFINED = {"__proofciValue": "undefined"}
SCHEMA_ERROR = {"_tag": "SchemaError", "ctor": "SchemaError", "lean": "Proofci.Package.effect.SchemaError"}


def decoded(raw, answer):
    return {"id": "decodeBody", "args": [raw], "answer": answer, "turns": 0}


def effect_cases():
    return {
        "src/boundary.ts::parse": [
            {"inputs": ["r1"], "trace": [decoded("r1", {"value": {"id": "a", "n": 4}})]},
            {"inputs": ["r2"], "trace": [decoded("r2", {"failed": SCHEMA_ERROR})]},
            {"inputs": ["r3"], "trace": [decoded("r3", {"kind": "Error", "reject": {"__proofciValue": "error", "value": ["Error", "boom"]}})]},
        ],
        "src/boundary.ts::parseOrZero": [
            {"inputs": ["r4"], "trace": [decoded("r4", {"failed": SCHEMA_ERROR})]},
            {"inputs": ["r5"], "trace": [decoded("r5", {"value": {"id": "b", "n": 7}})]},
        ],
        "src/boundary.ts::encodeId": [
            {"inputs": [{"id": "x", "n": 1}],
             "trace": [{"id": "encodeBody", "args": [{"id": "x", "n": 1}], "answer": {"value": {"id": "y", "n": 1}}, "turns": 0}]},
        ],
        "src/boundary.ts::need": [
            {"inputs": [5], "trace": []},
            {"inputs": [UNDEFINED], "trace": []},
            {"inputs": [0], "trace": []},
        ],
        "src/boundary.ts::needRaw": [
            {"inputs": [3], "trace": []},
            {"inputs": [UNDEFINED], "trace": []},
        ],
        "src/boundary.ts::pick": [
            {"inputs": [3], "trace": []},
            {"inputs": [UNDEFINED], "trace": []},
        ],
        "src/boundary.ts::wrap": [
            {"inputs": [2], "trace": []},
            {"inputs": [-1], "trace": []},
        ],
    }


@unittest.skipUnless(os.environ.get("PROOFCI_TOOLCHAIN"), "needs the ProofCI toolchain image")
class EffectBoundarySemantics(unittest.TestCase):
    maxDiff = None

    def test_pinned_runtime_and_generated_lean_agree_on_the_boundary(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            package = work / "repo" / "package"
            (package / "src").mkdir(parents=True)
            shutil.copy(EFFECT_TGZ, package)
            (package / "package.json").write_text(json.dumps(PACKAGE))
            (package / "package-lock.json").write_text(json.dumps(LOCK))
            (package / "tsconfig.json").write_text(json.dumps(TSCONFIG))
            (package / "src/boundary.ts").write_text(SOURCE)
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
            self.assertEqual((int(summary.group(1)), int(summary.group(2))), (15, 0), notes[-1])

            generated = (batch / "differential" / "Differential.lean").read_text()
            self.assertEqual(generated.count("ProofciDifferential.agreeAsync"), 14)
            self.assertEqual(generated.count("ProofciDifferential.agreeDefectAsync"), 1)
            # The decode was the world's answer, recorded in the history with its input,
            # never the real schema run on the string.
            self.assertIn("Proofci.Effects.Op.decodeBody => Js.Answer.value (Js.Settled.failed "
                          "(Proofci.Effects.Failure.SchemaError", generated)
            self.assertIn("Proofci.Effects.Op.encodeBody => Js.Answer.value (Js.Settled.fulfilled", generated)
            # The pinned runtime's own `NoSuchElementError` is the typed failure the model gives.
            self.assertIn("(some (Js.Settled.failed (Proofci.Effects.Failure.NoSuchElementError", generated)
            # An `Option` result reads back as the model's `Option`.
            self.assertIn("(some (Js.Settled.fulfilled (some (Js.lit (2)))))", generated)
            self.assertIn("(some (Js.Settled.fulfilled none))", generated)

            # Controlled negative: the replay must reject a wrong outcome. `need 5` is 10;
            # claiming 11 has to be a disagreement.
            negative = generated.replace("(some (Js.Settled.fulfilled (Js.lit (10))))",
                                         "(some (Js.Settled.fulfilled (Js.lit (11))))", 1)
            self.assertNotEqual(negative, generated)
            (ws.root / "Negative.lean").write_text(negative)
            replay = lean._lake(ws, ["env", "lean", "Negative.lean"], timeout=300)
            self.assertRegex(replay.output, r"PROOFCI_DIFF differ \d+", replay.output[-3000:])


if __name__ == "__main__":
    unittest.main()
