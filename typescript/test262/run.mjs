#!/usr/bin/env node
// Offline generator for the conformance probe. It writes Conformance.lean and
// rows.json into the directory named on the command line; running that Lean file
// is the semantic check (done by tests/test_test262_conformance.py in the image).
import { mkdirSync } from "node:fs";
import { resolve } from "node:path";
import { buildConformance } from "./harness.mjs";

const out = resolve(process.argv[2] ?? (() => { throw new Error("usage: node typescript/test262/run.mjs <out-dir>"); })());
mkdirSync(out, { recursive: true });
const result = await buildConformance(out);
console.log(JSON.stringify({ lean: result.leanFile, rows: result.rowsFile, counts: result.counts }));
