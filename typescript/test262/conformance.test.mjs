import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { buildConformance, CONTROLS, loadManifest, validateManifest } from "./harness.mjs";

const dir = mkdtempSync(join(tmpdir(), "proofci-test262-"));
after(() => rmSync(dir, { recursive: true, force: true }));

test("the pinned manifest is attributed, bounded and non-vacuous", () => {
  const manifest = loadManifest();
  assert.deepEqual(validateManifest(manifest), { supported: 37, unsupported: 6, total: 43 });
  assert.equal(manifest.test262.revision, "b0f0d0972a66d8d35665c16edba725889faef15b");
  assert.equal(new Set(manifest.rows.map(row => row.category)).size, 5);
  assert.ok(readFileSync(new URL("./LICENSE-test262", import.meta.url), "utf8").includes("Copyright (C) 2012 Ecma International"));
});

test("rows are generated through the real TypeScript-to-Core lowering", async () => {
  const out = join(dir, "build");
  const result = await buildConformance(out);
  assert.equal(result.counts.total, 43);
  assert.match(result.lean, /def src_ops_add\s*:\s*Fn[\s\S]*?\.bin\s+\.add[\s\S]*?\.var\s+"a"[\s\S]*?\.var\s+"b"/, "addition does not use the lowered variables");
  assert.match(result.lean, /def src_ops_coalesce\s*:\s*Fn[\s\S]*?\.coalesce[\s\S]*?\.var\s+"a"[\s\S]*?\.var\s+"b"/, "nullish coalescing is not lowered");
  assert.match(result.lean, /def src_ops_numberFromString\s*:\s*Fn[\s\S]*?\.prim\s+\.toNum[\s\S]*?\.var\s+"a"/, "explicit Number coercion is not lowered");
  assert.equal((result.lean.match(/^#eval /gm) ?? []).length, 43 + CONTROLS.length, "43 rows plus isolated comparator controls");
  assert.ok(result.lean.includes("def wrongAddControl"), "the deliberately wrong isolated control is missing");
  assert.ok(result.lean.includes("def sameValue262"), "the SameValue comparator is missing");
  const rows = JSON.parse(readFileSync(result.rowsFile, "utf8"));
  assert.equal(rows.rows.filter(row => row.status === "unsupported").length, 6);
  assert.ok(rows.rows.every(row => row.status !== "unsupported" || (row.coreOutcome && row.coreReason && row.languageExclusion)));
  assert.deepEqual(rows.controls, CONTROLS);
});

test("unsupported rows distinguish JavaScript expectations, language exclusion and Core outcomes", () => {
  const manifest = loadManifest();
  const outcomes = {};
  for (const row of manifest.rows.filter(row => row.status === "unsupported")) {
    assert.ok(row.expected, row.id);
    assert.ok(row.unsupported.languageExclusion.length > 0, row.id);
    assert.ok(row.unsupported.coreReason.length > 0, row.id);
    outcomes[row.id] = row.unsupported.coreOutcome;
  }
  assert.deepEqual(outcomes, {
    "unsupported-add-boolean-number": "thrown-typeerror",
    "unsupported-add-string-number": "thrown-typeerror",
    "unsupported-number-hex": "stuck",
    "unsupported-number-fraction": "stuck",
    "unsupported-number-infinity": "stuck",
    "unsupported-number-negative-zero": "stuck",
  });
});

test("number expectations encode SameValue rather than a NaN payload", () => {
  const manifest = loadManifest();
  const nanExpectations = manifest.rows.filter(row => row.expected.type === "number" && row.expected.js === "NaN");
  assert.ok(nanExpectations.length >= 2, "the probe no longer covers result NaN");
  for (const row of nanExpectations) {
    assert.equal(row.expected.nan, true, row.id);
    assert.ok(!("bits" in row.expected), `${row.id} pins a NaN payload`);
  }
  const zeroBits = new Set(manifest.rows
    .filter(row => row.expected.type === "number" && row.expected.bits)
    .map(row => row.expected.bits));
  assert.ok(zeroBits.has("0x0000000000000000"), "positive zero is not checked bit-exactly");
  assert.ok(zeroBits.has("0x8000000000000000"), "negative zero is not checked bit-exactly");
});

test("the manually checked extraction correction stays pinned", () => {
  const row = loadManifest().rows.find(row => row.id === "number-negative-digits");
  assert.equal(row.reference, "assertion 21");
  assert.equal(row.assertion, 'Number("-7") === -7');
});

test("manifest validation rejects unknown outcomes, missing reasons and NaN payloads", () => {
  const reclassified = structuredClone(loadManifest());
  reclassified.rows.find(row => row.id === "unsupported-number-hex").unsupported.coreOutcome = "exceptional";
  assert.throws(() => validateManifest(reclassified), /unknown Core outcome|invalid Test262 manifest/);

  const missingReason = structuredClone(loadManifest());
  delete missingReason.rows.find(row => row.id === "unsupported-number-hex").unsupported.coreReason;
  assert.throws(() => validateManifest(missingReason), /reason for its Core outcome/);

  const payload = structuredClone(loadManifest());
  const nan = payload.rows.find(row => row.id === "add-opposite-infinities").expected;
  nan.bits = "0x7ff8000000000000";
  assert.throws(() => validateManifest(payload), /not a pinned payload/);
});
