import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { buildConformance, loadManifest, validateManifest } from "./harness.mjs";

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
  assert.ok(result.lean.includes("def src_ops_add : Fn"), "the real lowered function is absent");
  assert.ok(result.lean.includes(".ret (.bin .add (.var \"a\") (.var \"b\"))"), "addition does not use the lowered variables");
  assert.ok(result.lean.includes(".ret (.coalesce (.var \"a\") (.var \"b\"))"), "nullish coalescing is not lowered");
  assert.ok(result.lean.includes(".ret (.prim .toNum [.var \"a\"])]"), "explicit Number coercion is not lowered");
  assert.equal((result.lean.match(/^#eval /gm) ?? []).length, 44, "43 rows plus the isolated negative control");
  assert.ok(result.lean.includes("def wrongAddControl"), "the deliberately wrong isolated control is missing");
  const rows = JSON.parse(readFileSync(result.rowsFile, "utf8"));
  assert.equal(rows.rows.filter(row => row.status === "unsupported").length, 6);
});

test("unsupported rows carry independent JavaScript outcomes and explicit reasons", () => {
  const manifest = loadManifest();
  for (const row of manifest.rows.filter(row => row.status === "unsupported")) {
    assert.ok(row.expected, row.id);
    assert.match(row.unsupported, /coercion|parse|preserve/);
    assert.ok(row.assertion.length > 0, row.id);
  }
});
