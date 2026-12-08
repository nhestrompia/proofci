import test from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, mkdirSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { inventory } from "./inventory.mjs";

test("inventory counts exported named functions deterministically", () => {
  const root = mkdtempSync(join(tmpdir(), "proofci-inventory-"));
  mkdirSync(join(root, "src", "internal"), { recursive: true });
  writeFileSync(join(root, "src", "direct.ts"), "export function direct() { return 1 }\nexport const arrow = () => 2\n");
  writeFileSync(join(root, "src", "alias.ts"), "function local() { return 3 }\nexport { local as renamed }\n");
  writeFileSync(join(root, "src", "private.ts"), "function hidden() { return 4 }\n");
  writeFileSync(join(root, "src", "direct.test.ts"), "export function testOnly() { return 5 }\n");
  writeFileSync(join(root, "src", "internal", "helper.ts"), "export function helper() { return 6 }\n");

  const all = inventory(root);
  assert.deepEqual(all.targets, [
    "src/alias.ts::local",
    "src/direct.ts::arrow",
    "src/direct.ts::direct",
    "src/internal/helper.ts::helper",
  ]);
  assert.equal(all.denominator, 4);
  assert.equal(inventory(root).sha256, all.sha256);

  const scoped = inventory(root, ["^src/internal/"]);
  assert.deepEqual(scoped.targets, [
    "src/alias.ts::local",
    "src/direct.ts::arrow",
    "src/direct.ts::direct",
  ]);
  assert.equal(scoped.denominator, 3);
});


test("inventory scope excludes symlinks and non-declaration public-ish callables", () => {
  const root = mkdtempSync(join(tmpdir(), "proofci-inventory-scope-"));
  const outside = mkdtempSync(join(tmpdir(), "proofci-inventory-outside-"));
  mkdirSync(join(root, "src"), { recursive: true });
  writeFileSync(join(root, "src", "direct.ts"), "export function direct() { return 1 }\n");
  writeFileSync(join(root, "src", "wrapped.ts"), "const wrap = f => f\nexport const wrapped = wrap((x) => x)\n");
  writeFileSync(join(root, "src", "reexport.ts"), "export { direct } from './direct.js'\n");
  writeFileSync(join(root, "src", "module.mts"), "export function moduleTs() { return 2 }\n");
  writeFileSync(join(outside, "outside.ts"), "export function outside() { return 3 }\n");
  writeFileSync(join(outside, "linked.ts"), "export function linkedFile() { return 4 }\n");
  symlinkSync(outside, join(root, "src", "outside-link"), "dir");
  symlinkSync(join(outside, "linked.ts"), join(root, "src", "linked.ts"), "file");

  assert.deepEqual(inventory(root).targets, ["src/direct.ts::direct"]);
});
