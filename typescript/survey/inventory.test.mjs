import test from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, mkdirSync, writeFileSync } from "node:fs";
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

  const publicOnly = inventory(root, ["^src/internal/"]);
  assert.deepEqual(publicOnly.targets, [
    "src/alias.ts::local",
    "src/direct.ts::arrow",
    "src/direct.ts::direct",
  ]);
  assert.equal(publicOnly.denominator, 3);
});
