// Sync test for the ProofCI agent skill (docs/skills/proofci). Every construct the
// skill lists as supported must still translate, and every construct it lists as
// refused must still fail, so the table an adopting agent reads can't drift from
// the translator. Each `source` is compiled as a whole a.ts with a.ts::f the target.
import assert from "node:assert/strict";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { after, test } from "node:test";
import { refusalCode } from "./hints.mjs";
import { translate } from "./translate.mjs";

const tablePath = join(dirname(fileURLToPath(import.meta.url)), "..", "docs", "skills", "proofci", "constructs.json");
const table = JSON.parse(readFileSync(tablePath, "utf8"));

const dir = mkdtempSync(join(tmpdir(), "constructs-"));
after(() => rmSync(dir, { recursive: true, force: true }));
let count = 0;

function outcome(source, files = {}, effects = []) {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  // Packages the translator's own install pins (`effect` for Effect support) resolve the
  // way a project under test resolves its dependencies.
  const modules = join(dirname(fileURLToPath(import.meta.url)), "node_modules");
  if (existsSync(modules)) symlinkSync(modules, join(root, "node_modules"), "dir");
  writeFileSync(join(root, "a.ts"), source);
  // Entries that need a helper file (e.g. a `purry` helper name-checks its own
  // filename) declare it as `files: { "<name>.ts": source }`.
  for (const [file, text] of Object.entries(files)) {
    mkdirSync(dirname(join(root, file)), { recursive: true });
    writeFileSync(join(root, file), text);
  }
  // Entries that rest on a policy entry (a `decode:` schema) declare it as `effects`.
  return translate({ root, module: "M", targets: ["a.ts::f"], effects });
}

for (const entry of table.supported) {
  test(`skill table: "${entry.construct}" translates`, () => {
    const result = outcome(entry.source, entry.files, entry.effects);
    const reason = result.failures["a.ts::f"] ?? result.fatal;
    assert.ok(!reason, `refused:\n${reason}\nin\n${entry.source}`);
    // Translating is not enough: the function must actually be emitted, not
    // just absent from the failures.
    const lean = result.names["a.ts::f"];
    assert.ok(lean, `no Lean name for a.ts::f\nin\n${entry.source}`);
    assert.match(result.source, new RegExp(`def ${lean.replaceAll(".", "\\.")}\\b`),
      `no 'def ${lean}' in the generated Lean for "${entry.construct}"`);
  });
}

for (const entry of table.refused) {
  test(`skill table: "${entry.construct}" is refused`, () => {
    const result = outcome(entry.source, entry.files, entry.effects);
    const reason = result.failures["a.ts::f"] ?? result.fatal;
    assert.ok(reason, `accepted:\n${entry.source}`);
    // Refused for the *expected* reason: a typo or a different unsupported
    // construct in the snippet must not silently satisfy this row.
    assert.ok(reason.includes(entry.reason),
      `expected refusal containing:\n${entry.reason}\ngot:\n${reason}`);
    // The table's `code` is the stable refusalCode a gaps.jsonl entry copies
    // from `scan --json`.
    assert.equal(refusalCode(reason), entry.code,
      `expected code '${entry.code}', got '${refusalCode(reason)}'`);
  });
}
