import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { POLICY, finer, rank, reach } from "./reach.mjs";

const dir = mkdtempSync(join(tmpdir(), "reach-"));
after(() => rmSync(dir, { recursive: true, force: true }));

test("a reason counts as single-blocker reach only when it is all a function needs", async () => {
  const root = join(dir, "p");
  mkdirSync(join(root, "src"), { recursive: true });
  writeFileSync(join(root, "src/m.ts"), `export function ok(a: number): number { return a + 1; }
export function one(a: unknown): number { return 1; }
export function two(a: unknown, b: any): number { return 1; }
export function untyped(a: number) { return a; }
`);
  const result = await reach({ repository: root, sample: ["src/m.ts::one", "src/m.ts::two"] });
  const byTarget = Object.fromEntries(result.rows.map(r => [r.target, r]));
  assert.equal(byTarget["src/m.ts::ok"].actual, null);
  assert.deepEqual(byTarget["src/m.ts::ok"].blockers, []);
  assert.deepEqual(byTarget["src/m.ts::untyped"].blockers, [POLICY]);
  assert.equal(result.all.policyOnly, 1);
  const unknown = result.all.ranking.find(r => r.blocker === "the type `unknown` is not supported yet");
  assert.equal(unknown.single, 1, JSON.stringify(result.all.ranking));
  assert.equal(unknown.present, 2);
  assert.equal(result.sample.functions, 2);
  assert.equal(result.sample.translated, 0);
});

test("finer keeps the named type and the package of outside code", () => {
  assert.equal(finer("src/a.ts:3: the type `Foo<1>` is not supported yet\nHow to fix: x"), "the type `Foo<N>` is not supported yet");
  assert.equal(finer("/w/node_modules/.bun/viem@2.1.0+ab/node_modules/viem/_types/x.d.ts is outside the translated package"),
    "code outside the translated package (viem)");
  assert.equal(finer("src/a.ts:9: add a return type of `number`: functions a guarantee reaches must write out their types"), POLICY);
});

test("rank orders by single-blocker reach, then presence", () => {
  const rows = [{ target: "a", blockers: ["x"], actual: "x" }, { target: "b", blockers: ["x", "y"], actual: "y" },
    { target: "c", blockers: ["y", "z"], actual: "y" }, { target: "d", blockers: [], actual: null }];
  const { ranking, translated, clean } = rank(rows);
  assert.deepEqual(ranking.map(r => [r.blocker, r.single, r.present, r.first]), [["x", 1, 2, 1], ["y", 0, 2, 2], ["z", 0, 1, 0]]);
  assert.equal(translated, 1);
  assert.equal(clean, 1);
});
