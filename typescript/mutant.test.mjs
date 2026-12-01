import { test } from "node:test";
import assert from "node:assert/strict";
import { checkMutant } from "./mutant.mjs";

const original = `import { k } from "./k";
// helper
export function take(s: string, n: number): string {
  return s.slice(0, n);
}

export const twice = (x: number): number => x * 2;
`;

test("a body-only change is valid and splices into the target", () => {
  const mutant = original.replace("s.slice(0, n)", "s.slice(0, n + 1)");
  const target = "// moved\n\n" + original.replace("x * 2", "x + x");
  const r = checkMutant({ reference: original, mutant, target, name: "take" });
  assert.equal(r.ok, true);
  assert.match(r.source, /s\.slice\(0, n \+ 1\)/);
  assert.match(r.source, /x \+ x/);
  assert.equal(r.line, 6);
  assert.equal(r.text, "return s.slice(0, n + 1);");
});

test("comments and layout outside the function are not changes", () => {
  const mutant = original.replace("// helper", "// other comment").replace("x * 2", "x  *  2")
    .replace("s.slice(0, n)", "s.slice(1, n)");
  assert.equal(checkMutant({ reference: original, mutant, target: original, name: "take" }).ok, true);
});

test("an arrow const is a function too", () => {
  const mutant = original.replace("x * 2", "x * 3");
  const r = checkMutant({ reference: original, mutant, target: original, name: "twice" });
  assert.equal(r.ok, true);
  assert.equal(r.line, 7);
});

test("touching another declaration is refused", () => {
  const mutant = original.replace("x * 2", "x * 3").replace("s.slice(0, n)", "s.slice(1, n)");
  assert.match(checkMutant({ reference: original, mutant, target: original, name: "take" }).reason,
               /changes code outside `take`/);
});

test("changing the signature is refused", () => {
  const mutant = original.replace("n: number): string", "n: number): string | undefined");
  assert.match(checkMutant({ reference: original, mutant, target: original, name: "take" }).reason,
               /changes the signature/);
});

test("an unchanged function, a missing one and a parse error are refused", () => {
  assert.match(checkMutant({ reference: original, mutant: original, target: original, name: "take" }).reason,
               /does not change/);
  assert.match(checkMutant({ reference: original, mutant: original, target: original, name: "nope" }).reason,
               /no top-level function `nope`/);
  assert.match(checkMutant({ reference: original, mutant: original + "\nfunction (", target: original, name: "take" }).reason,
               /does not parse/);
  const gone = original.replace(/export function take[\s\S]*?\n}\n/, "");
  assert.match(checkMutant({ reference: original, mutant: original.replace("(0, n)", "(1, n)"), target: gone, name: "take" }).reason,
               /no longer has/);
});

test("a base mutant survives unrelated edits to the module", () => {
  const mutant = original.replace("s.slice(0, n)", "s.slice(1, n)");
  const target = original.replace("x * 2", "x + x").replace("// helper", "const extra = 1;");
  assert.match(checkMutant({ reference: target, mutant, target, name: "take" }).reason, /outside `take`/);
  const r = checkMutant({ reference: target, mutant, target, name: "take", strict: false });
  assert.equal(r.ok, true);
  assert.match(r.source, /s\.slice\(1, n\)[\s\S]*x \+ x/);
  assert.match(checkMutant({ reference: target, mutant: target, target, name: "take", strict: false }).reason,
               /does not change/);
});

test("a base mutant must keep the code's signature", () => {
  const mutant = original.replace("(s: string, n: number)", "(n: number, s: string)");
  assert.notEqual(mutant, original);
  assert.match(checkMutant({ reference: original, mutant, target: original, name: "take", strict: false }).reason,
               /signature/);
});
