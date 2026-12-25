// Ranks translation blockers by single-blocker reach: for each refusal reason,
// how many functions would translate if only that reason were removed. A
// function's blockers co-occur, so the first reason the translator reports
// (what the scorecard shows) overstates fixes that only move a function on to
// its next refusal. This counts a function for a reason only when that reason is
// the whole of what it, and everything it calls, needs.
//
// It is a measurement on top of `blockers.mjs` and the real translator; nothing
// here changes what a translation accepts. The policy that functions a guarantee
// reaches must write out their types is counted as its own blocker.
//
// Usage: node survey/reach.mjs <config.json>
// config: { repository, package, exclude?: string[], sample?: string[], out }
// Writes { rows, ranking, sample: {...}, all: {...} } to `out`.

import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { inventory } from "./inventory.mjs";
import { Translator, translate } from "../translate.mjs";
import { protectedPaths } from "../paths.mjs";

export const POLICY = "policy: functions a guarantee reaches must write out their types";

// A finer kind than `blockers.mjs`'s: the named type, helper or construct is kept,
// because which type is missing decides what to build. Locations and numbers fold.
export function finer(message) {
  const text = message.split("\n")[0].replace(/^[^:\s]*:\d+: /, "");
  if (/outside the translated package/.test(text)) {
    const pkg = text.match(/node_modules\/(?:\.bun\/[^/]+\/node_modules\/)?((?:@[^/]+\/)?[^/]+)/);
    return `code outside the translated package (${pkg ? pkg[1] : "local"})`;
  }
  const type = text.match(/^the type `(.*)` is not supported yet/s);
  if (type) return `the type \`${type[1].replace(/\d+n?\b/g, "N").slice(0, 60)}\` is not supported yet`;
  if (/^add .*: functions a guarantee reaches must write out their types/.test(text)) return POLICY;
  return text.replace(/\d+/g, "N").slice(0, 140);
}

// What the real translator says, one function at a time inside one program.
function actual(root, repository, targets) {
  const result = translate({ root, module: "Reach", targets, repository, policyRoot: repository, requireTypes: true });
  return Object.fromEntries(targets.map(t => [t, result.failures[t] ? finer(result.failures[t]) : null]));
}

export function rank(rows, filter = () => true) {
  const chosen = rows.filter(filter);
  const single = new Map(), any = new Map(), first = new Map();
  for (const row of chosen) {
    for (const b of row.blockers) any.set(b, (any.get(b) ?? 0) + 1);
    if (row.blockers.length === 1) single.set(row.blockers[0], (single.get(row.blockers[0]) ?? 0) + 1);
    if (row.actual) first.set(row.actual, (first.get(row.actual) ?? 0) + 1);
  }
  const ranking = [...any.keys()].map(b => ({ blocker: b, single: single.get(b) ?? 0, present: any.get(b), first: first.get(b) ?? 0 }))
    .sort((a, b) => b.single - a.single || b.present - a.present || a.blocker.localeCompare(b.blocker));
  return {
    functions: chosen.length,
    translated: chosen.filter(r => r.actual === null).length,
    clean: chosen.filter(r => !r.blockers.length).length,
    policyOnly: chosen.filter(r => r.blockers.length === 1 && r.blockers[0] === POLICY).length,
    ranking,
  };
}

// `blockers.mjs` patches the shared `Scope` methods to recover from refusals, so
// the real translator's verdicts are taken first and it is only loaded after.
export async function reach({ repository, package: pkg = ".", exclude = [], sample = [] }) {
  const root = join(repository, pkg);
  const { targets } = inventory(root, exclude);
  const says = actual(root, repository, targets);
  const { measure } = await import("./blockers.mjs");
  const paths = protectedPaths(repository, repository);
  const translator = new Translator(root, targets, paths, repository);
  const measured = measure(root, targets, paths, { translator, categorize: finer });
  const rows = measured.map(row => {
    const blockers = new Set(row.blockers);
    if (row.untyped) blockers.add(POLICY);
    return { target: row.target, blockers: [...blockers].sort(), actual: says[row.target] };
  });
  const inSample = new Set(sample);
  return { rows, sample: rank(rows, r => inSample.has(r.target)), all: rank(rows) };
}

if (process.argv[1]?.endsWith("reach.mjs")) {
  const config = JSON.parse(readFileSync(process.argv[2], "utf8"));
  const result = await reach(config);
  writeFileSync(config.out, JSON.stringify(result, null, 2) + "\n");
  for (const [label, part] of [["sample", result.sample], ["all", result.all]]) {
    console.log(`${label}: ${part.translated}/${part.functions} translated, ${part.clean} with no blocker found, ${part.policyOnly} blocked only by the return-type policy`);
    for (const r of part.ranking.slice(0, 15)) console.log(`  ${String(r.single).padStart(3)} single ${String(r.present).padStart(3)} present ${String(r.first).padStart(3)} first  ${r.blocker}`);
  }
}
