// remeda support — the `purry`/`purryN` data-first/data-last dispatchers and the
// `lazy`/`purryOn` helpers they share. An overloaded export `f` whose whole body
// is `return purryN(impl, arguments.length, a…)` is modelled by its worker `impl`
// (emitted as `f`) plus a `f.last` wrapper for the data-last overload; lazy
// helpers fuse `pipe` stages through metadata the model cannot see, so a call to
// one is refused rather than approximated.
//
// A helper is only trusted when the callee's declaration is the pinned remeda
// release's file, byte for byte, and so is every helper file it reaches through
// relative imports — a vendored copy like `examples/ts-remeda/src/internal/`
// hashing to the official source. An installed `node_modules/remeda` ships
// compiled `.d.ts`/`.mjs`, never the hashed `.ts` source, so it fails the hash
// and is refused like any other look-alike. Anything that merely looks like
// `purry` — a same-name file with other contents — is not the dispatch the
// model assumes and is refused.

import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { dirname, join, resolve as resolvePath } from "node:path";

// The remeda release the model is pinned to (the version `packages/remeda` of
// remeda/remeda@v2.62.4 publishes). The manifest is every helper file that
// release ships, hashed.
export const REMEDA_VERSION = "2.62.4";
const REMEDA_MANIFEST = JSON.parse(readFileSync(new URL("./remeda-2.62.4.manifest.json", import.meta.url), "utf8"));

const hash = file => createHash("sha256").update(readFileSync(file)).digest("hex");
const basename = file => file.split("/").pop().split("\\").pop().replace(/\.d\.ts$/, ".ts");

// A relative runtime import inside a helper file must resolve to another
// manifest file; anything else (or a file that doesn't hash) makes the helper
// a look-alike. `import type` carries no runtime behavior and resolves to
// internal/types/ files outside the manifest, so it is skipped.
const IMPORTS = /(?:import|export)(?!\s+type\b)[^'"]*?from\s*['"]([^'"]+)['"]|import\s*\(\s*['"]([^'"]+)['"]/g;

function verify(file, seen) {
  const name = basename(file);
  if (!Object.hasOwn(REMEDA_MANIFEST, name)) return null; // not a helper at all
  if (seen.has(file)) return null;
  seen.add(file);
  let text;
  try { text = readFileSync(file, "utf8"); } catch { return { name }; }
  if (hash(file) !== REMEDA_MANIFEST[name]) return { name };
  // Only runtime imports carry behavior into the dispatch.
  for (const m of text.matchAll(IMPORTS)) {
    const rel = m[1] ?? m[2];
    if (!rel || !rel.startsWith(".")) continue;
    const base = resolvePath(dirname(file), rel);
    let dep = null;
    for (const cand of [`${base}.ts`, `${base}.tsx`, join(base, "index.ts"), base]) {
      if (existsSync(cand) && Object.hasOwn(REMEDA_MANIFEST, basename(cand))) { dep = cand; break; }
    }
    // A relative import to a non-manifest file, a manifest name at the wrong
    // path, or a hash mismatch: none of it is the pinned release's code.
    if (!dep) {
      const cand = [`${base}.ts`, `${base}.tsx`, base].find(existsSync) ?? `${base}.ts`;
      return { name: basename(cand), via: name };
    }
    const bad = verify(dep, seen);
    if (bad) return bad;
  }
  return null;
}

// The verified helper files `file` (itself trusted) reaches through relative
// imports, itself included — the set the Node comparison must really run.
export function remedaHelperFiles(file) {
  const files = [file];
  let text;
  try { text = readFileSync(file, "utf8"); } catch { return files; }
  for (const m of text.matchAll(IMPORTS)) {
    const rel = m[1] ?? m[2];
    if (!rel || !rel.startsWith(".")) continue;
    const base = resolvePath(dirname(file), rel);
    const dep = [`${base}.ts`, `${base}.tsx`, join(base, "index.ts"), base]
      .find(c => existsSync(c) && Object.hasOwn(REMEDA_MANIFEST, basename(c)));
    if (dep) files.push(...remedaHelperFiles(dep));
  }
  return [...new Set(files)];
}

// `file` is a declaration's source path (any slash flavour). Returns
//   { recognized }   — named like one of remeda's dispatch helpers
//   { trusted }      — and its bytes (plus every helper file it imports)
//                      are the pinned release's
export function remedaHelperFile(file) {
  const name = basename(file);
  if (!Object.hasOwn(REMEDA_MANIFEST, name)) return { recognized: false };
  const bad = verify(file, new Set());
  if (!bad) return { recognized: true, trusted: true };
  return { recognized: true, trusted: false,
    reason: bad.via
      ? `\`${bad.via}\` imports \`${bad.name}\`, which is not the remeda ${REMEDA_VERSION} helper the dispatch model is pinned to`
      : `\`${bad.name}\` here is not the remeda ${REMEDA_VERSION} helper the dispatch model is pinned to` };
}
