// remeda support — the `purry`/`purryN` data-first/data-last dispatchers and the
// `lazy`/`purryOn` helpers they share. An overloaded export `f` whose whole body
// is `return purryN(impl, arguments.length, a…)` is modelled by its worker `impl`
// (emitted as `f`) plus a `f.last` wrapper for the data-last overload; lazy
// helpers fuse `pipe` stages through metadata the model cannot see, so a call to
// one is refused rather than approximated.
//
// A helper is only trusted when the callee's declaration is the pinned remeda
// release's file, byte for byte: an installed `node_modules/remeda` must report
// version REMEDA_VERSION, and a vendored copy (the documented adoption route)
// must hash to the same file as the official source. Anything that merely looks
// like `purry` — a same-name file with other contents — is not the dispatch the
// model assumes and is refused.

import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";

// The remeda release the model is pinned to (the version `packages/remeda` of
// remeda/remeda@v2.62.4 publishes). The manifest is every helper file that
// release ships, hashed.
export const REMEDA_VERSION = "2.62.4";
const REMEDA_MANIFEST = JSON.parse(readFileSync(new URL("./remeda-2.62.4.manifest.json", import.meta.url), "utf8"));

// `file` is a declaration's source path (any slash flavour). Returns
//   { recognized }   — named like one of remeda's dispatch helpers
//   { trusted }      — and its bytes are the pinned release's
export function remedaHelperFile(file) {
  const name = file.split("/").pop().replace(/\.d\.ts$/, ".ts");
  if (!Object.hasOwn(REMEDA_MANIFEST, name)) return { recognized: false };
  const installed = file.match(/node_modules[\/]remeda[\/]/);
  if (installed) {
    const manifest = join(dirname(file.split("node_modules/")[0] + "node_modules/remeda"), "package.json");
    if (existsSync(manifest) && JSON.parse(readFileSync(manifest, "utf8")).version !== REMEDA_VERSION) {
      return { recognized: true, trusted: false,
        reason: `the project's \`remeda\` reports ${JSON.parse(readFileSync(manifest, "utf8")).version}, but the dispatch model is pinned to remeda ${REMEDA_VERSION}` };
    }
  }
  try {
    if (createHash("sha256").update(readFileSync(file)).digest("hex") === REMEDA_MANIFEST[name]) return { recognized: true, trusted: true };
  } catch { /* unreadable: not the helper */ }
  return { recognized: true, trusted: false,
    reason: `\`${name}\` here is not the remeda ${REMEDA_VERSION} helper the dispatch model is pinned to` };
}
