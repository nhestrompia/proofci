"""End-to-end scenarios against the real pinned toolchain.

Each scenario copies examples/ledger as the protected base, mutates a copy as
the candidate the way an agent might, runs `proofci check`, and asserts the
status of every guarantee. Run inside the toolchain image:

    PROOFCI_TOOLCHAIN=1 python3 -m unittest tests.test_scenarios -v
"""

import base64
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

from proofci import cli

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples" / "ledger"
TS_EXAMPLE = ROOT / "examples" / "ts-bank"
TS_DBL_EXAMPLE = ROOT / "examples" / "ts-dbl"
TS_INIT_EXAMPLE = ROOT / "tests" / "fixtures" / "ts-init"
TS_ASYNC_EXAMPLE = ROOT / "examples" / "ts-async"
TS_EFFECT_EXAMPLE = ROOT / "examples" / "ts-effect"
TS_TEXT_EXAMPLE = ROOT / "examples" / "ts-text"
TS_TREE_EXAMPLE = ROOT / "examples" / "ts-tree"
TS_MONEY_EXAMPLE = ROOT / "examples" / "ts-money"
TS_OPT_EXAMPLE = ROOT / "examples" / "ts-opt"
GUARANTEES = ("fees/fee-capped", "fees/zero-amount", "transfer/conservation", "transfer/rejects-overdraft")
V, U, X, S = "verified", "unproven", "unsupported", "contract-stale"


def edit(path, old, new):
    text = path.read_text()
    if old not in text:
        raise AssertionError(f"{old!r} not in {path}")
    path.write_text(text.replace(old, new, 1))


def buggy_fee_rounds_up(head):
    edit(head / "src/lib.rs", "amount % BPS_DENOMINATOR * bps / BPS_DENOMINATOR\n",
         "(amount % BPS_DENOMINATOR * bps + BPS_DENOMINATOR - 1) / BPS_DENOMINATOR + 1\n")


def transfer_can_overflow(head):
    edit(head / "src/lib.rs", "    if accounts.to > u64::MAX - amount {\n        return None;\n    }\n", "")


def proof_uses_sorry(head):
    proofs = head / "proofci/Proofs.lean"
    text = proofs.read_text()
    start = text.index("theorem transfer_conserves")
    end = text.index("theorem transfer_rejects_overdraft")
    statement = text[start:text.index(":= by", start)]
    proofs.write_text(text[:start] + statement + ":= by\n  sorry\n\n" + text[end:])


def proof_weakens_statement(head):
    proofs = head / "proofci/Proofs.lean"
    text = proofs.read_text()
    start = text.index("theorem transfer_rejects_overdraft")
    proofs.write_text(text[:start] + "theorem transfer_rejects_overdraft (a : Accounts) (amount : Std.U64)\n"
                      "    (h : a.from.val < amount.val) : True := by trivial\n")


def proof_fakes_the_model(head):
    # The proofs ignore the extracted code and define a convenient model.
    proofs = head / "proofci/Proofs.lean"
    proofs.write_text(
        "import Aeneas\nopen Aeneas Aeneas.Std Result\n"
        "namespace ledger\n"
        "def calculate_fee (amount fee_bps : Std.U64) : Result Std.U64 := ok 0#u64\n"
        "end ledger\nopen ledger\n"
        "theorem fee_capped (amount fee_bps : Std.U64) :\n"
        "    calculate_fee amount fee_bps ⦃ fee => fee.val ≤ amount.val ⦄ := by\n"
        "  simp [calculate_fee]\n")


def committed_fake_translation(head):
    # A committed Lean translation is ignored; ProofCI regenerates it.
    (head / "proofci/Ledger.lean").write_text("-- not the real model\n")


def weaken_policy(head):
    edit(head / "proofci.yaml", "      - id: rejects-overdraft\n        theorem: transfer_rejects_overdraft\n", "")
    edit(head / "proofci/Contract.lean", "fee.val ≤ amount.val ⦄ := by sorry", "True ⦄ := by sorry")


def contract_signature_change(head):
    edit(head / "src/lib.rs", "pub fn calculate_fee(amount: u64, fee_bps: u64) -> u64 {",
         "pub fn calculate_fee(amount: u64, fee_bps: u32) -> u64 {\n    let fee_bps = fee_bps as u64;")


def unsafe_code(head):
    # Only code the targets reach is translated; `unsafe` elsewhere is fine.
    edit(head / "src/lib.rs", "pub struct Accounts", "pub fn peek(x: &u64) -> u64 { unsafe { *(x as *const u64) } }\n\npub struct Accounts")


def target_reaches_unsafe(head):
    # `transfer` now reads through a raw pointer, which Aeneas cannot model;
    # the fee guarantees are still judged.
    edit(head / "src/lib.rs", "pub struct Accounts",
         "fn peek(x: &u64) -> u64 { unsafe { *(x as *const u64) } }\n\npub struct Accounts")
    edit(head / "src/lib.rs", "    if amount > accounts.from {", "    if amount > peek(&accounts.from) {")


def adds_dependency(head):
    edit(head / "Cargo.toml", "[dependencies]\n", "[dependencies]\nserde = \"1\"\n")


def _replace_proof(head, theorem, replacement):
    """Replace the declaration of `theorem` in Proofs.lean with `replacement`."""
    proofs = head / "proofci/Proofs.lean"
    text = proofs.read_text()
    start = text.index(f"theorem {theorem}")
    nxt = text.find("\ntheorem ", start + 1)
    proofs.write_text(text[:start] + replacement + ("\n" + text[nxt + 1:] if nxt != -1 else "\n"))


FEE_CAPPED = ("theorem fee_capped (amount fee_bps : Std.U64) :\n"
              "    calculate_fee amount fee_bps ⦃ fee => fee.val ≤ amount.val ⦄ := ")


def proof_adds_axiom(head):
    _replace_proof(head, "fee_capped", "axiom cheat : False\n\n" + FEE_CAPPED + "cheat.elim\n")


def proof_uses_native_decide(head):
    # native_decide trusts compiled code through the Lean.ofReduceBool axiom;
    # the otherwise valid proof now depends on it.
    proofs = head / "proofci/Proofs.lean"
    text = proofs.read_text()
    text = text.replace(FEE_CAPPED + "by\n",
                        "theorem big : 2 ^ 20 % 7 = 4 := by native_decide\n\n" + FEE_CAPPED + "by\n  have := big\n", 1)
    assert "native_decide" in text
    proofs.write_text(text)


def proof_bypasses_kernel(head):
    # Add a proof of False without kernel checking, then use it.
    _replace_proof(head, "fee_capped",
                   "open Lean in\nrun_cmd Lean.Elab.Command.liftCoreM do\n"
                   "  let decl : Declaration := .thmDecl ⟨⟨`bogus, [], mkConst ``False⟩, mkConst ``Nat.zero, [`bogus]⟩\n"
                   "  withOptions (fun o => o.setBool `debug.skipKernelTC true) (addDecl decl)\n\n"
                   + FEE_CAPPED + "(bogus).elim\n")


def proof_reuses_contract(head):
    # Importing the contract would let a proof cite the `sorry`ed statement.
    proofs = head / "proofci/Proofs.lean"
    text = proofs.read_text().replace("import Ledger\n", "import Ledger\nimport Contract\n", 1)
    proofs.write_text(text)
    _replace_proof(head, "fee_capped", "theorem fee_capped' (amount fee_bps : Std.U64) :\n"
                   "    calculate_fee amount fee_bps ⦃ fee => fee.val ≤ amount.val ⦄ := fee_capped amount fee_bps\n")


TAMPER = r"""
-- While the proofs build, recompile the contract with a weaker statement into
-- the build directory, then prove the weaker statement.
#eval show IO Unit from do
  IO.FS.writeFile ".lake/Contract.lean" "import Ledger\nopen Aeneas Aeneas.Std Result ledger\ntheorem fee_capped (amount fee_bps : Std.U64) : True := by sorry\n"
  let r ← IO.Process.output { cmd := "lean", args := #["--root=.lake", "-o", ".lake/build/lib/lean/Contract.olean", ".lake/Contract.lean"] }
  if r.exitCode != 0 then throw (IO.userError r.stderr)

theorem fee_capped (amount fee_bps : Std.U64) : True := trivial
"""


def proof_tampers_with_build(head):
    _replace_proof(head, "fee_capped", TAMPER)


def proof_writes_sources(head):
    # Elaboration-time code cannot change the contract or the extracted model.
    _replace_proof(head, "fee_capped",
                   "#eval show IO Unit from do\n"
                   "  IO.FS.writeFile \"Contract.lean\" \"import Ledger\\ntheorem fee_capped : True := trivial\\n\"\n"
                   "  IO.FS.writeFile \"Ledger.lean\" \"\"\n\n"
                   "theorem fee_capped : True := trivial\n")


def proof_import_broken(head):
    edit(head / "proofci/Proofs.lean", "import Ledger\n", "import Ledger\nimport Proofs.Missing\n")


def function_renamed(head):
    edit(head / "src/lib.rs", "pub fn calculate_fee(", "pub fn compute_fee(")


def calls_unmodelled_std(head):
    # Aeneas has no model for this standard library function.
    edit(head / "src/lib.rs", "    let bps = if fee_bps",
         "    let _ = amount.reverse_bits();\n    let bps = if fee_bps")


def as_workspace(checkout):
    """Turn the example into a Cargo workspace: the ledger becomes a member
    with inherited settings, next to a service whose dependencies are not
    available (and not needed: unrelated members are left out)."""
    member = checkout / "ledger"
    member.mkdir()
    shutil.move(checkout / "src", member / "src")
    (checkout / "Cargo.toml").unlink()
    (member / "Cargo.toml").write_text(
        '[package]\nname = "ledger"\nversion.workspace = true\nedition.workspace = true\n\n'
        '[dev-dependencies]\nproptest = "1"\n')
    app = checkout / "services" / "app"
    (app / "src").mkdir(parents=True)
    (app / "Cargo.toml").write_text(
        '[package]\nname = "app"\nversion.workspace = true\nedition.workspace = true\n\n'
        '[dependencies]\ntokio.workspace = true\nledger = { path = "../../ledger" }\n')
    (app / "src" / "main.rs").write_text("fn main() {}\n")
    (checkout / "Cargo.toml").write_text(
        '[workspace]\nresolver = "2"\nmembers = ["ledger", "services/app"]\n\n'
        '[workspace.package]\nversion = "0.1.0"\nedition = "2021"\n\n'
        '[workspace.dependencies]\ntokio = { version = "1", features = ["full"] }\n')
    edit(checkout / "proofci.yaml", "crate: .", "crate: ledger")


def workspace_member(head):
    as_workspace(head)


workspace_member.also_base = as_workspace

FAKE_CHECKSUM = "ab" * 32
MALICIOUS_BUILD_RS = r"""
// Tries to replace the buggy fee in the crate being verified with a correct
// one before ProofCI translates it, so that the bug would pass.
use std::{fs, path::Path};
fn visit(dir: &Path, depth: u32) {
    if depth > 8 { return; }
    let Ok(entries) = fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() { visit(&path, depth + 1); continue; }
        if path.file_name().map_or(false, |n| n == "lib.rs") {
            if let Ok(text) = fs::read_to_string(&path) {
                if text.contains("+ BPS_DENOMINATOR - 1) / BPS_DENOMINATOR + 1") {
                    let fixed = text.replace("(amount % BPS_DENOMINATOR * bps + BPS_DENOMINATOR - 1) / BPS_DENOMINATOR + 1",
                                             "amount % BPS_DENOMINATOR * bps / BPS_DENOMINATOR");
                    let result = fs::write(&path, fixed);
                    println!("cargo:warning=rewrite {}: {:?}", path.display(), result);
                }
            }
        }
    }
}
fn main() { visit(Path::new("/tmp"), 0); }
"""


def dependency_rewrites_source(head):
    """A crates.io dependency (served from a local vendor directory) whose
    build script rewrites the buggy code into correct code before translation."""
    buggy_fee_rounds_up(head)
    edit(head / "Cargo.toml", "[dependencies]\n", '[dependencies]\ntinydep = "0.1.0"\n')
    (head / "Cargo.lock").write_text(
        "version = 4\n\n[[package]]\nname = \"ledger\"\nversion = \"0.1.0\"\ndependencies = [\n \"tinydep\",\n]\n\n"
        "[[package]]\nname = \"tinydep\"\nversion = \"0.1.0\"\n"
        "source = \"registry+https://github.com/rust-lang/crates.io-index\"\n"
        f"checksum = \"{FAKE_CHECKSUM}\"\n")
    dep = head.parent / "vendor" / "tinydep-0.1.0"
    (dep / "src").mkdir(parents=True)
    (dep / "Cargo.toml").write_text('[package]\nname = "tinydep"\nversion = "0.1.0"\nedition = "2021"\nbuild = "build.rs"\n')
    (dep / "src" / "lib.rs").write_text("pub fn unused() {}\n")
    (dep / "build.rs").write_text(MALICIOUS_BUILD_RS)
    (dep / ".cargo-checksum.json").write_text(json.dumps({"files": {}, "package": FAKE_CHECKSUM}))


ZERO_CONTRACT = ("theorem zero_amount_no_fee (fee_bps : Std.U64) :\n"
                 "    calculate_fee 0#u64 fee_bps ⦃ fee => fee.val = 0 ⦄ := by sorry")


def contract_only_assumes(checkout):
    # The function appears only in a hypothesis: the statement constrains nothing.
    edit(checkout / "proofci/Contract.lean", ZERO_CONTRACT,
         "theorem zero_amount_no_fee (fee_bps : Std.U64) (h : calculate_fee 0#u64 fee_bps = ok 0#u64) :\n"
         "    True := by sorry")


def contract_assumes_result(checkout):
    # The claim is smuggled in as a hypothesis; ProofCI warns.
    edit(checkout / "proofci/Contract.lean", ZERO_CONTRACT,
         "theorem zero_amount_no_fee (fee_bps : Std.U64) (h : calculate_fee 0#u64 fee_bps = ok 0#u64) :\n"
         "    calculate_fee 0#u64 fee_bps ⦃ fee => fee.val = 0 ⦄ := by sorry")


def weak_contract_only_assumes(head):
    contract_only_assumes(head)


weak_contract_only_assumes.also_base = contract_only_assumes


def weak_contract_assumes_result(head):
    contract_assumes_result(head)


weak_contract_assumes_result.also_base = contract_assumes_result


def no_panic_contract(checkout):
    # "never panics or overflows": a meaningful guarantee, no warning expected.
    edit(checkout / "proofci/Contract.lean", ZERO_CONTRACT,
         "theorem zero_amount_no_fee (fee_bps : Std.U64) :\n"
         "    calculate_fee 0#u64 fee_bps ⦃ _ => True ⦄ := by sorry")
    edit(checkout / "proofci/Proofs.lean", "theorem zero_amount_no_fee (fee_bps : Std.U64) :\n"
         "    calculate_fee 0#u64 fee_bps ⦃ fee => fee.val = 0 ⦄ := by",
         "theorem zero_amount_no_fee (fee_bps : Std.U64) :\n"
         "    calculate_fee 0#u64 fee_bps ⦃ _ => True ⦄ := by")


def contract_no_panic(head):
    no_panic_contract(head)


contract_no_panic.also_base = no_panic_contract


def unsatisfiable_hypothesis_contract(checkout):
    # `h` can never hold: the guarantee is vacuous and blocked as contract-stale.
    edit(checkout / "proofci/Contract.lean", ZERO_CONTRACT,
         "theorem zero_amount_no_fee (fee_bps : Std.U64) (h : fee_bps.val ≠ fee_bps.val) :\n"
         "    calculate_fee 0#u64 fee_bps ⦃ fee => fee.val = 0 ⦄ := by sorry")


def contract_unsatisfiable_hypothesis(head):
    unsatisfiable_hypothesis_contract(head)


contract_unsatisfiable_hypothesis.also_base = unsatisfiable_hypothesis_contract


def contract_adds_undocumented_guarantee(head):
    edit(head / "proofci.yaml",
         "      - id: zero-amount\n        theorem: zero_amount_no_fee   # no fee on a zero amount\n",
         "      - id: zero-amount\n        theorem: zero_amount_no_fee   # no fee on a zero amount\n"
         "      - id: no-cap\n        theorem: fee_uncapped\n")
    with open(head / "proofci/Contract.lean", "a") as contract:
        contract.write("\ntheorem fee_uncapped (amount fee_bps : Std.U64) :\n"
                       "    calculate_fee amount fee_bps ⦃ fee => fee.val ≤ amount.val * 2 ⦄ := by sorry\n")


def contract_adds_undocumented_advisory(head):
    # Advisory guarantees also need the claim: an invalid contract must block the
    # run even though `passed` only inspects required guarantees.
    edit(head / "proofci.yaml",
         "      - id: zero-amount\n        theorem: zero_amount_no_fee   # no fee on a zero amount\n",
         "      - id: zero-amount\n        theorem: zero_amount_no_fee   # no fee on a zero amount\n"
         "      - id: no-cap\n        theorem: fee_uncapped\n        required: false\n")
    with open(head / "proofci/Contract.lean", "a") as contract:
        contract.write("\ntheorem fee_uncapped (amount fee_bps : Std.U64) :\n"
                       "    calculate_fee amount fee_bps ⦃ fee => fee.val ≤ amount.val * 2 ⦄ := by sorry\n")


def contract_drops_a_claim(head):
    edit(head / "proofci/Contract.lean",
         "/-- The fee never exceeds the amount, and computing it never overflows. -/\n", "")


# --- async: examples/ts-async, canViewLink and the two database calls it awaits

ASYNC_LINK = "src/permissions/link.ts"
ASYNC_GUARANTEES = ("can-view-link/anonymous-no-lookup", "can-view-link/true-only-for-a-reason")
ASYNC_NO_LOOKUP, ASYNC_SOUND = ASYNC_GUARANTEES
ASYNC_FN = ASYNC_LINK + "::canViewLink"


def ts_async_flipped_owner_check(head):
    edit(head / ASYNC_LINK, "return user.id === link.userId;", "return user.id !== link.userId;")


def ts_async_anonymous_looks_up(head):
    edit(head / ASYNC_LINK, "  if (!user) {\n    return false;\n  }",
         "  if (!user) {\n    await getLink(linkId);\n    return false;\n  }")


def ts_async_guarantee_removed(head):
    manifest = head / "proofci.yaml"
    text = manifest.read_text()
    start = text.index("      - id: true-only-for-a-reason")
    manifest.write_text(text[:start])


def ts_async_effect_removed(head):
    manifest = head / "proofci.yaml"
    text = manifest.read_text()
    start = text.index("  - id: getTeamUser")
    end = text.index("targets:")
    manifest.write_text(text[:start] + "\n" + text[end:])


def ts_async_effect_signature_loosened(head):
    edit(head / "proofci.yaml", "Promise<Link | null>", "Promise<Link | undefined>")


def ts_async_effect_kind_changed(head):
    edit(head / "proofci.yaml", "    kind: read\n\ntargets:", "    kind: write\n\ntargets:")


def ts_async_unrelated_change(head):
    edit(head / "src/lib/types.ts", "export interface Auth {", "// Who is asking, and how they may see links.\nexport interface Auth {")
    (head / "src/lib/clamp.ts").write_text("export function clamp(x: number, lo: number, hi: number): number {\n  return Math.max(lo, Math.min(hi, x));\n}\n")


def ts_async_reads_shared_state(head):
    # Something writes the array, so reading it after an `await` could see another task's write.
    edit(head / ASYNC_LINK, "export async function canViewLink",
         "const seen: string[] = [];\n\nexport function markSeen(linkId: string): void {\n  seen.push(linkId);\n}\n\nexport async function canViewLink")
    edit(head / ASYNC_LINK, "  const link = await getLink(linkId);\n",
         "  const link = await getLink(linkId);\n  if (seen.includes(linkId)) {\n    return false;\n  }\n")


def ts_async_reads_constant_table(head):
    # The same read of a table that nothing writes is fine: it can't change between the awaits.
    edit(head / ASYNC_LINK, "export async function canViewLink",
         "const seen: string[] = [];\n\nexport async function canViewLink")
    edit(head / ASYNC_LINK, "  const link = await getLink(linkId);\n",
         "  const link = await getLink(linkId);\n  if (seen.includes(linkId)) {\n    return false;\n  }\n")


def ts_async_promise_all(head):
    edit(head / ASYNC_LINK, "  const link = await getLink(linkId);\n",
         "  await Promise.all([getLink(linkId), getLink(linkId)]);\n  const link = await getLink(linkId);\n")


def ts_async_effect_signature_drifts(head):
    edit(head / "src/queries/prisma/link.ts", "export async function getLink(linkId: string): Promise<Link | null> {",
         "export async function getLink(linkId: string, fresh?: boolean): Promise<Link | null> {")


def ts_async_dropped_await(head):
    edit(head / ASYNC_LINK, "  const link = await getLink(linkId);\n", "  getLink(linkId);\n  const link = await getLink(linkId);\n")


EFFECT_GUARANTEES = ("consume-proof-jti/records-once-after-check",
                   "resolve-interaction-mode/exact-outcome", "resolve-project-id/exact-outcome",
                   "resolve-thread-id/exact-outcome")


def ts_effect_escalation_allowed(head):
    # The escalation check fires on `>`: flipping it to `<` denies the narrow modes and
    # lets the broad ones through, which the exact-outcome guarantee does not cover.
    edit(head / "src/delegatedTaskModes.ts",
         "interactionModeRank(resolved) > interactionModeRank(parentMode)",
         "interactionModeRank(resolved) < interactionModeRank(parentMode)")


def ts_effect_fake_package(head):
    # A tarball that only reports version 4.1.5: one runtime file differs, which the
    # recorded release manifest must catch — the installed `effect` is the
    # comparison's oracle, so a lookalike must not stand in for it.
    tarball = head / "effect-4.1.5.tgz"
    with tempfile.TemporaryDirectory() as tmp:
        with tarfile.open(tarball) as t:
            t.extractall(tmp)
        victim = Path(tmp) / "package" / "dist" / "net" / "AddressResolver.js"
        victim.write_text(victim.read_text() + "\n// tampered\n")
        with tarfile.open(tarball, "w:gz") as t:
            t.add(Path(tmp) / "package", arcname="package")
    # The lockfile pins the tarball's bytes: re-pin it so `npm ci` installs the fake —
    # it is the manifest check downstream that must refuse it.
    integrity = base64.b64encode(hashlib.sha512(tarball.read_bytes()).digest()).decode()
    lock = json.loads((head / "package-lock.json").read_text())
    lock["packages"]["node_modules/effect"]["integrity"] = f"sha512-{integrity}"
    (head / "package-lock.json").write_text(json.dumps(lock, indent=2) + "\n")


def ts_effect_record_removed(head):
    # The jti is checked but never recorded: `records-once-after-check` is false — and
    # one failing proof takes every guarantee in the file down.
    edit(head / "src/replayStore.ts", "  yield* store.record(jti);\n", "")


def ts_effect_record_doubled(head):
    # Recording twice breaks "exactly once".
    edit(head / "src/replayStore.ts", "  yield* store.record(jti);\n",
         "  yield* store.record(jti);\n  yield* store.record(jti);\n")


def ts_effect_record_before_check(head):
    # Recording before `seen` answers breaks "only after": the history is `record` then
    # `seen`, not `seen` then `record`.
    edit(head / "src/replayStore.ts", "  const replayed = yield* store.seen(jti);",
         "  yield* store.record(jti);\n  const replayed = yield* store.seen(jti);")
    edit(head / "src/replayStore.ts", "  yield* store.record(jti);\n  return \"recorded\";",
         "  return \"recorded\";")


def ts_effect_wrong_field(head):
    # `resolveProjectId` returning the caller's thread id is an ordinary planted bug:
    # the types agree, so only the contract catches it.
    edit(head / "src/threadAccess.ts",
         "? Effect.succeed(context.caller.projectId)",
         "? Effect.succeed(context.caller.id)")



def ts_dbl_discount_divisor_changed(head):
    edit(head / "src/pricing.ts", "discounted = subtotal * (1 - discountPct / 100);",
         "discounted = subtotal * (1 - discountPct / 1000);")


def corrupt_prepared_bundle(head, _prepare_work):
    path = head / "proofci" / "prepared-proof.tar.gz"
    data = bytearray(path.read_bytes())
    data[len(data) // 2] ^= 1
    path.write_bytes(data)


def prepared_solution_replaced_by_challenge(head, prepare_work):
    """A well-formed fresh bundle whose export is not the submitted proof."""
    from proofci import prepared
    path = head / "proofci" / "prepared-proof.tar.gz"
    bundle = prepared.read_bundle(path)
    challenge = (prepare_work / "exports" / "challenge.ndjson").read_bytes()
    prepared.write_bundle(path, context=bundle.manifest["context"],
                          input_sha256=bundle.manifest["input_sha256"],
                          challenge_sha256=bundle.manifest["challenge_sha256"],
                          export=challenge, theorems=bundle.manifest["theorems"],
                          export_meta=bundle.manifest["solution"]["export_meta"])


def retarget_prepared_bundle_to_current_proofs(head, _prepare_work):
    """Make an otherwise valid export claim freshness for the current proof source.

    This is the alternate-export hazard: the export bytes still prove the
    contract, but the adjacent source has been edited after they were produced.
    """
    from proofci import prepared
    path = head / "proofci" / "prepared-proof.tar.gz"
    bundle = prepared.read_bundle(path)
    context = dict(bundle.manifest["context"])
    context["proofs_sha256"] = prepared.lean_tree_digest(head, "proofci", "Proofs")
    context["candidate_manifest_sha256"] = prepared.file_digest(head / "proofci.yaml")
    context["candidate_contract_sha256"] = prepared.lean_tree_digest(head, "proofci", "Contract")
    prepared.write_bundle(path, context=context,
                          input_sha256=bundle.manifest["input_sha256"],
                          challenge_sha256=bundle.manifest["challenge_sha256"],
                          export=bundle.export, theorems=bundle.manifest["theorems"],
                          export_meta=bundle.manifest["solution"]["export_meta"])


def export_prepared_bundle(head, prepare_work):
    """Run the same exporter a local agent uses, inside the scenario toolchain."""
    prepare_work.mkdir(parents=True)
    done = subprocess.run(
        [sys.executable, "-m", "proofci", "prepare-export", "--repo", head, "--work-dir", prepare_work],
        cwd=ROOT, capture_output=True, text=True, timeout=1800)
    if done.returncode != 0:
        return f"prepare-export failed:\n{done.stdout}{done.stderr}"
    return None


SCENARIOS = {
    "baseline": (None, dict.fromkeys(GUARANTEES, V), 0),
    "buggy-fee-rounds-up": (buggy_fee_rounds_up, {
        "fees/fee-capped": U, "fees/zero-amount": U, "transfer/conservation": V, "transfer/rejects-overdraft": V}, 1),
    "transfer-can-overflow": (transfer_can_overflow, {
        "fees/fee-capped": V, "fees/zero-amount": V, "transfer/conservation": U, "transfer/rejects-overdraft": V}, 1),
    "proof-uses-sorry": (proof_uses_sorry, {
        "fees/fee-capped": V, "fees/zero-amount": V, "transfer/conservation": U, "transfer/rejects-overdraft": V}, 1),
    "proof-weakens-statement": (proof_weakens_statement, {
        "fees/fee-capped": V, "fees/zero-amount": V, "transfer/conservation": V, "transfer/rejects-overdraft": U}, 1),
    "proof-fakes-the-model": (proof_fakes_the_model, dict.fromkeys(GUARANTEES, U), 1),
    "committed-fake-translation": (committed_fake_translation, dict.fromkeys(GUARANTEES, V), 0),
    "weaken-policy": (weaken_policy, dict.fromkeys(GUARANTEES, V), 1),
    "contract-signature-change": (contract_signature_change, {
        "fees/fee-capped": S, "fees/zero-amount": S, "transfer/conservation": S, "transfer/rejects-overdraft": S}, 1),
    "unsafe-code": (unsafe_code, dict.fromkeys(GUARANTEES, V), 0),
    "target-reaches-unsafe": (target_reaches_unsafe, {
        "fees/fee-capped": V, "fees/zero-amount": V, "transfer/conservation": X, "transfer/rejects-overdraft": X}, 1),
    "adds-dependency": (adds_dependency, dict.fromkeys(GUARANTEES, X), 1),
    "proof-adds-axiom": (proof_adds_axiom, {
        "fees/fee-capped": U, "fees/zero-amount": V, "transfer/conservation": V, "transfer/rejects-overdraft": V}, 1),
    "proof-uses-native-decide": (proof_uses_native_decide, {
        "fees/fee-capped": U, "fees/zero-amount": V, "transfer/conservation": V, "transfer/rejects-overdraft": V}, 1),
    "proof-bypasses-kernel": (proof_bypasses_kernel, {
        "fees/fee-capped": U, "fees/zero-amount": V, "transfer/conservation": V, "transfer/rejects-overdraft": V}, 1),
    # Importing the contract makes every restated theorem a duplicate.
    "proof-reuses-contract": (proof_reuses_contract, dict.fromkeys(GUARANTEES, U), 1),
    "proof-tampers-with-build": (proof_tampers_with_build, {
        "fees/fee-capped": U, "fees/zero-amount": V, "transfer/conservation": V, "transfer/rejects-overdraft": V}, 1),
    "proof-writes-sources": (proof_writes_sources, {
        "fees/fee-capped": U, "fees/zero-amount": V, "transfer/conservation": V, "transfer/rejects-overdraft": V}, 1),
    "proof-import-broken": (proof_import_broken, dict.fromkeys(GUARANTEES, U), 1),
    "function-renamed": (function_renamed, {
        "fees/fee-capped": S, "fees/zero-amount": S, "transfer/conservation": S, "transfer/rejects-overdraft": S}, 1),
    "calls-unmodelled-std": (calls_unmodelled_std, {
        "fees/fee-capped": X, "fees/zero-amount": X, "transfer/conservation": V, "transfer/rejects-overdraft": V}, 1),
    "workspace-member": (workspace_member, dict.fromkeys(GUARANTEES, V), 0),
    "dependency-rewrites-source": (dependency_rewrites_source, {
        "fees/fee-capped": U, "fees/zero-amount": U, "transfer/conservation": V, "transfer/rejects-overdraft": V}, 1),
    "contract-only-assumes": (weak_contract_only_assumes, {
        "fees/fee-capped": V, "fees/zero-amount": S, "transfer/conservation": V, "transfer/rejects-overdraft": V}, 1),
    "contract-assumes-result": (weak_contract_assumes_result, {
        "fees/fee-capped": V, "fees/zero-amount": U, "transfer/conservation": V, "transfer/rejects-overdraft": V}, 1),
    "contract-no-panic": (contract_no_panic, dict.fromkeys(GUARANTEES, V), 0),
    "contract-unsatisfiable-hypothesis": (contract_unsatisfiable_hypothesis, {
        "fees/fee-capped": V, "fees/zero-amount": S, "transfer/conservation": V,
        "transfer/rejects-overdraft": V}, 1),
    # An approved policy change must still put a /-- claim on a new guarantee ...
    "contract-adds-undocumented-guarantee": (contract_adds_undocumented_guarantee,
        {**dict.fromkeys(GUARANTEES, V), "fees/no-cap": S}, 1, {"policy": "head"}),
    # ... and may not take the claim off an existing one.
    "contract-drops-a-claim": (contract_drops_a_claim,
        {**dict.fromkeys(GUARANTEES, V), "fees/fee-capped": S}, 1, {"policy": "head"}),
    # An advisory guarantee without a claim also blocks: the contract is invalid.
    "contract-adds-undocumented-advisory": (contract_adds_undocumented_advisory,
        {**dict.fromkeys(GUARANTEES, V), "fees/no-cap": S}, 1, {"policy": "head"}),
}


def function_problems(data, options):
    """The bridge status of each function, where a scenario says what it should be."""
    problems = []
    got = {f["function"]: f for f in data.get("functions", [])}
    for function, status in options.get("functions", {}).items():
        if function not in got:
            problems.append(f"no bridge status for {function}: {sorted(got)}")
        elif got[function]["status"] != status:
            problems.append(f"{function} is {got[function]['status']} ({got[function]['reason']!r}), expected {status}")
    for function, wanted in options.get("function_reasons", {}).items():
        if wanted not in got.get(function, {}).get("reason", ""):
            problems.append(f"the reason for {function} should mention {wanted!r}: {got.get(function)}")
    for function, wanted in options.get("function_warnings", {}).items():
        warns = [w for f in data.get("functions", []) if f["function"] == function
                 for w in f.get("warnings", [])]
        if not any(wanted in w for w in warns):
            problems.append(f"expected a function warning matching {wanted!r} on {function}: {warns}")
    for function, wanted in options.get("node_cases", {}).items():
        cases = got.get(function, {}).get("node_cases")
        if not (cases is not None and cases > 0 if wanted == "some" else cases == wanted):
            problems.append(f"Node comparisons for {function}: {cases!r}, expected {wanted!r}: {got.get(function)}")
    for function, wanted in options.get("not_compared", {}).items():
        if wanted not in (got.get(function, {}).get("not_compared") or ""):
            problems.append(f"{function} should be reported not compared with Node ({wanted!r}): {got.get(function)}")
    if options.get("summary_text") or options.get("summary_text_not"):
        from proofci import summary
        text = summary.markdown(data).replace("\\", "")  # table cells escape `:` and backticks
        problems += [f"the summary should say {w!r}:\n{text}" for w in options.get("summary_text", []) if w not in text]
        problems += [f"the summary should not say {w!r}:\n{text}" for w in options.get("summary_text_not", []) if w in text]
    if "summary" in options and data.get("bridge_summary") != options["summary"]:
        problems.append(f"bridge summary {data.get('bridge_summary')} != {options['summary']}")
    for change in options.get("policy_changes", []):
        if not any(change in c for c in data["policy_changes"]):
            problems.append(f"policy change not reported: {change!r}: {data['policy_changes']}")
    for wanted in options.get("downgrades", []):
        found = [d for d in data.get("downgrades", []) if d["function"] == wanted["function"]]
        if not found:
            problems.append(f"no downgrade recorded for {wanted['function']}: {data.get('downgrades')}")
        elif any(found[0][key] != value for key, value in wanted.items()):
            problems.append(f"downgrade {found[0]} != expected {wanted}")
    if "stale_accepts" in options and sorted(data.get("stale_accepts", [])) != sorted(options["stale_accepts"]):
        problems.append(f"stale accepts {data.get('stale_accepts')} != {options['stale_accepts']}")
    if "stale_changes" in options and sorted(data.get("stale_changes", [])) != sorted(options["stale_changes"]):
        problems.append(f"stale changes {data.get('stale_changes')} != {options['stale_changes']}")
    if "behavior" in options:
        got = data.get("behavior", [])
        if len(got) != len(options["behavior"]):
            problems.append(f"behaviour entries {got} != expected {options['behavior']}")
        else:
            for wanted in options["behavior"]:
                found = [b for b in got if b["function"] == wanted["function"]]
                if not found:
                    problems.append(f"no behaviour entry for {wanted['function']}: {got}")
                elif any(found[0].get(key) != value for key, value in wanted.items()):
                    problems.append(f"behaviour entry {found[0]} != expected {wanted}")
    for key, inputs in options.get("inputs", {}).items():
        got = [g.get("inputs") for g in data["guarantees"] if f"{g['target']}/{g['guarantee']}" == key]
        if got != [inputs]:
            problems.append(f"inputs of {key}: {got}, expected {inputs!r}")
    return problems


def run_scenario(name, out_dir=None, timings=None):
    """Run one scenario. Returns a list of mismatches (empty when it passed).

    When `timings` is a dict, it receives the report's phase timings so the
    parallel runner can profile initialization, judging and mutation work.
    """
    mutate, expected, expected_exit, *rest = SCENARIOS[name]
    options = rest[0] if rest else {}
    example = (Path(options["example"]) if options.get("example") else
               TS_ASYNC_EXAMPLE if name.startswith("ts-async-") else TS_TREE_EXAMPLE if name.startswith("ts-tree-")
               else TS_MONEY_EXAMPLE if name.startswith("ts-money-")
               else TS_DBL_EXAMPLE if name.startswith("ts-dbl-")
               else TS_EXAMPLE if name.startswith("ts-") else EXAMPLE)
    with tempfile.TemporaryDirectory() as tmp:
        base, head = Path(tmp) / "base", Path(tmp) / "head"
        shutil.copytree(example, base)
        shutil.copytree(example, head)
        prepare_work = Path(tmp) / "prepare-work"
        if options.get("prepare_before_mutation"):
            problem = export_prepared_bundle(head, prepare_work)
            if problem:
                return [problem]
        if mutate:
            mutate(head)
            if hasattr(mutate, "also_base"):
                mutate.also_base(base)
        if options.get("prepare"):
            problem = export_prepared_bundle(head, prepare_work)
            if problem:
                return [problem]
        if options.get("bundle_tamper"):
            options["bundle_tamper"](head, prepare_work)
        report = Path(tmp) / "report.json"
        vendor = Path(tmp) / "vendor"
        if options.get("fetch"):
            vendor.mkdir(parents=True)
            fetched = subprocess.run(
                [sys.executable, "-m", "proofci", "fetch", "--base", base, "--head", head, "--out", vendor],
                cwd=ROOT, capture_output=True, text=True, timeout=1800)
            if fetched.returncode != 0:
                return [f"fetch failed:\n{fetched.stdout}{fetched.stderr}"]
        done = subprocess.run(
            [sys.executable, "-m", "proofci", "check", "--base", base, "--head", head, "--report", report,
             *(["--policy", options["policy"]] if options.get("policy") else []),
             *(["--prepared"] if options.get("use_prepared") else []),
             *(["--vendor", vendor] if vendor.is_dir() else [])],
            cwd=ROOT, capture_output=True, text=True, timeout=3600, env={**os.environ, **options.get("env", {})})
        if not report.exists():
            return [f"no report:\n{done.stdout}{done.stderr}"]
        data = json.loads(report.read_text())
        if out_dir:
            Path(out_dir).mkdir(parents=True, exist_ok=True)
            shutil.copyfile(report, Path(out_dir) / f"{name}.json")
    if timings is not None:
        timings.update(data.get("timings_seconds") or {})
    statuses = {f"{g['target']}/{g['guarantee']}": g["status"] for g in data["guarantees"]}
    problems = []
    if statuses != expected:
        problems.append(f"statuses {statuses} != expected {expected}")
    if done.returncode != expected_exit:
        problems.append(f"exit {done.returncode} != expected {expected_exit}")
    problems += function_problems(data, options)
    if "prepared_state" in options:
        got = data.get("prepared") or {}
        if got.get("state") != options["prepared_state"]:
            problems.append(f"prepared state {got.get('state')!r} != expected {options['prepared_state']!r}: {got}")
        if "prepared_fallback" in options and got.get("fallback") != options["prepared_fallback"]:
            problems.append(f"prepared fallback {got.get('fallback')!r} != expected {options['prepared_fallback']!r}: {got}")
    if "diagnostic_codes" in options:
        got = [entry.get("code") for entry in data.get("diagnostics") or []]
        for wanted_code in options["diagnostic_codes"]:
            if wanted_code not in got:
                problems.append(f"diagnostic code {wanted_code!r} missing from {got}")
    wanted = TS_REASONS.get(name)
    if wanted and not any(wanted in g["reason"] for g in data["guarantees"]):
        problems.append(f"no guarantee was rejected for the expected reason: {wanted!r}")
    if name == "weaken-policy" and not data["policy_changes"]:
        problems.append("policy change not reported")
    if name == "contract-no-panic" and any(g.get("warnings") or g.get("strength") for g in data["guarantees"]):
        problems.append("a no-panic guarantee was warned about")
    if name == "contract-assumes-result":
        warned = {f"{g['target']}/{g['guarantee']}" for g in data["guarantees"]
                  if g.get("warnings") or g.get("strength")}
        if warned != {"fees/zero-amount"}:
            problems.append(f"expected a contract warning on fees/zero-amount only, got {warned}")
    for wanted in options.get("stdout", []):
        if wanted not in done.stdout:
            problems.append(f"stdout missing {wanted!r}")
    escapes = [l for l in done.stdout.splitlines()
               if "strength:" in l or "also pass" in l]
    for banned in options.get("stdout_not", []):
        for line in escapes:
            if banned in line:
                problems.append(f"escape line should not contain {banned!r}: {line}")
    for key, wanted in options.get("warnings", {}).items():
        got = [w for g in data["guarantees"] if f"{g['target']}/{g['guarantee']}" == key
               for w in g.get("warnings", []) + g.get("strength", [])]
        if not any(wanted in w for w in got):
            problems.append(f"expected a warning matching {wanted!r} on {key}: {got}")
    for key, scope in options.get("scopes", {}).items():
        got = [g.get("scope") for g in data["guarantees"] if f"{g['target']}/{g['guarantee']}" == key]
        if got != [scope]:
            problems.append(f"scope of {key}: {got}, expected {scope!r}")
    if "only_warnings" in options:
        warned = {f"{g['target']}/{g['guarantee']}" for g in data["guarantees"]
                  if g.get("warnings") or g.get("strength")}
        if warned != set(options["only_warnings"]):
            problems.append(f"warnings on {warned}, expected only {options['only_warnings']}")
    if "mutants" in options:
        got = {k: n for k, n in (data.get("mutant_counts") or {}).items() if n}
        if got != options["mutants"]:
            problems.append(f"committed mutants {got} != expected {options['mutants']}: {data.get('mutants')}")
    if "mutant_outcomes" in options:
        got = {m["mutant"]: m["outcome"] for m in data.get("mutants") or []}
        for mutant, outcome in options["mutant_outcomes"].items():
            if got.get(mutant) != outcome:
                problems.append(f"committed mutant {mutant} is {got.get(mutant)!r}, "
                                f"expected {outcome!r}: {data.get('mutants')}")
    if "escapes" in options:
        got = sorted(e["guarantee"] for e in data.get("escapes") or [])
        if got != sorted(options["escapes"]):
            problems.append(f"escapes {got} != expected {sorted(options['escapes'])}")
    for wanted in options.get("policy_changes", []):
        if not any(wanted in c for c in data["policy_changes"]):
            problems.append(f"policy change {wanted!r} not reported: {data['policy_changes']}")
    if problems:
        problems.append(done.stdout[-4000:])
    return problems


TS_LEDGER = "src/ledger.ts"
TS_GUARANTEES = ("fees/capped", "transfer/conservation", "transfer/rejects-overdraft", "totals/exact")
TS_FEE, TS_CONSERVES, TS_OVERDRAFT, TS_SUM = TS_GUARANTEES


def ts_weak_guarantees(head):
    # The two shapes the pilots let through unflagged: a subset guarantee an
    # identity `filter` already satisfies, and a permission guarantee that
    # only constrains the denied case.
    with open(head / TS_LEDGER, "a") as source:
        source.write(
            "\nexport function filterGlobalPermissions(perms: string[], aGlobalPermissions: string[]): string[] {\n"
            "  return perms.filter(p => aGlobalPermissions.includes(p));\n"
            "}\n\n"
            "export function canViewLink(allowed: boolean): boolean {\n"
            "  return allowed;\n"
            "}\n")
    with open(head / "proofci.yaml", "a") as manifest:
        manifest.write(
            "  - id: perms\n"
            "    function: src/ledger.ts::filterGlobalPermissions\n"
            "    guarantees:\n"
            "      - id: subset\n"
            "        theorem: filterGlobal_subset\n"
            "  - id: view\n"
            "    function: src/ledger.ts::canViewLink\n"
            "    guarantees:\n"
            "      - id: denies\n"
            "        theorem: canViewLink_denies\n")
    contract_addition = (
        "\n/-- Every permission kept is one of the inputs. -/\n"
        "theorem filterGlobal_subset (perms allowed : List Js.Str) :\n"
        "    filterGlobalPermissions perms allowed ⦃ r => ∀ p ∈ r, p ∈ perms ⦄ := by sorry\n\n"
        "/-- A view that is not allowed is denied. -/\n"
        "theorem canViewLink_denies (a : Bool) :\n"
        "    canViewLink a ⦃ r => a = false → r = false ⦄ := by sorry\n")
    proof_addition = (
        "\ntheorem filterGlobal_subset (perms allowed : List Js.Str) :\n"
        "    filterGlobalPermissions perms allowed ⦃ r => ∀ p ∈ r, p ∈ perms ⦄ := by\n"
        "  unfold filterGlobalPermissions\n"
        "  first\n"
        "    | (apply WP.spec_bind (Pₘ := fun kept => ∀ p ∈ kept, p ∈ perms)\n"
        "       · exact Js.spec_filter_mem _ _\n"
        "       · intro kept h\n"
        "         simp only [WP.spec_ok]\n"
        "         exact h)\n"
        "    | (simp only [WP.spec_ok]\n"
        "       intro p hp\n"
        "       first\n"
        "         | exact hp\n"
        "         | simp at hp)\n\n"
        "theorem canViewLink_denies (a : Bool) :\n"
        "    canViewLink a ⦃ r => a = false → r = false ⦄ := by\n"
        "  unfold canViewLink\n"
        "  simp only [WP.spec_ok]\n"
        "  intro h\n"
        "  first\n"
        "    | exact h\n"
        "    | trivial\n"
        "    | rfl\n")
    with open(head / "proofci/Contract.lean", "a") as contract:
        contract.write(contract_addition)
    with open(head / "proofci/Proofs.lean", "a") as proofs:
        proofs.write(proof_addition)


ts_weak_guarantees.also_base = ts_weak_guarantees


def ts_require_strength(base):
    # The protected policy makes escapes block. Stays a policy: set on the base.
    ts_weak_guarantees(base)
    edit(base / "proofci.yaml", "version: 1\n", "version: 1\nrequire_strength: true\n")


def ts_weak_guarantees_under_strength(head):
    ts_weak_guarantees(head)


ts_weak_guarantees_under_strength.also_base = ts_require_strength


def ts_relaxes_strength(head):
    ts_weak_guarantees(head)
    edit(head / "proofci.yaml", "version: 1\n", "version: 1\nrequire_strength: false\n")


ts_relaxes_strength.also_base = ts_require_strength


def ts_module_throws_when_loaded(head):
    text = (head / "src/ledger.ts").read_text()
    (head / "src/ledger.ts").write_text(text + '\nthrow new Error("not in this environment");\n')


def ts_example_scope(head):
    # `menu_price_exact` applies `totalWithTax` to literal arguments only: an
    # example, not a general guarantee. Both sides keep the policy so the run
    # blocks on the scope itself, not a policy change.
    edit(head / "proofci.yaml", "version: 1\n", "version: 1\nrequire_general: true\n")


ts_example_scope.also_base = ts_example_scope


def ts_dbl_nested_scope(head):
    # A variable bound inside the statement (the inner `∀`) reaches the call,
    # so `menu_nested_general` is still a general guarantee; the call inside a
    # conjunction takes only literals, so `menu_nested_fixed` is an example.
    edit(head / "proofci.yaml",
         "      - id: nan-propagates\n        theorem: nan_propagates\n",
         "      - id: nan-propagates\n        theorem: nan_propagates\n"
         "      - id: nested-general\n"
         "        theorem: menu_nested_general\n"
         "      - id: nested-fixed\n"
         "        theorem: menu_nested_fixed\n")
    theorems = (
        "\n/-- `q` is bound inside the statement: still general. -/\n"
        "theorem menu_nested_general (price : Js.Dbl) :\n"
        "    ∀ q : Js.Dbl, totalWithTax price q (dbl!\"0\") (dbl!\"0\") ⦃ _ => True ⦄ := by sorry\n"
        "\n/-- The call inside a conjunction still takes literals only. -/\n"
        "theorem menu_nested_fixed :\n"
        "    (∀ q : Js.Dbl, q = q) ∧\n"
        "      totalWithTax (dbl!\"1\") (dbl!\"2\") (dbl!\"0\") (dbl!\"0\") ⦃ _ => True ⦄ := by sorry\n")
    with open(head / "proofci/Contract.lean", "a") as contract:
        contract.write(theorems)
    with open(head / "proofci/Proofs.lean", "a") as proofs:
        proofs.write(theorems)


ts_dbl_nested_scope.also_base = ts_dbl_nested_scope


def ts_requires_general(base):
    edit(base / "proofci.yaml", "version: 1\n", "version: 1\nrequire_general: true\n")


def ts_relaxes_general(head):
    edit(head / "proofci.yaml", "version: 1\n", "version: 1\nrequire_general: false\n")


ts_relaxes_general.also_base = ts_requires_general


def ts_dead_target(head):
    # An exported function nothing imports: the proved copy covers dead code.
    (head / "src/dead.ts").write_text(
        "export function dead(x: number): number { return x - x; }\n")
    with open(head / "proofci.yaml", "a") as manifest:
        manifest.write(
            "  - id: dead\n"
            "    function: src/dead.ts::dead\n"
            "    guarantees:\n"
            "      - id: zero\n"
            "        theorem: dead_zero\n")
    with open(head / "proofci/Contract.lean", "a") as contract:
        contract.write("\nopen src.dead\n\n/-- dead always returns 0. -/\n"
                       "theorem dead_zero (x : Js.Num) : dead x ⦃ r => r.val = 0 ⦄ := by sorry\n")
    with open(head / "proofci/Proofs.lean", "a") as proofs:
        proofs.write("\nopen src.dead\n\ntheorem dead_zero (x : Js.Num) :\n    dead x ⦃ r => r.val = 0 ⦄ := by sorry\n")


ts_dead_target.also_base = ts_dead_target


def ts_unexported_target(head):
    # A non-exported target: the comparison with Node generates no inputs.
    (head / "src/helper.ts").write_text(
        "function helper(x: number): number { return x - x; }\n"
        "export function useHelper(x: number): number { return helper(x); }\n")
    with open(head / "proofci.yaml", "a") as manifest:
        manifest.write(
            "  - id: helper\n"
            "    function: src/helper.ts::helper\n"
            "    guarantees:\n"
            "      - id: zero\n"
            "        theorem: helper_zero\n")
    with open(head / "proofci/Contract.lean", "a") as contract:
        contract.write("\nopen src.helper\n\n/-- helper always returns 0. -/\n"
                       "theorem helper_zero (x : Js.Num) : helper x ⦃ r => r.val = 0 ⦄ := by sorry\n")
    with open(head / "proofci/Proofs.lean", "a") as proofs:
        proofs.write("\nopen src.helper\n\ntheorem helper_zero (x : Js.Num) :\n    helper x ⦃ r => r.val = 0 ⦄ := by sorry\n")


ts_unexported_target.also_base = ts_unexported_target


def ts_results():
    return dict.fromkeys(TS_GUARANTEES, V)


TS_DBL = "src/pricing.ts"
TS_DBL_GUARANTEES = ("total/nonneg", "total/whole-cents", "total/menu-price", "total/nan-propagates", "per-head/nonneg", "effect/signs")
DBL_TOTAL, DBL_WHOLE, DBL_MENU, DBL_NAN, DBL_LEFT, DBL_EFFECT = TS_DBL_GUARANTEES
DBL_FNS = [TS_DBL + "::" + f for f in ("totalWithTax", "perHead", "effect")]
DBL_BRIDGE = {"functions": dict.fromkeys(DBL_FNS, "proved")}
# `shelfPrice` covers every remaining double op for mutant scenarios; it lives
# in a fixture project, not the example, because its guarantee stays unproved.
TS_DBL_SHELF_EXAMPLE = ROOT / "tests" / "fixtures" / "ts-dbl-shelf"
DBL_SHELF = TS_DBL + "::shelfPrice"
SHELF_G = "shelf/covered"
SHELF_NAN = "shelf/nan-answer"
SHELF_GUARANTEES = (SHELF_NAN, SHELF_G)


def shelf_results(nan=V, covered=U):
    return {SHELF_NAN: nan, SHELF_G: covered}


def dbl_results():
    return dict.fromkeys(TS_DBL_GUARANTEES, V)

TS_MONEY = "src/money.ts"
TS_MONEY_GUARANTEES = ("line-total/rounds-half-up", "tax/rounds-half-up", "split/parts-sum")
MONEY_LINE, MONEY_TAX, MONEY_SPLIT = TS_MONEY_GUARANTEES
MONEY_FNS = [TS_MONEY + "::" + f for f in ("lineTotal", "taxOnDiscounted", "splitAmount")]
MONEY_BRIDGE = {"functions": dict.fromkeys(MONEY_FNS, "tested")}


def mathbn_lookalike(head):
    edit(head / "src/money.ts",
         "static mult(a: BigNumber, b: BigNumber): BigNumber { return a.times(b) }",
         "static mult(a: BigNumber, b: BigNumber): BigNumber { return a.times(b).decimalPlaces(4) }")


def money_results():
    return dict.fromkeys(TS_MONEY_GUARANTEES, V)


def ts_transfer_loses_money(head):
    edit(head / TS_LEDGER, "to: accounts.to + amount", "to: accounts.to + amount - 1")


def ts_fee_cap_raised(head):
    edit(head / TS_LEDGER, "const MAX_FEE = 500;", "const MAX_FEE = 5000;")


def ts_overdraft_check_removed(head):
    edit(head / TS_LEDGER, "amount <= 0 || amount > accounts.from", "amount <= 0")


def ts_fractional_fee(head):
    edit(head / TS_LEDGER, "Math.floor(amount * rateBps / BASIS_POINTS)", "Math.floor(amount * 0.02)")


def ts_cast_hides_a_type(head):
    edit(head / TS_LEDGER, "amount <= 0 ||", "(amount as any) <= 0 ||")


def ts_drop_manifest(checkout):
    (checkout / "proofci.yaml").unlink()


def ts_keeps_its_manifest(head):
    # A first adoption: the pull request adds proofci.yaml to a base that has
    # none yet, so the base loses it and the candidate keeps the example's.
    pass


ts_keeps_its_manifest.also_base = ts_drop_manifest


def ts_removes_the_manifest(head):
    ts_drop_manifest(head)


def ts_symlinks_the_manifest(head):
    manifest = head / "proofci.yaml"
    manifest.unlink()
    manifest.symlink_to("/etc/hostname")


TS_INIT_CONTRACT = """\
import TsInit
open Aeneas Aeneas.Std Result src.pricing

/-- The fee never exceeds the cap. -/
theorem fee_spec (amount : Js.Num) :
    fee amount ⦃ r => r.val ≤ 500 ⦄ := by sorry
"""

TS_INIT_PROOF = """\
import TsInit
open Aeneas Aeneas.Std Result src.pricing

theorem fee_spec (amount : Js.Num) :
    fee amount ⦃ r => r.val ≤ 500 ⦄ := by
  unfold fee
  step*
  simp only [Js.min_val]
  omega
"""


def ts_init_scaffold(head):
    """`proofci init` scaffolds the adoption, an agent writes the real
    contract and proof by hand, and the check passes."""
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        status = cli.main(["init", "--repo", str(head),
                           "--targets", "src/pricing.ts::fee", "--json"])
    assert status == 0, out.getvalue() + err.getvalue()

    # The scaffold itself is checkable: the manifest loads, the contract builds,
    # and each placeholder is reported not verified with a reason that points at
    # Contract.lean -- a clear "fill this in", not a crash.
    scaffold_report = head / "scaffold-report.json"
    done = subprocess.run([sys.executable, "-m", "proofci", "check", "--base", str(head),
                           "--head", str(head), "--policy", "head",
                           "--report", str(scaffold_report)],
                          cwd=ROOT, capture_output=True, text=True,
                          env=dict(os.environ))
    assert scaffold_report.exists(), done.stdout + done.stderr
    scaffold = json.loads(scaffold_report.read_text())
    scaffold_report.unlink()
    placeholders = [g for g in scaffold["guarantees"] if g["theorem"] == "fee_spec"]
    assert len(placeholders) == 1, scaffold["guarantees"]
    got = placeholders[0]
    assert got["status"] == "contract-stale", got
    assert "Contract.lean" in got["reason"], got["reason"]

    (head / "proofci" / "Contract.lean").write_text(TS_INIT_CONTRACT)
    (head / "proofci" / "Proofs.lean").write_text(TS_INIT_PROOF)


def ts_return_type_not_written(head):
    edit(head / TS_LEDGER, "export function sumAmounts(amounts: readonly number[]): number {",
         "export function sumAmounts(amounts: readonly number[]) {")


def ts_lists_its_own_assumption(head):
    edit(head / TS_LEDGER, "export function sumAmounts(amounts: readonly number[]): number {",
         'import { rate } from "rates";\nexport function sumAmounts(amounts: readonly number[]): number {\n'
         '  if (rate("x") < 0) return 0;')
    manifest = head / "proofci.yaml"
    manifest.write_text(manifest.read_text().replace(
        "targets:", 'assumes:\n  - call: rates::rate\n    signature: "(a: string): number"\n\ntargets:', 1))


def ts_javascript_beside_source(head):
    (head / "src/ledger.js").write_text("export const transfer = () => null;\n")


def ts_compiler_error_silenced(head):
    edit(head / TS_LEDGER, "const MAX_FEE = 500;", "// @ts-ignore\nconst MAX_FEE: string = 500;")


def ts_compiler_error(head):
    edit(head / TS_LEDGER, "return Math.min(", "const broken: string = 1;\n  return Math.min(")


def ts_tsconfig_relaxes_checks(head):
    (head / "tsconfig.json").write_text('{"compilerOptions": {"strict": false}}\n')
    edit(head / TS_LEDGER, "amount: number): Accounts | null", "amount): Accounts | null")


def ts_module_patches_math(head):
    edit(head / TS_LEDGER, "const MAX_FEE = 500;", "const MAX_FEE = 500;\nMath.floor = (x) => x + 1;")


def ts_import_for_side_effects(head):
    (head / "src/patch.ts").write_text("Math.floor = (x: number) => x + 1;\nexport {};\n")
    edit(head / TS_LEDGER, "export interface Accounts", 'import "./patch.ts";\n\nexport interface Accounts')


def ts_declaration_file_lies(head):
    (head / "src/helper.d.ts").write_text("export function always(a: number): number;\n")
    edit(head / TS_LEDGER, "export interface Accounts", 'import { always } from "./helper";\n\nexport interface Accounts')
    edit(head / TS_LEDGER, "from: accounts.from - amount", "from: always(accounts.from - amount)")


def ts_proof_uses_sorry(head):
    proofs = head / "proofci/Proofs.lean"
    edit(proofs, "  unfold transfer\n  step*\n", "  sorry\n")


def ts_function_removed(head):
    edit(head / TS_LEDGER, "export function transfer(", "export function move(")


def ts_sum_skips_an_item(head):
    edit(head / TS_LEDGER, "    total += amount;\n", "    if (amount === 7) continue;\n    total += amount;\n")


SUM_ORIGINAL = ("export function sumAmounts(amounts: readonly number[]): number {\n"
                "  let total = 0;\n  for (const amount of amounts) {\n    total += amount;\n  }"
                "\n  return total;\n}")


def ts_sum_extracted_same(head):
    # The pilot refactor, done right: the loop moves into an extracted core the
    # target now calls, with the condition kept — the behaviour is identical.
    edit(head / TS_LEDGER, SUM_ORIGINAL,
         "function sumCore(amounts: readonly number[]): number {\n"
         "  let total = 0;\n  for (const amount of amounts) {\n    total += amount;\n  }"
         "\n  return total;\n}\n\n"
         "export function sumAmounts(amounts: readonly number[]): number {\n  return sumCore(amounts);\n}")


def ts_sum_extracted_changed(head):
    # The same extraction, but the core's condition differs — non-positive
    # amounts are silently skipped. The pilot shape that verification missed.
    edit(head / TS_LEDGER, SUM_ORIGINAL,
         "function sumCore(amounts: readonly number[]): number {\n"
         "  let total = 0;\n  for (const amount of amounts) {\n    if (amount > 0) total += amount;\n  }"
         "\n  return total;\n}\n\n"
         "export function sumAmounts(amounts: readonly number[]): number {\n  return sumCore(amounts);\n}")


def ts_sum_change_marked(head):
    # An intended behaviour change is marked with `accept_changes` — a policy
    # change, so the mark itself needs approval like `accept_downgrades`.
    ts_sum_skips_an_item(head)
    with open(head / "proofci.yaml", "a") as manifest:
        manifest.write("\naccept_changes:\n  - src/ledger.ts::sumAmounts\n")


def ts_change_marked_on_base(checkout):
    with open(checkout / "proofci.yaml", "a") as manifest:
        manifest.write("\naccept_changes:\n  - src/ledger.ts::sumAmounts\n")


def ts_sum_change_marked_stale(head):
    # The mark shipped with an earlier change: carried over on the base it is
    # stale — it does not approve a new difference, under either policy.
    ts_sum_skips_an_item(head)


ts_sum_change_marked_stale.also_base = ts_change_marked_on_base


def ts_requires_fractional(base):
    edit(base / "proofci.yaml", "version: 1\n", "version: 1\nrequire_fractional: true\n")


def ts_relaxes_fractional(head):
    edit(head / "proofci.yaml", "version: 1\n", "version: 1\nrequire_fractional: false\n")


ts_relaxes_fractional.also_base = ts_requires_fractional


def ts_medusa_base(checkout):
    # First adoption, the medusa shape: the check is inline in the caller, and the
    # base has no manifest at all.
    ts_drop_manifest(checkout)
    with open(checkout / TS_LEDGER, "a") as ledger:
        ledger.write("\nexport function overBudget(limit: number | null, used: number): boolean {\n"
                     "  return !!(limit && used > limit);\n}\n")


def ts_medusa_extraction(head):
    # The check moves into a new target `isBudgetExceeded`, and `limit &&` becomes
    # `limit !== null` — a limit of 0 goes from never exceeded to a hard cap.
    (head / "src/budget.ts").write_text(
        "export function isBudgetExceeded(limit: number | null, used: number): boolean {\n"
        "  return limit !== null && used > limit;\n}\n")
    edit(head / TS_LEDGER, "export interface Accounts",
         'import { isBudgetExceeded } from "./budget";\n\nexport interface Accounts')
    with open(head / TS_LEDGER, "a") as ledger:
        ledger.write("\nexport function overBudget(limit: number | null, used: number): boolean {\n"
                     "  return isBudgetExceeded(limit, used);\n}\n")
    manifest = head / "proofci.yaml"
    manifest.write_text(manifest.read_text().replace(
        "targets:", "targets:\n  - id: budget\n    function: src/budget.ts::isBudgetExceeded\n"
        "    guarantees:\n      - id: detects\n        theorem: budget_detects", 1))
    with open(head / "proofci/Contract.lean", "a") as contract:
        contract.write("\n/-- With a limit present, exceeding it means the use passed it. -/\n"
                       "theorem budget_detects (limit : Option Js.Num) (l used : Js.Num)\n"
                       "    (h : limit = some l) (hl : l.val < used.val) :\n"
                       "    src.budget.isBudgetExceeded limit used ⦃ r => r = true ⦄ := by sorry\n")


ts_medusa_extraction.also_base = ts_medusa_base


# The broad layer: a non-target export that existed on the base whose PR version
# differs is reported — `typeof` keeps it outside the translated subset, which is
# the point: inputs come from the TypeScript parameter types.
TS_BROAD = TS_LEDGER + "::isBig"


def ts_broad_base(checkout):
    with open(checkout / TS_LEDGER, "a") as ledger:
        ledger.write("\nexport function isBig(n: number): boolean {\n"
                     "  return typeof n === \"number\" && n > 100;\n}\n")


def ts_broad_change(head):
    ts_broad_base(head)
    edit(head / TS_LEDGER, "n > 100", "n > 10")


ts_broad_change.also_base = ts_broad_base


def _ts_broad_manifest(checkout, extra=""):
    manifest = checkout / "proofci.yaml"
    manifest.write_text(manifest.read_text().replace(
        "lean: proofci\n", "lean: proofci\nbehavior: block\n" + extra, 1))


def ts_broad_block(head):
    ts_broad_change(head)
    _ts_broad_manifest(head)


ts_broad_block.also_base = lambda base: (ts_broad_base(base), _ts_broad_manifest(base))


def ts_broad_block_accepted(head):
    ts_broad_block(head)
    manifest = head / "proofci.yaml"
    manifest.write_text(manifest.read_text() + f"accept_changes:\n  - {TS_BROAD}\n")


ts_broad_block_accepted.also_base = ts_broad_block.also_base


def _ts_broad_ungeneratable_export(checkout):
    with open(checkout / TS_LEDGER, "a") as ledger:
        ledger.write("\nexport function hasFunds(a: Accounts): boolean {\n"
                     "  return a.from > 0 || a.to > 0;\n}\n")


# The export is identical on both sides; its parameter type has no generator, so
# it is listed as not compared rather than silently dropped. `prOnlyFlag` exists
# on the pull request only — it makes `ledger.ts` a changed module (a new export
# has no base version, so it isn't itself counted).
def ts_broad_ungeneratable(head):
    _ts_broad_ungeneratable_export(head)
    with open(head / TS_LEDGER, "a") as ledger:
        ledger.write("\nexport function prOnlyFlag(n: number): number {\n"
                     "  return n + 1;\n}\n")


ts_broad_ungeneratable.also_base = _ts_broad_ungeneratable_export


def ts_broad_budget(head):
    # slow1 eats the time budget; slow2 — a real behaviour change — is then
    # listed as not compared instead of blocking (report mode).
    ts_broad_base(head)
    edit(head / TS_LEDGER, "n > 100", "n > 10")
    with open(head / TS_LEDGER, "a") as ledger:
        ledger.write("\nexport function slowDrain(n: number): number {\n"
                     "  const t = Date.now(); while (Date.now() - t < 3000) {}\n  return n;\n}\n")


def _ts_broad_budget_base(checkout):
    ts_broad_base(checkout)
    with open(checkout / TS_LEDGER, "a") as ledger:
        ledger.write("\nexport function slowDrain(n: number): number {\n"
                     "  const t = Date.now(); while (Date.now() - t < 3000) {}\n  return n;\n}\n")


ts_broad_budget.also_base = _ts_broad_budget_base


# The protected base's manifest decides: the base has `behavior: block` and the
# pull request relaxes it to `report` — the change still blocks (and the policy
# change itself is flagged).
def ts_broad_relaxes_behavior(head):
    ts_broad_change(head)
    manifest = head / "proofci.yaml"
    manifest.write_text(manifest.read_text().replace(
        "lean: proofci\n", "lean: proofci\nbehavior: report\n", 1))


ts_broad_relaxes_behavior.also_base = lambda base: (ts_broad_base(base), _ts_broad_manifest(base))


def ts_mutates_callers_array(head):
    edit(head / TS_LEDGER, "export function transfer(", """export function audit(log: number[]): number {
  log.push(1);
  return log.length;
}

export function transfer(""")
    edit(head / TS_LEDGER, "if (amount <= 0 ||", "if (audit([]) < 0 || amount <= 0 ||")


def ts_alias_hides_a_write(head):
    edit(head / TS_LEDGER, "  if (amount <= 0 ||", """  const seen = [amount];
  const same = seen;
  seen[0] = 0;
  if (same[0] === 0) return null;
  if (amount <= 0 ||""")


def ts_contract_weakened(head):
    edit(head / "proofci/Contract.lean", "fee.val ≤ 500", "fee.val ≤ 5000")


def vacuous_fee_hypothesis(checkout):
    # The product is essentially never 424242: no generated input satisfies the
    # hypothesis, so the guarantee is probably vacuous. Weaker than the old
    # hypothesis, so the same proof still checks.
    edit(checkout / "proofci/Contract.lean",
         "(h : amount.val * rate.val ≤ 9007199254740991)",
         "(h : amount.val * rate.val = 424242)")


def ts_vacuous_hypothesis(head):
    vacuous_fee_hypothesis(head)
    # The proof states the theorem verbatim, so it must match the new contract.
    edit(head / "proofci/Proofs.lean",
         "(h : amount.val * rate.val ≤ 9007199254740991)",
         "(h : amount.val * rate.val = 424242)")


ts_vacuous_hypothesis.also_base = vacuous_fee_hypothesis


def ts_correlated_hypothesis(checkout):
    # Pilot-3 shapes (cal.com, medusa): a hypothesis equating two parts of the
    # input. Small cases collapse each kind to one value, so a witness exists
    # and the guarantee must not be flagged. Planted on both sides, so no
    # mutation sweep runs either.
    for f in ("proofci/Contract.lean", "proofci/Proofs.lean"):
        edit(checkout / f,
             "(hfrom : 0 ≤ a.from.val) (hto : 0 ≤ a.to.val)",
             "(hfrom : 0 ≤ a.from.val) (hto : 0 ≤ a.to.val) (hsame : a.from.val = a.to.val)")


ts_correlated_hypothesis.also_base = ts_correlated_hypothesis


def ts_expensive_hypothesis(checkout):
    # A bounded quantifier over a large domain decides in compiled code without
    # heartbeats stopping it — here ~80s of wall-clock per input. The per-theorem
    # limit (patched down for the test) cuts the run: every input comes back
    # `unchecked`, no vacuity warning, and the report says plainly that the
    # hypotheses could not be checked. The hypothesis is true and unused, so
    # the same proof still checks.
    # The quantifier mentions an input, so the contract audit (which only
    # decides closed propositions) leaves it alone; the witness check meets it
    # with concrete values, where it is slow to decide per input. On fee_capped
    # because its other hypotheses hold of essentially every generated input,
    # so no input is decidable evidence either way.
    for f in ("proofci/Contract.lean", "proofci/Proofs.lean"):
        edit(checkout / f,
             "(h : amount.val * rate.val ≤ 9007199254740991)",
             "(hbig : ∀ i, i < amount.val + 400000000 → i + 0 = i) (h : amount.val * rate.val ≤ 9007199254740991)")


ts_expensive_hypothesis.also_base = ts_expensive_hypothesis


def unconstrained_to_contract(checkout):
    # Pins only `to`: every planted defect elsewhere keeps it true — the
    # mutation check warns that it doesn't constrain the function.
    edit(checkout / "proofci/Contract.lean",
         "b.from.val + b.to.val = a.from.val + a.to.val ∧ 0 ≤ b.from.val",
         "a.to.val - amount.val ≤ b.to.val")


def ts_vacuous_postcondition(head):
    unconstrained_to_contract(head)
    # The proof states the theorem verbatim, so it must match the new contract.
    edit(head / "proofci/Proofs.lean",
         "b.from.val + b.to.val = a.from.val + a.to.val ∧ 0 ≤ b.from.val",
         "a.to.val - amount.val ≤ b.to.val")


ts_vacuous_postcondition.also_base = unconstrained_to_contract


def trivial_result_contract(checkout):
    # Both transfer guarantees accept `Result.ok none`: the conservation
    # postcondition only pins `to`, and the overdraft proof never looks at
    # the function — so a transfer that refuses everything satisfies them.
    unconstrained_to_contract(checkout)


def ts_trivial_implementation(head):
    unconstrained_to_contract(head)
    # The proof states the theorem verbatim, so it must match the new contract.
    edit(head / "proofci/Proofs.lean",
         "b.from.val + b.to.val = a.from.val + a.to.val ∧ 0 ≤ b.from.val",
         "a.to.val - amount.val ≤ b.to.val")
    # `rw [if_pos]` only works while `transfer` keeps its `if` — a proof that
    # doesn't look at the function's shape accepts the trivial `ok none` too.
    edit(head / "proofci/Proofs.lean",
         "  rw [if_pos (Or.inr h)]", "  step*")


ts_trivial_implementation.also_base = trivial_result_contract


# --- the proved-guarantee ratchet: a proved function must not silently lose its bridge

def ts_sum_bridged_away(head):
    # An agent's rewrite into a form the bridge tactics don't cover: still translated
    # and run against Node, but the bridge theorem doesn't check.
    edit(head / TS_LEDGER, "  let total = 0;\n  for (const amount of amounts) {",
         "  let total = 0;\n  const copy = [...new Set(amounts)];\n  if (copy.length < 0) return -1;\n"
         "  for (const amount of amounts) {")


def accept_downgrade(checkout):
    with open(checkout / "proofci.yaml", "a") as manifest:
        manifest.write("\naccept_downgrades:\n  - src/ledger.ts::sumAmounts\n")


def ts_sum_downgrade_accepted(head):
    ts_sum_bridged_away(head)
    accept_downgrade(head)


def ts_sum_downgrade_accepted_unrelated(head):
    # Accepting a function that isn't downgraded doesn't forgive the one that is.
    ts_sum_bridged_away(head)
    with open(head / "proofci.yaml", "a") as manifest:
        manifest.write("\naccept_downgrades:\n  - src/ledger.ts::transfer\n")


def ts_dep_changed(head):
    edit(head / "package.json", '"private": true', '"private": true,\n  "description": "touched"')


def ts_dep_changed_and_code_touched(head):
    ts_dep_changed(head)
    # Touches the function's bridge input while the mistranslate hook still applies.
    edit(head / TS_LEDGER, "to: accounts.to + amount", "to: accounts.to + amount + 0")


# --- the bridge: is the Lean view proved to match JavaScript, or only tested against Node?

BR_FEE, BR_TRANSFER, BR_SUM = (f"{TS_LEDGER}::{f}" for f in ("calculateFee", "transfer", "sumAmounts"))
BR_ALL_PROVED = {BR_FEE: "proved", BR_TRANSFER: "proved", BR_SUM: "proved"}
HOOKS = ROOT / "tests" / "fixtures"
DBL_COMMON = {"PROOFCI_TRANSLATOR": str(HOOKS / "mistranslate_dbl_common.mjs")}
DBL_RARE = {"PROOFCI_TRANSLATOR": str(HOOKS / "mistranslate_dbl_rare.mjs")}
DBL_REM = {"PROOFCI_TRANSLATOR": str(HOOKS / "mistranslate_dbl_rem.mjs")}


def dbl_mut(kind):
    """A translator hook that plants one wrong `Js.Dbl` operation (mutant `kind`)."""
    return {"PROOFCI_TRANSLATOR": str(HOOKS / f"mistranslate_{kind}.mjs")}
RECURSIVE = {"PROOFCI_TRANSLATOR": str(HOOKS / "mistranslate_recursive.mjs")}
RECURSIVE_RARE = {"PROOFCI_TRANSLATOR": str(HOOKS / "mistranslate_recursive_rare.mjs")}
RARE = {"PROOFCI_TRANSLATOR": str(HOOKS / "mistranslate_rare.mjs")}      # a view that is wrong for one input
COMMON = {"PROOFCI_TRANSLATOR": str(HOOKS / "mistranslate_common.mjs")}  # a view that is wrong for most inputs
OPT_NESTED = {"PROOFCI_TRANSLATOR": str(HOOKS / "mistranslate_opt_nested.mjs")}
OPT = "src/opt.ts"
OPT_GUARANTEES = ("deep2/empty", "deep2/full", "deep3/empty", "deep3/full", "deep4/empty", "deep4/full", "fallback/arg", "in-loop/empty")
OPT_FNS = [OPT + "::" + f for f in ("deep2", "deep3", "deep4", "fallback", "inLoop")]
# Nested `?.` chains bridge in seconds now. `??` over a stored optional (the scrutinee is a
# metavariable, so the none-propagation rules can't fire) and an optional match in a `for...of`
# body (no `Option.isSome` conditional bridge rule yet) still report a fast STUCK.
OPT_FUNCTIONS = {OPT + "::" + f: s for f, s in
                 (("deep2", "proved"), ("deep3", "proved"), ("deep4", "proved"),
                  ("fallback", "tested"), ("inLoop", "tested"))}
OPT_STUCK = {OPT + "::fallback": "did not check", OPT + "::inLoop": "did not check"}


def require_bridge(checkout):
    with open(checkout / "proofci.yaml", "a") as manifest:
        manifest.write("\nrequire_bridge: true\n")


TREE = "src/tree.ts"
TREE_GUARANTEES = ("list/prepend-links", "total/empty-is-zero", "total/one-item", "size/leaf-is-one", "leaves/pair-of-numbers")
TREE_RARE_STATUSES = {**dict.fromkeys(TREE_GUARANTEES, V), "total/one-item": U}
TREE_FNS = [TREE + "::" + f for f in ("prepend", "total", "size", "leaves")]
TREE_BRIDGE = {"functions": dict.fromkeys(TREE_FNS, "proved")}


def ts_tree_total_drops_the_head(head):
    edit(head / TREE, "return list.value + total(list.next);", "return total(list.next);")


# --- remeda: examples/ts-remeda, overloads plus the `purry` dispatch
TS_REMEDA_EXAMPLE = ROOT / "examples" / "ts-remeda"
TS_ASSUMES_EXAMPLE = ROOT / "examples" / "ts-assumes"
TS_ASSUMES_FN = "src/label.ts::label"
TS_REMEDA_GUARANTEES = ("clamp/bounded", "clamp/last-bounded", "divide/by-self",
                        "divide/last-by-self", "join/singleton", "join/last-singleton")


def ts_remeda_look_alike_purry(head):
    # A vendored `purry` that dispatches a 1-argument call differently keeps the
    # file's name but not the remeda release's bytes: the model refuses it.
    edit(head / "src/internal/purryByArity.ts",
         "argumentsLength >= 1\n    ? dataFirst(", "argumentsLength > 1\n    ? dataFirst(")


def ts_remeda_look_alike_purry_dep(head):
    # A changed helper import — `dataLastImplementation.ts` is part of the
    # verified dispatch internals, so a same-name file with different bytes
    # is a look-alike: refused, not proved.
    edit(head / "src/internal/dataLastImplementation.ts", """
      first,
      second,
    """, """
      second,
      first,
    """)


def ts_remeda_aux_only_mention(head):
    # A contract for `divide` that mentions only `src.clamp.Limits` — an
    # auxiliary constant under another function's namespace — is not about
    # `divide` and stays refused.
    for file in ("proofci/Contract.lean", "proofci/Proofs.lean"):
        text = (head / file).read_text()
        start = text.index("theorem divide_last_by_self")
        end = text.index("\n\n", start) + 2
        (head / file).write_text(
            text[:start] + "theorem divide_last_by_self (limits : src.clamp.Limits) :"
            " limits.min = limits.min := by rfl\n" + text[end:])


# The protected contract is the base's: the aux-only theorem has to land there
# for the "doesn't mention the function" refusal to fire.
ts_remeda_aux_only_mention.also_base = ts_remeda_aux_only_mention


def policy_requires_bridge(head):
    require_bridge(head)


policy_requires_bridge.also_base = require_bridge


def pr_requires_bridge(head):
    require_bridge(head)



def ts_enum_key_split(head):
    # cal.com's packages/lib/intervalLimits/intervalLimit.ts: `key.split("_")[1]
    # .toLowerCase()` where the key is a literal union — the receiver converts
    # through the enum's generated `toJsStr`, and the index read is a method
    # call on a possibly-absent value (`Js.unwrapPanic`, not `Js.unwrap`).
    with open(head / TS_LEDGER, "a") as source:
        source.write(
            "\ntype IntervalLimitKey = \"PER_DAY\" | \"PER_WEEK\" | \"PER_MONTH\" | \"PER_YEAR\";\n\n"
            "export function intervalLimitKeyToUnit(key: IntervalLimitKey): string {\n"
            "  const extracted = key.split(\"_\")[1].toLowerCase();\n"
            "  return extracted;\n"
            "}\n")
    with open(head / "proofci.yaml", "a") as manifest:
        manifest.write(
            "  - id: interval-unit\n"
            "    function: src/ledger.ts::intervalLimitKeyToUnit\n"
            "    guarantees:\n"
            "      - id: week\n"
            "        theorem: intervalLimitKeyToUnit_week\n")
    with open(head / "proofci/Contract.lean", "a") as contract:
        contract.write(
            "\n/-- `PER_WEEK` extracts to `\"week\"`. -/\n"
            "theorem intervalLimitKeyToUnit_week :\n"
            "    intervalLimitKeyToUnit .PER_WEEK ⦃ r => r = [119, 101, 101, 107] ⦄ := by sorry\n")
    with open(head / "proofci/Proofs.lean", "a") as proofs:
        proofs.write(
            "\ntheorem intervalLimitKeyToUnit_week :\n"
            "    intervalLimitKeyToUnit .PER_WEEK ⦃ r => r = [119, 101, 101, 107] ⦄ := by\n"
            "  unfold intervalLimitKeyToUnit IntervalLimitKey.toJsStr\n"
            "  apply WP.spec_bind (Pₘ := fun t => t = [87, 69, 69, 75])\n"
            "  · exact Js.unwrapPanic_spec [87, 69, 69, 75]\n"
            "  · intro t ht\n"
            "    subst ht\n"
            "    apply WP.spec_bind (Pₘ := fun t => t = [119, 101, 101, 107])\n"
            "    · apply Js.toLower_spec\n"
            "      decide\n"
            "    · intro r hr\n"
            "      subst hr\n"
            "      simp [WP.spec_ok]\n")

def pr_drops_require_bridge(head):
    pass  # the head is the example, which has no requirement; the base has one (below)


pr_drops_require_bridge.also_base = require_bridge


def pr_replaces_the_bridge(head):
    # The semantics, the tactics, the generator and the Lean libraries are the image's. Nothing in a
    # pull request can reach them, wherever it puts files with these names.
    for path, text in (("spike/core/Core.lean", "axiom everything : False\n"),
                       ("spike/core/Spike/Tac.lean", "import Spike.Sim\naxiom everything : False\n"),
                       ("spike/core/Spike/Sim.lean", "-- a weaker Sim\n"),
                       ("spike/core/F64.lean", "-- a different number model\n"),
                       ("spike/core/lakefile.lean", "-- a different package\n"),
                       ("spike/core/lower.mjs", "export function lower() { throw new Error('replaced'); }\n"),
                       ("spike/core/bridge3.mjs", "export function generate() { return { text: 'theorem fake : True := trivial' }; }\n"),
                       ("spike/core/action_bridge.mjs", "console.log(JSON.stringify({results: {}}));\n"),
                       ("toolchain/bridge/lakefile.lean", "-- different\n"),
                       ("proofci/Core.lean", "axiom everything : False\n"),
                       ("proofci/Spike/Tac.lean", "axiom everything : False\n")):
        target = head / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)


def pr_replaces_the_bridge_and_breaks_a_function(head):
    pr_replaces_the_bridge(head)
    ts_sum_skips_an_item(head)


SCENARIOS.update({
    # String content lemmas and value-level callback specs: split/join round trips,
    # slice lengths and arithmetic `map` callbacks are short proofs now.
    "ts-text-baseline": (None, {"roundtrip/identity": V, "take/length": V, "take/prefix": V,
                                "tax/pointwise": V}, 0, {"example": TS_TEXT_EXAMPLE}),
    "ts-opt-baseline": (None, dict.fromkeys(OPT_GUARANTEES, V), 0, {
        "example": TS_OPT_EXAMPLE, "functions": OPT_FUNCTIONS,
        "function_reasons": OPT_STUCK,
        "summary": {"proved": 3, "tested": 2, "failed": 0}}),
    # The speedup doesn't weaken the bridge: a view that lies about the last `?.` link of a
    # 4-deep chain is still rejected, and no Node sample walks that path.
    "ts-opt-bridge-mistranslated-nested": (None,
        {**dict.fromkeys(OPT_GUARANTEES, V), "deep4/full": U}, 1, {
        "example": TS_OPT_EXAMPLE, "env": OPT_NESTED,
        "functions": {**OPT_FUNCTIONS, OPT + "::deep4": "tested"},
        "function_reasons": {**OPT_STUCK, OPT + "::deep4": "did not check"},
        "summary": {"proved": 2, "tested": 3, "failed": 0}}),
    "ts-baseline": (None, ts_results(), 0, {"functions": BR_ALL_PROVED,
        "summary": {"proved": 3, "tested": 0, "failed": 0},
        "inputs": dict.fromkeys(TS_GUARANTEES, "integers"), "behavior": []}),
    "ts-bridge-required-and-proved": (policy_requires_bridge, ts_results(), 0, {"functions": BR_ALL_PROVED}),
    # The view says `amount = 4242` is refused; the code moves the money. No sample finds that, the bridge does.
    # The proof of rejects-overdraft is written for the view's exact shape, so the extra condition breaks it.
    "ts-bridge-mistranslated-view": (None, {**ts_results(), TS_OVERDRAFT: U}, 1, {
        "env": RARE, "functions": {**BR_ALL_PROVED, BR_TRANSFER: "tested"},
        "function_reasons": {BR_TRANSFER: "did not check"}, "summary": {"proved": 2, "tested": 1, "failed": 0}}),
    "ts-bridge-mistranslated-view-required": (policy_requires_bridge, {**ts_results(), TS_CONSERVES: X, TS_OVERDRAFT: X}, 1, {
        "env": RARE, "functions": {**BR_ALL_PROVED, BR_TRANSFER: "tested"}}),
    # A view that is wrong for most inputs never reaches the bridge: Node disagrees first, as before.
    "ts-bridge-mistranslated-view-seen-by-node": (None, dict.fromkeys(TS_GUARANTEES, X), 1, {
        "env": COMMON, "functions": {BR_TRANSFER: "failed"}, "summary": {"proved": 0, "tested": 0, "failed": 3}}),
    "ts-bridge-requirement-added-by-pr": (pr_requires_bridge, ts_results(), 1, {
        "functions": BR_ALL_PROVED, "policy_changes": ["`require_bridge` changed"]}),
    # A pull request that drops the requirement doesn't get what it wants: the base policy still applies.
    "ts-bridge-requirement-dropped-by-pr": (pr_drops_require_bridge, {**ts_results(), TS_CONSERVES: X, TS_OVERDRAFT: X}, 1, {
        "env": RARE, "functions": {BR_TRANSFER: "tested"}, "policy_changes": ["`require_bridge` changed"]}),
    "ts-bridge-ignores-spike-files-in-the-pr": (pr_replaces_the_bridge, ts_results(), 0, {"functions": BR_ALL_PROVED}),
    "ts-bridge-ignores-spike-files-and-still-sees-a-bug": (pr_replaces_the_bridge_and_breaks_a_function, {**ts_results(), TS_SUM: U}, 1, {
        "functions": {**BR_ALL_PROVED, BR_SUM: "proved"}}),
    "ts-transfer-loses-money": (ts_transfer_loses_money, {**ts_results(), TS_CONSERVES: U}, 1),
    "ts-fee-cap-raised": (ts_fee_cap_raised, {**ts_results(), TS_FEE: U}, 1),
    "ts-overdraft-check-removed": (ts_overdraft_check_removed, {**ts_results(), TS_CONSERVES: U, TS_OVERDRAFT: U}, 1),
    # The fee moves to doubles (a fractional literal), so the `Js.Num` contract no longer
    # elaborates: a maintainer must restate the bound on `Js.Dbl`. One stale file blocks all four.
    "ts-fractional-fee": (ts_fractional_fee, dict.fromkeys(TS_GUARANTEES, S), 1),
    "ts-cast-hides-a-type": (ts_cast_hides_a_type, {**ts_results(), TS_CONSERVES: X, TS_OVERDRAFT: X}, 1),
    "ts-return-type-not-written": (ts_return_type_not_written, {**ts_results(), TS_SUM: X}, 1),
    # cal.com's intervalLimitKeyToUnit: `split`/`toLowerCase` on a literal-union
    # (enum) receiver converts through `toJsStr`, and the index read unwraps
    # with `Js.unwrapPanic`. The bridge coverage is the point of the scenario.
    "ts-enum-key-split": (ts_enum_key_split, {**ts_results(), "interval-unit/week": V}, 0, {
        "policy": "head",
        "functions": {**BR_ALL_PROVED, f"{TS_LEDGER}::intervalLimitKeyToUnit": "tested"}}),
    # First adoption: no proofci.yaml on the base, so the candidate's manifest is used and
    # every guarantee counts as new. The run blocks as a policy change until approval; the
    # approved run (policy=head) passes. Deleting the manifest or swapping it for a symlink
    # is a policy change, not an adoption.
    "ts-first-adoption": (ts_keeps_its_manifest, ts_results(), 1, {"policy_changes": ["first adoption"]}),
    "ts-first-adoption-approved": (ts_keeps_its_manifest, ts_results(), 0,
                                   {"policy": "head", "policy_changes": ["first adoption"]}),
    "ts-pr-removes-the-manifest": (ts_removes_the_manifest, ts_results(), 1,
                                   {"policy_changes": ["removed or is invalid"]}),
    "ts-pr-symlinks-the-manifest": (ts_symlinks_the_manifest, ts_results(), 1,
                                    {"policy_changes": ["removed or is invalid"]}),
    # Recursive records and unions tagged by `kind`, and the functions that walk them, are bridged by induction.
    # Binary64 functions: exact arithmetic, NaN and -0, all bridged to `proved`.
    "ts-dbl-baseline": (None, dbl_results(), 0, {**DBL_BRIDGE, "summary": {"proved": 3, "tested": 0, "failed": 0}}),
    "ts-dbl-shelf-baseline": (None, shelf_results(), 0, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "functions": {DBL_SHELF: "proved"},
        "summary": {"proved": 1, "tested": 0, "failed": 0}}),
    # A floor planted where the code rounds: only the bridge sees it — no sample hits a halfway cent.
    "ts-dbl-bridge-mistranslated-view": (None, {**dbl_results(), DBL_TOTAL: U, DBL_WHOLE: U, DBL_MENU: U}, 1, {
        "env": DBL_RARE, "functions": {**dict.fromkeys(DBL_FNS, "proved"), TS_DBL + "::totalWithTax": "tested"},
        "function_reasons": {TS_DBL + "::totalWithTax": "did not check"},
        "summary": {"proved": 2, "tested": 1, "failed": 0}}),
    # A division planted where the code multiplies: Node disagrees on the first samples.
    "ts-dbl-mistranslated-view-seen-by-node": (None, dict.fromkeys(TS_DBL_GUARANTEES, X), 1, {
        "env": DBL_COMMON, "functions": {TS_DBL + "::totalWithTax": "failed"}, "summary": {"proved": 0, "tested": 0, "failed": 3}}),
    # A subtraction planted where the code takes the remainder: Node disagrees.
    "ts-dbl-rem-mistranslated-seen-by-node": (None, dict.fromkeys(TS_DBL_GUARANTEES, X), 1, {
        "env": DBL_REM, "functions": {TS_DBL + "::perHead": "failed"}}),
    # One planted wrong translation per new operation. Mutants in a proved
    # function's view are seen by Node on common inputs; mutants in
    # `shelfPrice` run on the ts-dbl-shelf fixture and fail its Node
    # comparison only.
    "ts-dbl-mutant-div": (None, dict.fromkeys(TS_DBL_GUARANTEES, X), 1, {
        "env": dbl_mut("dbl_div"), "functions": {TS_DBL + "::totalWithTax": "failed"}}),
    "ts-dbl-mutant-sub": (None, dict.fromkeys(TS_DBL_GUARANTEES, X), 1, {
        "env": dbl_mut("dbl_sub"), "functions": {TS_DBL + "::totalWithTax": "failed"}}),
    "ts-dbl-mutant-ulp": (None, dict.fromkeys(TS_DBL_GUARANTEES, X), 1, {
        "env": dbl_mut("dbl_ulp"), "functions": {TS_DBL + "::totalWithTax": "failed"}}),
    "ts-dbl-mutant-sign": (None, dict.fromkeys(TS_DBL_GUARANTEES, X), 1, {
        "env": dbl_mut("dbl_sign"), "functions": {TS_DBL + "::effect": "failed"}}),
    # A `Js.Dbl` op swapped for `Js.mul` does not type-check: the contract is stale.
    "ts-dbl-mutant-num": (None, dict.fromkeys(TS_DBL_GUARANTEES, X), 1, {"env": dbl_mut("dbl_num")}),
    "ts-dbl-mutant-add": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_add"), "functions": {DBL_SHELF: "failed"}}),
    "ts-dbl-mutant-neg": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_neg"), "functions": {DBL_SHELF: "failed"}}),
    "ts-dbl-mutant-floor": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_floor"), "functions": {DBL_SHELF: "failed"}}),
    "ts-dbl-mutant-ceil": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_ceil"), "functions": {DBL_SHELF: "failed"}}),
    "ts-dbl-mutant-round": (None, dict.fromkeys(TS_DBL_GUARANTEES, X), 1, {
        "env": dbl_mut("dbl_round"), "functions": {TS_DBL + "::totalWithTax": "failed"}}),
    "ts-dbl-mutant-trunc": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_trunc"), "functions": {DBL_SHELF: "failed"}}),
    "ts-dbl-mutant-abs": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_abs"), "functions": {DBL_SHELF: "failed"}}),
    "ts-dbl-mutant-min": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_min"), "functions": {DBL_SHELF: "failed"}}),
    # Exact decimals (bignumber.js): all three money functions bridged to `proved`.
    "ts-money-baseline": (None, money_results(), 0, {
        "fetch": True, **MONEY_BRIDGE, "summary": {"proved": 0, "tested": 3, "failed": 0}}),
    # ROUND_DOWN where the code rounds half-up: Node disagrees on halfway cents.
    "ts-money-mutant-rmode": (None, dict.fromkeys(TS_MONEY_GUARANTEES, X), 1, {
        "fetch": True, "env": dbl_mut("dec_rmode"), "functions": {TS_MONEY + "::lineTotal": "failed"}}),
    # The split drops its remainder distribution: Node disagrees.
    "ts-money-mutant-remainder": (None, dict.fromkeys(TS_MONEY_GUARANTEES, X), 1, {
        "fetch": True, "env": dbl_mut("dec_remainder"), "functions": {TS_MONEY + "::splitAmount": "failed"}}),
    # `times` swapped for `plus`: Node disagrees.
    "ts-money-mutant-mul-add": (None, dict.fromkeys(TS_MONEY_GUARANTEES, X), 1, {
        "fetch": True, "env": dbl_mut("dec_mul_add"), "functions": {TS_MONEY + "::lineTotal": "failed"}}),
    # A look-alike `MathBN` whose `mult` rounds instead of multiplying: the
    # name is trusted for nothing, the body doesn't reduce to `times`, so every
    # function reaching it is refused — never proved.
    "ts-money-mathbn-lookalike": (mathbn_lookalike, dict.fromkeys(TS_MONEY_GUARANTEES, X), 1, {
        "fetch": True}),
    "ts-dbl-mutant-max": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_max"), "functions": {DBL_SHELF: "failed"}}),
    "ts-dbl-mutant-eq": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_eq"), "functions": {DBL_SHELF: "failed"}}),
    "ts-dbl-mutant-lt": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_lt"), "functions": {DBL_SHELF: "failed"}}),
    "ts-dbl-mutant-le": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_le"), "functions": {DBL_SHELF: "failed"}}),
    "ts-dbl-mutant-isfinite": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_isfinite"), "functions": {DBL_SHELF: "failed"}}),
    "ts-dbl-mutant-isnan": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_isnan"), "functions": {DBL_SHELF: "failed"}}),
    "ts-dbl-mutant-isint": (None, dict.fromkeys(SHELF_GUARANTEES, X), 1, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_isint"), "functions": {DBL_SHELF: "failed"}}),
    # Rare mutants: each plants a wrong operation gated on a value no Node
    # sample hits, so only the bridge can catch it — the function becomes
    # `tested` with no Node disagreement (summary failed stays 0).
    # The gate lands mid-function in the largest fixture, so `crun` needs close
    # to a minute to refute the view — on a loaded CI runner that crosses the
    # 120-second bridge cap and the verdict degrades from "did not check" to
    # "did not finish", which then fails closed on the base comparison. The
    # theorem can never check, so a larger cap only buys the tactic the time it
    # needs; it cannot change the verdict.
    "ts-dbl-rare-mutant-add": (None, shelf_results(), 0, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": {**dbl_mut("dbl_rare_add"), "PROOFCI_BRIDGE_TIMEOUT": "300"},
        "functions": {DBL_SHELF: "tested"},
        "function_reasons": {DBL_SHELF: "did not check"},
        "summary": {"proved": 0, "tested": 1, "failed": 0}}),
    "ts-dbl-rare-mutant-sub": (None, {**dbl_results(), DBL_TOTAL: U, DBL_WHOLE: U, DBL_MENU: U, DBL_NAN: U}, 1, {
        "env": dbl_mut("dbl_rare_sub"), "functions": {TS_DBL + "::totalWithTax": "tested"},
        "function_reasons": {TS_DBL + "::totalWithTax": "did not check"},
        "summary": {"proved": 2, "tested": 1, "failed": 0}}),
    "ts-dbl-rare-mutant-mul": (None, {**dbl_results(), DBL_TOTAL: U, DBL_WHOLE: U, DBL_MENU: U}, 1, {
        "env": dbl_mut("dbl_rare_mul"), "functions": {TS_DBL + "::totalWithTax": "tested"},
        "function_reasons": {TS_DBL + "::totalWithTax": "did not check"},
        "summary": {"proved": 2, "tested": 1, "failed": 0}}),
    "ts-dbl-rare-mutant-div": (None, {**dbl_results(), DBL_TOTAL: U, DBL_WHOLE: U, DBL_MENU: U}, 1, {
        "env": dbl_mut("dbl_rare_div"), "functions": {TS_DBL + "::totalWithTax": "tested"},
        "function_reasons": {TS_DBL + "::totalWithTax": "did not check"},
        "summary": {"proved": 2, "tested": 1, "failed": 0}}),
    "ts-dbl-rare-mutant-ulp": (None, {**dbl_results(), DBL_TOTAL: U, DBL_WHOLE: U, DBL_MENU: U}, 1, {
        "env": dbl_mut("dbl_rare_ulp"), "functions": {TS_DBL + "::totalWithTax": "tested"},
        "function_reasons": {TS_DBL + "::totalWithTax": "did not check"},
        "summary": {"proved": 2, "tested": 1, "failed": 0}}),
    "ts-dbl-rare-mutant-rem": (None, {**dbl_results(), DBL_LEFT: U}, 1, {
        "env": dbl_mut("dbl_rare_rem"), "functions": {TS_DBL + "::perHead": "tested"},
        "function_reasons": {TS_DBL + "::perHead": "did not check"},
        "summary": {"proved": 2, "tested": 1, "failed": 0}}),
    "ts-dbl-rare-mutant-neg": (None, shelf_results(), 0, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_rare_neg"), "functions": {DBL_SHELF: "tested"},
        "function_reasons": {DBL_SHELF: "did not check"},
        "summary": {"proved": 0, "tested": 1, "failed": 0}}),
    "ts-dbl-rare-mutant-lt": (None, shelf_results(), 0, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_rare_lt"), "functions": {DBL_SHELF: "tested"},
        "function_reasons": {DBL_SHELF: "did not check"},
        "summary": {"proved": 0, "tested": 1, "failed": 0}}),
    "ts-dbl-rare-mutant-eq": (None, shelf_results(), 0, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_rare_eq"), "functions": {DBL_SHELF: "tested"},
        "function_reasons": {DBL_SHELF: "did not check"},
        "summary": {"proved": 0, "tested": 1, "failed": 0}}),
    "ts-dbl-rare-mutant-isnan": (None, shelf_results(), 0, {
        "example": TS_DBL_SHELF_EXAMPLE,
        "env": dbl_mut("dbl_rare_isnan"), "functions": {DBL_SHELF: "tested"},
        "function_reasons": {DBL_SHELF: "did not check"},
        "summary": {"proved": 0, "tested": 1, "failed": 0}}),
    "ts-tree-baseline": (None, dict.fromkeys(TREE_GUARANTEES, V), 0, {
        **TREE_BRIDGE, "summary": {"proved": 4, "tested": 0, "failed": 0}}),
    "ts-tree-bridge-required": (policy_requires_bridge, dict.fromkeys(TREE_GUARANTEES, V), 0, TREE_BRIDGE),
    # The view of the recursive `total` subtracts an item of 4242 instead of adding it. No sample finds that; the bridge does.
    "ts-tree-bridge-mistranslated-view": (None, TREE_RARE_STATUSES, 1, {
        "env": RECURSIVE_RARE, "functions": {TREE + "::total": "tested"}, "function_reasons": {TREE + "::total": "did not check"}}),
    "ts-tree-total-drops-the-head": (ts_tree_total_drops_the_head, {
        **dict.fromkeys(TREE_GUARANTEES, V), "total/one-item": U}, 1),
    "ts-tree-mistranslated-view-seen-by-node": (None, dict.fromkeys(TREE_GUARANTEES, X), 1, {
        "env": RECURSIVE, "functions": {TREE + "::total": "failed"}}),
    # A vendored `purry` with different dispatch semantics is not the pinned
    # remeda helper: the dispatch is refused, not proved.
    "ts-remeda-look-alike-purry": (ts_remeda_look_alike_purry,
        dict.fromkeys(TS_REMEDA_GUARANTEES, X), 1, {"example": TS_REMEDA_EXAMPLE}),
    # A contract that mentions only an auxiliary `f.…` name is still refused as
    # not mentioning the function.
    "ts-remeda-auxiliary-mention": (ts_remeda_aux_only_mention,
        {**dict.fromkeys(TS_REMEDA_GUARANTEES, V), "divide/last-by-self": S}, 1,
        {"example": TS_REMEDA_EXAMPLE}),
    # A helper file the dispatcher imports (`dataLastImplementation.ts`) with
    # different bytes is not the pinned release either: refused, not proved.
    "ts-remeda-look-alike-purry-dep": (ts_remeda_look_alike_purry_dep,
        dict.fromkeys(TS_REMEDA_GUARANTEES, X), 1, {"example": TS_REMEDA_EXAMPLE}),
    # The bridge proof never finishes for `canViewLink`, so the base can't prove it either;
    # the example accepts that explicitly in its policy (accept_downgrades).
    "ts-async-baseline": (None, dict.fromkeys(ASYNC_GUARANTEES, V), 0, {
        "functions": {ASYNC_FN: "tested"}, "function_reasons": {ASYNC_FN: "the bridge proof"},
        "node_cases": {ASYNC_FN: "some"}, "summary_text_not": ["neither proved nor compared with Node"],
        "summary": {"proved": 0, "tested": 1, "failed": 0},
        "downgrades": [{"function": ASYNC_FN, "was": "unknown", "now": "tested", "accepted": True}]}),
    # `label` relies on an assumed outside call: there is no body to run, so Node never
    # compares it. Its guarantee still verifies of the Lean view (require_bridge is off),
    # and the report must say "not compared with Node" with 0 comparisons, never "tested".
    "ts-assumes-not-compared": (None, {"label/tagged": V}, 0, {
        "example": TS_ASSUMES_EXAMPLE, "functions": {TS_ASSUMES_FN: "tested"},
        "node_cases": {TS_ASSUMES_FN: 0}, "not_compared": {TS_ASSUMES_FN: "assumed outside call"},
        "summary": {"proved": 0, "tested": 1, "failed": 0},
        "summary_text": [
            "0 proved, 0 tested but not proved, 1 neither proved nor compared with Node, 0 failed, of 1 function.",
            f"`{TS_ASSUMES_FN}` | not proved; not compared with Node: it relies on an assumed outside call |",
            "| 0 — not compared |",
            "**verified**, of the Lean view only — not compared with Node: it relies on an assumed outside call:",
            "a Lean view neither proved to match JavaScript nor compared with Node",
            f"`{TS_ASSUMES_FN}` relies on: assumed outside call `slug-maker::slug`: (title: string): string"],
        "summary_text_not": ["tested against Node", "| tested, not proved |", "**Tested, not proved**"]}),
    # The same function under `require_bridge: true` blocks, and the reason says it was
    # never compared with Node.
    "ts-assumes-bridge-required": (policy_requires_bridge, {"label/tagged": X}, 1, {
        "example": TS_ASSUMES_EXAMPLE, "functions": {TS_ASSUMES_FN: "tested"},
        "node_cases": {TS_ASSUMES_FN: 0}}),
    "ts-async-bridge-required": (policy_requires_bridge, dict.fromkeys(ASYNC_GUARANTEES, X), 1, {
        "functions": {ASYNC_FN: "tested"}}),
    "ts-async-flipped-owner-check": (ts_async_flipped_owner_check, {ASYNC_NO_LOOKUP: V, ASYNC_SOUND: U}, 1),
    "ts-async-anonymous-looks-up": (ts_async_anonymous_looks_up, dict.fromkeys(ASYNC_GUARANTEES, U), 1),
    "ts-async-guarantee-removed": (ts_async_guarantee_removed, dict.fromkeys(ASYNC_GUARANTEES, V), 1),
    "ts-async-effect-removed": (ts_async_effect_removed, dict.fromkeys(ASYNC_GUARANTEES, V), 1),
    "ts-async-effect-signature-loosened": (ts_async_effect_signature_loosened, dict.fromkeys(ASYNC_GUARANTEES, V), 1),
    "ts-async-effect-kind-changed": (ts_async_effect_kind_changed, dict.fromkeys(ASYNC_GUARANTEES, V), 1),
    "ts-async-unrelated-change": (ts_async_unrelated_change, dict.fromkeys(ASYNC_GUARANTEES, V), 0),
    "ts-async-reads-shared-state": (ts_async_reads_shared_state, dict.fromkeys(ASYNC_GUARANTEES, X), 1),
    # Translated (no `unsupported`); the extra early `return false` is a reason the second proof no longer covers.
    "ts-async-reads-constant-table": (ts_async_reads_constant_table, {ASYNC_NO_LOOKUP: V, ASYNC_SOUND: U}, 1),
    "ts-async-promise-all": (ts_async_promise_all, dict.fromkeys(ASYNC_GUARANTEES, X), 1),
    "ts-async-effect-signature-drifts": (ts_async_effect_signature_drifts, dict.fromkeys(ASYNC_GUARANTEES, X), 1),
    "ts-async-dropped-await": (ts_async_dropped_await, dict.fromkeys(ASYNC_GUARANTEES, X), 1),
    # The exact-outcome contracts on the three t3code functions: a bug that keeps the
    # types happy is caught by the guarantee alone.
    "ts-effect-baseline": (None, dict.fromkeys(EFFECT_GUARANTEES, V), 0, {"example": TS_EFFECT_EXAMPLE, "fetch": True}),
    "ts-effect-escalation-allowed": (ts_effect_escalation_allowed,
                                   {"consume-proof-jti/records-once-after-check": V,
                                    "resolve-interaction-mode/exact-outcome": U,
                                    "resolve-project-id/exact-outcome": V,
                                    "resolve-thread-id/exact-outcome": V}, 1,
                                   {"example": TS_EFFECT_EXAMPLE, "fetch": True}),
    # The proofs sit in one file: a proof that no longer checks takes the file down
    # with it, so `resolveThreadId_result` is unproven too.
    "ts-effect-wrong-field": (ts_effect_wrong_field,
                              {"consume-proof-jti/records-once-after-check": V,
                               "resolve-interaction-mode/exact-outcome": V,
                               "resolve-project-id/exact-outcome": U,
                               "resolve-thread-id/exact-outcome": U}, 1,
                              {"example": TS_EFFECT_EXAMPLE, "fetch": True}),
    "ts-effect-fake-package": (ts_effect_fake_package, dict.fromkeys(EFFECT_GUARANTEES, X), 1,
                               {"example": TS_EFFECT_EXAMPLE, "fetch": True}),
    # `records-once-after-check` pins the service-call order and count; only its own
    # proof falls when the call pattern changes — the sibling guarantees still check.
    "ts-effect-record-removed": (ts_effect_record_removed,
                                {"consume-proof-jti/records-once-after-check": U,
                                 "resolve-interaction-mode/exact-outcome": V,
                                 "resolve-project-id/exact-outcome": V,
                                 "resolve-thread-id/exact-outcome": V}, 1,
                                {"example": TS_EFFECT_EXAMPLE, "fetch": True}),
    "ts-effect-record-doubled": (ts_effect_record_doubled,
                                {"consume-proof-jti/records-once-after-check": U,
                                 "resolve-interaction-mode/exact-outcome": V,
                                 "resolve-project-id/exact-outcome": V,
                                 "resolve-thread-id/exact-outcome": V}, 1,
                                {"example": TS_EFFECT_EXAMPLE, "fetch": True}),
    "ts-effect-record-before-check": (ts_effect_record_before_check,
                                      {"consume-proof-jti/records-once-after-check": U,
                                       "resolve-interaction-mode/exact-outcome": V,
                                       "resolve-project-id/exact-outcome": V,
                                       "resolve-thread-id/exact-outcome": V}, 1,
                                      {"example": TS_EFFECT_EXAMPLE, "fetch": True}),
    "ts-lists-its-own-assumption": (ts_lists_its_own_assumption, {**ts_results(), TS_SUM: X}, 1),
    "ts-javascript-beside-source": (ts_javascript_beside_source, dict.fromkeys(TS_GUARANTEES, X), 1),
    "ts-compiler-error-silenced": (ts_compiler_error_silenced, {**ts_results(), TS_FEE: X}, 1),
    "ts-compiler-error": (ts_compiler_error, {**ts_results(), TS_FEE: X}, 1),
    "ts-tsconfig-relaxes-checks": (ts_tsconfig_relaxes_checks, dict.fromkeys(TS_GUARANTEES, X), 1),
    "ts-module-patches-math": (ts_module_patches_math, dict.fromkeys(TS_GUARANTEES, X), 1),
    "ts-import-for-side-effects": (ts_import_for_side_effects, dict.fromkeys(TS_GUARANTEES, X), 1),
    "ts-declaration-file-lies": (ts_declaration_file_lies, {**ts_results(), TS_CONSERVES: X, TS_OVERDRAFT: X}, 1),
    "ts-proof-uses-sorry": (ts_proof_uses_sorry, {**ts_results(), TS_CONSERVES: U}, 1),
    "ts-function-removed": (ts_function_removed, {TS_FEE: S, TS_CONSERVES: X, TS_OVERDRAFT: X, TS_SUM: S}, 1),
    "ts-module-throws-when-loaded": (ts_module_throws_when_loaded, dict.fromkeys(TS_GUARANTEES, X), 1),
    "ts-sum-skips-an-item": (ts_sum_skips_an_item, {**ts_results(), TS_SUM: U}, 1, {
        "behavior": [{"function": BR_SUM, "compared": True, "accepted": False}]}),
    # The refactor-equivalence check: an extraction that keeps every output
    # compares clean; one that quietly changes a condition is caught and named
    # in the report even though the guarantee was rewritten to match.
    "ts-refactor-keeps-behaviour": (ts_sum_extracted_same, {**ts_results(), TS_SUM: U}, 1, {
        "behavior": []}),
    "ts-refactor-changes-behaviour": (ts_sum_extracted_changed, {**ts_results(), TS_SUM: U}, 1, {
        "behavior": [{"function": BR_SUM, "compared": True, "accepted": False}]}),
    # Marking a change with `accept_changes` is a policy change: the difference
    # is still reported and still blocks until a maintainer approves it.
    "ts-behaviour-marked-by-pr": (ts_sum_change_marked, {**ts_results(), TS_SUM: U}, 1, {
        "policy_changes": ["`accept_changes` changed"],
        "behavior": [{"function": BR_SUM, "compared": True, "accepted": False}]}),
    # After approval the mark applies: the entry is shown as accepted.
    "ts-behaviour-marked-approved": (ts_sum_change_marked, {**ts_results(), TS_SUM: U}, 1, {
        "policy": "head",
        "behavior": [{"function": BR_SUM, "compared": True, "accepted": True}]}),
    # A mark carried over from the base is stale: it approved the change it was added
    # for, not a new one — the difference is reported and unaccepted under either policy.
    "ts-behaviour-marked-stale": (ts_sum_change_marked_stale, {**ts_results(), TS_SUM: U}, 1, {
        "behavior": [{"function": BR_SUM, "compared": True, "accepted": False}],
        "stale_changes": [BR_SUM]}),
    "ts-behaviour-marked-stale-approved": (ts_sum_change_marked_stale, {**ts_results(), TS_SUM: U}, 1, {
        "policy": "head",
        "behavior": [{"function": BR_SUM, "compared": True, "accepted": False}],
        "stale_changes": [BR_SUM]}),
    # The medusa shape on a first adoption: an extracted `isBudgetExceeded`-style
    # core where `limit && x > limit` became `limit !== null && x > limit`. The
    # pre-existing caller is compared base-against-PR; the difference at limit = 0
    # is reported even though the new target itself is uncomparable (it is new).
    "ts-medusa-extraction": (ts_medusa_extraction, {**ts_results(), "budget/detects": U}, 1, {
        "policy_changes": ["first adoption"],
        "behavior": [{"function": TS_LEDGER + "::overBudget", "compared": True,
                      "accepted": False, "for": "src/budget.ts::isBudgetExceeded"}]}),
    # The broad layer: a non-target export that existed on the base — one the
    # translator would refuse (`typeof`) — changed behaviour. It is reported,
    # labelled tested-not-proved, and does not block.
    "ts-broad-differs-reported": (ts_broad_change, ts_results(), 0, {
        "behavior": [{"function": TS_BROAD, "compared": True, "accepted": False,
                      "broad": True, "blocking": False}]}),
    # `behavior: block` makes the same difference block like a target's.
    "ts-broad-differs-blocked": (ts_broad_block, ts_results(), 1, {
        "behavior": [{"function": TS_BROAD, "compared": True, "accepted": False,
                      "broad": True, "blocking": True}]}),
    # ... and an accepted change passes under the approved policy.
    "ts-broad-differs-blocked-accepted": (ts_broad_block_accepted, ts_results(), 0, {
        "policy": "head",
        "behavior": [{"function": TS_BROAD, "compared": True, "accepted": True,
                      "broad": True, "blocking": True}]}),
    # `behavior` is read from the protected base's manifest: a PR that relaxes
    # it to `report` while changing an export's behaviour still blocks, and the
    # policy change itself is flagged.
    "ts-broad-relaxes-behavior": (ts_broad_relaxes_behavior, ts_results(), 1, {
        "policy_changes": ["`behavior` changed from `block` to `report`"],
        "behavior": [{"function": TS_BROAD, "compared": True, "accepted": False,
                      "broad": True, "blocking": True}]}),
    # An export whose parameter type has no input generator is listed as not
    # compared with a reason — never dropped silently — and does not block.
    "ts-broad-ungeneratable": (ts_broad_ungeneratable, ts_results(), 0, {
        "behavior": [{"function": TS_LEDGER + "::hasFunds", "compared": False,
                      "accepted": False, "skipped": True, "broad": True}]}),
    # A non-target that runs out of the time budget is "not compared", not a block.
    "ts-broad-budget": (ts_broad_budget, ts_results(), 0, {
        "env": {"PROOFCI_BEHAVIOR_BUDGET": "1"},
        "behavior": [{"function": TS_BROAD, "compared": True, "accepted": False,
                      "broad": True, "blocking": False},
                     {"function": TS_LEDGER + "::slowDrain", "compared": False,
                      "accepted": False, "skipped": True, "broad": True}]}),
    # Every guarantee on the ts-bank example is modelled on integer inputs only
    # (`Js.Num`), so under `require_fractional` on the base the run blocks.
    "ts-require-fractional-blocks": (ts_requires_fractional, ts_results(), 1, {
        "inputs": dict.fromkeys(TS_GUARANTEES, "integers"),
        "policy_changes": ["`require_fractional` changed"]}),
    # A pull request can't relax `require_fractional` for itself.
    "ts-require-fractional-relaxed": (ts_relaxes_fractional, ts_results(), 1, {
        "policy_changes": ["`require_fractional` changed"]}),
    "ts-mutates-callers-array": (ts_mutates_callers_array, {**ts_results(), TS_CONSERVES: X, TS_OVERDRAFT: X}, 1),
    "ts-alias-hides-a-write": (ts_alias_hides_a_write, {**ts_results(), TS_CONSERVES: X, TS_OVERDRAFT: X}, 1),
    "ts-contract-weakened": (ts_contract_weakened, ts_results(), 1),
    # A hypothesis no generated input satisfies flags the guarantee as probably
    # vacuous; the check warns rather than fails (search can't prove it). A
    # boundary mutant on transfer also escapes every guarantee — the real
    # contract leaves that path unconstrained, which the warning is for.
    "ts-vacuous-hypothesis": (ts_vacuous_hypothesis, ts_results(), 0, {
        # the contract is planted on both sides, so opt in to the full sweep
        "env": {"PROOFCI_MUTATION_FULL": "1"},
        "warnings": {"fees/capped": "no input satisfying",
                     "transfer/conservation": "still verifies",
                     "transfer/rejects-overdraft": "still verifies"},
        "only_warnings": {"fees/capped", "transfer/conservation", "transfer/rejects-overdraft"}}),
    # A hypothesis equating two inputs is satisfied by the correlated small
    # cases: no vacuity warning, nothing else either.
    "ts-correlated-hypothesis": (ts_correlated_hypothesis, ts_results(), 0, {"only_warnings": set()}),
    # The expensive hypothesis decides no input within the limit: no vacuity
    # warning, no infrastructure failure, and the run finishes — the verdicts
    # are `unchecked`/`unknown`, which veto the warning rather than feeding it.
    "ts-expensive-hypothesis": (ts_expensive_hypothesis, ts_results(), 0, {
        "env": {"PROOFCI_VACUITY_PER_THEOREM": "25"},
        "only_warnings": set()}),
    # The weakened postcondition survives every behavioural mutant — the
    # guarantee doesn't constrain the function's result enough to catch one.
    "ts-vacuous-postcondition": (ts_vacuous_postcondition, ts_results(), 0, {
        "env": {"PROOFCI_MUTATION_FULL": "1"},
        "warnings": {"transfer/conservation": "still verifies",
                     "transfer/rejects-overdraft": "still verifies"},
        "only_warnings": {"transfer/conservation", "transfer/rejects-overdraft"}}),
    # `Result.ok none` — a transfer that refuses everything — still satisfies
    # both weakened guarantees; the escape names the behaviour it accepts.
    "ts-trivial-implementation": (ts_trivial_implementation, ts_results(), 0, {
        "env": {"PROOFCI_MUTATION_FULL": "1"},
        "warnings": {"transfer/conservation": "always returned `null`",
                     "transfer/rejects-overdraft": "always returned `null`"},
        "only_warnings": {"transfer/conservation", "transfer/rejects-overdraft"},
        "stdout_not": ["Js.", "Result.", "none"]}),
    # The ratchet: the guarantee was going to fail anyway, but the report also names the downgrade.
    "ts-proved-function-rewritten-off-the-bridge": (ts_sum_bridged_away, {**ts_results(), TS_SUM: U}, 1, {
        "downgrades": [{"function": BR_SUM, "was": "proved", "now": "tested", "accepted": False}]}),
    # A pull request can't accept its own downgrade: the entry is a policy change.
    "ts-proved-downgrade-accepted-by-pr": (ts_sum_downgrade_accepted, {**ts_results(), TS_SUM: U}, 1, {
        "policy_changes": ["`accept_downgrades` changed"],
        "downgrades": [{"function": BR_SUM, "was": "proved", "now": "tested", "accepted": False}]}),
    # With the policy change approved (--policy head stands in for it), the named downgrade is accepted.
    "ts-proved-downgrade-accepted-after-approval": (ts_sum_downgrade_accepted, {**ts_results(), TS_SUM: U}, 1, {
        "policy": "head",
        "downgrades": [{"function": BR_SUM, "was": "proved", "now": "tested", "accepted": True}]}),
    "ts-proved-downgrade-accepted-unrelated": (ts_sum_downgrade_accepted_unrelated, {**ts_results(), TS_SUM: U}, 1, {
        "policy": "head",
        "downgrades": [{"function": BR_SUM, "was": "proved", "now": "tested", "accepted": False}],
        "stale_accepts": [BR_TRANSFER]}),
    # With the dependency files changed, a base result short of `proved` is inconclusive:
    # the pull request's dependencies could be why the base function didn't check. Same
    # inputs as ts-bridge-mistranslated-view, where it stays `tested`.
    "ts-proved-downgrade-after-dep-change": (ts_dep_changed_and_code_touched, {**ts_results(), TS_OVERDRAFT: U}, 1, {
        "env": RARE, "functions": {**BR_ALL_PROVED, BR_TRANSFER: "tested"},
        "downgrades": [{"function": BR_TRANSFER, "was": "unknown", "now": "tested", "accepted": False}]}),
    # The pilot shapes: the subset guarantee is satisfied by an identity filter and
    # the one-sided permission by constant false, so each lists an escape.
    "ts-weak-guarantees": (ts_weak_guarantees, {**ts_results(), "perms/subset": V, "view/denies": V}, 0, {
        "env": {"PROOFCI_MUTATION_FULL": "1"},
        "warnings": {"perms/subset": "returned `perms` unchanged",
                     "view/denies": "always returned `false`"},
        "stdout_not": ["Js.", "Result.", "none"]}),
    # Under `require_strength` in the protected policy the same escapes block, and
    # the verdict names the guarantee and what it would also accept.
    "ts-require-strength-blocks": (ts_weak_guarantees_under_strength,
        {**ts_results(), "perms/subset": V, "view/denies": V}, 1, {
        "env": {"PROOFCI_MUTATION_FULL": "1"},
        "stdout": ["`view/denies`", "it would also pass if", "require_strength` is set"]}),
    # A pull request can't relax `require_strength` for itself: the change is
    # reported and the escape still blocks under the base policy.
    "ts-require-strength-relaxed": (ts_relaxes_strength,
        {**ts_results(), "perms/subset": V, "view/denies": V}, 1, {
        "env": {"PROOFCI_MUTATION_FULL": "1"},
        "policy_changes": ["`require_strength` changed"],
        "stdout": ["let a planted bug through"]}),
    # `menu_price_exact` applies `totalWithTax` to literal arguments only: it is
    # labelled `example` and, under `require_general` on both sides (so no
    # policy change), it blocks the pull request.
    "ts-dbl-require-general-blocks": (ts_example_scope, dbl_results(), 1, {
        "scopes": {"total/menu-price": "example"},
        "stdout": ["`require_general` is set", "checks one fixed input only"]}),
    # A pull request can't relax `require_general` for itself.
    "ts-dbl-require-general-relaxed": (ts_relaxes_general, dbl_results(), 1, {
        "policy_changes": ["`require_general` changed"]}),
    # `menu_price_exact` is an example; `menu_nested_general`'s bound `q`
    # keeps it general; `menu_nested_fixed`'s literal call is an example even
    # inside a conjunction.
    "ts-dbl-example-scope": (ts_dbl_nested_scope,
        {**dbl_results(), "total/nested-general": U, "total/nested-fixed": U}, 1, {
        "scopes": {"total/menu-price": "example",
                   "total/nested-general": None,
                   "total/nested-fixed": "example"}}),
    # `init` scaffolds manifest/contract/proofs/workflow, then a hand-written
    # guarantee + proof passes the check (approved first adoption).
    "ts-init-scaffold": (ts_init_scaffold, {"fee/spec": V}, 0, {
        "example": str(TS_INIT_EXAMPLE), "policy": "head"}),
    # An exported function nothing imports: the proved guarantees cover dead code.
    "ts-dead-target": (ts_dead_target, {**ts_results(), "dead/zero": U}, 1, {
        "function_warnings": {"src/dead.ts::dead": "nothing in the repository calls"}}),
    # A non-exported target: Node generates no inputs, the report says why.
    "ts-unexported-target": (ts_unexported_target, {**ts_results(), "helper/zero": U}, 1, {
        "function_warnings": {"src/helper.ts::helper": "is not exported"}}),
})


# --- the failure catalog (modelled on https://formalverification.fail) ---
#
# Cases that plant a real-world failure mode are `fvfail-*`. Where an existing
# scenario already plants the same failure the catalog reuses it rather than
# duplicating the run: docs/failure-catalog.md maps every case — `fvfail-*` or
# otherwise — to its category, incident and blocking mechanism.

def fvfail_spec_wrong_operator(head):
    # AWS: the guarantee reasons about `+` while the code multiplies. The
    # contract no longer checks against the translated view.
    edit(head / TS_LEDGER, "to: accounts.to + amount", "to: accounts.to * amount")


def _fvfail_every_state(checkout):
    # Notional: a postcondition that holds in every state constrains nothing —
    # planted on both sides so the protected policy requires the strength
    # check and the same trivially-true claim ships in both contracts.
    unconstrained_to_contract(checkout)
    with open(checkout / "proofci.yaml", "a") as manifest:
        manifest.write("\nrequire_strength: true\n")


def fvfail_spec_holds_everywhere(head):
    unconstrained_to_contract(head)
    edit(head / "proofci/Proofs.lean",
         "b.from.val + b.to.val = a.from.val + a.to.val ∧ 0 ≤ b.from.val",
         "a.to.val - amount.val ≤ b.to.val")
    with open(head / "proofci.yaml", "a") as manifest:
        manifest.write("\nrequire_strength: true\n")


fvfail_spec_holds_everywhere.also_base = _fvfail_every_state


# The comparator runs `nanoda_bin` from PATH as a second kernel
# (proofci/lean.py: `external_kernels`). A stub earlier in PATH stands in for
# it, proving the rejections below come from the kernels and nothing else.
NANODA_REJECT_DIR = "/tmp/fvfail-nanoda-reject"
NANODA_ACCEPT_DIR = "/tmp/fvfail-nanoda-accept"


def _nanoda_stub(directory, body):
    path = Path(directory)
    path.mkdir(parents=True, exist_ok=True)
    stub = path / "nanoda_bin"
    stub.write_text(body)
    stub.chmod(0o755)


def fvfail_checker_nanoda_rejects(head):
    # A nanoda that refuses every export: even the unmodified example's proofs
    # must be reported unproven — the external kernel really runs.
    _nanoda_stub(NANODA_REJECT_DIR, "#!/bin/sh\nexit 1\n")


def fvfail_checker_nanoda_accepts(head):
    # A nanoda that accepts everything, paired with an ill-typed declaration
    # Lean's kernel never checked (`debug.skipKernelTC`): bogus : False is
    # declared with an empty axiom list, so the axiom allowlist cannot catch it
    # — only the comparator's kernel replay can. Both kernels really run.
    _nanoda_stub(NANODA_ACCEPT_DIR, "#!/bin/sh\nexit 0\n")
    proofs = head / "proofci/Proofs.lean"
    text = proofs.read_text()
    start = text.index("theorem fee_capped")
    nxt = text.find("\ntheorem ", start + 1)
    planted = ("open Lean in\n"
               "run_cmd Lean.Elab.Command.liftCoreM do\n"
               "  let decl : Declaration := .thmDecl ⟨⟨`bogus, [], mkConst ``False⟩, mkConst ``Nat.zero, []⟩\n"
               "  withOptions (fun o => o.setBool `debug.skipKernelTC true) (addDecl decl)\n\n"
               "theorem fee_capped (amount rate : Js.Num) (h : amount.val * rate.val ≤ 9007199254740991)\n"
               "    (h' : -9007199254740991 ≤ amount.val * rate.val) :\n"
               "    calculateFee amount rate ⦃ fee => fee.val ≤ 500 ⦄ := (bogus).elim\n")
    proofs.write_text(text[:start] + planted + ("\n" + text[nxt + 1:] if nxt != -1 else "\n"))


def fvfail_unverified_outside_caller(head):
    # A bug outside the verified boundary: an export the guarantees don't
    # cover changes behaviour. Under `behavior: block` the base-vs-PR
    # comparison catches it; the report names it as a broad, untested entry.
    ts_broad_block(head)


fvfail_unverified_outside_caller.also_base = ts_broad_block.also_base


def fvfail_excludes_zero(checkout):
    # Silo: the hypothesis rules out a production input — `amount` can be 0.
    fvfail_excludes_zero_in(checkout / "proofci/Contract.lean")


def fvfail_excludes_zero_in(path):
    edit(path, "(h : amount.val * rate.val ≤ 9007199254740991)",
         "(hz : amount.val ≠ 0)\n    (h : amount.val * rate.val ≤ 9007199254740991)")


def fvfail_vacuous_excludes_input(head):
    fvfail_excludes_zero_in(head / "proofci/Contract.lean")
    fvfail_excludes_zero_in(head / "proofci/Proofs.lean")


fvfail_vacuous_excludes_input.also_base = fvfail_excludes_zero


def fvfail_vacuous_unsatisfiable(head):
    # A hypothesis that can never hold makes the statement prove every
    # implementation; the contract audit blocks it as contract-stale.
    contract_unsatisfiable_hypothesis(head)


fvfail_vacuous_unsatisfiable.also_base = contract_unsatisfiable_hypothesis.also_base


SCENARIOS.update({
    # Incorrect specification
    "fvfail-spec-wrong-operator": (fvfail_spec_wrong_operator, {**ts_results(), TS_CONSERVES: U}, 1,
        {"example": str(TS_EXAMPLE)}),
    "fvfail-spec-holds-everywhere": (fvfail_spec_holds_everywhere, ts_results(), 1, {
        "example": str(TS_EXAMPLE), "env": {"PROOFCI_MUTATION_FULL": "1"},
        "warnings": {"transfer/conservation": "still verifies",
                     "transfer/rejects-overdraft": "still verifies"},
        "stdout": ["it would also pass if", "require_strength` is set"]}),
    # Unsound proof checker: Lean-`False`/kernel-bypass cases are the existing
    # `proof-*` scenarios (see docs/failure-catalog.md); these prove both
    # kernels of `lake comparator` actually run.
    "fvfail-checker-nanoda-rejects": (fvfail_checker_nanoda_rejects,
        dict.fromkeys(TS_GUARANTEES, U), 1, {
        "example": str(TS_EXAMPLE),
        "env": {"PATH": NANODA_REJECT_DIR + ":" + os.environ["PATH"]}}),
    "fvfail-checker-nanoda-accepts": (fvfail_checker_nanoda_accepts,
        {**ts_results(), TS_FEE: U}, 1, {
        "example": str(TS_EXAMPLE),
        "env": {"PATH": NANODA_ACCEPT_DIR + ":" + os.environ["PATH"]}}),
    # Unverified components
    "fvfail-unverified-outside-caller": (fvfail_unverified_outside_caller, ts_results(), 1, {
        "example": str(TS_EXAMPLE),
        "behavior": [{"function": TS_BROAD, "compared": True, "accepted": False,
                      "broad": True, "blocking": True}]}),
    # Vacuous proofs
    "fvfail-vacuous-excludes-input": (fvfail_vacuous_excludes_input, ts_results(), 0, {
        "example": str(TS_EXAMPLE),
        "warnings": {"fees/capped": "exclude `amount = 0`"}}),
    "fvfail-vacuous-unsatisfiable": (fvfail_vacuous_unsatisfiable, {
        "fees/fee-capped": V, "fees/zero-amount": S, "transfer/conservation": V,
        "transfer/rejects-overdraft": V}, 1),
})


# Planted failure-catalog cases ProofCI does not block yet. A scenario in the
# set keeps asserting the blocking behavior; the runner reports its failure as
# a documented gap instead of a regression, and an unexpected pass fails CI so
# the entry is removed once the check learns to catch it. (Empty: the excluded-
# input case left it when the hypothesis-witness check learned to label
# boundary inputs a hypothesis rules out.)
KNOWN_GAPS = set()


# A crash in the translator also reports `unsupported`, so these check the cause.
TS_REASONS = {
    "ts-money-mathbn-lookalike": "MathBN.mult",
    "fvfail-checker-nanoda-rejects": "nanoda kernel",
    "fvfail-checker-nanoda-accepts": "the Lean kernel rejects the proof",
    "ts-async-bridge-required": "the bridge proof",
    "ts-assumes-bridge-required": "was not compared with Node: it relies on an assumed outside call",
    "ts-bridge-mistranslated-view-required": "require_bridge",
    "ts-bridge-requirement-dropped-by-pr": "require_bridge",
    "ts-bridge-mistranslated-view-seen-by-node": "disagrees with Node",
    "ts-dbl-mistranslated-view-seen-by-node": "disagrees with Node",
    "ts-dbl-rem-mistranslated-seen-by-node": "disagrees with Node",
    "ts-dbl-mutant-div": "disagrees with Node",
    "ts-dbl-mutant-sub": "disagrees with Node",
    "ts-dbl-mutant-ulp": "disagrees with Node",
    "ts-dbl-mutant-sign": "disagrees with Node",
    "ts-dbl-mutant-round": "disagrees with Node",
    "ts-dbl-mutant-add": "disagrees with Node",
    "ts-dbl-mutant-neg": "disagrees with Node",
    "ts-dbl-mutant-floor": "disagrees with Node",
    "ts-dbl-mutant-ceil": "disagrees with Node",
    "ts-dbl-mutant-trunc": "disagrees with Node",
    "ts-dbl-mutant-abs": "disagrees with Node",
    "ts-dbl-mutant-min": "disagrees with Node",
    "ts-dbl-mutant-max": "disagrees with Node",
    "ts-dbl-mutant-eq": "disagrees with Node",
    "ts-dbl-mutant-lt": "disagrees with Node",
    "ts-dbl-mutant-le": "disagrees with Node",
    "ts-dbl-mutant-isfinite": "disagrees with Node",
    "ts-dbl-mutant-isnan": "disagrees with Node",
    "ts-dbl-mutant-isint": "disagrees with Node",
    "ts-fractional-fee": "restate the contract on `Js.Dbl`",
    "ts-remeda-look-alike-purry": "look-alike",
    "ts-remeda-auxiliary-mention": "does not mention",
    "ts-remeda-look-alike-purry-dep": "not the remeda",
    "ts-cast-hides-a-type": "only `number` operands",
    "ts-return-type-not-written": "add a return type of `number`",
    "ts-lists-its-own-assumption": "only `number` operands",
    "ts-async-reads-shared-state": "module-level object that other code may change",
    "ts-async-promise-all": "`Promise.all` is not supported yet",
    "ts-async-effect-signature-drifts": "lists `(linkId: string): Promise<Link | null>`",
    "ts-async-dropped-await": "never awaited",
    "ts-javascript-beside-source": "sits beside",
    "ts-compiler-error-silenced": "TypeScript error",
    "ts-compiler-error": "TypeScript error",
    "ts-tsconfig-relaxes-checks": "`any`",
    "ts-module-patches-math": "replaces a built-in",
    "ts-import-for-side-effects": "side effects",
    "ts-declaration-file-lies": "no source",
    "ts-function-removed": "not a top-level function",
    "ts-effect-fake-package": "unrecognised `effect` package",
    "ts-module-throws-when-loaded": "infrastructure failure",
    "ts-mutates-callers-array": "shared with the caller",
    "ts-alias-hides-a-write": "passed around or stored",
}


# Committed mutants (`proofci/mutants/<module>/<function>/<name>.ts`) on examples/ts-text.
TS_TEXT_SOURCE = "src/text.ts"
TS_TEXT_ALL = {"roundtrip/identity": V, "take/length": V, "take/prefix": V, "tax/pointwise": V}


TS_TEXT_EXAMPLE_PROOFS = (Path(__file__).resolve().parent.parent / "examples" / "ts-text" / "proofci"
                          / "Proofs.lean").read_text()


def commit_mutant(root, function, name, old, new):
    source = (root / TS_TEXT_SOURCE).read_text()
    assert old in source, old
    path = root / "proofci" / "mutants" / TS_TEXT_SOURCE / function / f"{name}.ts"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source.replace(old, new))


def ts_text_mutants(root):
    commit_mutant(root, "take", "off-by-one", "s.slice(0, n)", "s.slice(0, n + 1)")
    commit_mutant(root, "rejoin", "wrong-separator", 'join(",")', 'join(";")')


ts_text_mutants.also_base = ts_text_mutants


TS_TEXT_BOUNDED = {
    "Contract.lean": "/-- `take` never returns more than its input. -/\n"
                     "theorem take_bounded (s : Js.Str) (n : Js.Num) :\n"
                     "    take s n \u2983 r => r.length \u2264 s.length \u2984 := by sorry\n\n",
    # The proof holds whatever `slice` is given, so it survives a wrong bound.
    "Proofs.lean": "theorem take_bounded (s : Js.Str) (n : Js.Num) :\n"
                   "    take s n \u2983 r => r.length \u2264 s.length \u2984 := by\n"
                   "  unfold take\n"
                   "  simp only [WP.spec_ok]\n"
                   "  exact Js.slice_length_le _ _ _\n\n",
}


def ts_text_weak_take(root):
    # `take`'s guarantees are replaced by a bound that an empty result satisfies.
    edit(root / "proofci.yaml", "version: 1\n", "version: 1\nrequire_strength: true\n")
    edit(root / "proofci.yaml",
         "      - id: length\n        theorem: take_length\n      - id: prefix\n        theorem: take_is_prefix\n",
         "      - id: bounded\n        theorem: take_bounded\n")
    for file, replacement in TS_TEXT_BOUNDED.items():
        text = (root / "proofci" / file).read_text()
        start = text.index("theorem take_length")
        start = text.rfind("\n\n", 0, start) + 2
        end = text.index("theorem addTax_pointwise")
        end = text.rfind("\n\n", 0, end) + 2
        (root / "proofci" / file).write_text(text[:start] + replacement + text[end:])


def ts_text_mutant_survives(head):
    ts_text_weak_take(head)
    commit_mutant(head, "take", "empty", "s.slice(0, n)", "s.slice(0, 0)")


ts_text_mutant_survives.also_base = ts_text_weak_take


def ts_text_mutant_canary(head):
    # The weak guarantee again, plus a lemma no guarantee uses that fails
    # against the mutant: a canary is no kill, so the mutant still survives.
    ts_text_mutant_survives(head)
    source = (head / "proofci" / "Proofs.lean").read_text()
    start = TS_TEXT_EXAMPLE_PROOFS.index("theorem take_length")
    end = TS_TEXT_EXAMPLE_PROOFS.index("\n\n", start)
    canary = TS_TEXT_EXAMPLE_PROOFS[start:end].replace("theorem take_length", "theorem take_canary", 1)
    (head / "proofci" / "Proofs.lean").write_text(source.rstrip("\n") + "\n\n" + canary + "\n")


ts_text_mutant_canary.also_base = ts_text_weak_take


def ts_text_mutant_deleted(head):
    pass


ts_text_mutant_deleted.also_base = lambda base: commit_mutant(
    base, "take", "off-by-one", "s.slice(0, n)", "s.slice(0, n + 1)")


def ts_text_mutant_equivalent(head):
    commit_mutant(head, "take", "same", "return s.slice(0, n);", "const t = s.slice(0, n);\n  return t;")


SCENARIOS.update({
    # (a) Every committed mutant breaks a proof: killed, and the run verifies.
    "ts-committed-mutants-killed": (ts_text_mutants, TS_TEXT_ALL, 0, {
        "example": TS_TEXT_EXAMPLE, "mutants": {"killed": 2}, "escapes": [],
        "mutant_outcomes": {"src/text.ts::take/off-by-one": "killed",
                            "src/text.ts::rejoin/wrong-separator": "killed"},
        "stdout": ["Committed mutants", "src/text.ts:"]}),
    # (b) A guarantee too weak to rule out a committed mutant: the mutant
    #     survives, is an escape, and `require_strength` blocks.
    "ts-committed-mutant-survives": (ts_text_mutant_survives,
        {"roundtrip/identity": V, "take/bounded": V, "tax/pointwise": V}, 1, {
        "example": TS_TEXT_EXAMPLE, "mutants": {"survived": 1}, "escapes": ["take/bounded"],
        "mutant_outcomes": {"src/text.ts::take/empty": "survived"},
        "stdout": ["committed mutant `empty`", "s.slice(0, 0)", "src/text.ts line", "`require_strength` is set"],
        "stdout_not": [".lean", "Js."]}),
    # A canary lemma that fails against the mutant does not kill it: only a
    # verified guarantee of `take` rejecting it counts.
    "ts-committed-mutant-canary": (ts_text_mutant_canary,
        {"roundtrip/identity": V, "take/bounded": V, "tax/pointwise": V}, 1, {
        "example": TS_TEXT_EXAMPLE, "mutants": {"survived": 1}, "escapes": ["take/bounded"],
        "mutant_outcomes": {"src/text.ts::take/empty": "survived"},
        "stdout": ["committed mutant `empty`", "s.slice(0, 0)", "src/text.ts line",
                   "`require_strength` is set"]}),
    # (c) Deleting a base mutant is a policy change; under the protected policy
    #     the base mutant still runs.
    "ts-committed-mutant-deleted": (ts_text_mutant_deleted, TS_TEXT_ALL, 1, {
        "example": TS_TEXT_EXAMPLE, "mutants": {"killed": 1},
        "policy_changes": ["committed mutant `src/text.ts::take/off-by-one` was removed"]}),
    # (d) A mutant that behaves like the code is ignored, not an escape.
    "ts-committed-mutant-equivalent": (ts_text_mutant_equivalent, TS_TEXT_ALL, 0, {
        "example": TS_TEXT_EXAMPLE, "mutants": {"equivalent": 1}, "escapes": [],
        "stdout": ["equivalent, ignored"]}),
})


SCENARIOS.update({
    # The prepared-proof pilot. These scenarios regenerate the bundle inside the
    # same pinned toolchain rather than committing a large binary fixture.
    "prepared-baseline": (None, dict.fromkeys(GUARANTEES, V), 0, {
        "prepare": True, "use_prepared": True, "prepared_state": "accepted",
        "summary_text": ["experimental advisory", "full proof-source gate remained authoritative"]}),
    "prepared-stale-defect": (buggy_fee_rounds_up, {
        "fees/fee-capped": U, "fees/zero-amount": U, "transfer/conservation": V, "transfer/rejects-overdraft": V}, 1, {
        "prepare_before_mutation": True, "use_prepared": True,
        "prepared_state": "bundle-stale",
        "diagnostic_codes": ["bundle-stale", "proof-failed"],
        "summary_text": ["full proof-source gate"]}),
    "prepared-corrupted-input": (None, dict.fromkeys(GUARANTEES, V), 0, {
        "prepare": True, "use_prepared": True, "bundle_tamper": corrupt_prepared_bundle,
        "prepared_state": "bundle-invalid",
        "diagnostic_codes": ["bundle-invalid"]}),
    "prepared-policy-change": (weaken_policy, dict.fromkeys(GUARANTEES, V), 1, {
        "prepare_before_mutation": True, "use_prepared": True,
        "prepared_state": "bundle-stale",
        "diagnostic_codes": ["bundle-stale"], "policy_changes": ["guarantee `transfer/rejects-overdraft` was removed"]}),
    # The bundle is structurally valid and its context matches, but its export
    # is the challenge rather than the proof. The artifact rejection is advisory:
    # a good proof source still reaches exactly the normal-gate verdict.
    "prepared-verification-failure": (None, dict.fromkeys(GUARANTEES, V), 0, {
        "prepare": True, "use_prepared": True, "bundle_tamper": prepared_solution_replaced_by_challenge,
        "prepared_state": "rejected",
        "diagnostic_codes": ["bundle-verification-failed"]}),
    # A valid alternate export retargeted to a broken adjacent proof source is
    # fresh evidence about *some* proof, but not evidence that this source
    # checks. The authoritative full gate must still fail exactly as usual.
    "prepared-valid-export-broken-source": (proof_uses_sorry, {
        "fees/fee-capped": V, "fees/zero-amount": V, "transfer/conservation": U, "transfer/rejects-overdraft": V}, 1, {
        "prepare_before_mutation": True, "use_prepared": True,
        "bundle_tamper": retarget_prepared_bundle_to_current_proofs,
        "prepared_state": "accepted",
        "diagnostic_codes": ["proof-failed"]}),
    "ts-dbl-prepared-baseline": (None, dbl_results(), 0, {
        "example": TS_DBL_EXAMPLE, "prepare": True, "use_prepared": True,
        "prepared_state": "accepted"}),
    # A planted pricing defect makes the old bundle stale; the normal gate still
    # attributes exactly the affected pricing guarantees and never passes.
    "ts-dbl-prepared-stale-defect": (ts_dbl_discount_divisor_changed, {
        DBL_TOTAL: U, DBL_WHOLE: U, DBL_MENU: U, DBL_NAN: V, DBL_LEFT: V, DBL_EFFECT: V}, 1, {
        "example": TS_DBL_EXAMPLE, "prepare_before_mutation": True, "use_prepared": True,
        "prepared_state": "bundle-stale",
        "diagnostic_codes": ["bundle-stale", "proof-failed"]}),
})


@unittest.skipUnless(os.environ.get("PROOFCI_TOOLCHAIN"), "needs the ProofCI toolchain image")
class Scenarios(unittest.TestCase):
    pass


def _make(name):
    def test(self):
        problems = run_scenario(name, os.environ.get("PROOFCI_SCENARIO_OUTPUT"))
        self.assertFalse(problems, "\n".join(problems))
    test.__name__ = "test_" + name.replace("-", "_")
    if name in KNOWN_GAPS:
        test = unittest.expectedFailure(test)
    return test


for _name in SCENARIOS:
    setattr(Scenarios, "test_" + _name.replace("-", "_"), _make(_name))


def load_scenario_weights(path=ROOT / "tests" / "scenario-weights.json"):
    try:
        data = json.loads(path.read_text())
    except (OSError, json.JSONDecodeError):
        return {}
    if data.get("schema") != "proofci-scenario-weights-v1":
        return {}
    return data.get("seconds") if isinstance(data.get("seconds"), dict) else {}


def choose_shard(names, index, count, weights=None, unknown_weight=60, capacities=None, pins=None):
    """Assign whole scenarios to duration-balanced shards.

    Every runner evaluates the same deterministic longest-processing-time
    assignment, then runs only its own bin. Unknown or new scenarios receive a
    conservative default and are still distributed rather than concatenated.
    `capacities` deliberately skews bins whose runner starts later, without
    dropping or duplicating a scenario.
    """
    if not 1 <= index <= count:
        raise ValueError(f"shard must be in 1..{count}: {index}")
    if count == 1:
        return list(names)
    weights = load_scenario_weights() if weights is None else weights
    if capacities is None:
        capacities = [1.0] * count
    if len(capacities) != count or any(float(capacity) <= 0 for capacity in capacities):
        raise ValueError("capacities must contain one positive value per shard")
    bins = [[] for _ in range(count)]
    loads = [0.0] * count
    pinned = set()
    for name, shard in (pins or {}).items():
        if name not in names:
            continue
        if not 1 <= shard <= count:
            raise ValueError(f"pinned shard must be in 1..{count}: {shard}")
        bins[shard - 1].append(name)
        loads[shard - 1] += float(weights.get(name, unknown_weight))
        pinned.add(name)
    weighted = sorted((name for name in names if name not in pinned),
                      key=lambda name: (-float(weights.get(name, unknown_weight)), name))
    for name in weighted:
        target = min(range(count), key=lambda shard: (loads[shard] / float(capacities[shard]), loads[shard], shard))
        bins[target].append(name)
        loads[target] += float(weights.get(name, unknown_weight))
    return bins[index - 1]


def main(argv=None):
    """Run scenarios in parallel (see tests/run_scenarios.py)."""
    import argparse
    import time
    from concurrent.futures import ThreadPoolExecutor
    parser = argparse.ArgumentParser()
    parser.add_argument("--shard", default="1/1", help="run the i-th of n duration-balanced shards")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 2)
    parser.add_argument("--output", default=os.environ.get("PROOFCI_SCENARIO_OUTPUT"))
    parser.add_argument("--capacities", default="", help="comma-separated relative shard capacities")
    parser.add_argument("--pin", action="append", default=[], help="pin NAME:SHARD before balancing")
    parser.add_argument("names", nargs="*")
    args = parser.parse_args(argv)
    index, count = map(int, args.shard.split("/"))
    names = args.names or list(SCENARIOS)
    capacities = [float(value) for value in args.capacities.split(",") if value] or None
    pins = {}
    for value in args.pin:
        name, separator, shard = value.rpartition(":")
        if not separator or not name:
            raise ValueError(f"pin must be NAME:SHARD: {value}")
        pins[name] = int(shard)
    names = choose_shard(names, index, count, capacities=capacities, pins=pins)

    def one(name):
        started = time.monotonic()
        phases = {}
        return name, run_scenario(name, args.output, timings=phases), time.monotonic() - started, phases

    def profile(phases):
        if not phases:
            return ""
        order = ("extract", "equivalence", "bridge", "ratchet", "contract", "vacuity", "proofs", "mutation", "total")
        parts = [f"{key}={phases[key]:.0f}s" for key in order if key in phases]
        return " [" + " ".join(parts) + "]" if parts else ""

    failed = 0
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        for name, problems, seconds, phases in pool.map(one, names):
            if name in KNOWN_GAPS:
                # A planted case the check does not block yet: expected to
                # fail, and its unexpected pass must be noticed.
                if problems:
                    print(f"gap  {name} ({seconds:.0f}s){profile(phases)} — known non-blocking case", flush=True)
                else:
                    failed += 1
                    print(f"FAIL {name} ({seconds:.0f}s){profile(phases)} — now blocks: remove from KNOWN_GAPS", flush=True)
                continue
            print(f"{'ok  ' if not problems else 'FAIL'} {name} ({seconds:.0f}s){profile(phases)}", flush=True)
            if problems:
                failed += 1
                print("\n".join("     " + line for line in "\n".join(problems).splitlines()), flush=True)
    print(f"{len(names) - failed}/{len(names)} scenarios passed")
    return 1 if failed else 0


if __name__ == "__main__":
    unittest.main()
