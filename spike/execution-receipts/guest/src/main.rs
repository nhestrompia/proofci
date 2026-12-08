#![no_main]
#![no_std]

extern crate alloc;

use alloc::{format, string::String, string::ToString, vec::Vec};
use risc0_zkvm::guest::env;
use serde::Deserialize;
use serde_json::json;
use risc0_zkvm::sha::rust_crypto::{Digest, Sha256};

risc0_zkvm::guest::entry!(main);

struct EvidenceFile {
    path: String,
    text: String,
}

#[derive(Deserialize)]
struct GuaranteeEvidence {
    status: String,
    required: bool,
}

#[derive(Deserialize)]
struct BehaviorEvidence {
    function: String,
    count: u32,
    tested: u32,
    accepted: bool,
    first_input: String,
    base_outcome: String,
    head_outcome: String,
}

#[derive(Deserialize)]
struct ReportEvidence {
    passed: bool,
    policy_source: String,
    invalid_contract: bool,
    guarantees: Vec<GuaranteeEvidence>,
    behavior: Vec<BehaviorEvidence>,
    replay_base: String,
    replay_head: String,
    replay_path: String,
    replay_image: String,
    verifier_seconds_x10: u32,
}

#[derive(Deserialize)]
struct Input {
    schema: u32,
    case: String,
    base_commit: String,
    head_commit: String,
    package_path: String,
    proofci_image: String,
    report_sha256: String,
    action_ref: String,
    report: ReportEvidence,
}

fn hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 15) as usize] as char);
    }
    out
}

fn manifest_digest(files: &[EvidenceFile]) -> String {
    let mut sorted: Vec<&EvidenceFile> = files.iter().collect();
    sorted.sort_by(|a, b| a.path.as_bytes().cmp(b.path.as_bytes()));
    let mut h = Sha256::new();
    for f in sorted {
        h.update((f.path.len() as u64).to_be_bytes());
        h.update(f.path.as_bytes());
        h.update((f.text.len() as u64).to_be_bytes());
        h.update(f.text.as_bytes());
    }
    hex(&h.finalize())
}

fn file<'a>(files: &'a [EvidenceFile], path: &str) -> &'a EvidenceFile {
    files.iter().find(|f| f.path == path).expect("required evidence file missing")
}

fn extract_divisor(constants: &str) -> i128 {
    let marker = "export const AUCTION_TICK_DIVISOR = ";
    let start = constants.find(marker).expect("divisor declaration missing") + marker.len();
    let rest = &constants[start..];
    let end = rest.find('n').expect("bigint divisor suffix missing");
    rest[..end].parse::<i128>().expect("divisor is not an integer")
}

fn spacing(raw: i128, divisor: i128) -> i128 {
    let tick = raw / divisor;
    if tick > 0 { tick } else { 1 }
}

fn pricing(raw: i128, divisor: i128) -> (i128, i128) {
    let tick = spacing(raw, divisor);
    (raw - (raw % tick), tick)
}

fn spacing_small(raw: u32, divisor: u32) -> u32 {
    let tick = raw / divisor;
    if tick > 0 { tick } else { 1 }
}

fn pricing_small(raw: u32, divisor: u32) -> (u32, u32) {
    let tick = spacing_small(raw, divisor);
    (raw - (raw % tick), tick)
}

fn read_frame() -> Vec<u8> {
    let mut frame_len: u32 = 0;
    env::read_slice(core::slice::from_mut(&mut frame_len));
    let mut frame = alloc::vec![0u8; frame_len as usize];
    env::read_slice(&mut frame);
    frame
}

fn take<'a>(frame: &'a [u8], pos: &mut usize, len: usize) -> &'a [u8] {
    if frame.len() < *pos + len { panic!("truncated binary input") }
    let out = &frame[*pos..*pos + len];
    *pos += len;
    out
}

fn take_u32(frame: &[u8], pos: &mut usize) -> u32 {
    u32::from_le_bytes(take(frame, pos, 4).try_into().expect("u32 input"))
}

fn read_files() -> Vec<EvidenceFile> {
    let frame = read_frame();
    let mut pos = 0usize;
    let count = take_u32(&frame, &mut pos) as usize;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let path_len = take_u32(&frame, &mut pos) as usize;
        let path_bytes = take(&frame, &mut pos, path_len);
        let text_len = take_u32(&frame, &mut pos) as usize;
        let text_bytes = take(&frame, &mut pos, text_len);
        out.push(EvidenceFile {
            path: String::from_utf8(path_bytes.to_vec()).expect("non-utf8 evidence path"),
            text: String::from_utf8(text_bytes.to_vec()).expect("non-utf8 evidence file"),
        });
    }
    if pos != frame.len() { panic!("trailing file evidence bytes") }
    out
}

fn read_i128_corpus() -> Vec<i128> {
    let frame = read_frame();
    if frame.len() < 4 || (frame.len() - 4) % 16 != 0 { panic!("malformed corpus frame") }
    let count = u32::from_le_bytes(frame[0..4].try_into().expect("corpus count")) as usize;
    if frame.len() != 4 + count * 16 { panic!("corpus length mismatch") }
    let mut out = Vec::with_capacity(count);
    for index in 0..count {
        let start = 4 + index * 16;
        out.push(i128::from_le_bytes(frame[start..start + 16].try_into().expect("corpus value")));
    }
    out
}

struct BehaviorResult {
    count: u32,
    first_input: i128,
    base_first: String,
    head_first: String,
}

fn compare_pricing(base_divisor: i128, head_divisor: i128, inputs: &[i128]) -> BehaviorResult {
    let mut count = 0;
    let mut first_input = 0;
    let mut base_first = String::new();
    let mut head_first = String::new();
    for &raw in inputs {
        let (bf, bt, hf, ht) = if raw >= 0 && raw <= u32::MAX as i128 {
            let r = raw as u32;
            let (bf, bt) = pricing_small(r, base_divisor as u32);
            let (hf, ht) = pricing_small(r, head_divisor as u32);
            (bf as i128, bt as i128, hf as i128, ht as i128)
        } else {
            let (bf, bt) = pricing(raw, base_divisor);
            let (hf, ht) = pricing(raw, head_divisor);
            (bf, bt, hf, ht)
        };
        if bf != hf || bt != ht {
            count += 1;
            if count == 1 {
                first_input = raw;
                base_first = format!("returned {{\"floorPriceX96\":\"{}n\",\"tickSpacing\":\"{}n\"}}", bf, bt);
                head_first = format!("returned {{\"floorPriceX96\":\"{}n\",\"tickSpacing\":\"{}n\"}}", hf, ht);
            }
        }
    }
    BehaviorResult { count, first_input, base_first, head_first }
}

fn compare_spacing(base_divisor: i128, head_divisor: i128, inputs: &[i128]) -> BehaviorResult {
    let mut count = 0;
    let mut first_input = 0;
    let mut base_first = String::new();
    let mut head_first = String::new();
    for &raw in inputs {
        let (b, h) = if raw >= 0 && raw <= u32::MAX as i128 {
            (spacing_small(raw as u32, base_divisor as u32) as i128,
             spacing_small(raw as u32, head_divisor as u32) as i128)
        } else {
            (spacing(raw, base_divisor), spacing(raw, head_divisor))
        };
        if b != h {
            count += 1;
            if count == 1 {
                first_input = raw;
                base_first = format!("returned \"{}n\"", b);
                head_first = format!("returned \"{}n\"", h);
            }
        }
    }
    BehaviorResult { count, first_input, base_first, head_first }
}

fn behavior_entry<'a>(report: &'a ReportEvidence, suffix: &str) -> Option<&'a BehaviorEvidence> {
    report.behavior.iter().find(|b| b.function.ends_with(suffix))
}

fn first_evidence_matches(entry: Option<&BehaviorEvidence>, got: &BehaviorResult) -> bool {
    match (entry, got.count) {
        (None, 0) => true,
        (Some(e), n) if n > 0 => !e.accepted
            && e.first_input == format!("{}n", got.first_input)
            && e.base_outcome == got.base_first
            && e.head_outcome == got.head_first,
        _ => false,
    }
}

fn exact_behavior_matches(entry: Option<&BehaviorEvidence>, got: &BehaviorResult) -> bool {
    match (entry, got.count) {
        (None, 0) => true,
        (Some(e), _) => e.count == got.count
            && e.tested == 203
            && first_evidence_matches(entry, got),
        (None, _) => false,
    }
}

fn require_source_shape(price: &str) -> bool {
    price.contains("const tickSpacing = floorPriceX96 / AUCTION_TICK_DIVISOR")
        && price.contains("return tickSpacing > 0n ? tickSpacing : 1n")
        && price.contains("const tickSpacing = deriveAuctionTickSpacing(rawFloorPriceX96)")
        && price.contains("return { floorPriceX96: rawFloorPriceX96 - (rawFloorPriceX96 % tickSpacing), tickSpacing }")
}

fn main() {
    let frame = read_frame();
    let input: Input = serde_json::from_slice(&frame).expect("invalid experiment input");
    let base_files = read_files();
    let candidate_files = read_files();
    let pricing_inputs = read_i128_corpus();
    let spacing_inputs = read_i128_corpus();
    if input.schema != 2 { panic!("unsupported input schema") }

    let base_digest = manifest_digest(&base_files);
    let candidate_digest = manifest_digest(&candidate_files);
    let base_constants = file(&base_files, "src/constants.ts");
    let head_constants = file(&candidate_files, "src/constants.ts");
    let base_price = file(&base_files, "src/config/price.ts");
    let head_price = file(&candidate_files, "src/config/price.ts");
    if !require_source_shape(&base_price.text) || !require_source_shape(&head_price.text) {
        panic!("pricing source is outside the executable spike subset")
    }

    let base_divisor = extract_divisor(&base_constants.text);
    let head_divisor = extract_divisor(&head_constants.text);
    let pricing_result = compare_pricing(base_divisor, head_divisor, &pricing_inputs);
    let spacing_result = compare_spacing(base_divisor, head_divisor, &spacing_inputs);

    let full_behavior_corpus = pricing_inputs.len() == 203 && spacing_inputs.len() == 203;
    let pricing_matches = if full_behavior_corpus {
        exact_behavior_matches(behavior_entry(&input.report, "::deriveAuctionPricing"), &pricing_result)
    } else {
        first_evidence_matches(behavior_entry(&input.report, "::deriveAuctionPricing"), &pricing_result)
    };
    let spacing_matches = if full_behavior_corpus {
        exact_behavior_matches(behavior_entry(&input.report, "::deriveAuctionTickSpacing"), &spacing_result)
    } else {
        first_evidence_matches(behavior_entry(&input.report, "::deriveAuctionTickSpacing"), &spacing_result)
    };
    let behavior_matches_report = pricing_matches && spacing_matches;
    let independent_behavior_clean = pricing_result.count == 0 && spacing_result.count == 0;
    let required_verified = input.report.guarantees.iter().all(|g| !g.required || g.status == "verified");
    let recomputed_report_pass = required_verified && independent_behavior_clean && full_behavior_corpus;
    let report_consistent = input.report.passed == recomputed_report_pass
        && input.report.policy_source == "base"
        && !input.report.invalid_contract
        && input.report.replay_base == input.base_commit
        && input.report.replay_head == input.head_commit
        && input.report.replay_path == input.package_path
        && input.report.replay_image == input.proofci_image;

    let output = json!({
        "schema": 1,
        "receipt_verdict": if !independent_behavior_clean { "fail-behavior" } else if full_behavior_corpus { "pass-full-behavior" } else { "pass-prefix-only" },
        "case": input.case,
        "report_sha256": input.report_sha256,
        "action_ref": input.action_ref,
        "base_manifest_sha256": base_digest,
        "candidate_manifest_sha256": candidate_digest,
        "base_divisor": base_divisor.to_string(),
        "candidate_divisor": head_divisor.to_string(),
        "pricing_differences": pricing_result.count,
        "tick_spacing_differences": spacing_result.count,
        "pricing_first_input": format!("{}n", pricing_result.first_input),
        "tick_spacing_first_input": format!("{}n", spacing_result.first_input),
        "pricing_evidence_matches_report": pricing_matches,
        "tick_spacing_evidence_matches_report": spacing_matches,
        "behavior_matches_report": behavior_matches_report,
        "required_guarantees_reported_verified": required_verified,
        "reported_passed": input.report.passed,
        "report_consistent": report_consistent,
        "proofci_verifier_seconds_x10": input.report.verifier_seconds_x10,
        "behavior_cases_per_function": pricing_inputs.len(),
        "full_behavior_corpus": full_behavior_corpus,
        "boundary": "behavior execution, input generation, evidence cross-checks and verdict aggregation inside guest; TypeScript translation, Node semantics fidelity, Lean/kernel/nanoda proof checking, bridge proof, package install and image provenance outside guest"
    });
    let bytes = serde_json::to_string(&output).expect("journal serialization").into_bytes();
    env::write_slice(&bytes);
    env::commit_slice(&bytes);
}
