use hex::FromHex;
use risc0_zkvm::{sha::Digest, InnerReceipt, Receipt, VerifierContext};
use std::env;
use std::fs;
use std::process;
use std::time::Instant;

fn usage() -> ! {
    eprintln!("usage: proofci-receipt-verifier RECEIPT_PATH IMAGE_ID_HEX JOURNAL_OUT");
    process::exit(64)
}

fn fail(message: impl core::fmt::Display) -> ! {
    eprintln!("receipt verification failed: {message}");
    process::exit(1)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 4 {
        usage();
    }

    let receipt_bytes = fs::read(&args[1]).unwrap_or_else(|err| fail(format!("read receipt: {err}")));
    let decode_start = Instant::now();
    let receipt: Receipt = bincode::deserialize(&receipt_bytes)
        .unwrap_or_else(|err| fail(format!("decode typed Receipt with bincode: {err}")));
    let decode_seconds = decode_start.elapsed().as_secs_f64();

    let receipt_kind = match &receipt.inner {
        InnerReceipt::Composite(_) => "composite",
        InnerReceipt::Succinct(_) => "succinct",
        InnerReceipt::Groth16(_) => "groth16",
        InnerReceipt::Fake(_) => fail("dev-mode fake receipts are rejected"),
        _ => fail("unrecognized receipt kind"),
    };

    let image_id = match Digest::from_hex(&args[2]) {
        Ok(digest) => digest,
        Err(err) => fail(format!("decode image ID: {err}")),
    };

    let context = VerifierContext::default().with_dev_mode(false);
    let verify_start = Instant::now();
    if let Err(err) = receipt.verify_with_context(&context, image_id) {
        fail(format!("typed Receipt::verify_with_context rejected the receipt: {err}"));
    }
    let verify_seconds = verify_start.elapsed().as_secs_f64();

    fs::write(&args[3], &receipt.journal.bytes)
        .unwrap_or_else(|err| fail(format!("write authenticated journal bytes: {err}")));

    println!(
        "{{\"receipt_kind\":\"{receipt_kind}\",\"decode_seconds\":{decode_seconds:.6},\"verify_seconds\":{verify_seconds:.6},\"journal_bytes\":{}}}",
        receipt.journal.bytes.len()
    );
}
