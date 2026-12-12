/// Admits fees up to and including the cap.
pub fn fee_within_cap(fee: u64, cap: u64) -> bool {
    fee <= cap
}
