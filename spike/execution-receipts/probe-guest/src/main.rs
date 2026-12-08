#![no_main]
#![no_std]
extern crate alloc;
use risc0_zkvm::guest::env;
risc0_zkvm::guest::entry!(main);
fn main() {
    let mut len: u32 = 0;
    env::read_slice(core::slice::from_mut(&mut len));
    let mut frame = alloc::vec![0u8; len as usize];
    env::read_slice(&mut frame);
    env::commit_slice(&frame);
}
