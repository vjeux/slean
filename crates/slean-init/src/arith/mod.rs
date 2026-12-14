//! `Init.Data.{Nat,Int,Fin,UInt,SInt,BitVec,Rat,Float}.*` (perf-kernel lane; spec 002 FR29). One
//! file per Lean module at its lean-calls path (`init/data/bit_vec/basic.rs`), its declarations in
//! `ports.txt`'s `arith` section.

pub mod init;
pub(crate) mod num;

// The unit tests link the runtime's C ABI without Lean's Init: its stand-ins (spec 010 FR20).
#[cfg(test)]
use slean_test_stubs as _;
// The big-number arithmetic lean-obj's numbers call (slean-rt-std's C entries).
#[cfg(test)]
use slean_rt as _;
