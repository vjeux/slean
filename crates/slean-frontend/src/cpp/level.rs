//! C exports of the functions of Lean v4.36.0's `src/kernel/level.cpp` ported in
//! [`slean_leanobj::level`].

use lean_obj::{Nat, Value};
use slean_leanobj::abi::internal_panic;
use slean_leanobj::obj::Level;

lean_obj::export! {
    native fn lean_level_mk_data(h: u64, depth: &Nat, has_mvar: u8, has_param: u8) -> u64 = crate::cpp::level::mk_data;
    native fn lean_level_eq(l1: &Level, l2: &Level) -> bool = slean_leanobj::level::level_eq;
}

/// `Level.mkData` (`lean_level_mk_data`), panicking as Lean's on a depth past 2^24 - 1.
pub fn mk_data(h: u64, depth: &Nat, has_mvar: u8, has_param: u8) -> u64 {
    slean_leanobj::level::mk_data(h, depth.as_obj(), has_mvar, has_param)
        .unwrap_or_else(|msg| internal_panic(msg))
}
