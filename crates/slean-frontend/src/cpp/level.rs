//! C exports of the functions of Lean v4.36.0's `src/kernel/level.cpp` ported in
//! [`slean_leanobj::level`], cross-checked against the C++ originals under `SLEAN_CROSSCHECK`.

use lean_obj::{Nat, Value};
use slean_leanobj::abi::internal_panic;
use slean_leanobj::crosscheck;
use slean_leanobj::obj::Level;

lean_obj::export! {
    native fn lean_level_mk_data(h: u64, depth: &Nat, has_mvar: u8, has_param: u8) -> u64 = crate::cpp::level::mk_data;
    native fn lean_level_eq(l1: &Level, l2: &Level) -> bool = crate::cpp::level::eq;
}

/// `Level.mkData` (`lean_level_mk_data`), panicking as Lean's on a depth past 2^24 - 1.
pub fn mk_data(h: u64, depth: &Nat, has_mvar: u8, has_param: u8) -> u64 {
    let r = slean_leanobj::level::mk_data(h, depth.as_obj(), has_mvar, has_param)
        .unwrap_or_else(|msg| internal_panic(msg));
    crosscheck::check_level_mk_data(h, depth.as_obj(), has_mvar, has_param, r);
    r
}

/// `Level` equality (`lean_level_eq`).
pub fn eq(l1: &Level, l2: &Level) -> bool {
    crosscheck::borrowed_bool_call("lean_level_eq", l1.obj(), l2.obj(), || {
        slean_leanobj::level::level_eq(l1, l2)
    })
}
