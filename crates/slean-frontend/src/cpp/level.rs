//! C exports of the functions of Lean v4.36.0's `src/kernel/level.cpp` ported in [`slean_leanobj::level`],
//! cross-checked against the C++ originals under `SLEAN_CROSSCHECK`.

use slean_leanobj::abi::internal_panic;
use slean_leanobj::crosscheck;
use slean_leanobj::level::*;
use slean_leanobj::obj::*;
use slean_rt::lean::*;

/// `Level.mkData` (`lean_level_mk_data`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_level_mk_data(
    h: u64,
    depth: *mut lean_object,
    has_mvar: u8,
    has_param: u8,
) -> u64 {
    let r = mk_data(h, depth, has_mvar, has_param).unwrap_or_else(|msg| internal_panic(msg));
    if crosscheck::enabled() {
        type F = unsafe extern "C" fn(u64, *mut lean_object, u8, u8) -> u64;
        // SAFETY: `F` is the C++ signature.
        if let Some(f) = unsafe { crosscheck::original::<F>("lean_level_mk_data") } {
            // SAFETY: the same arguments; `depth` is borrowed by both calls.
            let c = unsafe { f(h, depth, has_mvar, has_param) };
            crosscheck::check(
                "lean_level_mk_data",
                format_args!("{h:#x}, {depth:p}, {has_mvar}, {has_param}"),
                r,
                c,
            );
        }
    }
    r
}

/// `Level.beq` (`lean_level_eq`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_level_eq(l1: *mut lean_object, l2: *mut lean_object) -> u8 {
    type F = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> u8;
    crosscheck::scalar_call(
        "lean_level_eq",
        // SAFETY: borrowed `Level`s.
        || unsafe { level_eq(Level::borrow(&l1), Level::borrow(&l2)) as u8 },
        // SAFETY: `F` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F>("lean_level_eq").map(|f| f(l1, l2)) },
    )
}
