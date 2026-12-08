//! Port of the cached-data function of Lean v4.36.0's `src/kernel/level.cpp` (Copyright
//! Microsoft Corporation, Apache 2.0): `Level.mkData` packs a level's hash, depth and
//! has-mvar/param flags into the `Level.Data` word stored in every `Level` object.

use super::crosscheck;
use crate::abi::{internal_panic, lean_is_scalar, lean_object, lean_unbox};
use std::ffi::CStr;

/// `lean_level_mk_data` without its panics: `Err` carries the panic message.
pub fn mk_data(
    h: u64,
    depth: *mut lean_object,
    has_mvar: u8,
    has_param: u8,
) -> Result<u64, &'static CStr> {
    if !lean_is_scalar(depth) {
        return Err(c"universe level depth is too big");
    }
    let d = lean_unbox(depth);
    if d > 16777215 {
        return Err(c"universe level depth is too big");
    }
    let h1 = h as u32;
    Ok((h1 as u64)
        .wrapping_add((has_mvar as u64) << 32)
        .wrapping_add((has_param as u64) << 33)
        .wrapping_add((d as u64) << 40))
}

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packs_fields() {
        let d = mk_data(
            0xffff_ffff_0000_0042,
            ((7usize << 1) | 1) as *mut lean_object,
            1,
            1,
        )
        .unwrap();
        assert_eq!(d as u32, 0x42);
        assert_eq!((d >> 32) & 3, 3);
        assert_eq!(d >> 40, 7);
        assert!(mk_data(0, ((16777216usize << 1) | 1) as *mut lean_object, 0, 0).is_err());
    }
}

/// C++ `level == level` (`src/kernel/level.cpp`): structural equality, with hash, depth and
/// pointer shortcuts.
pub fn level_eq(l1: &super::obj::Level, l2: &super::obj::Level) -> bool {
    use super::obj::{LevelKind, name_eq};
    if l1.kind() != l2.kind() {
        return false;
    }
    if l1.hash() != l2.hash() {
        return false;
    }
    if l1.ptr_eq(l2) {
        return true;
    }
    match l1.kind() {
        LevelKind::Zero => true,
        LevelKind::Param | LevelKind::MVar => name_eq(l1.id(), l2.id()),
        LevelKind::Max | LevelKind::IMax => {
            l1.depth() == l2.depth() && level_eq(l1.lhs(), l2.lhs()) && level_eq(l1.rhs(), l2.rhs())
        }
        LevelKind::Succ => l1.depth() == l2.depth() && level_eq(l1.succ_of(), l2.succ_of()),
    }
}

/// `Level.beq` (`lean_level_eq`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_level_eq(l1: *mut lean_object, l2: *mut lean_object) -> u8 {
    type F = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> u8;
    crosscheck::scalar_call(
        "lean_level_eq",
        // SAFETY: borrowed `Level`s.
        || unsafe {
            level_eq(
                super::obj::Level::borrow(&l1),
                super::obj::Level::borrow(&l2),
            ) as u8
        },
        // SAFETY: `F` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F>("lean_level_eq").map(|f| f(l1, l2)) },
    )
}
