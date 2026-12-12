//! Port of parts of Lean v4.36.0's `src/kernel/level.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): `Level.mkData` (the hash, depth and has-mvar/param flags stored in every
//! `Level` object), level equality, and the simplifying constructors `mk_max`/`mk_imax`.

use crate::abi::{lean_is_scalar, lean_object, lean_unbox};
use crate::obj::{Level, LevelKind, ObjRef};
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

unsafe extern "C-unwind" {
    // `src/Lean/Level.lean` exports; arguments owned.
    fn lean_level_mk_succ(l: *mut lean_object) -> *mut lean_object;
    fn lean_level_mk_max(l1: *mut lean_object, l2: *mut lean_object) -> *mut lean_object;
    fn lean_level_mk_imax(l1: *mut lean_object, l2: *mut lean_object) -> *mut lean_object;
}

fn level_of(o: *mut lean_object) -> Level {
    // SAFETY: an owned `Level` returned by Lean.
    Level(unsafe { ObjRef::from_owned(o) })
}

/// C++ `mk_succ`.
pub fn mk_succ(l: &Level) -> Level {
    level_of(unsafe { lean_level_mk_succ(l.0.to_obj_arg()) })
}

/// C++ `mk_max_core`: `Level.max` without simplification.
pub fn mk_max_core(l1: &Level, l2: &Level) -> Level {
    level_of(unsafe { lean_level_mk_max(l1.0.to_obj_arg(), l2.0.to_obj_arg()) })
}

/// C++ `mk_imax_core`: `Level.imax` without simplification.
pub fn mk_imax_core(l1: &Level, l2: &Level) -> Level {
    level_of(unsafe { lean_level_mk_imax(l1.0.to_obj_arg(), l2.0.to_obj_arg()) })
}

/// C++ `is_explicit`: `succ^k zero`.
pub fn is_explicit(l: &Level) -> bool {
    match l.kind() {
        LevelKind::Zero => true,
        LevelKind::Param | LevelKind::MVar | LevelKind::Max | LevelKind::IMax => false,
        LevelKind::Succ => is_explicit(l.succ_of()),
    }
}

/// C++ `is_not_zero`.
pub fn is_not_zero(l: &Level) -> bool {
    match l.kind() {
        LevelKind::Zero | LevelKind::Param | LevelKind::MVar => false,
        LevelKind::Succ => true,
        LevelKind::Max => is_not_zero(l.lhs()) || is_not_zero(l.rhs()),
        LevelKind::IMax => is_not_zero(l.rhs()),
    }
}

/// C++ `is_one` (`l == mk_level_one()`): structural, so `succ zero`.
fn is_one(l: &Level) -> bool {
    l.kind() == LevelKind::Succ && l.succ_of().kind() == LevelKind::Zero
}

/// C++ `to_offset`: `succ^k l` as `(l, k)`.
fn to_offset(l: &Level) -> (Level, u32) {
    let mut l = l.clone();
    let mut k = 0;
    while l.kind() == LevelKind::Succ {
        l = l.succ_of().clone();
        k += 1;
    }
    (l, k)
}

/// C++ `mk_max`: `Level.max` with the kernel's simplifications.
pub fn mk_max(l1: &Level, l2: &Level) -> Level {
    if is_explicit(l1) && is_explicit(l2) {
        if l1.depth() >= l2.depth() {
            l1.clone()
        } else {
            l2.clone()
        }
    } else if level_eq(l1, l2) {
        l1.clone()
    } else if l1.kind() == LevelKind::Zero {
        l2.clone()
    } else if l2.kind() == LevelKind::Zero {
        l1.clone()
    } else if l2.kind() == LevelKind::Max && (level_eq(l2.lhs(), l1) || level_eq(l2.rhs(), l1)) {
        l2.clone()
    } else if l1.kind() == LevelKind::Max && (level_eq(l1.lhs(), l2) || level_eq(l1.rhs(), l2)) {
        l1.clone()
    } else {
        let p1 = to_offset(l1);
        let p2 = to_offset(l2);
        if level_eq(&p1.0, &p2.0) {
            if p1.1 > p2.1 { l1.clone() } else { l2.clone() }
        } else {
            mk_max_core(l1, l2)
        }
    }
}

/// C++ `mk_imax`: `Level.imax` with the kernel's simplifications.
pub fn mk_imax(l1: &Level, l2: &Level) -> Level {
    if is_not_zero(l2) {
        mk_max(l1, l2)
    } else if l2.kind() == LevelKind::Zero || l1.kind() == LevelKind::Zero || is_one(l1) {
        // imax u 0 = 0; imax 0 u = imax 1 u = u.
        l2.clone()
    } else if level_eq(l1, l2) {
        l1.clone()
    } else {
        mk_imax_core(l1, l2)
    }
}

/// C++ `update_succ`.
pub fn update_succ(l: &Level, new_arg: &Level) -> Level {
    if l.succ_of().ptr_eq(new_arg) {
        l.clone()
    } else {
        mk_succ(new_arg)
    }
}

/// C++ `update_max`: for `max` and `imax`.
pub fn update_max(l: &Level, new_lhs: &Level, new_rhs: &Level) -> Level {
    if l.lhs().ptr_eq(new_lhs) && l.rhs().ptr_eq(new_rhs) {
        l.clone()
    } else if l.kind() == LevelKind::Max {
        mk_max(new_lhs, new_rhs)
    } else {
        mk_imax(new_lhs, new_rhs)
    }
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
pub fn level_eq(l1: &Level, l2: &Level) -> bool {
    use crate::obj::name_eq;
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
