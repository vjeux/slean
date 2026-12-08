//! `Name` comparisons (Lean/Data/Name.lean).

use crate::Obj;
use slean_rt::lean::*;
use std::cmp::Ordering;

/// `Name.hash`: stored after the two fields of `str`/`num`; 1723 for `anonymous`.
pub unsafe fn hash(n: Obj) -> u64 {
    unsafe {
        if lean_is_scalar(n) {
            1723
        } else {
            *(lean_ctor_scalar_cptr(n) as *const u64)
        }
    }
}

/// `Name.quickCmpAux`: anonymous < num < str; components compared from the last one.
pub unsafe fn quick_cmp_aux(mut a: Obj, mut b: Obj) -> Ordering {
    unsafe {
        loop {
            match (lean_is_scalar(a), lean_is_scalar(b)) {
                (true, true) => return Ordering::Equal,
                (true, false) => return Ordering::Less,
                (false, true) => return Ordering::Greater,
                _ => {}
            }
            // `str` is constructor 1, `num` constructor 2.
            let (ta, tb) = (lean_ptr_tag(a), lean_ptr_tag(b));
            let ord = match (ta, tb) {
                (2, 2) => lean_nat_cmp(lean_ctor_get(a, 1), lean_ctor_get(b, 1)),
                (2, _) => return Ordering::Less,
                (_, 2) => return Ordering::Greater,
                _ => string_cmp(lean_ctor_get(a, 1), lean_ctor_get(b, 1)),
            };
            if ord != Ordering::Equal {
                return ord;
            }
            a = lean_ctor_get(a, 0);
            b = lean_ctor_get(b, 0);
        }
    }
}

/// `Name.quickCmp`: by hash, then structurally.
pub unsafe fn quick_cmp(a: Obj, b: Obj) -> Ordering {
    unsafe {
        match hash(a).cmp(&hash(b)) {
            Ordering::Equal => quick_cmp_aux(a, b),
            o => o,
        }
    }
}

/// `compare` on `String`: byte-wise (UTF-8 order is code point order).
unsafe fn string_cmp(a: Obj, b: Obj) -> Ordering {
    unsafe {
        let sa = std::slice::from_raw_parts(lean_string_cstr(a), lean_string_size(a) - 1);
        let sb = std::slice::from_raw_parts(lean_string_cstr(b), lean_string_size(b) - 1);
        sa.cmp(sb)
    }
}

/// `compare` on `Nat`.
unsafe fn lean_nat_cmp(a: Obj, b: Obj) -> Ordering {
    unsafe {
        if lean_nat_lt(a, b) {
            Ordering::Less
        } else if lean_nat_eq(a, b) {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }
}
