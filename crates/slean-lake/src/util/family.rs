//! Port of Lake's `Lake.Util.Family` (`src/lake/Lake/Util/Family.lean`): the casts between a
//! type family and its specific types (`@[macro_inline]`, so compiled callers inline them;
//! Rust callers use these).

#![forbid(unsafe_code)]

use lean_obj::Obj;

/// `Lake.toFamily b`: `cast FamilyOut.fam_eq.symm b` (the same object).
pub fn to_family(b: Obj) -> Obj {
    b
}

/// `Lake.ofFamily b`: `cast FamilyOut.fam_eq b` (the same object).
pub fn of_family(b: Obj) -> Obj {
    b
}
