//! Init/Data/String/Compare.lean (Lean 4, Apache 2.0): `String.decLE` and the `min`/`max` lambdas
//! of `String.instLinearOrderPackage` (spec 002 FR29).

use lean_obj::{LString, Obj, Value};

/// `String.decLE a b`: `¬ b < a` (strings ordered by characters, which UTF-8's byte order keeps).
#[lean_obj::lean_export("String.decLE", boxed)]
pub fn string_dec_le(a: &LString, b: &LString) -> bool {
    !(b.as_bytes() < a.as_bytes())
}

/// `String.instLinearOrderPackage`'s `min a b` (`_lam_0`): `a` when `a ≤ b`.
#[lean_obj::lean_export("String.instLinearOrderPackage._lam_0", boxed)]
pub fn string_min_lam(a: &Obj, b: &Obj) -> Obj {
    if string_dec_le(LString::cast_ref(a), LString::cast_ref(b)) {
        a.clone()
    } else {
        b.clone()
    }
}

/// Its `max a b` (`_lam_1`): `a` when `b ≤ a`.
#[lean_obj::lean_export("String.instLinearOrderPackage._lam_1", boxed)]
pub fn string_max_lam(a: &Obj, b: &Obj) -> Obj {
    if string_dec_le(LString::cast_ref(b), LString::cast_ref(a)) {
        a.clone()
    } else {
        b.clone()
    }
}
