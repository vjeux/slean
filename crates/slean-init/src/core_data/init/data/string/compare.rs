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

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        pap fn p_l_instbeqofdecidableeq_redarg_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instBEqOfDecidableEq___redArg___lam__0___boxed" / 3;
        pap fn p_l_instdecidableeqstring_boxed_0() -> lean_obj::closure::Closure = "l_instDecidableEqString___boxed" / 2;
        pap fn p_l_string_compare_boxed_0() -> lean_obj::closure::Closure = "l_String_compare___boxed" / 2;
        pap fn p_l_string_decidablelt_boxed_0() -> lean_obj::closure::Closure = "l_String_decidableLT___boxed" / 2;
        pap fn p_l_string_decle_boxed_0() -> lean_obj::closure::Closure = "l_String_decLE___boxed" / 2;
        pap fn p_l_string_instlinearorderpackage_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_instLinearOrderPackage___lam__0___boxed" / 2;
        pap fn p_l_string_instlinearorderpackage_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_String_instLinearOrderPackage___lam__1___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instLE", module = "Init.Data.String.Compare")] pub c_l_string_instle "String.instLE" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instLinearOrderPackage", module = "Init.Data.String.Compare")] pub c_l_string_instlinearorderpackage "String.instLinearOrderPackage" = {
        let v8013_x_1 = obj(p_l_string_instlinearorderpackage_lam_1_boxed_0());
        let v8013_x_2 = obj(p_l_string_instlinearorderpackage_lam_0_boxed_0());
        let v8012_x_1 = c_l_string_instord_closed_0();
        let v8011_x_1 = obj(p_l_string_decidablelt_boxed_0());
        let v8011_x_2 = obj(p_l_string_decle_boxed_0());
        let v8009_x_1 = obj(p_l_instdecidableeqstring_boxed_0());
        let v8011_x_3 = obj(p_l_instbeqofdecidableeq_redarg_lam_0_boxed_1(v8009_x_1.clone()));
        let v8011_x_4 = boxed(0);
        let v8011_x_5 = boxed(0);
        let v8012_x_2 = ctor(0, [v8011_x_5.clone(), v8011_x_4.clone(), v8011_x_3.clone(), v8011_x_2.clone(), v8011_x_1.clone()], 0).finish();
        let v8013_x_3 = ctor(0, [v8012_x_2.clone(), v8012_x_1.clone()], 0).finish();
        ctor(0, [v8013_x_3.clone(), v8013_x_2.clone(), v8013_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instLT", module = "Init.Data.String.Compare")] pub c_l_string_instlt "String.instLT" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.instOrd", module = "Init.Data.String.Compare")] pub c_l_string_instord "String.instOrd" = { c_l_string_instord_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_string_instord_closed_0 "String.instOrd._closed_0" = { obj(p_l_string_compare_boxed_0()) } }
}
