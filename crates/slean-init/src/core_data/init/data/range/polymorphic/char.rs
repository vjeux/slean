//! Init/Data/Range/Polymorphic/Char.lean (Lean 4, Apache 2.0) (spec 002 FR28): the sizes of
//! character ranges, by `Char.ordinal` (the surrogates skipped).

use crate::core_data::init::data::char::ordinal::{NUM_CODE_POINTS, ordinal};
use lean_obj::{Nat, Obj, Value};

/// A closed range's size (`instHasSize`, `_lam_0`): `hi.ordinal + 1 - lo.ordinal`.
#[lean_obj::lean_export("Char.instHasSize._lam_0", boxed)]
pub fn char_has_size_lam(lo: u32, hi: u32) -> Obj {
    Nat::small((ordinal(hi) as usize + 1).saturating_sub(ordinal(lo) as usize)).into_obj()
}

/// A half-open range's size (`instHasSize_1`, `_lam_0`): `hi.ordinal + 1 - lo.ordinal - 1`.
#[lean_obj::lean_export("Char.instHasSize_1._lam_0", boxed)]
pub fn char_has_size_1_lam(lo: u32, hi: u32) -> Obj {
    let s = (ordinal(hi) as usize + 1).saturating_sub(ordinal(lo) as usize);
    Nat::small(s.saturating_sub(1)).into_obj()
}

/// An unbounded range's size from `hi` (`instHasSize_2`, `_lam_0`): `numCodePoints - hi.ordinal`.
#[lean_obj::lean_export("Char.instHasSize_2._lam_0", boxed)]
pub fn char_has_size_2_lam(hi: u32) -> Obj {
    Nat::small((NUM_CODE_POINTS as usize).saturating_sub(ordinal(hi) as usize)).into_obj()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        pap fn p_l_char_insthassize_1_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Char_instHasSize__1___lam__0___boxed" / 2;
        pap fn p_l_char_insthassize_2_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Char_instHasSize__2___lam__0___boxed" / 1;
        pap fn p_l_char_insthassize_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Char_instHasSize___lam__0___boxed" / 2;
        pap fn p_l_char_succ_x3f_boxed_0() -> lean_obj::closure::Closure = "l_Char_succ_x3f___boxed" / 1;
        pap fn p_l_char_succmany_x3f_boxed_0() -> lean_obj::closure::Closure = "l_Char_succMany_x3f___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.instHasSize", module = "Init.Data.Range.Polymorphic.Char")] pub c_l_char_insthassize "Char.instHasSize" = { obj(p_l_char_insthassize_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.instHasSize_1", module = "Init.Data.Range.Polymorphic.Char")] pub c_l_char_insthassize_1 "Char.instHasSize_1" = { obj(p_l_char_insthassize_1_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.instHasSize_2", module = "Init.Data.Range.Polymorphic.Char")] pub c_l_char_insthassize_2 "Char.instHasSize_2" = { obj(p_l_char_insthassize_2_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.instLeast?", module = "Init.Data.Range.Polymorphic.Char")] pub c_l_char_instleast_x3f "Char.instLeast?" = { let v154_x_1 = c_l_char_instleast_x3f_closed_0_boxed_const_1(); ctor(1, [v154_x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.instLeast?._closed_0._boxed_const_1", module = "Init.Data.Range.Polymorphic.Char")] pub c_l_char_instleast_x3f_closed_0_boxed_const_1 "Char.instLeast?._closed_0._boxed_const_1" = { let x_1 = 0u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Char.instUpwardEnumerable", module = "Init.Data.Range.Polymorphic.Char")] pub c_l_char_instupwardenumerable "Char.instUpwardEnumerable" = {
        let v157_x_1 = obj(p_l_char_succmany_x3f_boxed_0());
        let v157_x_2 = obj(p_l_char_succ_x3f_boxed_0());
        ctor(0, [v157_x_2.clone(), v157_x_1.clone()], 0).finish()
    } }
}
