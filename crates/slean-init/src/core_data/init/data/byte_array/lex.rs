//! Init/Data/ByteArray/Lex.lean (Lean 4, Apache 2.0) (spec 002 FR28): `ByteArray`'s
//! lexicographic order (its bytes compared as `Array UInt8`'s) and the `LinearOrderPackage`
//! lambdas built over it.

use lean_obj::{LByteArray, Obj, Value};
use lean_types::ByteArray;

fn bytes(b: &Obj) -> &[u8] {
    LByteArray::cast_ref(b).as_slice()
}

/// `ByteArray.instDecidableLT a b` (`ByteArray.decidableLT`, `lean_byte_array_dec_lt`):
/// `a.data < b.data`.
#[lean_obj::lean_export("ByteArray.instDecidableLT", boxed)]
pub fn byte_array_inst_decidable_lt(a: &ByteArray, b: &ByteArray) -> bool {
    bytes(a.as_obj()) < bytes(b.as_obj())
}

/// `ByteArray.instDecidableLE a b`: `¬ b < a`.
#[lean_obj::lean_export("ByteArray.instDecidableLE", boxed)]
pub fn byte_array_inst_decidable_le(a: &ByteArray, b: &ByteArray) -> bool {
    !(bytes(b.as_obj()) < bytes(a.as_obj()))
}

/// `instLinearOrderPackage`'s `min a b` (`_lam_0`): `if a ≤ b then a else b`.
#[lean_obj::lean_export("ByteArray.instLinearOrderPackage._lam_0", boxed)]
pub fn byte_array_linear_order_min_lam(a: &Obj, b: &Obj) -> Obj {
    if !(bytes(b) < bytes(a)) {
        a.clone()
    } else {
        b.clone()
    }
}

/// `instLinearOrderPackage`'s `max a b` (`_lam_1`): `if b ≤ a then a else b`.
#[lean_obj::lean_export("ByteArray.instLinearOrderPackage._lam_1", boxed)]
pub fn byte_array_linear_order_max_lam(a: &Obj, b: &Obj) -> Obj {
    if !(bytes(a) < bytes(b)) {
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
        pap fn p_l_bytearray_beq_boxed_0() -> lean_obj::closure::Closure = "l_ByteArray_beq___boxed" / 2;
        pap fn p_l_bytearray_compare_boxed_0() -> lean_obj::closure::Closure = "l_ByteArray_compare___boxed" / 2;
        pap fn p_l_bytearray_instdecidablele_boxed_0() -> lean_obj::closure::Closure = "l_ByteArray_instDecidableLE___boxed" / 2;
        pap fn p_l_bytearray_instdecidablelt_boxed_0() -> lean_obj::closure::Closure = "l_ByteArray_instDecidableLT___boxed" / 2;
        pap fn p_l_bytearray_instlinearorderpackage_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_ByteArray_instLinearOrderPackage___lam__0___boxed" / 2;
        pap fn p_l_bytearray_instlinearorderpackage_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_ByteArray_instLinearOrderPackage___lam__1___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instLE", module = "Init.Data.ByteArray.Lex")] pub c_l_bytearray_instle "ByteArray.instLE" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instLinearOrderPackage", module = "Init.Data.ByteArray.Lex")] pub c_l_bytearray_instlinearorderpackage "ByteArray.instLinearOrderPackage" = {
        let v132_x_1 = obj(p_l_bytearray_instlinearorderpackage_lam_1_boxed_0());
        let v132_x_2 = obj(p_l_bytearray_instlinearorderpackage_lam_0_boxed_0());
        let v131_x_1 = c_l_bytearray_instord_closed_0();
        let v130_x_1 = obj(p_l_bytearray_instdecidablelt_boxed_0());
        let v130_x_2 = obj(p_l_bytearray_instdecidablele_boxed_0());
        let v130_x_3 = obj(p_l_bytearray_beq_boxed_0());
        let v130_x_4 = boxed(0);
        let v130_x_5 = boxed(0);
        let v131_x_2 = ctor(0, [v130_x_5.clone(), v130_x_4.clone(), v130_x_3.clone(), v130_x_2.clone(), v130_x_1.clone()], 0).finish();
        let v132_x_3 = ctor(0, [v131_x_2.clone(), v131_x_1.clone()], 0).finish();
        ctor(0, [v132_x_3.clone(), v132_x_2.clone(), v132_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instLT", module = "Init.Data.ByteArray.Lex")] pub c_l_bytearray_instlt "ByteArray.instLT" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("ByteArray.instOrd", module = "Init.Data.ByteArray.Lex")] pub c_l_bytearray_instord "ByteArray.instOrd" = { c_l_bytearray_instord_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_bytearray_instord_closed_0 "ByteArray.instOrd._closed_0" = { obj(p_l_bytearray_compare_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.ByteArray.Lex.0.ByteArray.instTransNotLt", module = "Init.Data.ByteArray.Lex")] pub c_l_private_init_data_bytearray_lex_0_bytearray_insttransnotlt "_private.Init.Data.ByteArray.Lex.0.ByteArray.instTransNotLt" = { boxed(0) } }
}
