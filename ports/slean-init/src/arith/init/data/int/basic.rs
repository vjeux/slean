//! `Init.Data.Int.Basic` (src/Init/Data/Int/Basic.lean, Lean v4.36.0): the numerals of the
//! integers and their natural powers.

use crate::arith::num::int_pow;
use lean_obj::{Int, Nat, Value};
use lean_types::init::prelude::OfNat;

/// `instOfNat : OfNat Int n`: `⟨Int.ofNat n⟩`, a one-field structure, so the integer itself.
#[lean_obj::lean_export("instOfNat")]
pub fn inst_of_nat(n: Nat) -> OfNat<Int> {
    OfNat::from_obj(Int::of_nat(&n).into_obj())
}

/// `Int.sign i`: -1, 0 or 1.
#[lean_obj::lean_export("Int.sign", boxed)]
pub fn sign(i: &Int) -> Int {
    slean_rt::bits::int_sign(i)
}

/// `Int.pow m n`: `ofNat (m ^ n)` for `m ≥ 0`; for `m < 0`, `|m| ^ n`, negated when `n` is odd.
#[lean_obj::lean_export("Int.pow", boxed)]
pub fn pow(m: &Int, n: &Nat) -> Int {
    int_pow(m, n)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::{int, nat};

    /// spec 002 FR29: integer powers are exact, with the sign of an odd power of a negative base.
    #[test]
    fn integer_powers_are_exact() {
        for m in -7i64..=7 {
            for n in 0u32..=9 {
                assert_eq!(
                    pow(&int(m), &nat(u64::from(n))).to_i64(),
                    Some(m.pow(n)),
                    "{m}^{n}"
                );
            }
        }
        let big = pow(&int(-2), &nat(101));
        assert_eq!(big, Int::of_nat(&nat(1).shiftl(&nat(101))).neg());
        assert_eq!(
            Int::from_obj(inst_of_nat(nat(5)).into_obj()).to_i64(),
            Some(5)
        );
    }
}

// ---- Instance lambdas (Init/Data/Int/Basic.lean), ported for a pure-Rust link (spec 002 FR28;
// frontend, at the coordinator's request). ----

/// `Int.instMax`'s `max` (`_lam_0`): `if x ≤ y then y else x`.
#[lean_obj::lean_export("Int.instMax._lam_0", boxed)]
pub fn int_inst_max_lam(x: &lean_obj::Obj, y: &lean_obj::Obj) -> lean_obj::Obj {
    if Int::cast_ref(x) <= Int::cast_ref(y) {
        y.clone()
    } else {
        x.clone()
    }
}

/// `Int.instMin`'s `min` (`_lam_0`): `if x ≤ y then x else y`.
#[lean_obj::lean_export("Int.instMin._lam_0", boxed)]
pub fn int_inst_min_lam(x: &lean_obj::Obj, y: &lean_obj::Obj) -> lean_obj::Obj {
    if Int::cast_ref(x) <= Int::cast_ref(y) {
        x.clone()
    } else {
        y.clone()
    }
}

/// `instIntCastInt`'s `intCast n` (`_lam_0`): `n`.
#[lean_obj::lean_export("instIntCastInt._lam_0", boxed)]
pub fn inst_int_cast_int_lam(n: &lean_obj::Obj) -> lean_obj::Obj {
    n.clone()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, nat, obj};
    lean_obj::import! {
        fn f_lean_nat_to_int(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_nat_to_int";
        pap fn p_l_instintcastint_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instIntCastInt___lam__0___boxed" / 1;
        pap fn p_l_int_add_boxed_0() -> lean_obj::closure::Closure = "l_Int_add___boxed" / 2;
        pap fn p_l_int_instmax_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Int_instMax___lam__0___boxed" / 2;
        pap fn p_l_int_instmin_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Int_instMin___lam__0___boxed" / 2;
        pap fn p_l_int_mul_boxed_0() -> lean_obj::closure::Closure = "l_Int_mul___boxed" / 2;
        pap fn p_l_int_neg_boxed_0() -> lean_obj::closure::Closure = "l_Int_neg___boxed" / 1;
        pap fn p_l_int_ofnat_boxed_0() -> lean_obj::closure::Closure = "l_Int_ofNat___boxed" / 1;
        pap fn p_l_int_pow_boxed_0() -> lean_obj::closure::Closure = "l_Int_pow___boxed" / 2;
        pap fn p_l_int_sub_boxed_0() -> lean_obj::closure::Closure = "l_Int_sub___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instIntCastInt", module = "Init.Data.Int.Basic")] pub c_l_instintcastint "instIntCastInt" = { obj(p_l_instintcastint_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instNatCastInt", module = "Init.Data.Int.Basic")] pub c_l_instnatcastint "instNatCastInt" = { obj(p_l_int_ofnat_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instAdd", module = "Init.Data.Int.Basic")] pub c_l_int_instadd "Int.instAdd" = { obj(p_l_int_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instDvd", module = "Init.Data.Int.Basic")] pub c_l_int_instdvd "Int.instDvd" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instInhabited", module = "Init.Data.Int.Basic")] pub c_l_int_instinhabited "Int.instInhabited" = { let v629_x_1 = nat(0); f_lean_nat_to_int(v629_x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instLEInt", module = "Init.Data.Int.Basic")] pub c_l_int_instleint "Int.instLEInt" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instLTInt", module = "Init.Data.Int.Basic")] pub c_l_int_instltint "Int.instLTInt" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instMax", module = "Init.Data.Int.Basic")] pub c_l_int_instmax "Int.instMax" = { obj(p_l_int_instmax_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instMin", module = "Init.Data.Int.Basic")] pub c_l_int_instmin "Int.instMin" = { obj(p_l_int_instmin_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instMul", module = "Init.Data.Int.Basic")] pub c_l_int_instmul "Int.instMul" = { obj(p_l_int_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instNatPow", module = "Init.Data.Int.Basic")] pub c_l_int_instnatpow "Int.instNatPow" = { obj(p_l_int_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instNegInt", module = "Init.Data.Int.Basic")] pub c_l_int_instnegint "Int.instNegInt" = { obj(p_l_int_neg_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Int.instSub", module = "Init.Data.Int.Basic")] pub c_l_int_instsub "Int.instSub" = { obj(p_l_int_sub_boxed_0()) } }
}
