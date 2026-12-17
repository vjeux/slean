//! Init/GrindInstances/Ring/Int.lean (Lean 4, Apache 2.0) (spec 002 FR28): the compiled lambda
//! `Lean.Grind.instCommRingInt` closes over.

use lean_obj::{Int, Nat, Obj, Value};

/// `instCommRingInt`'s `nsmul n i` (`_lam_0`): `(n : Int) * i`.
#[lean_obj::lean_export("Lean.Grind.instCommRingInt._lam_0", boxed)]
pub fn inst_comm_ring_int_lam(n: Obj, i: &Obj) -> Obj {
    let n = Int::of_nat(&Nat::from_obj(n));
    n.mul(Int::cast_ref(i)).into_obj()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_insthadd_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instHAdd___redArg___lam__0" / 3;
        pap fn p_l_instintcastint_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instIntCastInt___lam__0___boxed" / 1;
        pap fn p_l_instofnat_0() -> lean_obj::closure::Closure = "l_instOfNat" / 1;
        pap fn p_l_instpownat_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instPowNat___redArg___lam__0" / 3;
        pap fn p_l_instsmulofmul_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instSMulOfMul___redArg___lam__0" / 3;
        pap fn p_l_int_add_boxed_0() -> lean_obj::closure::Closure = "l_Int_add___boxed" / 2;
        pap fn p_l_int_mul_boxed_0() -> lean_obj::closure::Closure = "l_Int_mul___boxed" / 2;
        pap fn p_l_int_neg_boxed_0() -> lean_obj::closure::Closure = "l_Int_neg___boxed" / 1;
        pap fn p_l_int_ofnat_boxed_0() -> lean_obj::closure::Closure = "l_Int_ofNat___boxed" / 1;
        pap fn p_l_int_pow_boxed_0() -> lean_obj::closure::Closure = "l_Int_pow___boxed" / 2;
        pap fn p_l_int_sub_boxed_0() -> lean_obj::closure::Closure = "l_Int_sub___boxed" / 2;
        pap fn p_l_lean_grind_instcommringint_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Grind_instCommRingInt___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.instCommRingInt", module = "Init.GrindInstances.Ring.Int")] pub c_l_lean_grind_instcommringint "Lean.Grind.instCommRingInt" = {
        let v1116_x_1 = c_l_lean_grind_instcommringint_closed_2();
        let v1109_x_1 = obj(p_l_instsmulofmul_redarg_lam_0_1(v1116_x_1.clone()));
        let v1109_x_2 = obj(p_l_instintcastint_lam_0_boxed_0());
        let v1109_x_3 = obj(p_l_int_sub_boxed_0());
        let v1109_x_4 = obj(p_l_int_neg_boxed_0());
        let v1111_x_1 = obj(p_l_int_pow_boxed_0());
        let v1112_x_1 = obj(p_l_instpownat_redarg_lam_0_1(v1111_x_1.clone()));
        let v1108_x_1 = obj(p_l_insthadd_redarg_lam_0_1(v1112_x_1.clone()));
        let v1108_x_2 = obj(p_l_lean_grind_instcommringint_lam_0_boxed_0());
        let v1108_x_3 = obj(p_l_instofnat_0());
        let v1108_x_4 = obj(p_l_int_ofnat_boxed_0());
        let v1108_x_5 = c_l_lean_grind_instcommringint_closed_2();
        let v1108_x_6 = obj(p_l_int_add_boxed_0());
        let v1109_x_5 = ctor(0, [v1108_x_6.clone(), v1108_x_5.clone(), v1108_x_4.clone(), v1108_x_3.clone(), v1108_x_2.clone(), v1108_x_1.clone()], 0).finish();
        ctor(0, [v1109_x_5.clone(), v1109_x_4.clone(), v1109_x_3.clone(), v1109_x_2.clone(), v1109_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_instcommringint_closed_2 "Lean.Grind.instCommRingInt._closed_2" = { obj(p_l_int_mul_boxed_0()) } }
}
