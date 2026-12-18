//! Init/Data/String/OrderInstances.lean (Lean 4, Apache 2.0) (spec 002 FR28): the `min`/`max` of
//! `String.Pos.Raw`'s `LinearOrderPackage` (byte indices compared).

use lean_obj::{Nat, Obj, Value};

/// `min a b` (`_lam_0`): `if a ≤ b then a else b`.
#[lean_obj::lean_export("String.Pos.Raw.instLinearOrderPackage._lam_0", boxed)]
pub fn pos_raw_linear_order_min_lam(a: &Obj, b: &Obj) -> Obj {
    if Nat::cast_ref(a) <= Nat::cast_ref(b) {
        a.clone()
    } else {
        b.clone()
    }
}

/// `max a b` (`_lam_1`): `if b ≤ a then a else b`.
#[lean_obj::lean_export("String.Pos.Raw.instLinearOrderPackage._lam_1", boxed)]
pub fn pos_raw_linear_order_max_lam(a: &Obj, b: &Obj) -> Obj {
    if Nat::cast_ref(b) <= Nat::cast_ref(a) {
        a.clone()
    } else {
        b.clone()
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        pap fn p_l_instbeqofdecidableeq_redarg_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_instBEqOfDecidableEq___redArg___lam__0___boxed" / 3;
        pap fn p_l_instdecidableeqraw_boxed_0() -> lean_obj::closure::Closure = "l_instDecidableEqRaw___boxed" / 2;
        pap fn p_l_std_factoryinstances_instordofdecidablele_redarg_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Std_FactoryInstances_instOrdOfDecidableLE___redArg___lam__0___boxed" / 3;
        pap fn p_l_string_instdecidableleraw_boxed_0() -> lean_obj::closure::Closure = "l_String_instDecidableLeRaw___boxed" / 2;
        pap fn p_l_string_instdecidableltraw_boxed_0() -> lean_obj::closure::Closure = "l_String_instDecidableLtRaw___boxed" / 2;
        pap fn p_l_string_pos_raw_instlinearorderpackage_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_String_Pos_Raw_instLinearOrderPackage___lam__0___boxed" / 2;
        pap fn p_l_string_pos_raw_instlinearorderpackage_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_String_Pos_Raw_instLinearOrderPackage___lam__1___boxed" / 2;
        pap fn p_l_int_ofnat_boxed_0() -> lean_obj::closure::Closure = "l_Int_ofNat___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Internal.tacticOrder", module = "Init.Data.String.OrderInstances")] pub c_l_string_internal_tacticorder "String.Internal.tacticOrder" = {
        let v8019_x_1 = 0u8;
        let v8019_x_2 = s("order");
        let v8020_x_1 = ctor(6, [v8019_x_2.clone()], 1).u8(0, v8019_x_1).finish();
        let v8020_x_2 = nat(1024);
        let v8017_x_1 = s("tacticOrder");
        let v8017_x_2 = s("Internal");
        let v8017_x_3 = s("String");
        let v8020_x_3 = f_l_lean_name_mkstr3(v8017_x_3.clone(), v8017_x_2.clone(), v8017_x_1.clone());
        ctor(3, [v8020_x_3.clone(), v8020_x_2.clone(), v8020_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Pos.Raw.instLinearOrderPackage", module = "Init.Data.String.OrderInstances")] pub c_l_string_pos_raw_instlinearorderpackage "String.Pos.Raw.instLinearOrderPackage" = {
        let v8029_x_1 = obj(p_l_string_pos_raw_instlinearorderpackage_lam_1_boxed_0());
        let v8029_x_2 = obj(p_l_string_pos_raw_instlinearorderpackage_lam_0_boxed_0());
        let v8026_x_1 = c_l_string_pos_raw_instlinearorderpackage_closed_2();
        let v8028_x_1 = obj(p_l_std_factoryinstances_instordofdecidablele_redarg_lam_0_boxed_1(v8026_x_1.clone()));
        let v8027_x_1 = obj(p_l_string_instdecidableltraw_boxed_0());
        let v8027_x_2 = c_l_string_pos_raw_instlinearorderpackage_closed_2();
        let v8024_x_1 = obj(p_l_instdecidableeqraw_boxed_0());
        let v8027_x_3 = obj(p_l_instbeqofdecidableeq_redarg_lam_0_boxed_1(v8024_x_1.clone()));
        let v8027_x_4 = boxed(0);
        let v8027_x_5 = boxed(0);
        let v8028_x_2 = ctor(0, [v8027_x_5.clone(), v8027_x_4.clone(), v8027_x_3.clone(), v8027_x_2.clone(), v8027_x_1.clone()], 0).finish();
        let v8029_x_3 = ctor(0, [v8028_x_2.clone(), v8028_x_1.clone()], 0).finish();
        ctor(0, [v8029_x_3.clone(), v8029_x_2.clone(), v8029_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_string_pos_raw_instlinearorderpackage_closed_2 "String.Pos.Raw.instLinearOrderPackage._closed_2" = { obj(p_l_string_instdecidableleraw_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Pos.Raw.instToIntCiOfNatInt", module = "Init.Data.String.OrderInstances")] pub c_l_string_pos_raw_insttointciofnatint "String.Pos.Raw.instToIntCiOfNatInt" = { obj(p_l_int_ofnat_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("String.Pos.Raw.instTransLe", module = "Init.Data.String.OrderInstances")] pub c_l_string_pos_raw_insttransle "String.Pos.Raw.instTransLe" = { boxed(0) } }
}
