//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.bitwise_div_two_pow._auto_9", module = "Init.Data.Nat.Bitwise.Lemmas")] pub c_l_nat_bitwise_div_two_pow_auto_9 "Nat.bitwise_div_two_pow._auto_9" = { c_l_nat_bitwise_div_two_pow_auto_9_closed_21() } }
    lean_obj::lean_const! { pub(crate) c_l_nat_bitwise_div_two_pow_auto_9_closed_0 "Nat.bitwise_div_two_pow._auto_9._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_nat_bitwise_div_two_pow_auto_9_closed_1 "Nat.bitwise_div_two_pow._auto_9._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_nat_bitwise_div_two_pow_auto_9_closed_2 "Nat.bitwise_div_two_pow._auto_9._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_nat_bitwise_div_two_pow_auto_9_closed_21 "Nat.bitwise_div_two_pow._auto_9._closed_21" = {
        let v5351_x_1 = s("rfl");
        let v5352_x_1 = f_l_lean_mkatom(v5351_x_1.clone());
        let v5352_x_2 = c_l_nat_bitwise_div_two_pow_auto_9_closed_5();
        let v5353_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5352_x_2.clone()).push(v5352_x_1.clone()));
        let v5349_x_1 = s("tacticRfl");
        let v5349_x_2 = c_l_nat_bitwise_div_two_pow_auto_9_closed_2();
        let v5349_x_3 = c_l_nat_bitwise_div_two_pow_auto_9_closed_1();
        let v5349_x_4 = c_l_nat_bitwise_div_two_pow_auto_9_closed_0();
        let v5353_x_2 = f_l_lean_name_mkstr4(v5349_x_4.clone(), v5349_x_3.clone(), v5349_x_2.clone(), v5349_x_1.clone());
        let v5353_x_3 = boxed(2);
        let v5354_x_1 = ctor(1, [v5353_x_3.clone(), v5353_x_2.clone(), v5353_x_1.clone()], 0).finish();
        let v5354_x_2 = c_l_nat_bitwise_div_two_pow_auto_9_closed_5();
        let v5355_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5354_x_2.clone()).push(v5354_x_1.clone()));
        let v5364_x_1 = s("null");
        let v5355_x_2 = f_l_lean_name_mkstr1(v5364_x_1.clone());
        let v5355_x_3 = boxed(2);
        let v5356_x_1 = ctor(1, [v5355_x_3.clone(), v5355_x_2.clone(), v5355_x_1.clone()], 0).finish();
        let v5356_x_2 = c_l_nat_bitwise_div_two_pow_auto_9_closed_5();
        let v5357_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5356_x_2.clone()).push(v5356_x_1.clone()));
        let v5362_x_1 = s("tacticSeq1Indented");
        let v5362_x_2 = c_l_nat_bitwise_div_two_pow_auto_9_closed_2();
        let v5362_x_3 = c_l_nat_bitwise_div_two_pow_auto_9_closed_1();
        let v5362_x_4 = c_l_nat_bitwise_div_two_pow_auto_9_closed_0();
        let v5357_x_2 = f_l_lean_name_mkstr4(v5362_x_4.clone(), v5362_x_3.clone(), v5362_x_2.clone(), v5362_x_1.clone());
        let v5357_x_3 = boxed(2);
        let v5358_x_1 = ctor(1, [v5357_x_3.clone(), v5357_x_2.clone(), v5357_x_1.clone()], 0).finish();
        let v5358_x_2 = c_l_nat_bitwise_div_two_pow_auto_9_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5358_x_2.clone()).push(v5358_x_1.clone()));
        let v5360_x_1 = s("tacticSeq");
        let v5360_x_2 = c_l_nat_bitwise_div_two_pow_auto_9_closed_2();
        let v5360_x_3 = c_l_nat_bitwise_div_two_pow_auto_9_closed_1();
        let v5360_x_4 = c_l_nat_bitwise_div_two_pow_auto_9_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v5360_x_4.clone(), v5360_x_3.clone(), v5360_x_2.clone(), v5360_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_nat_bitwise_div_two_pow_auto_9_closed_5 "Nat.bitwise_div_two_pow._auto_9._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.bitwise_mod_two_pow._auto_9", module = "Init.Data.Nat.Bitwise.Lemmas")] pub c_l_nat_bitwise_mod_two_pow_auto_9 "Nat.bitwise_mod_two_pow._auto_9" = { c_l_nat_bitwise_div_two_pow_auto_9_closed_21() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.bitwise_mul_two_pow._auto_9", module = "Init.Data.Nat.Bitwise.Lemmas")] pub c_l_nat_bitwise_mul_two_pow_auto_9 "Nat.bitwise_mul_two_pow._auto_9" = { c_l_nat_bitwise_div_two_pow_auto_9_closed_21() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.shiftLeft_bitwise_distrib._auto_5", module = "Init.Data.Nat.Bitwise.Lemmas")] pub c_l_nat_shiftleft_bitwise_distrib_auto_5 "Nat.shiftLeft_bitwise_distrib._auto_5" = { c_l_nat_bitwise_div_two_pow_auto_9_closed_21() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.shiftRight_bitwise_distrib._auto_5", module = "Init.Data.Nat.Bitwise.Lemmas")] pub c_l_nat_shiftright_bitwise_distrib_auto_5 "Nat.shiftRight_bitwise_distrib._auto_5" = { c_l_nat_bitwise_div_two_pow_auto_9_closed_21() } }
}
