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
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.CommSemiring.mul_zero._autoParam", module = "Init.Grind.Ring.Basic")] pub c_l_lean_grind_commsemiring_mul_zero_autoparam "Lean.Grind.CommSemiring.mul_zero._autoParam" = {
        let v941_x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_14();
        let v956_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_51();
        let v950_x_1 = boxed(0);
        let v949_x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_0();
        let v950_x_2 = f_l_lean_name_mkstr1(v949_x_1.clone());
        let v938_x_1 = nat(8);
        let v938_x_2 = nat(0);
        let v938_x_3 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_0();
        let v950_x_3 = ctor(0, [v938_x_3.clone(), v938_x_2.clone(), v938_x_1.clone()], 0).finish();
        let v950_x_4 = boxed(2);
        let v951_x_1 = ctor(3, [v950_x_4.clone(), v950_x_3.clone(), v950_x_2.clone(), v950_x_1.clone()], 0).finish();
        let v951_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_21();
        let v952_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v951_x_2.clone()).push(v951_x_1.clone()));
        let v952_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_30();
        let v952_x_3 = boxed(2);
        let v953_x_1 = ctor(1, [v952_x_3.clone(), v952_x_2.clone(), v952_x_1.clone()], 0).finish();
        let v953_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_40();
        let v954_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v953_x_2.clone()).push(v953_x_1.clone()));
        let v954_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let v954_x_3 = boxed(2);
        let v955_x_1 = ctor(1, [v954_x_3.clone(), v954_x_2.clone(), v954_x_1.clone()], 0).finish();
        let v955_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_28();
        let v956_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v955_x_2.clone()).push(v955_x_1.clone()));
        let v939_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v956_x_2.clone()).push(v956_x_1.clone()));
        let v939_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_25();
        let v939_x_3 = boxed(2);
        let v940_x_1 = ctor(1, [v939_x_3.clone(), v939_x_2.clone(), v939_x_1.clone()], 0).finish();
        let v940_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_23();
        let v941_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v940_x_2.clone()).push(v940_x_1.clone()));
        let v942_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v941_x_2.clone()).push(v941_x_1.clone()));
        let v942_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_15();
        let v942_x_3 = boxed(2);
        let v943_x_1 = ctor(1, [v942_x_3.clone(), v942_x_2.clone(), v942_x_1.clone()], 0).finish();
        let v943_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_13();
        let v944_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v943_x_2.clone()).push(v943_x_1.clone()));
        let v944_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let v944_x_3 = boxed(2);
        let v945_x_1 = ctor(1, [v944_x_3.clone(), v944_x_2.clone(), v944_x_1.clone()], 0).finish();
        let v945_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v946_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v945_x_2.clone()).push(v945_x_1.clone()));
        let v946_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_7();
        let v946_x_3 = boxed(2);
        let v947_x_1 = ctor(1, [v946_x_3.clone(), v946_x_2.clone(), v946_x_1.clone()], 0).finish();
        let v947_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v948_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v947_x_2.clone()).push(v947_x_1.clone()));
        let v948_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_4();
        let v948_x_3 = boxed(2);
        ctor(1, [v948_x_3.clone(), v948_x_2.clone(), v948_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_0 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_0" = { s("zero_mul") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.CommSemiring.one_mul._autoParam", module = "Init.Grind.Ring.Basic")] pub c_l_lean_grind_commsemiring_one_mul_autoparam "Lean.Grind.CommSemiring.one_mul._autoParam" = {
        let v991_x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_14();
        let v988_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_51();
        let v980_x_1 = boxed(0);
        let v979_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_41();
        let v980_x_2 = f_l_lean_name_mkstr1(v979_x_1.clone());
        let v978_x_1 = nat(7);
        let v978_x_2 = nat(0);
        let v978_x_3 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_41();
        let v980_x_3 = ctor(0, [v978_x_3.clone(), v978_x_2.clone(), v978_x_1.clone()], 0).finish();
        let v980_x_4 = boxed(2);
        let v981_x_1 = ctor(3, [v980_x_4.clone(), v980_x_3.clone(), v980_x_2.clone(), v980_x_1.clone()], 0).finish();
        let v981_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_21();
        let v982_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v981_x_2.clone()).push(v981_x_1.clone()));
        let v982_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_30();
        let v982_x_3 = boxed(2);
        let v983_x_1 = ctor(1, [v982_x_3.clone(), v982_x_2.clone(), v982_x_1.clone()], 0).finish();
        let v983_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_40();
        let v984_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v983_x_2.clone()).push(v983_x_1.clone()));
        let v984_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let v984_x_3 = boxed(2);
        let v985_x_1 = ctor(1, [v984_x_3.clone(), v984_x_2.clone(), v984_x_1.clone()], 0).finish();
        let v985_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_28();
        let v988_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v985_x_2.clone()).push(v985_x_1.clone()));
        let v989_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v988_x_2.clone()).push(v988_x_1.clone()));
        let v989_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_25();
        let v989_x_3 = boxed(2);
        let v990_x_1 = ctor(1, [v989_x_3.clone(), v989_x_2.clone(), v989_x_1.clone()], 0).finish();
        let v990_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_23();
        let v991_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v990_x_2.clone()).push(v990_x_1.clone()));
        let v992_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v991_x_2.clone()).push(v991_x_1.clone()));
        let v992_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_15();
        let v992_x_3 = boxed(2);
        let v993_x_1 = ctor(1, [v992_x_3.clone(), v992_x_2.clone(), v992_x_1.clone()], 0).finish();
        let v993_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_13();
        let v994_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v993_x_2.clone()).push(v993_x_1.clone()));
        let v994_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let v994_x_3 = boxed(2);
        let v995_x_1 = ctor(1, [v994_x_3.clone(), v994_x_2.clone(), v994_x_1.clone()], 0).finish();
        let v995_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v997_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v995_x_2.clone()).push(v995_x_1.clone()));
        let v997_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_7();
        let v997_x_3 = boxed(2);
        let v998_x_1 = ctor(1, [v997_x_3.clone(), v997_x_2.clone(), v997_x_1.clone()], 0).finish();
        let v998_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v999_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v998_x_2.clone()).push(v998_x_1.clone()));
        let v999_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_4();
        let v999_x_3 = boxed(2);
        ctor(1, [v999_x_3.clone(), v999_x_2.clone(), v999_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_0 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_0" = { s("intro") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_1 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_1" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_0();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_13 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_13" = {
        let x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_19();
        let v1001_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_8();
        let v1001_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let v1001_x_3 = boxed(2);
        let v957_x_1 = ctor(1, [v1001_x_3.clone(), v1001_x_2.clone(), v1001_x_1.clone()], 0).finish();
        let v957_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_3();
        let v958_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v957_x_2.clone()).push(v957_x_1.clone()));
        let v958_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_1();
        let v958_x_3 = boxed(2);
        let v959_x_1 = ctor(1, [v958_x_3.clone(), v958_x_2.clone(), v958_x_1.clone()], 0).finish();
        let v959_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v959_x_2.clone()).push(v959_x_1.clone()));
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_15 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_15" = {
        let x_1 = s("rwSeq");
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_21 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_21" = {
        let x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_14();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_23 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_23" = {
        let v967_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_21();
        let v966_x_1 = s("optConfig");
        let v966_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let v966_x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let v966_x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        let v967_x_2 = f_l_lean_name_mkstr4(v966_x_4.clone(), v966_x_3.clone(), v966_x_2.clone(), v966_x_1.clone());
        let v967_x_3 = boxed(2);
        let x_1 = ctor(1, [v967_x_3.clone(), v967_x_2.clone(), v967_x_1.clone()], 0).finish();
        let v962_x_1 = s("rw");
        let v963_x_1 = f_l_lean_mkatom(v962_x_1.clone());
        let v963_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v963_x_2.clone()).push(v963_x_1.clone()));
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_25 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_25" = {
        let x_1 = s("rwRuleSeq");
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_28 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_28" = {
        let v970_x_1 = s("[");
        let x_1 = f_l_lean_mkatom(v970_x_1.clone());
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_3 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_3" = {
        let v965_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_0();
        let x_1 = f_l_lean_mkatom(v965_x_1.clone());
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_30 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_30" = {
        let x_1 = s("rwRule");
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_31 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_31" = { s("mul_comm") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_34 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_34" = {
        let x_1 = boxed(0);
        let v973_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_31();
        let x_2 = f_l_lean_name_mkstr1(v973_x_1.clone());
        let v972_x_1 = nat(8);
        let v972_x_2 = nat(0);
        let v972_x_3 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_31();
        let x_3 = ctor(0, [v972_x_3.clone(), v972_x_2.clone(), v972_x_1.clone()], 0).finish();
        let x_4 = boxed(2);
        ctor(3, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_39 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_39" = { let x_1 = s(","); f_l_lean_mkatom(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_4 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_4" = { s("a") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_40 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_40" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_39();
        let v974_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_34();
        let v974_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_21();
        let v975_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v974_x_2.clone()).push(v974_x_1.clone()));
        let v975_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_30();
        let v975_x_3 = boxed(2);
        let v976_x_1 = ctor(1, [v975_x_3.clone(), v975_x_2.clone(), v975_x_1.clone()], 0).finish();
        let v976_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v976_x_2.clone()).push(v976_x_1.clone()));
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_41 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_41" = { s("mul_one") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_51 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_51" = { let x_1 = s("]"); f_l_lean_mkatom(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_8 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_8" = {
        let v1000_x_1 = boxed(0);
        let v996_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_4();
        let v1000_x_2 = f_l_lean_name_mkstr1(v996_x_1.clone());
        let v986_x_1 = nat(1);
        let v986_x_2 = nat(0);
        let v986_x_3 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_4();
        let v1000_x_3 = ctor(0, [v986_x_3.clone(), v986_x_2.clone(), v986_x_1.clone()], 0).finish();
        let v1000_x_4 = boxed(2);
        let x_1 = ctor(3, [v1000_x_4.clone(), v1000_x_3.clone(), v1000_x_2.clone(), v1000_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.CommSemiring.right_distrib._autoParam", module = "Init.Grind.Ring.Basic")] pub c_l_lean_grind_commsemiring_right_distrib_autoparam "Lean.Grind.CommSemiring.right_distrib._autoParam" = {
        let v1035_x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_14();
        let v1031_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_51();
        let v1028_x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_32();
        let v1027_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_39();
        let v1026_x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_32();
        let v1015_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_39();
        let v1010_x_1 = boxed(0);
        let v1009_x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_15();
        let v1010_x_2 = f_l_lean_name_mkstr1(v1009_x_1.clone());
        let v1008_x_1 = nat(12);
        let v1008_x_2 = nat(0);
        let v1008_x_3 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_15();
        let v1010_x_3 = ctor(0, [v1008_x_3.clone(), v1008_x_2.clone(), v1008_x_1.clone()], 0).finish();
        let v1010_x_4 = boxed(2);
        let v1011_x_1 = ctor(3, [v1010_x_4.clone(), v1010_x_3.clone(), v1010_x_2.clone(), v1010_x_1.clone()], 0).finish();
        let v1011_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_21();
        let v1013_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1011_x_2.clone()).push(v1011_x_1.clone()));
        let v1013_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_30();
        let v1013_x_3 = boxed(2);
        let v1014_x_1 = ctor(1, [v1013_x_3.clone(), v1013_x_2.clone(), v1013_x_1.clone()], 0).finish();
        let v1014_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_40();
        let v1015_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1014_x_2.clone()).push(v1014_x_1.clone()));
        let v1026_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1015_x_2.clone()).push(v1015_x_1.clone()));
        let v1027_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1026_x_2.clone()).push(v1026_x_1.clone()));
        let v1028_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1027_x_2.clone()).push(v1027_x_1.clone()));
        let v1029_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1028_x_2.clone()).push(v1028_x_1.clone()));
        let v1029_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let v1029_x_3 = boxed(2);
        let v1030_x_1 = ctor(1, [v1029_x_3.clone(), v1029_x_2.clone(), v1029_x_1.clone()], 0).finish();
        let v1030_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_28();
        let v1031_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1030_x_2.clone()).push(v1030_x_1.clone()));
        let v1032_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1031_x_2.clone()).push(v1031_x_1.clone()));
        let v1032_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_25();
        let v1032_x_3 = boxed(2);
        let v1034_x_1 = ctor(1, [v1032_x_3.clone(), v1032_x_2.clone(), v1032_x_1.clone()], 0).finish();
        let v1034_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_23();
        let v1035_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1034_x_2.clone()).push(v1034_x_1.clone()));
        let v1036_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1035_x_2.clone()).push(v1035_x_1.clone()));
        let v1036_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_15();
        let v1036_x_3 = boxed(2);
        let v1037_x_1 = ctor(1, [v1036_x_3.clone(), v1036_x_2.clone(), v1036_x_1.clone()], 0).finish();
        let v1007_x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_19();
        let v1045_x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_8();
        let v1023_x_1 = boxed(0);
        let v1012_x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_0();
        let v1023_x_2 = f_l_lean_name_mkstr1(v1012_x_1.clone());
        let v1002_x_1 = nat(1);
        let v1002_x_2 = nat(0);
        let v1002_x_3 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_0();
        let v1023_x_3 = ctor(0, [v1002_x_3.clone(), v1002_x_2.clone(), v1002_x_1.clone()], 0).finish();
        let v1023_x_4 = boxed(2);
        let v1033_x_1 = ctor(3, [v1023_x_4.clone(), v1023_x_3.clone(), v1023_x_2.clone(), v1023_x_1.clone()], 0).finish();
        let v1033_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_8();
        let v1045_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1033_x_2.clone()).push(v1033_x_1.clone()));
        let v1003_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1045_x_2.clone()).push(v1045_x_1.clone()));
        let v1003_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let v1003_x_3 = boxed(2);
        let v1004_x_1 = ctor(1, [v1003_x_3.clone(), v1003_x_2.clone(), v1003_x_1.clone()], 0).finish();
        let v1004_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_3();
        let v1005_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1004_x_2.clone()).push(v1004_x_1.clone()));
        let v1005_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_1();
        let v1005_x_3 = boxed(2);
        let v1006_x_1 = ctor(1, [v1005_x_3.clone(), v1005_x_2.clone(), v1005_x_1.clone()], 0).finish();
        let v1006_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v1007_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1006_x_2.clone()).push(v1006_x_1.clone()));
        let v1037_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1007_x_2.clone()).push(v1007_x_1.clone()));
        let v1038_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1037_x_2.clone()).push(v1037_x_1.clone()));
        let v1038_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let v1038_x_3 = boxed(2);
        let v1039_x_1 = ctor(1, [v1038_x_3.clone(), v1038_x_2.clone(), v1038_x_1.clone()], 0).finish();
        let v1039_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v1040_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1039_x_2.clone()).push(v1039_x_1.clone()));
        let v1040_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_7();
        let v1040_x_3 = boxed(2);
        let v1041_x_1 = ctor(1, [v1040_x_3.clone(), v1040_x_2.clone(), v1040_x_1.clone()], 0).finish();
        let v1041_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v1042_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1041_x_2.clone()).push(v1041_x_1.clone()));
        let v1042_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_4();
        let v1042_x_3 = boxed(2);
        ctor(1, [v1042_x_3.clone(), v1042_x_2.clone(), v1042_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_0 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_0" = { s("b") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_15 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_15" = { s("left_distrib") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_32 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_32" = {
        let v1020_x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_8();
        let v1020_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v1021_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1020_x_2.clone()).push(v1020_x_1.clone()));
        let v1021_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let v1021_x_3 = boxed(2);
        let v1022_x_1 = ctor(1, [v1021_x_3.clone(), v1021_x_2.clone(), v1021_x_1.clone()], 0).finish();
        let v1019_x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_34();
        let v1019_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v1022_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1019_x_2.clone()).push(v1019_x_1.clone()));
        let v1024_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1022_x_2.clone()).push(v1022_x_1.clone()));
        let v1018_x_1 = s("app");
        let v1018_x_2 = s("Term");
        let v1018_x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let v1018_x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        let v1024_x_2 = f_l_lean_name_mkstr4(v1018_x_4.clone(), v1018_x_3.clone(), v1018_x_2.clone(), v1018_x_1.clone());
        let v1024_x_3 = boxed(2);
        let v1025_x_1 = ctor(1, [v1024_x_3.clone(), v1024_x_2.clone(), v1024_x_1.clone()], 0).finish();
        let v1025_x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_21();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1025_x_2.clone()).push(v1025_x_1.clone()));
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_30();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_5 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_5" = { s("c") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_8 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_8" = {
        let x_1 = boxed(0);
        let v1044_x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_5();
        let x_2 = f_l_lean_name_mkstr1(v1044_x_1.clone());
        let v1043_x_1 = nat(1);
        let v1043_x_2 = nat(0);
        let v1043_x_3 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_5();
        let x_3 = ctor(0, [v1043_x_3.clone(), v1043_x_2.clone(), v1043_x_1.clone()], 0).finish();
        let x_4 = boxed(2);
        ctor(3, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.Ring.intCast_neg._autoParam", module = "Init.Grind.Ring.Basic")] pub c_l_lean_grind_ring_intcast_neg_autoparam "Lean.Grind.Ring.intCast_neg._autoParam" = { c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_32() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.Ring.intCast_ofNat._autoParam", module = "Init.Grind.Ring.Basic")] pub c_l_lean_grind_ring_intcast_ofnat_autoparam "Lean.Grind.Ring.intCast_ofNat._autoParam" = { c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_32() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.Ring.zsmul_natCast_eq_nsmul._autoParam", module = "Init.Grind.Ring.Basic")] pub c_l_lean_grind_ring_zsmul_natcast_eq_nsmul_autoparam "Lean.Grind.Ring.zsmul_natCast_eq_nsmul._autoParam" = { c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_32() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.Semiring.nsmul_eq_natCast_mul._autoParam", module = "Init.Grind.Ring.Basic")] pub c_l_lean_grind_semiring_nsmul_eq_natcast_mul_autoparam "Lean.Grind.Semiring.nsmul_eq_natCast_mul._autoParam" = { c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_32() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.Semiring.ofNat_eq_natCast._autoParam", module = "Init.Grind.Ring.Basic")] pub c_l_lean_grind_semiring_ofnat_eq_natcast_autoparam "Lean.Grind.Semiring.ofNat_eq_natCast._autoParam" = { c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_32() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.Semiring.ofNat_succ._autoParam", module = "Init.Grind.Ring.Basic")] pub c_l_lean_grind_semiring_ofnat_succ_autoparam "Lean.Grind.Semiring.ofNat_succ._autoParam" = { c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_32() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_10 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_10" = { s("intros") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_14 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_14" = {
        let x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_19 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_19" = { let x_1 = s(";"); f_l_lean_mkatom(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_32 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_32" = {
        let v1128_x_1 = s("rfl");
        let v1129_x_1 = f_l_lean_mkatom(v1128_x_1.clone());
        let v1129_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v1130_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1129_x_2.clone()).push(v1129_x_1.clone()));
        let v1126_x_1 = s("tacticRfl");
        let v1126_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let v1126_x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let v1126_x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        let v1130_x_2 = f_l_lean_name_mkstr4(v1126_x_4.clone(), v1126_x_3.clone(), v1126_x_2.clone(), v1126_x_1.clone());
        let v1130_x_3 = boxed(2);
        let v1131_x_1 = ctor(1, [v1130_x_3.clone(), v1130_x_2.clone(), v1130_x_1.clone()], 0).finish();
        let v1124_x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_19();
        let v1120_x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_14();
        let v1118_x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_10();
        let v1119_x_1 = f_l_lean_mkatom(v1118_x_1.clone());
        let v1119_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v1120_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1119_x_2.clone()).push(v1119_x_1.clone()));
        let v1121_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1120_x_2.clone()).push(v1120_x_1.clone()));
        let v1117_x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_10();
        let v1117_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let v1117_x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let v1117_x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        let v1121_x_2 = f_l_lean_name_mkstr4(v1117_x_4.clone(), v1117_x_3.clone(), v1117_x_2.clone(), v1117_x_1.clone());
        let v1121_x_3 = boxed(2);
        let v1122_x_1 = ctor(1, [v1121_x_3.clone(), v1121_x_2.clone(), v1121_x_1.clone()], 0).finish();
        let v1122_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v1124_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1122_x_2.clone()).push(v1122_x_1.clone()));
        let v1131_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1124_x_2.clone()).push(v1124_x_1.clone()));
        let v1132_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1131_x_2.clone()).push(v1131_x_1.clone()));
        let v1132_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let v1132_x_3 = boxed(2);
        let v1133_x_1 = ctor(1, [v1132_x_3.clone(), v1132_x_2.clone(), v1132_x_1.clone()], 0).finish();
        let v1133_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let v1135_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1133_x_2.clone()).push(v1133_x_1.clone()));
        let v1135_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_7();
        let v1135_x_3 = boxed(2);
        let v1136_x_1 = ctor(1, [v1135_x_3.clone(), v1135_x_2.clone(), v1135_x_1.clone()], 0).finish();
        let v1136_x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1136_x_2.clone()).push(v1136_x_1.clone()));
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_4();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_4 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_4" = {
        let x_1 = s("tacticSeq");
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_7 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_7" = {
        let x_1 = s("tacticSeq1Indented");
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_9" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
}
