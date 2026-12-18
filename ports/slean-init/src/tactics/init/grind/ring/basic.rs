//! The closed constants of the Lean module this file stands for (spec 016).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_lean_string_utf8_byte_size(a0: &lean_obj::Obj) -> lean_obj::Obj = "lean_string_utf8_byte_size";
    }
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
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.CommSemiring.one_mul._autoParam", module = "Init.Grind.Ring.Basic")] pub c_l_lean_grind_commsemiring_one_mul_autoparam "Lean.Grind.CommSemiring.one_mul._autoParam" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_65();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_0 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_0" = {
        let x_1 = s("intro");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_1 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_1" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_0();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_10 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_10" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_9();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_11 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_11" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_10();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_3();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_12 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_12" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_11();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_1();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_13 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_13" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_12();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_14 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_14" = {
        let x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_19();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_13();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_15 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_15" = {
        let x_1 = s("rwSeq");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_16 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_16" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_15();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_17 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_17" = {
        let x_1 = s("rw");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_18 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_18" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_17();
        let x_2 = f_l_lean_mkatom(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_19 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_19" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_18();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_2 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_2" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_0();
        let x_2 = f_l_lean_mkatom(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_20 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_20" = {
        let x_1 = s("optConfig");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_21 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_21" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_20();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_22 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_22" = {
        let x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_14();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_23 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_23" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_22();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_21();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_24 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_24" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_23();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_19();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_25 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_25" = {
        let x_1 = s("rwRuleSeq");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_26 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_26" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_25();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_27 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_27" = {
        let x_1 = s("[");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_28 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_28" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_27();
        let x_2 = f_l_lean_mkatom(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_29 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_29" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_28();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_3 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_3" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_2();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_30 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_30" = {
        let x_1 = s("rwRule");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_31 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_31" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_30();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_2();
        let x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_32 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_32" = {
        let x_1 = s("mul_comm");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_33 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_33" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_32();
        let x_2 = f_lean_string_utf8_byte_size(&x_1);
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_34 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_34" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_33();
        let x_2 = boxed(0);
        let x_3 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_32();
        let x_4 = ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_35 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_35" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_32();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_36 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_36" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_35();
        let x_3 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_34();
        let x_4 = boxed(2);
        let x_5 = ctor(3, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_37 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_37" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_36();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_22();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_38 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_38" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_37();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_31();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_39 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_39" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_38();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_4 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_4" = {
        let x_1 = s("a");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_40 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_40" = {
        let x_1 = s(",");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_41 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_41" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_40();
        let x_2 = f_l_lean_mkatom(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_42 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_42" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_41();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_39();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_43 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_43" = {
        let x_1 = s("mul_one");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_44 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_44" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_43();
        let x_2 = f_lean_string_utf8_byte_size(&x_1);
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_45 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_45" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_44();
        let x_2 = boxed(0);
        let x_3 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_43();
        let x_4 = ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_46 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_46" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_43();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_47 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_47" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_46();
        let x_3 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_45();
        let x_4 = boxed(2);
        let x_5 = ctor(3, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_48 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_48" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_47();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_22();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_49 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_49" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_48();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_31();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_5 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_5" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_4();
        let x_2 = f_lean_string_utf8_byte_size(&x_1);
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_50 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_50" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_49();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_42();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_51 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_51" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_50();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_52 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_52" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_51();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_29();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_53 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_53" = {
        let x_1 = s("]");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_54 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_54" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_53();
        let x_2 = f_l_lean_mkatom(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_55 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_55" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_54();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_52();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_56 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_56" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_55();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_26();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_57 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_57" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_56();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_24();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_58 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_58" = {
        let x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_14();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_57();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_59 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_59" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_58();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_16();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_6 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_6" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_5();
        let x_2 = boxed(0);
        let x_3 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_4();
        let x_4 = ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_60 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_60" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_59();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_14();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_61 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_61" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_60();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_62 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_62" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_61();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_63 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_63" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_62();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_7();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_64 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_64" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_63();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_65 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_65" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_64();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_4();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_7 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_7" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_4();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_8 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_8" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_7();
        let x_3 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_6();
        let x_4 = boxed(2);
        let x_5 = ctor(3, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_one_mul_autoparam_closed_9 "Lean.Grind.CommSemiring.one_mul._autoParam._closed_9" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_8();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_18 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_18" = {
        let x_1 = s(";");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_3 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_3" = {
        let x_1 = s("tacticSeq");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_6 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_6" = {
        let x_1 = s("tacticSeq1Indented");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_8 "Lean.Grind.Semiring.ofNat_succ._autoParam._closed_8" = {
        let x_1 = s("null");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.CommSemiring.mul_zero._autoParam", module = "Init.Grind.Ring.Basic")] pub c_l_lean_grind_commsemiring_mul_zero_autoparam "Lean.Grind.CommSemiring.mul_zero._autoParam" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_20();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_0 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_0" = {
        let x_1 = s("zero_mul");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_1 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_1" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_0();
        let x_2 = f_lean_string_utf8_byte_size(&x_1);
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_10 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_10" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_54();
        let x_2 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_9();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_11 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_11" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_10();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_26();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_12 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_12" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_11();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_24();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_13 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_13" = {
        let x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_14();
        let x_2 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_12();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_14 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_14" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_13();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_16();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_15 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_15" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_14();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_14();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_16 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_16" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_15();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_17 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_17" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_16();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_18 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_18" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_17();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_7();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_19 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_19" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_18();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_2 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_2" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_1();
        let x_2 = boxed(0);
        let x_3 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_0();
        let x_4 = ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_20 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_20" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_19();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_4();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_3 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_3" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_0();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_4 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_4" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_3();
        let x_3 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_2();
        let x_4 = boxed(2);
        let x_5 = ctor(3, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_5 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_5" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_4();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_22();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_6 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_6" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_5();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_31();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_7 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_7" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_6();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_42();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_8 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_8" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_7();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_9 "Lean.Grind.CommSemiring.mul_zero._autoParam._closed_9" = {
        let x_1 = c_l_lean_grind_commsemiring_mul_zero_autoparam_closed_8();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_29();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Grind.CommSemiring.right_distrib._autoParam", module = "Init.Grind.Ring.Basic")] pub c_l_lean_grind_commsemiring_right_distrib_autoparam "Lean.Grind.CommSemiring.right_distrib._autoParam" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_51();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_0 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_0" = {
        let x_1 = s("b");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_1 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_1" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_0();
        let x_2 = f_lean_string_utf8_byte_size(&x_1);
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_10 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_10" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_9();
        let x_3 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_8();
        let x_4 = boxed(2);
        let x_5 = ctor(3, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_11 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_11" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_10();
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_12 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_12" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_11();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_13 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_13" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_12();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_3();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_14 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_14" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_13();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_1();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_15 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_15" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_14();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_16 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_16" = {
        let x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_19();
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_15();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_17 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_17" = {
        let x_1 = s("left_distrib");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_18 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_18" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_17();
        let x_2 = f_lean_string_utf8_byte_size(&x_1);
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_19 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_19" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_18();
        let x_2 = boxed(0);
        let x_3 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_17();
        let x_4 = ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_2 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_2" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_1();
        let x_2 = boxed(0);
        let x_3 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_0();
        let x_4 = ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_20 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_20" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_17();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_21 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_21" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_20();
        let x_3 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_19();
        let x_4 = boxed(2);
        let x_5 = ctor(3, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_22 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_22" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_21();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_22();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_23 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_23" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_22();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_31();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_24 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_24" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_23();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_42();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_25 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_25" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_41();
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_24();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_26 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_26" = {
        let x_1 = s("Term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_27 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_27" = {
        let x_1 = s("app");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_28 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_28" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_27();
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_26();
        let x_3 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_1();
        let x_4 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_29 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_29" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_36();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_3 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_3" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_0();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_30 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_30" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_10();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_31 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_31" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_30();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_32 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_32" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_31();
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_29();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_33 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_33" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_32();
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_28();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_34 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_34" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_33();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_22();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_35 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_35" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_34();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_31();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_36 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_36" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_35();
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_25();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_37 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_37" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_41();
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_36();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_38 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_38" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_35();
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_37();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_39 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_39" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_38();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_4 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_4" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_3();
        let x_3 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_2();
        let x_4 = boxed(2);
        let x_5 = ctor(3, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_40 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_40" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_39();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_29();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_41 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_41" = {
        let x_1 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_54();
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_40();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_42 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_42" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_41();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_26();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_43 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_43" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_42();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_24();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_44 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_44" = {
        let x_1 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_14();
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_43();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_45 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_45" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_44();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_16();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_46 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_46" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_45();
        let x_2 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_16();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_47 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_47" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_46();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_48 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_48" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_47();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_49 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_49" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_48();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_7();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_5 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_5" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_4();
        let x_2 = c_l_lean_grind_commsemiring_one_mul_autoparam_closed_9();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_50 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_50" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_49();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_51 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_51" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_50();
        let x_2 = c_l_lean_grind_semiring_ofnat_succ_autoparam_closed_4();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_6 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_6" = {
        let x_1 = s("c");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_7 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_7" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_6();
        let x_2 = f_lean_string_utf8_byte_size(&x_1);
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_8 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_8" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_7();
        let x_2 = boxed(0);
        let x_3 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_6();
        let x_4 = ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_9 "Lean.Grind.CommSemiring.right_distrib._autoParam._closed_9" = {
        let x_1 = c_l_lean_grind_commsemiring_right_distrib_autoparam_closed_6();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
}
