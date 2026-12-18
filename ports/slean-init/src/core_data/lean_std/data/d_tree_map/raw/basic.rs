//! Std/Data/DTreeMap/Raw/Basic.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016).

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.Const.ofArray._auto_1", module = "Std.Data.DTreeMap.Raw.Basic")] pub c_l_std_dtreemap_raw_const_ofarray_auto_1 "Std.DTreeMap.Raw.Const.ofArray._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.Const.ofList._auto_1", module = "Std.Data.DTreeMap.Raw.Basic")] pub c_l_std_dtreemap_raw_const_oflist_auto_1 "Std.DTreeMap.Raw.Const.ofList._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.Const.unitOfArray._auto_1", module = "Std.Data.DTreeMap.Raw.Basic")] pub c_l_std_dtreemap_raw_const_unitofarray_auto_1 "Std.DTreeMap.Raw.Const.unitOfArray._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.Const.unitOfList._auto_1", module = "Std.Data.DTreeMap.Raw.Basic")] pub c_l_std_dtreemap_raw_const_unitoflist_auto_1 "Std.DTreeMap.Raw.Const.unitOfList._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw._auto_1", module = "Std.Data.DTreeMap.Raw.Basic")] pub c_l_std_dtreemap_raw_auto_1 "Std.DTreeMap.Raw._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_0 "Std.DTreeMap.Raw._auto_1._closed_0" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_1 "Std.DTreeMap.Raw._auto_1._closed_1" = {
        let x_1 = s("Parser");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_10 "Std.DTreeMap.Raw._auto_1._closed_10" = {
        let x_1 = s("exact");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_11 "Std.DTreeMap.Raw._auto_1._closed_11" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_10();
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_2();
        let x_3 = c_l_std_dtreemap_raw_auto_1_closed_1();
        let x_4 = c_l_std_dtreemap_raw_auto_1_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_12 "Std.DTreeMap.Raw._auto_1._closed_12" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_10();
        let x_2 = f_l_lean_mkatom(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_13 "Std.DTreeMap.Raw._auto_1._closed_13" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_12();
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_14 "Std.DTreeMap.Raw._auto_1._closed_14" = {
        let x_1 = s("compare");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_15 "Std.DTreeMap.Raw._auto_1._closed_15" = {
        let x_1 = boxed(7);
        let x_2 = boxed(0);
        let x_3 = c_l_std_dtreemap_raw_auto_1_closed_14();
        let x_4 = ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_16 "Std.DTreeMap.Raw._auto_1._closed_16" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_14();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_17 "Std.DTreeMap.Raw._auto_1._closed_17" = {
        let x_1 = boxed(0);
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_16();
        let x_3 = c_l_std_dtreemap_raw_auto_1_closed_15();
        let x_4 = boxed(2);
        let x_5 = ctor(3, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_18 "Std.DTreeMap.Raw._auto_1._closed_18" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_17();
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_13();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_19 "Std.DTreeMap.Raw._auto_1._closed_19" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_18();
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_11();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_2 "Std.DTreeMap.Raw._auto_1._closed_2" = {
        let x_1 = s("Tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_20 "Std.DTreeMap.Raw._auto_1._closed_20" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_19();
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_21 "Std.DTreeMap.Raw._auto_1._closed_21" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_20();
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_9();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_22 "Std.DTreeMap.Raw._auto_1._closed_22" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_21();
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_23 "Std.DTreeMap.Raw._auto_1._closed_23" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_22();
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_7();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_24 "Std.DTreeMap.Raw._auto_1._closed_24" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_23();
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_5();
        let x_3 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()));
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_25 "Std.DTreeMap.Raw._auto_1._closed_25" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_24();
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_4();
        let x_3 = boxed(2);
        let x_4 = ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_3 "Std.DTreeMap.Raw._auto_1._closed_3" = {
        let x_1 = s("tacticSeq");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_4 "Std.DTreeMap.Raw._auto_1._closed_4" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_3();
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_2();
        let x_3 = c_l_std_dtreemap_raw_auto_1_closed_1();
        let x_4 = c_l_std_dtreemap_raw_auto_1_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_5 "Std.DTreeMap.Raw._auto_1._closed_5" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_6 "Std.DTreeMap.Raw._auto_1._closed_6" = {
        let x_1 = s("tacticSeq1Indented");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_7 "Std.DTreeMap.Raw._auto_1._closed_7" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_6();
        let x_2 = c_l_std_dtreemap_raw_auto_1_closed_2();
        let x_3 = c_l_std_dtreemap_raw_auto_1_closed_1();
        let x_4 = c_l_std_dtreemap_raw_auto_1_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_8 "Std.DTreeMap.Raw._auto_1._closed_8" = {
        let x_1 = s("null");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_auto_1_closed_9 "Std.DTreeMap.Raw._auto_1._closed_9" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.ofArray._auto_1", module = "Std.Data.DTreeMap.Raw.Basic")] pub c_l_std_dtreemap_raw_ofarray_auto_1 "Std.DTreeMap.Raw.ofArray._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.ofList._auto_1", module = "Std.Data.DTreeMap.Raw.Basic")] pub c_l_std_dtreemap_raw_oflist_auto_1 "Std.DTreeMap.Raw.ofList._auto_1" = {
        let x_1 = c_l_std_dtreemap_raw_auto_1_closed_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DTreeMap.Raw.term_~m_", module = "Std.Data.DTreeMap.Raw.Basic")] pub c_l_std_dtreemap_raw_term_x7em "Std.DTreeMap.Raw.term_~m_" = {
        let x_1 = c_l_std_dtreemap_raw_term_x7em_00_closed_13();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_0 "Std.DTreeMap.Raw.term_~m_._closed_0" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_1 "Std.DTreeMap.Raw.term_~m_._closed_1" = {
        let x_1 = s("DTreeMap");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_10 "Std.DTreeMap.Raw.term_~m_._closed_10" = {
        let x_1 = c_l_std_dtreemap_raw_term_x7em_00_closed_9();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_11 "Std.DTreeMap.Raw.term_~m_._closed_11" = {
        let x_1 = boxed(51);
        let x_2 = c_l_std_dtreemap_raw_term_x7em_00_closed_10();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_12 "Std.DTreeMap.Raw.term_~m_._closed_12" = {
        let x_1 = c_l_std_dtreemap_raw_term_x7em_00_closed_11();
        let x_2 = c_l_std_dtreemap_raw_term_x7em_00_closed_8();
        let x_3 = c_l_std_dtreemap_raw_term_x7em_00_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_13 "Std.DTreeMap.Raw.term_~m_._closed_13" = {
        let x_1 = c_l_std_dtreemap_raw_term_x7em_00_closed_12();
        let x_2 = boxed(51);
        let x_3 = boxed(50);
        let x_4 = c_l_std_dtreemap_raw_term_x7em_00_closed_4();
        let x_5 = ctor(4, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_2 "Std.DTreeMap.Raw.term_~m_._closed_2" = {
        let x_1 = s("Raw");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_3 "Std.DTreeMap.Raw.term_~m_._closed_3" = {
        let x_1 = s("term_~m_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_4 "Std.DTreeMap.Raw.term_~m_._closed_4" = {
        let x_1 = c_l_std_dtreemap_raw_term_x7em_00_closed_3();
        let x_2 = c_l_std_dtreemap_raw_term_x7em_00_closed_2();
        let x_3 = c_l_std_dtreemap_raw_term_x7em_00_closed_1();
        let x_4 = c_l_std_dtreemap_raw_term_x7em_00_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_5 "Std.DTreeMap.Raw.term_~m_._closed_5" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_6 "Std.DTreeMap.Raw.term_~m_._closed_6" = {
        let x_1 = c_l_std_dtreemap_raw_term_x7em_00_closed_5();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_7 "Std.DTreeMap.Raw.term_~m_._closed_7" = {
        let x_1 = s(" ~m ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_8 "Std.DTreeMap.Raw.term_~m_._closed_8" = {
        let x_1 = c_l_std_dtreemap_raw_term_x7em_00_closed_7();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dtreemap_raw_term_x7em_00_closed_9 "Std.DTreeMap.Raw.term_~m_._closed_9" = {
        let x_1 = s("term");
        x_1
    } }
}
