//! Std/Data/DHashMap/Raw.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016).
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.DHashMap.Raw.term_~m_", module = "Std.Data.DHashMap.Raw")] pub c_l_std_dhashmap_raw_term_x7em "Std.DHashMap.Raw.term_~m_" = {
        let x_1 = c_l_std_dhashmap_raw_term_x7em_00_closed_13();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_0 "Std.DHashMap.Raw.term_~m_._closed_0" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_1 "Std.DHashMap.Raw.term_~m_._closed_1" = {
        let x_1 = s("DHashMap");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_10 "Std.DHashMap.Raw.term_~m_._closed_10" = {
        let x_1 = c_l_std_dhashmap_raw_term_x7em_00_closed_9();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_11 "Std.DHashMap.Raw.term_~m_._closed_11" = {
        let x_1 = boxed(51);
        let x_2 = c_l_std_dhashmap_raw_term_x7em_00_closed_10();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_12 "Std.DHashMap.Raw.term_~m_._closed_12" = {
        let x_1 = c_l_std_dhashmap_raw_term_x7em_00_closed_11();
        let x_2 = c_l_std_dhashmap_raw_term_x7em_00_closed_8();
        let x_3 = c_l_std_dhashmap_raw_term_x7em_00_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_13 "Std.DHashMap.Raw.term_~m_._closed_13" = {
        let x_1 = c_l_std_dhashmap_raw_term_x7em_00_closed_12();
        let x_2 = boxed(50);
        let x_3 = c_l_std_dhashmap_raw_term_x7em_00_closed_4();
        let x_4 = ctor(4, [x_3.clone(), x_2.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_2 "Std.DHashMap.Raw.term_~m_._closed_2" = {
        let x_1 = s("Raw");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_3 "Std.DHashMap.Raw.term_~m_._closed_3" = {
        let x_1 = s("term_~m_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_4 "Std.DHashMap.Raw.term_~m_._closed_4" = {
        let x_1 = c_l_std_dhashmap_raw_term_x7em_00_closed_3();
        let x_2 = c_l_std_dhashmap_raw_term_x7em_00_closed_2();
        let x_3 = c_l_std_dhashmap_raw_term_x7em_00_closed_1();
        let x_4 = c_l_std_dhashmap_raw_term_x7em_00_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_5 "Std.DHashMap.Raw.term_~m_._closed_5" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_6 "Std.DHashMap.Raw.term_~m_._closed_6" = {
        let x_1 = c_l_std_dhashmap_raw_term_x7em_00_closed_5();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_7 "Std.DHashMap.Raw.term_~m_._closed_7" = {
        let x_1 = s(" ~m ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_8 "Std.DHashMap.Raw.term_~m_._closed_8" = {
        let x_1 = c_l_std_dhashmap_raw_term_x7em_00_closed_7();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_dhashmap_raw_term_x7em_00_closed_9 "Std.DHashMap.Raw.term_~m_._closed_9" = {
        let x_1 = s("term");
        x_1
    } }
}
