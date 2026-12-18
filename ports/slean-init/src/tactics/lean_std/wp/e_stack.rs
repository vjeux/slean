//! Std/WP/EStack.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016).

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.WP.EStackEnd.mk", module = "Std.WP.EStack")] pub c_l_std_wp_estackend_mk "Std.WP.EStackEnd.mk" = {
        let x_1 = boxed(0);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.WP.termEStack⟨_⟩", module = "Std.WP.EStack")] pub c_l_std_wp_termestack_u27e8_u27e9 "Std.WP.termEStack⟨_⟩" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_19();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_0 "Std.WP.termEStack⟨_⟩._closed_0" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_1 "Std.WP.termEStack⟨_⟩._closed_1" = {
        let x_1 = s("WP");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_10 "Std.WP.termEStack⟨_⟩._closed_10" = {
        let x_1 = boxed(0);
        let x_2 = c_l_std_wp_termestack_u27e8_u27e9_closed_9();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_11 "Std.WP.termEStack⟨_⟩._closed_11" = {
        let x_1 = s(",");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_12 "Std.WP.termEStack⟨_⟩._closed_12" = {
        let x_1 = s(", ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_13 "Std.WP.termEStack⟨_⟩._closed_13" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_12();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_14 "Std.WP.termEStack⟨_⟩._closed_14" = {
        let x_1 = 0u8;
        let x_2 = c_l_std_wp_termestack_u27e8_u27e9_closed_13();
        let x_3 = c_l_std_wp_termestack_u27e8_u27e9_closed_11();
        let x_4 = c_l_std_wp_termestack_u27e8_u27e9_closed_10();
        let x_5 = ctor(10, [x_4.clone(), x_3.clone(), x_2.clone()], 1).u8(0, x_1).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_15 "Std.WP.termEStack⟨_⟩._closed_15" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_14();
        let x_2 = c_l_std_wp_termestack_u27e8_u27e9_closed_7();
        let x_3 = c_l_std_wp_termestack_u27e8_u27e9_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_16 "Std.WP.termEStack⟨_⟩._closed_16" = {
        let x_1 = s("⟩");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_17 "Std.WP.termEStack⟨_⟩._closed_17" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_16();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_18 "Std.WP.termEStack⟨_⟩._closed_18" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_17();
        let x_2 = c_l_std_wp_termestack_u27e8_u27e9_closed_15();
        let x_3 = c_l_std_wp_termestack_u27e8_u27e9_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_19 "Std.WP.termEStack⟨_⟩._closed_19" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_18();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_wp_termestack_u27e8_u27e9_closed_3();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_2 "Std.WP.termEStack⟨_⟩._closed_2" = {
        let x_1 = s("termEStack⟨_⟩");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_3 "Std.WP.termEStack⟨_⟩._closed_3" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_2();
        let x_2 = c_l_std_wp_termestack_u27e8_u27e9_closed_1();
        let x_3 = c_l_std_wp_termestack_u27e8_u27e9_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_4 "Std.WP.termEStack⟨_⟩._closed_4" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_5 "Std.WP.termEStack⟨_⟩._closed_5" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_4();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_6 "Std.WP.termEStack⟨_⟩._closed_6" = {
        let x_1 = s("EStack⟨");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_7 "Std.WP.termEStack⟨_⟩._closed_7" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_8 "Std.WP.termEStack⟨_⟩._closed_8" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_9 "Std.WP.termEStack⟨_⟩._closed_9" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.WP.termEstack⟨_⟩", module = "Std.WP.EStack")] pub c_l_std_wp_termestack_u27e8_u27e9_2 "Std.WP.termEstack⟨_⟩" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_6_2();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_0_2 "Std.WP.termEstack⟨_⟩._closed_0" = {
        let x_1 = s("termEstack⟨_⟩");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_1_2 "Std.WP.termEstack⟨_⟩._closed_1" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_0_2();
        let x_2 = c_l_std_wp_termestack_u27e8_u27e9_closed_1();
        let x_3 = c_l_std_wp_termestack_u27e8_u27e9_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_2_2 "Std.WP.termEstack⟨_⟩._closed_2" = {
        let x_1 = s("estack⟨");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_3_2 "Std.WP.termEstack⟨_⟩._closed_3" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_2_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_4_2 "Std.WP.termEstack⟨_⟩._closed_4" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_14();
        let x_2 = c_l_std_wp_termestack_u27e8_u27e9_closed_3_2();
        let x_3 = c_l_std_wp_termestack_u27e8_u27e9_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_5_2 "Std.WP.termEstack⟨_⟩._closed_5" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_17();
        let x_2 = c_l_std_wp_termestack_u27e8_u27e9_closed_4_2();
        let x_3 = c_l_std_wp_termestack_u27e8_u27e9_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_termestack_u27e8_u27e9_closed_6_2 "Std.WP.termEstack⟨_⟩._closed_6" = {
        let x_1 = c_l_std_wp_termestack_u27e8_u27e9_closed_5_2();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_wp_termestack_u27e8_u27e9_closed_1_2();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
}
