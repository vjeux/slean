//! Std/WP/Triple/Basic.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016).
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.WP.tripleExceptPost", module = "Std.WP.Triple.Basic")] pub c_l_std_wp_tripleexceptpost "Std.WP.tripleExceptPost" = {
        let x_1 = c_l_std_wp_tripleexceptpost_closed_7();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_tripleexceptpost_closed_0 "Std.WP.tripleExceptPost._closed_0" = {
        let x_1 = s("tripleExceptPost");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_tripleexceptpost_closed_1 "Std.WP.tripleExceptPost._closed_1" = {
        let x_1 = c_l_std_wp_tripleexceptpost_closed_0();
        let x_2 = c_l_private_std_wp_triple_basic_0_std_wp_hintprogram_closed_10();
        let x_3 = c_l_private_std_wp_triple_basic_0_std_wp_hintprogram_closed_9();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_tripleexceptpost_closed_2 "Std.WP.tripleExceptPost._closed_2" = {
        let x_1 = s("; ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_tripleexceptpost_closed_3 "Std.WP.tripleExceptPost._closed_3" = {
        let x_1 = c_l_std_wp_tripleexceptpost_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_tripleexceptpost_closed_4 "Std.WP.tripleExceptPost._closed_4" = {
        let x_1 = c_l_std_wp_tripleexceptpost_closed_3();
        let x_2 = c_l_std_wp_triplenotation_closed_35();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_tripleexceptpost_closed_5 "Std.WP.tripleExceptPost._closed_5" = {
        let x_1 = c_l_std_wp_triplenotation_closed_8();
        let x_2 = c_l_std_wp_tripleexceptpost_closed_4();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_tripleexceptpost_closed_6 "Std.WP.tripleExceptPost._closed_6" = {
        let x_1 = c_l_std_wp_triplenotation_closed_37();
        let x_2 = c_l_std_wp_tripleexceptpost_closed_5();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_tripleexceptpost_closed_7 "Std.WP.tripleExceptPost._closed_7" = {
        let x_1 = c_l_std_wp_tripleexceptpost_closed_6();
        let x_2 = boxed(60);
        let x_3 = c_l_std_wp_tripleexceptpost_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.WP.tripleNotation", module = "Std.WP.Triple.Basic")] pub c_l_std_wp_triplenotation "Std.WP.tripleNotation" = {
        let x_1 = c_l_std_wp_triplenotation_closed_39();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_0 "Std.WP.tripleNotation._closed_0" = {
        let x_1 = s("tripleNotation");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_1 "Std.WP.tripleNotation._closed_1" = {
        let x_1 = c_l_std_wp_triplenotation_closed_0();
        let x_2 = c_l_private_std_wp_triple_basic_0_std_wp_hintprogram_closed_10();
        let x_3 = c_l_private_std_wp_triple_basic_0_std_wp_hintprogram_closed_9();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_10 "Std.WP.tripleNotation._closed_10" = {
        let x_1 = s(" ⦄ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_11 "Std.WP.tripleNotation._closed_11" = {
        let x_1 = c_l_std_wp_triplenotation_closed_10();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_12 "Std.WP.tripleNotation._closed_12" = {
        let x_1 = c_l_std_wp_triplenotation_closed_11();
        let x_2 = c_l_std_wp_triplenotation_closed_9();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_13 "Std.WP.tripleNotation._closed_13" = {
        let x_1 = s("optional");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_14 "Std.WP.tripleNotation._closed_14" = {
        let x_1 = c_l_std_wp_triplenotation_closed_13();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_15 "Std.WP.tripleNotation._closed_15" = {
        let x_1 = s("atomic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_16 "Std.WP.tripleNotation._closed_16" = {
        let x_1 = c_l_std_wp_triplenotation_closed_15();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_17 "Std.WP.tripleNotation._closed_17" = {
        let x_1 = c_l_private_std_wp_triple_basic_0_std_wp_hintprogram_closed_4();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_18 "Std.WP.tripleNotation._closed_18" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_19 "Std.WP.tripleNotation._closed_19" = {
        let x_1 = c_l_std_wp_triplenotation_closed_18();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_2 "Std.WP.tripleNotation._closed_2" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_20 "Std.WP.tripleNotation._closed_20" = {
        let x_1 = c_l_std_wp_triplenotation_closed_19();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_21 "Std.WP.tripleNotation._closed_21" = {
        let x_1 = c_l_std_wp_triplenotation_closed_20();
        let x_2 = c_l_std_wp_triplenotation_closed_17();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_22 "Std.WP.tripleNotation._closed_22" = {
        let x_1 = s(" := ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_23 "Std.WP.tripleNotation._closed_23" = {
        let x_1 = c_l_std_wp_triplenotation_closed_22();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_24 "Std.WP.tripleNotation._closed_24" = {
        let x_1 = c_l_std_wp_triplenotation_closed_23();
        let x_2 = c_l_std_wp_triplenotation_closed_21();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_25 "Std.WP.tripleNotation._closed_25" = {
        let x_1 = c_l_std_wp_triplenotation_closed_24();
        let x_2 = c_l_std_wp_triplenotation_closed_16();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_26 "Std.WP.tripleNotation._closed_26" = {
        let x_1 = c_l_std_wp_triplenotation_closed_8();
        let x_2 = c_l_std_wp_triplenotation_closed_25();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_27 "Std.WP.tripleNotation._closed_27" = {
        let x_1 = c_l_private_std_wp_triple_basic_0_std_wp_hintprogram_closed_32();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_28 "Std.WP.tripleNotation._closed_28" = {
        let x_1 = c_l_std_wp_triplenotation_closed_27();
        let x_2 = c_l_std_wp_triplenotation_closed_26();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_29 "Std.WP.tripleNotation._closed_29" = {
        let x_1 = c_l_std_wp_triplenotation_closed_28();
        let x_2 = c_l_std_wp_triplenotation_closed_14();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_3 "Std.WP.tripleNotation._closed_3" = {
        let x_1 = c_l_std_wp_triplenotation_closed_2();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_30 "Std.WP.tripleNotation._closed_30" = {
        let x_1 = c_l_std_wp_triplenotation_closed_29();
        let x_2 = c_l_std_wp_triplenotation_closed_12();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_31 "Std.WP.tripleNotation._closed_31" = {
        let x_1 = c_l_std_wp_triplenotation_closed_8();
        let x_2 = c_l_std_wp_triplenotation_closed_30();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_32 "Std.WP.tripleNotation._closed_32" = {
        let x_1 = s(" ⦃ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_33 "Std.WP.tripleNotation._closed_33" = {
        let x_1 = c_l_std_wp_triplenotation_closed_32();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_34 "Std.WP.tripleNotation._closed_34" = {
        let x_1 = c_l_std_wp_triplenotation_closed_33();
        let x_2 = c_l_std_wp_triplenotation_closed_31();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_35 "Std.WP.tripleNotation._closed_35" = {
        let x_1 = c_l_std_wp_triplenotation_closed_8();
        let x_2 = c_l_std_wp_triplenotation_closed_34();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_36 "Std.WP.tripleNotation._closed_36" = {
        let x_1 = s(" ⦄");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_37 "Std.WP.tripleNotation._closed_37" = {
        let x_1 = c_l_std_wp_triplenotation_closed_36();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_38 "Std.WP.tripleNotation._closed_38" = {
        let x_1 = c_l_std_wp_triplenotation_closed_37();
        let x_2 = c_l_std_wp_triplenotation_closed_35();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_39 "Std.WP.tripleNotation._closed_39" = {
        let x_1 = c_l_std_wp_triplenotation_closed_38();
        let x_2 = boxed(60);
        let x_3 = c_l_std_wp_triplenotation_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_4 "Std.WP.tripleNotation._closed_4" = {
        let x_1 = s("⦃ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_5 "Std.WP.tripleNotation._closed_5" = {
        let x_1 = c_l_std_wp_triplenotation_closed_4();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_6 "Std.WP.tripleNotation._closed_6" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_7 "Std.WP.tripleNotation._closed_7" = {
        let x_1 = c_l_std_wp_triplenotation_closed_6();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_8 "Std.WP.tripleNotation._closed_8" = {
        let x_1 = boxed(0);
        let x_2 = c_l_std_wp_triplenotation_closed_7();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_wp_triplenotation_closed_9 "Std.WP.tripleNotation._closed_9" = {
        let x_1 = c_l_std_wp_triplenotation_closed_8();
        let x_2 = c_l_std_wp_triplenotation_closed_5();
        let x_3 = c_l_std_wp_triplenotation_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_wp_triple_basic_0_std_wp_hintprogram_closed_10 "_private.Std.WP.Triple.Basic.0.Std.WP.hintProgram._closed_10" = {
        let x_1 = s("WP");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_wp_triple_basic_0_std_wp_hintprogram_closed_32 "_private.Std.WP.Triple.Basic.0.Std.WP.hintProgram._closed_32" = {
        let x_1 = s(")");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_wp_triple_basic_0_std_wp_hintprogram_closed_4 "_private.Std.WP.Triple.Basic.0.Std.WP.hintProgram._closed_4" = {
        let x_1 = s("(");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_wp_triple_basic_0_std_wp_hintprogram_closed_9 "_private.Std.WP.Triple.Basic.0.Std.WP.hintProgram._closed_9" = {
        let x_1 = s("Std");
        x_1
    } }
}
