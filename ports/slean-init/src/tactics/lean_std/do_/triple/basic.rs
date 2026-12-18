//! Std/Do/Triple/Basic.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016).
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Do.triple", module = "Std.Do.Triple.Basic")] pub c_l_std_do_triple "Std.Do.triple" = {
        let x_1 = c_l_std_do_triple_closed_24();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_0 "Std.Do.triple._closed_0" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_1 "Std.Do.triple._closed_1" = {
        let x_1 = s("Do");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_10 "Std.Do.triple._closed_10" = {
        let x_1 = boxed(0);
        let x_2 = c_l_std_do_triple_closed_9();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_11 "Std.Do.triple._closed_11" = {
        let x_1 = c_l_std_do_triple_closed_10();
        let x_2 = c_l_std_do_triple_closed_7();
        let x_3 = c_l_std_do_triple_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_12 "Std.Do.triple._closed_12" = {
        let x_1 = s("⦄ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_13 "Std.Do.triple._closed_13" = {
        let x_1 = c_l_std_do_triple_closed_12();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_14 "Std.Do.triple._closed_14" = {
        let x_1 = c_l_std_do_triple_closed_13();
        let x_2 = c_l_std_do_triple_closed_11();
        let x_3 = c_l_std_do_triple_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_15 "Std.Do.triple._closed_15" = {
        let x_1 = boxed(1022);
        let x_2 = c_l_std_do_triple_closed_9();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_16 "Std.Do.triple._closed_16" = {
        let x_1 = c_l_std_do_triple_closed_15();
        let x_2 = c_l_std_do_triple_closed_14();
        let x_3 = c_l_std_do_triple_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_17 "Std.Do.triple._closed_17" = {
        let x_1 = s(" ⦃");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_18 "Std.Do.triple._closed_18" = {
        let x_1 = c_l_std_do_triple_closed_17();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_19 "Std.Do.triple._closed_19" = {
        let x_1 = c_l_std_do_triple_closed_18();
        let x_2 = c_l_std_do_triple_closed_16();
        let x_3 = c_l_std_do_triple_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_2 "Std.Do.triple._closed_2" = {
        let x_1 = s("triple");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_20 "Std.Do.triple._closed_20" = {
        let x_1 = c_l_std_do_triple_closed_10();
        let x_2 = c_l_std_do_triple_closed_19();
        let x_3 = c_l_std_do_triple_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_21 "Std.Do.triple._closed_21" = {
        let x_1 = s("⦄");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_22 "Std.Do.triple._closed_22" = {
        let x_1 = c_l_std_do_triple_closed_21();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_23 "Std.Do.triple._closed_23" = {
        let x_1 = c_l_std_do_triple_closed_22();
        let x_2 = c_l_std_do_triple_closed_20();
        let x_3 = c_l_std_do_triple_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_24 "Std.Do.triple._closed_24" = {
        let x_1 = c_l_std_do_triple_closed_23();
        let x_2 = boxed(1022);
        let x_3 = c_l_std_do_triple_closed_3();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_3 "Std.Do.triple._closed_3" = {
        let x_1 = c_l_std_do_triple_closed_2();
        let x_2 = c_l_std_do_triple_closed_1();
        let x_3 = c_l_std_do_triple_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_4 "Std.Do.triple._closed_4" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_5 "Std.Do.triple._closed_5" = {
        let x_1 = c_l_std_do_triple_closed_4();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_6 "Std.Do.triple._closed_6" = {
        let x_1 = s("⦃");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_7 "Std.Do.triple._closed_7" = {
        let x_1 = c_l_std_do_triple_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_8 "Std.Do.triple._closed_8" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_triple_closed_9 "Std.Do.triple._closed_9" = {
        let x_1 = c_l_std_do_triple_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
}
