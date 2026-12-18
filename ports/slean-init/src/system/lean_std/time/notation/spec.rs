//! `Std.Time.Notation.Spec` (src/Std/Time/Notation/Spec.lean, Lean v4.37.0): the parser
//! descriptors of its `datespec(…)` term syntaxes, transcribed from the IR (`cargo xtask const-check
//! --emit`, spec 016).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.termDatespec(_)", module = "Std.Time.Notation.Spec")] pub c_l_std_time_termdatespec_x28_x29 "Std.Time.«termDatespec(_)»" = {
        let x_1 = c_l_std_time_termdatespec_x28_x29_closed_12();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_0 "Std.Time.«termDatespec(_)»._closed_0" = {
        let x_1 = s("termDatespec(_)");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_1 "Std.Time.«termDatespec(_)»._closed_1" = {
        let x_1 = c_l_std_time_termdatespec_x28_x29_closed_0();
        let x_2 = c_l_private_std_time_notation_spec_0_std_time_converttext_closed_3();
        let x_3 = c_l_private_std_time_notation_spec_0_std_time_converttext_closed_2();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_10 "Std.Time.«termDatespec(_)»._closed_10" = {
        let x_1 = c_l_private_std_time_notation_spec_0_std_time_convertmodifier_closed_72();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_11 "Std.Time.«termDatespec(_)»._closed_11" = {
        let x_1 = c_l_std_time_termdatespec_x28_x29_closed_10();
        let x_2 = c_l_std_time_termdatespec_x28_x29_closed_9();
        let x_3 = c_l_std_time_termdatespec_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_12 "Std.Time.«termDatespec(_)»._closed_12" = {
        let x_1 = c_l_std_time_termdatespec_x28_x29_closed_11();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_time_termdatespec_x28_x29_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_2 "Std.Time.«termDatespec(_)»._closed_2" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_3 "Std.Time.«termDatespec(_)»._closed_3" = {
        let x_1 = c_l_std_time_termdatespec_x28_x29_closed_2();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_4 "Std.Time.«termDatespec(_)»._closed_4" = {
        let x_1 = s("datespec(");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_5 "Std.Time.«termDatespec(_)»._closed_5" = {
        let x_1 = c_l_std_time_termdatespec_x28_x29_closed_4();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_6 "Std.Time.«termDatespec(_)»._closed_6" = {
        let x_1 = s("str");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_7 "Std.Time.«termDatespec(_)»._closed_7" = {
        let x_1 = c_l_std_time_termdatespec_x28_x29_closed_6();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_8 "Std.Time.«termDatespec(_)»._closed_8" = {
        let x_1 = c_l_std_time_termdatespec_x28_x29_closed_7();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x29_closed_9 "Std.Time.«termDatespec(_)»._closed_9" = {
        let x_1 = c_l_std_time_termdatespec_x28_x29_closed_8();
        let x_2 = c_l_std_time_termdatespec_x28_x29_closed_5();
        let x_3 = c_l_std_time_termdatespec_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Time.termDatespec(_,_)", module = "Std.Time.Notation.Spec")] pub c_l_std_time_termdatespec_x28_x2c_x29 "Std.Time.«termDatespec(_,_)»" = {
        let x_1 = c_l_std_time_termdatespec_x28_x2c_x29_closed_10();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x2c_x29_closed_0 "Std.Time.«termDatespec(_,_)»._closed_0" = {
        let x_1 = s("termDatespec(_,_)");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x2c_x29_closed_1 "Std.Time.«termDatespec(_,_)»._closed_1" = {
        let x_1 = c_l_std_time_termdatespec_x28_x2c_x29_closed_0();
        let x_2 = c_l_private_std_time_notation_spec_0_std_time_converttext_closed_3();
        let x_3 = c_l_private_std_time_notation_spec_0_std_time_converttext_closed_2();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x2c_x29_closed_10 "Std.Time.«termDatespec(_,_)»._closed_10" = {
        let x_1 = c_l_std_time_termdatespec_x28_x2c_x29_closed_9();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_time_termdatespec_x28_x2c_x29_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x2c_x29_closed_2 "Std.Time.«termDatespec(_,_)»._closed_2" = {
        let x_1 = s(",");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x2c_x29_closed_3 "Std.Time.«termDatespec(_,_)»._closed_3" = {
        let x_1 = c_l_std_time_termdatespec_x28_x2c_x29_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x2c_x29_closed_4 "Std.Time.«termDatespec(_,_)»._closed_4" = {
        let x_1 = c_l_std_time_termdatespec_x28_x2c_x29_closed_3();
        let x_2 = c_l_std_time_termdatespec_x28_x29_closed_9();
        let x_3 = c_l_std_time_termdatespec_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x2c_x29_closed_5 "Std.Time.«termDatespec(_,_)»._closed_5" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x2c_x29_closed_6 "Std.Time.«termDatespec(_,_)»._closed_6" = {
        let x_1 = c_l_std_time_termdatespec_x28_x2c_x29_closed_5();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x2c_x29_closed_7 "Std.Time.«termDatespec(_,_)»._closed_7" = {
        let x_1 = boxed(0);
        let x_2 = c_l_std_time_termdatespec_x28_x2c_x29_closed_6();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x2c_x29_closed_8 "Std.Time.«termDatespec(_,_)»._closed_8" = {
        let x_1 = c_l_std_time_termdatespec_x28_x2c_x29_closed_7();
        let x_2 = c_l_std_time_termdatespec_x28_x2c_x29_closed_4();
        let x_3 = c_l_std_time_termdatespec_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_time_termdatespec_x28_x2c_x29_closed_9 "Std.Time.«termDatespec(_,_)»._closed_9" = {
        let x_1 = c_l_std_time_termdatespec_x28_x29_closed_10();
        let x_2 = c_l_std_time_termdatespec_x28_x2c_x29_closed_8();
        let x_3 = c_l_std_time_termdatespec_x28_x29_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_notation_spec_0_std_time_convertmodifier_closed_72 "_private.Std.Time.Notation.Spec.0.Std.Time.convertModifier._closed_72" = {
        let x_1 = s(")");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_notation_spec_0_std_time_converttext_closed_2 "_private.Std.Time.Notation.Spec.0.Std.Time.convertText._closed_2" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_time_notation_spec_0_std_time_converttext_closed_3 "_private.Std.Time.Notation.Spec.0.Std.Time.convertText._closed_3" = {
        let x_1 = s("Time");
        x_1
    } }
}
