//! Std/Do/PostCond.lean (Lean 4, Apache 2.0): the public constants compiled programs read, transcribed from
//! its IR by `cargo xtask const-check --emit` (spec 016).
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Do.termPost⟨_,,⟩", module = "Std.Do.PostCond")] pub c_l_std_do_termpost_u27e8_x2c_x2c_u27e9 "Std.Do.termPost⟨_,,⟩" = {
        let x_1 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_13();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_0 "Std.Do.termPost⟨_,,⟩._closed_0" = {
        let x_1 = s("termPost⟨_,,⟩");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_1 "Std.Do.termPost⟨_,,⟩._closed_1" = {
        let x_1 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_0();
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_1();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_10 "Std.Do.termPost⟨_,,⟩._closed_10" = {
        let x_1 = s("⟩");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_11 "Std.Do.termPost⟨_,,⟩._closed_11" = {
        let x_1 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_10();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_12 "Std.Do.termPost⟨_,,⟩._closed_12" = {
        let x_1 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_11();
        let x_2 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_9();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_13 "Std.Do.termPost⟨_,,⟩._closed_13" = {
        let x_1 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_12();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_2 "Std.Do.termPost⟨_,,⟩._closed_2" = {
        let x_1 = s("post⟨");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_3 "Std.Do.termPost⟨_,,⟩._closed_3" = {
        let x_1 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_4 "Std.Do.termPost⟨_,,⟩._closed_4" = {
        let x_1 = boxed(0);
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_9();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_5 "Std.Do.termPost⟨_,,⟩._closed_5" = {
        let x_1 = s(",");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_6 "Std.Do.termPost⟨_,,⟩._closed_6" = {
        let x_1 = s(", ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_7 "Std.Do.termPost⟨_,,⟩._closed_7" = {
        let x_1 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_8 "Std.Do.termPost⟨_,,⟩._closed_8" = {
        let x_1 = 1u8;
        let x_2 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_7();
        let x_3 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_5();
        let x_4 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_4();
        let x_5 = ctor(11, [x_4.clone(), x_3.clone(), x_2.clone()], 1).u8(0, x_1).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_9 "Std.Do.termPost⟨_,,⟩._closed_9" = {
        let x_1 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_8();
        let x_2 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_3();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Do.term_→ₑ_", module = "Std.Do.PostCond")] pub c_l_std_do_term_u2192_u2091 "Std.Do.term_→ₑ_" = {
        let x_1 = c_l_std_do_term_u2192_u2091_00_closed_5();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2192_u2091_00_closed_0 "Std.Do.term_→ₑ_._closed_0" = {
        let x_1 = s("term_→ₑ_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2192_u2091_00_closed_1 "Std.Do.term_→ₑ_._closed_1" = {
        let x_1 = c_l_std_do_term_u2192_u2091_00_closed_0();
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_1();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2192_u2091_00_closed_2 "Std.Do.term_→ₑ_._closed_2" = {
        let x_1 = s(" →ₑ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2192_u2091_00_closed_3 "Std.Do.term_→ₑ_._closed_3" = {
        let x_1 = c_l_std_do_term_u2192_u2091_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2192_u2091_00_closed_4 "Std.Do.term_→ₑ_._closed_4" = {
        let x_1 = c_l_std_do_term_u22a2_u2091_00_closed_10();
        let x_2 = c_l_std_do_term_u2192_u2091_00_closed_3();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2192_u2091_00_closed_5 "Std.Do.term_→ₑ_._closed_5" = {
        let x_1 = c_l_std_do_term_u2192_u2091_00_closed_4();
        let x_2 = boxed(26);
        let x_3 = boxed(25);
        let x_4 = c_l_std_do_term_u2192_u2091_00_closed_1();
        let x_5 = ctor(4, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Do.term_→ₚ_", module = "Std.Do.PostCond")] pub c_l_std_do_term_u2192_u209a "Std.Do.term_→ₚ_" = {
        let x_1 = c_l_std_do_term_u2192_u209a_00_closed_5();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2192_u209a_00_closed_0 "Std.Do.term_→ₚ_._closed_0" = {
        let x_1 = s("term_→ₚ_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2192_u209a_00_closed_1 "Std.Do.term_→ₚ_._closed_1" = {
        let x_1 = c_l_std_do_term_u2192_u209a_00_closed_0();
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_1();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2192_u209a_00_closed_2 "Std.Do.term_→ₚ_._closed_2" = {
        let x_1 = s(" →ₚ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2192_u209a_00_closed_3 "Std.Do.term_→ₚ_._closed_3" = {
        let x_1 = c_l_std_do_term_u2192_u209a_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2192_u209a_00_closed_4 "Std.Do.term_→ₚ_._closed_4" = {
        let x_1 = c_l_std_do_term_u22a2_u2091_00_closed_10();
        let x_2 = c_l_std_do_term_u2192_u209a_00_closed_3();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2192_u209a_00_closed_5 "Std.Do.term_→ₚ_._closed_5" = {
        let x_1 = c_l_std_do_term_u2192_u209a_00_closed_4();
        let x_2 = boxed(26);
        let x_3 = boxed(25);
        let x_4 = c_l_std_do_term_u2192_u209a_00_closed_1();
        let x_5 = ctor(4, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Do.term_⇓?_=>_", module = "Std.Do.PostCond")] pub c_l_std_do_term_u21d3_x3f_x3d_x3e "Std.Do.term_⇓?_=>_" = {
        let x_1 = c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_8();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_0 "Std.Do.term_⇓?_=>_._closed_0" = {
        let x_1 = s("term_⇓?_=>_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_1 "Std.Do.term_⇓?_=>_._closed_1" = {
        let x_1 = c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_0();
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_1();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_2 "Std.Do.term_⇓?_=>_._closed_2" = {
        let x_1 = s("⇓?");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_3 "Std.Do.term_⇓?_=>_._closed_3" = {
        let x_1 = c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_4 "Std.Do.term_⇓?_=>_._closed_4" = {
        let x_1 = c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_3();
        let x_2 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_7();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_5 "Std.Do.term_⇓?_=>_._closed_5" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_14();
        let x_2 = c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_4();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_6 "Std.Do.term_⇓?_=>_._closed_6" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_17();
        let x_2 = c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_5();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_7 "Std.Do.term_⇓?_=>_._closed_7" = {
        let x_1 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_4();
        let x_2 = c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_6();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_8 "Std.Do.term_⇓?_=>_._closed_8" = {
        let x_1 = c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_7();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_do_term_u21d3_x3f_x3d_x3e_00_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Do.term_⇓_=>_", module = "Std.Do.PostCond")] pub c_l_std_do_term_u21d3_x3d_x3e "Std.Do.term_⇓_=>_" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_20();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_0 "Std.Do.term_⇓_=>_._closed_0" = {
        let x_1 = s("term_⇓_=>_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_1 "Std.Do.term_⇓_=>_._closed_1" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_0();
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_1();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_10 "Std.Do.term_⇓_=>_._closed_10" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_9();
        let x_2 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_7();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_11 "Std.Do.term_⇓_=>_._closed_11" = {
        let x_1 = s("many1");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_12 "Std.Do.term_⇓_=>_._closed_12" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_11();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_13 "Std.Do.term_⇓_=>_._closed_13" = {
        let x_1 = boxed(1024);
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_9();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_14 "Std.Do.term_⇓_=>_._closed_14" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_13();
        let x_2 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_12();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_15 "Std.Do.term_⇓_=>_._closed_15" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_14();
        let x_2 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_10();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_16 "Std.Do.term_⇓_=>_._closed_16" = {
        let x_1 = s(" => ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_17 "Std.Do.term_⇓_=>_._closed_17" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_16();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_18 "Std.Do.term_⇓_=>_._closed_18" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_17();
        let x_2 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_15();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_19 "Std.Do.term_⇓_=>_._closed_19" = {
        let x_1 = c_l_std_do_termpost_u27e8_x2c_x2c_u27e9_closed_4();
        let x_2 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_18();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_2 "Std.Do.term_⇓_=>_._closed_2" = {
        let x_1 = s("group");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_20 "Std.Do.term_⇓_=>_._closed_20" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_19();
        let x_2 = boxed(1024);
        let x_3 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_3 "Std.Do.term_⇓_=>_._closed_3" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_2();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_4 "Std.Do.term_⇓_=>_._closed_4" = {
        let x_1 = s("ppAllowUngrouped");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_5 "Std.Do.term_⇓_=>_._closed_5" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_4();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_6 "Std.Do.term_⇓_=>_._closed_6" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_5();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_7 "Std.Do.term_⇓_=>_._closed_7" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_6();
        let x_2 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_8 "Std.Do.term_⇓_=>_._closed_8" = {
        let x_1 = s("⇓");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u21d3_x3d_x3e_00_closed_9 "Std.Do.term_⇓_=>_._closed_9" = {
        let x_1 = c_l_std_do_term_u21d3_x3d_x3e_00_closed_8();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Do.term_∧ₑ_", module = "Std.Do.PostCond")] pub c_l_std_do_term_u2227_u2091 "Std.Do.term_∧ₑ_" = {
        let x_1 = c_l_std_do_term_u2227_u2091_00_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u2091_00_closed_0 "Std.Do.term_∧ₑ_._closed_0" = {
        let x_1 = s("term_∧ₑ_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u2091_00_closed_1 "Std.Do.term_∧ₑ_._closed_1" = {
        let x_1 = c_l_std_do_term_u2227_u2091_00_closed_0();
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_1();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u2091_00_closed_2 "Std.Do.term_∧ₑ_._closed_2" = {
        let x_1 = s(" ∧ₑ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u2091_00_closed_3 "Std.Do.term_∧ₑ_._closed_3" = {
        let x_1 = c_l_std_do_term_u2227_u2091_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u2091_00_closed_4 "Std.Do.term_∧ₑ_._closed_4" = {
        let x_1 = boxed(35);
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_9();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u2091_00_closed_5 "Std.Do.term_∧ₑ_._closed_5" = {
        let x_1 = c_l_std_do_term_u2227_u2091_00_closed_4();
        let x_2 = c_l_std_do_term_u2227_u2091_00_closed_3();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u2091_00_closed_6 "Std.Do.term_∧ₑ_._closed_6" = {
        let x_1 = c_l_std_do_term_u2227_u2091_00_closed_5();
        let x_2 = boxed(36);
        let x_3 = boxed(35);
        let x_4 = c_l_std_do_term_u2227_u2091_00_closed_1();
        let x_5 = ctor(4, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Do.term_∧ₚ_", module = "Std.Do.PostCond")] pub c_l_std_do_term_u2227_u209a "Std.Do.term_∧ₚ_" = {
        let x_1 = c_l_std_do_term_u2227_u209a_00_closed_5();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u209a_00_closed_0 "Std.Do.term_∧ₚ_._closed_0" = {
        let x_1 = s("term_∧ₚ_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u209a_00_closed_1 "Std.Do.term_∧ₚ_._closed_1" = {
        let x_1 = c_l_std_do_term_u2227_u209a_00_closed_0();
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_1();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u209a_00_closed_2 "Std.Do.term_∧ₚ_._closed_2" = {
        let x_1 = s(" ∧ₚ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u209a_00_closed_3 "Std.Do.term_∧ₚ_._closed_3" = {
        let x_1 = c_l_std_do_term_u2227_u209a_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u209a_00_closed_4 "Std.Do.term_∧ₚ_._closed_4" = {
        let x_1 = c_l_std_do_term_u2227_u2091_00_closed_4();
        let x_2 = c_l_std_do_term_u2227_u209a_00_closed_3();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u2227_u209a_00_closed_5 "Std.Do.term_∧ₚ_._closed_5" = {
        let x_1 = c_l_std_do_term_u2227_u209a_00_closed_4();
        let x_2 = boxed(36);
        let x_3 = boxed(35);
        let x_4 = c_l_std_do_term_u2227_u209a_00_closed_1();
        let x_5 = ctor(4, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Do.term_⊢ₑ_", module = "Std.Do.PostCond")] pub c_l_std_do_term_u22a2_u2091 "Std.Do.term_⊢ₑ_" = {
        let x_1 = c_l_std_do_term_u22a2_u2091_00_closed_12();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_0 "Std.Do.term_⊢ₑ_._closed_0" = {
        let x_1 = s("Std");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_1 "Std.Do.term_⊢ₑ_._closed_1" = {
        let x_1 = s("Do");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_10 "Std.Do.term_⊢ₑ_._closed_10" = {
        let x_1 = boxed(25);
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_9();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_11 "Std.Do.term_⊢ₑ_._closed_11" = {
        let x_1 = c_l_std_do_term_u22a2_u2091_00_closed_10();
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_7();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_12 "Std.Do.term_⊢ₑ_._closed_12" = {
        let x_1 = c_l_std_do_term_u22a2_u2091_00_closed_11();
        let x_2 = boxed(26);
        let x_3 = boxed(25);
        let x_4 = c_l_std_do_term_u22a2_u2091_00_closed_3();
        let x_5 = ctor(4, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_2 "Std.Do.term_⊢ₑ_._closed_2" = {
        let x_1 = s("term_⊢ₑ_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_3 "Std.Do.term_⊢ₑ_._closed_3" = {
        let x_1 = c_l_std_do_term_u22a2_u2091_00_closed_2();
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_1();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_4 "Std.Do.term_⊢ₑ_._closed_4" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_5 "Std.Do.term_⊢ₑ_._closed_5" = {
        let x_1 = c_l_std_do_term_u22a2_u2091_00_closed_4();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_6 "Std.Do.term_⊢ₑ_._closed_6" = {
        let x_1 = s(" ⊢ₑ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_7 "Std.Do.term_⊢ₑ_._closed_7" = {
        let x_1 = c_l_std_do_term_u22a2_u2091_00_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_8 "Std.Do.term_⊢ₑ_._closed_8" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u2091_00_closed_9 "Std.Do.term_⊢ₑ_._closed_9" = {
        let x_1 = c_l_std_do_term_u22a2_u2091_00_closed_8();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Do.term_⊢ₚ_", module = "Std.Do.PostCond")] pub c_l_std_do_term_u22a2_u209a "Std.Do.term_⊢ₚ_" = {
        let x_1 = c_l_std_do_term_u22a2_u209a_00_closed_5();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u209a_00_closed_0 "Std.Do.term_⊢ₚ_._closed_0" = {
        let x_1 = s("term_⊢ₚ_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u209a_00_closed_1 "Std.Do.term_⊢ₚ_._closed_1" = {
        let x_1 = c_l_std_do_term_u22a2_u209a_00_closed_0();
        let x_2 = c_l_std_do_term_u22a2_u2091_00_closed_1();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u209a_00_closed_2 "Std.Do.term_⊢ₚ_._closed_2" = {
        let x_1 = s(" ⊢ₚ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u209a_00_closed_3 "Std.Do.term_⊢ₚ_._closed_3" = {
        let x_1 = c_l_std_do_term_u22a2_u209a_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u209a_00_closed_4 "Std.Do.term_⊢ₚ_._closed_4" = {
        let x_1 = c_l_std_do_term_u22a2_u2091_00_closed_10();
        let x_2 = c_l_std_do_term_u22a2_u209a_00_closed_3();
        let x_3 = c_l_std_do_term_u22a2_u2091_00_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_std_do_term_u22a2_u209a_00_closed_5 "Std.Do.term_⊢ₚ_._closed_5" = {
        let x_1 = c_l_std_do_term_u22a2_u209a_00_closed_4();
        let x_2 = boxed(26);
        let x_3 = boxed(25);
        let x_4 = c_l_std_do_term_u22a2_u209a_00_closed_1();
        let x_5 = ctor(4, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
}
