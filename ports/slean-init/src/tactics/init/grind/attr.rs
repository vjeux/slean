//! The closed constants of the Lean module this file stands for (spec 016).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::global! {
        pub static G_L_LEAN_PARSER_TACTIC_SIMPPOST: lean_obj::Obj = "l_Lean_Parser_Tactic_simpPost";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPPRE: lean_obj::Obj = "l_Lean_Parser_Tactic_simpPre";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grind", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grind "Lean.Parser.Attr.grind" = { c_l_lean_parser_attr_grind_closed_6() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_closed_0 "Lean.Parser.Attr.grind._closed_0" = { s("grind") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_closed_1 "Lean.Parser.Attr.grind._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grind_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_closed_2 "Lean.Parser.Attr.grind._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grind_closed_0();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_closed_3 "Lean.Parser.Attr.grind._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grindmod();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_7();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_closed_4 "Lean.Parser.Attr.grind._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grind_closed_3();
        let x_2 = c_l_lean_parser_attr_grindeq_closed_5();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_closed_5 "Lean.Parser.Attr.grind._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grind_closed_4();
        let x_2 = c_l_lean_parser_attr_grind_closed_2();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_closed_6 "Lean.Parser.Attr.grind._closed_6" = {
        let x_1 = c_l_lean_parser_attr_grind_closed_5();
        let x_2 = nat(1022);
        let x_3 = c_l_lean_parser_attr_grind_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grind!", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grind_x21 "Lean.Parser.Attr.grind!" = { c_l_lean_parser_attr_grind_x21_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x21_closed_0 "Lean.Parser.Attr.grind!._closed_0" = { s("grind!") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x21_closed_1 "Lean.Parser.Attr.grind!._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grind_x21_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x21_closed_2 "Lean.Parser.Attr.grind!._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grind_x21_closed_0();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x21_closed_3 "Lean.Parser.Attr.grind!._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grind_closed_4();
        let x_2 = c_l_lean_parser_attr_grind_x21_closed_2();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x21_closed_4 "Lean.Parser.Attr.grind!._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grind_x21_closed_3();
        let x_2 = nat(1022);
        let x_3 = c_l_lean_parser_attr_grind_x21_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grind!?", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grind_x21_x3f "Lean.Parser.Attr.grind!?" = { c_l_lean_parser_attr_grind_x21_x3f_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x21_x3f_closed_0 "Lean.Parser.Attr.grind!?._closed_0" = { s("grind!?") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x21_x3f_closed_1 "Lean.Parser.Attr.grind!?._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grind_x21_x3f_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x21_x3f_closed_2 "Lean.Parser.Attr.grind!?._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grind_x21_x3f_closed_0();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x21_x3f_closed_3 "Lean.Parser.Attr.grind!?._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grind_closed_4();
        let x_2 = c_l_lean_parser_attr_grind_x21_x3f_closed_2();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x21_x3f_closed_4 "Lean.Parser.Attr.grind!?._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grind_x21_x3f_closed_3();
        let x_2 = nat(1022);
        let x_3 = c_l_lean_parser_attr_grind_x21_x3f_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grind?", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grind_x3f "Lean.Parser.Attr.grind?" = { c_l_lean_parser_attr_grind_x3f_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x3f_closed_0 "Lean.Parser.Attr.grind?._closed_0" = { s("grind?") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x3f_closed_1 "Lean.Parser.Attr.grind?._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grind_x3f_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x3f_closed_2 "Lean.Parser.Attr.grind?._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grind_x3f_closed_0();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x3f_closed_3 "Lean.Parser.Attr.grind?._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grind_closed_4();
        let x_2 = c_l_lean_parser_attr_grind_x3f_closed_2();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grind_x3f_closed_4 "Lean.Parser.Attr.grind?._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grind_x3f_closed_3();
        let x_2 = nat(1022);
        let x_3 = c_l_lean_parser_attr_grind_x3f_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindBwd", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindbwd "Lean.Parser.Attr.grindBwd" = { c_l_lean_parser_attr_grindbwd_closed_10() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_0 "Lean.Parser.Attr.grindBwd._closed_0" = { s("grindBwd") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_1 "Lean.Parser.Attr.grindBwd._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindbwd_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_2 "Lean.Parser.Attr.grindBwd._closed_2" = { s("token") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_3 "Lean.Parser.Attr.grindBwd._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_8();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_4 "Lean.Parser.Attr.grindBwd._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_9();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_3();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_8();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_5 "Lean.Parser.Attr.grindBwd._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_13();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_6 "Lean.Parser.Attr.grindBwd._closed_6" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_14();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_5();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_13();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_7 "Lean.Parser.Attr.grindBwd._closed_7" = {
        let x_1 = c_l_lean_parser_attr_grindbwd_closed_6();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_4();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_8 "Lean.Parser.Attr.grindBwd._closed_8" = {
        let x_1 = c_l_lean_parser_attr_grindbwd_closed_7();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_9 "Lean.Parser.Attr.grindBwd._closed_9" = {
        let x_1 = c_l_lean_parser_attr_grindeq_closed_6();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_8();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindbwd_closed_10 "Lean.Parser.Attr.grindBwd._closed_10" = {
        let x_1 = c_l_lean_parser_attr_grindbwd_closed_9();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_1();
        let x_3 = c_l_lean_parser_attr_grindbwd_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindCases", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindcases "Lean.Parser.Attr.grindCases" = { c_l_lean_parser_attr_grindcases_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcases_closed_0 "Lean.Parser.Attr.grindCases._closed_0" = { s("grindCases") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcases_closed_1 "Lean.Parser.Attr.grindCases._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindcases_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcases_closed_2 "Lean.Parser.Attr.grindCases._closed_2" = { s("cases") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcases_closed_3 "Lean.Parser.Attr.grindCases._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindcases_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcases_closed_4 "Lean.Parser.Attr.grindCases._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindcases_closed_3();
        let x_2 = c_l_lean_parser_attr_grindcases_closed_1();
        let x_3 = c_l_lean_parser_attr_grindcases_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindCasesEager", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindcaseseager "Lean.Parser.Attr.grindCasesEager" = { c_l_lean_parser_attr_grindcaseseager_closed_6() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcaseseager_closed_0 "Lean.Parser.Attr.grindCasesEager._closed_0" = { s("grindCasesEager") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcaseseager_closed_1 "Lean.Parser.Attr.grindCasesEager._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindcaseseager_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcaseseager_closed_2 "Lean.Parser.Attr.grindCasesEager._closed_2" = { s("eager") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcaseseager_closed_3 "Lean.Parser.Attr.grindCasesEager._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindcaseseager_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcaseseager_closed_4 "Lean.Parser.Attr.grindCasesEager._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindcaseseager_closed_3();
        let x_2 = c_l_lean_parser_attr_grindcases_closed_3();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcaseseager_closed_5 "Lean.Parser.Attr.grindCasesEager._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grindcaseseager_closed_4();
        let x_2 = c_l_lean_parser_attr_grindeqrhs_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindcaseseager_closed_6 "Lean.Parser.Attr.grindCasesEager._closed_6" = {
        let x_1 = c_l_lean_parser_attr_grindcaseseager_closed_5();
        let x_2 = c_l_lean_parser_attr_grindcaseseager_closed_1();
        let x_3 = c_l_lean_parser_attr_grindcaseseager_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindDef", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grinddef "Lean.Parser.Attr.grindDef" = { c_l_lean_parser_attr_grinddef_closed_13() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_0 "Lean.Parser.Attr.grindDef._closed_0" = { s("grindDef") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_1 "Lean.Parser.Attr.grindDef._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grinddef_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_2 "Lean.Parser.Attr.grindDef._closed_2" = { s(".") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_3 "Lean.Parser.Attr.grindDef._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grinddef_closed_2();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_4 "Lean.Parser.Attr.grindDef._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grinddef_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_5 "Lean.Parser.Attr.grindDef._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grinddef_closed_4();
        let x_2 = c_l_lean_parser_attr_grinddef_closed_3();
        let x_3 = c_l_lean_parser_attr_grinddef_closed_2();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_6 "Lean.Parser.Attr.grindDef._closed_6" = { s("·") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_7 "Lean.Parser.Attr.grindDef._closed_7" = {
        let x_1 = c_l_lean_parser_attr_grinddef_closed_6();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_8 "Lean.Parser.Attr.grindDef._closed_8" = {
        let x_1 = c_l_lean_parser_attr_grinddef_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_9 "Lean.Parser.Attr.grindDef._closed_9" = {
        let x_1 = c_l_lean_parser_attr_grinddef_closed_8();
        let x_2 = c_l_lean_parser_attr_grinddef_closed_7();
        let x_3 = c_l_lean_parser_attr_grinddef_closed_6();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_10 "Lean.Parser.Attr.grindDef._closed_10" = {
        let x_1 = c_l_lean_parser_attr_grinddef_closed_9();
        let x_2 = c_l_lean_parser_attr_grinddef_closed_5();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_11 "Lean.Parser.Attr.grindDef._closed_11" = {
        let x_1 = c_l_lean_parser_attr_grinddef_closed_10();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_12 "Lean.Parser.Attr.grindDef._closed_12" = {
        let x_1 = c_l_lean_parser_attr_grindeq_closed_6();
        let x_2 = c_l_lean_parser_attr_grinddef_closed_11();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grinddef_closed_13 "Lean.Parser.Attr.grindDef._closed_13" = {
        let x_1 = c_l_lean_parser_attr_grinddef_closed_12();
        let x_2 = c_l_lean_parser_attr_grinddef_closed_1();
        let x_3 = c_l_lean_parser_attr_grinddef_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindEq", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindeq "Lean.Parser.Attr.grindEq" = { c_l_lean_parser_attr_grindeq_closed_8() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_0 "Lean.Parser.Attr.grindEq._closed_0" = { s("grindEq") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_1 "Lean.Parser.Attr.grindEq._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindeq_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_2 "Lean.Parser.Attr.grindEq._closed_2" = { s("=") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_3 "Lean.Parser.Attr.grindEq._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grindeq_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_4 "Lean.Parser.Attr.grindEq._closed_4" = { s("optional") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_5 "Lean.Parser.Attr.grindEq._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grindeq_closed_4();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_6 "Lean.Parser.Attr.grindEq._closed_6" = {
        let x_1 = c_l_lean_parser_attr_grindgen();
        let x_2 = c_l_lean_parser_attr_grindeq_closed_5();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_7 "Lean.Parser.Attr.grindEq._closed_7" = {
        let x_1 = c_l_lean_parser_attr_grindeq_closed_6();
        let x_2 = c_l_lean_parser_attr_grindeq_closed_3();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeq_closed_8 "Lean.Parser.Attr.grindEq._closed_8" = {
        let x_1 = c_l_lean_parser_attr_grindeq_closed_7();
        let x_2 = c_l_lean_parser_attr_grindeq_closed_1();
        let x_3 = c_l_lean_parser_attr_grindeq_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindEqBoth", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindeqboth "Lean.Parser.Attr.grindEqBoth" = { c_l_lean_parser_attr_grindeqboth_closed_6() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqboth_closed_0 "Lean.Parser.Attr.grindEqBoth._closed_0" = { s("grindEqBoth") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqboth_closed_1 "Lean.Parser.Attr.grindEqBoth._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindeqboth_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqboth_closed_2 "Lean.Parser.Attr.grindEqBoth._closed_2" = {
        let x_1 = c_l_lean_parser_attr_grindeq_closed_3();
        let x_2 = c_l_lean_parser_attr_grindeqrhs_closed_5();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqboth_closed_3 "Lean.Parser.Attr.grindEqBoth._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grindeqrhs_closed_5();
        let x_2 = c_l_lean_parser_attr_grindeqboth_closed_2();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqboth_closed_4 "Lean.Parser.Attr.grindEqBoth._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindeqboth_closed_3();
        let x_2 = c_l_lean_parser_attr_grindeqrhs_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqboth_closed_5 "Lean.Parser.Attr.grindEqBoth._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grindeq_closed_6();
        let x_2 = c_l_lean_parser_attr_grindeqboth_closed_4();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqboth_closed_6 "Lean.Parser.Attr.grindEqBoth._closed_6" = {
        let x_1 = c_l_lean_parser_attr_grindeqboth_closed_5();
        let x_2 = c_l_lean_parser_attr_grindeqboth_closed_1();
        let x_3 = c_l_lean_parser_attr_grindeqboth_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindEqBwd", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindeqbwd "Lean.Parser.Attr.grindEqBwd" = { c_l_lean_parser_attr_grindeqbwd_closed_20() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_0 "Lean.Parser.Attr.grindEqBwd._closed_0" = { s("grindEqBwd") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_1 "Lean.Parser.Attr.grindEqBwd._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_2 "Lean.Parser.Attr.grindEqBwd._closed_2" = { s("patternIgnore") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_3 "Lean.Parser.Attr.grindEqBwd._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_2();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_4 "Lean.Parser.Attr.grindEqBwd._closed_4" = { s("orelse") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_5 "Lean.Parser.Attr.grindEqBwd._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_4();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_6 "Lean.Parser.Attr.grindEqBwd._closed_6" = { s("group") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_7 "Lean.Parser.Attr.grindEqBwd._closed_7" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_6();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_8 "Lean.Parser.Attr.grindEqBwd._closed_8" = { s("←") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_9 "Lean.Parser.Attr.grindEqBwd._closed_9" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_8();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_10 "Lean.Parser.Attr.grindEqBwd._closed_10" = {
        let x_1 = c_l_lean_parser_attr_grindeq_closed_3();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_9();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_11 "Lean.Parser.Attr.grindEqBwd._closed_11" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_10();
        let x_2 = c_l_lean_parser_attr_grindeqrhs_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_12 "Lean.Parser.Attr.grindEqBwd._closed_12" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_11();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_7();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_13 "Lean.Parser.Attr.grindEqBwd._closed_13" = { s("<-") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_14 "Lean.Parser.Attr.grindEqBwd._closed_14" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_13();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_15 "Lean.Parser.Attr.grindEqBwd._closed_15" = {
        let x_1 = c_l_lean_parser_attr_grindeq_closed_3();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_14();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_16 "Lean.Parser.Attr.grindEqBwd._closed_16" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_15();
        let x_2 = c_l_lean_parser_attr_grindeqrhs_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_17 "Lean.Parser.Attr.grindEqBwd._closed_17" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_16();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_7();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_18 "Lean.Parser.Attr.grindEqBwd._closed_18" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_17();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_12();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_19 "Lean.Parser.Attr.grindEqBwd._closed_19" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_18();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqbwd_closed_20 "Lean.Parser.Attr.grindEqBwd._closed_20" = {
        let x_1 = c_l_lean_parser_attr_grindeqbwd_closed_19();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_1();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindEqRhs", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindeqrhs "Lean.Parser.Attr.grindEqRhs" = { c_l_lean_parser_attr_grindeqrhs_closed_9() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_0 "Lean.Parser.Attr.grindEqRhs._closed_0" = { s("grindEqRhs") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_1 "Lean.Parser.Attr.grindEqRhs._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindeqrhs_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_2 "Lean.Parser.Attr.grindEqRhs._closed_2" = { s("atomic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_3 "Lean.Parser.Attr.grindEqRhs._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grindeqrhs_closed_2();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_4 "Lean.Parser.Attr.grindEqRhs._closed_4" = { s("_") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_5 "Lean.Parser.Attr.grindEqRhs._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grindeqrhs_closed_4();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_6 "Lean.Parser.Attr.grindEqRhs._closed_6" = {
        let x_1 = c_l_lean_parser_attr_grindeqrhs_closed_5();
        let x_2 = c_l_lean_parser_attr_grindeq_closed_3();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_7 "Lean.Parser.Attr.grindEqRhs._closed_7" = {
        let x_1 = c_l_lean_parser_attr_grindeqrhs_closed_6();
        let x_2 = c_l_lean_parser_attr_grindeqrhs_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_8 "Lean.Parser.Attr.grindEqRhs._closed_8" = {
        let x_1 = c_l_lean_parser_attr_grindeq_closed_6();
        let x_2 = c_l_lean_parser_attr_grindeqrhs_closed_7();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindeqrhs_closed_9 "Lean.Parser.Attr.grindEqRhs._closed_9" = {
        let x_1 = c_l_lean_parser_attr_grindeqrhs_closed_8();
        let x_2 = c_l_lean_parser_attr_grindeqrhs_closed_1();
        let x_3 = c_l_lean_parser_attr_grindeqrhs_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindExt", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindext "Lean.Parser.Attr.grindExt" = { c_l_lean_parser_attr_grindext_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindext_closed_0 "Lean.Parser.Attr.grindExt._closed_0" = { s("grindExt") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindext_closed_1 "Lean.Parser.Attr.grindExt._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindext_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindext_closed_2 "Lean.Parser.Attr.grindExt._closed_2" = { s("ext") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindext_closed_3 "Lean.Parser.Attr.grindExt._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindext_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindext_closed_4 "Lean.Parser.Attr.grindExt._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindext_closed_3();
        let x_2 = c_l_lean_parser_attr_grindext_closed_1();
        let x_3 = c_l_lean_parser_attr_grindext_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindFunCC", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindfuncc "Lean.Parser.Attr.grindFunCC" = { c_l_lean_parser_attr_grindfuncc_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfuncc_closed_0 "Lean.Parser.Attr.grindFunCC._closed_0" = { s("grindFunCC") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfuncc_closed_1 "Lean.Parser.Attr.grindFunCC._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindfuncc_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfuncc_closed_2 "Lean.Parser.Attr.grindFunCC._closed_2" = { s("funCC") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfuncc_closed_3 "Lean.Parser.Attr.grindFunCC._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindfuncc_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfuncc_closed_4 "Lean.Parser.Attr.grindFunCC._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindfuncc_closed_3();
        let x_2 = c_l_lean_parser_attr_grindfuncc_closed_1();
        let x_3 = c_l_lean_parser_attr_grindfuncc_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindFwd", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindfwd "Lean.Parser.Attr.grindFwd" = { c_l_lean_parser_attr_grindfwd_closed_12() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_0 "Lean.Parser.Attr.grindFwd._closed_0" = { s("grindFwd") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_1 "Lean.Parser.Attr.grindFwd._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindfwd_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_2 "Lean.Parser.Attr.grindFwd._closed_2" = { s("→") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_3 "Lean.Parser.Attr.grindFwd._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grindfwd_closed_2();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_4 "Lean.Parser.Attr.grindFwd._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindfwd_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_5 "Lean.Parser.Attr.grindFwd._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grindfwd_closed_4();
        let x_2 = c_l_lean_parser_attr_grindfwd_closed_3();
        let x_3 = c_l_lean_parser_attr_grindfwd_closed_2();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_6 "Lean.Parser.Attr.grindFwd._closed_6" = { s("->") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_7 "Lean.Parser.Attr.grindFwd._closed_7" = {
        let x_1 = c_l_lean_parser_attr_grindfwd_closed_6();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_8 "Lean.Parser.Attr.grindFwd._closed_8" = {
        let x_1 = c_l_lean_parser_attr_grindfwd_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_9 "Lean.Parser.Attr.grindFwd._closed_9" = {
        let x_1 = c_l_lean_parser_attr_grindfwd_closed_8();
        let x_2 = c_l_lean_parser_attr_grindfwd_closed_7();
        let x_3 = c_l_lean_parser_attr_grindfwd_closed_6();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_10 "Lean.Parser.Attr.grindFwd._closed_10" = {
        let x_1 = c_l_lean_parser_attr_grindfwd_closed_9();
        let x_2 = c_l_lean_parser_attr_grindfwd_closed_5();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_11 "Lean.Parser.Attr.grindFwd._closed_11" = {
        let x_1 = c_l_lean_parser_attr_grindfwd_closed_10();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindfwd_closed_12 "Lean.Parser.Attr.grindFwd._closed_12" = {
        let x_1 = c_l_lean_parser_attr_grindfwd_closed_11();
        let x_2 = c_l_lean_parser_attr_grindfwd_closed_1();
        let x_3 = c_l_lean_parser_attr_grindfwd_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindGen", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindgen "Lean.Parser.Attr.grindGen" = { c_l_lean_parser_attr_grindgen_closed_11() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_0 "Lean.Parser.Attr.grindGen._closed_0" = { s("grindGen") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_1 "Lean.Parser.Attr.grindGen._closed_1" = { s("Attr") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_2 "Lean.Parser.Attr.grindGen._closed_2" = {
        let x_1 = c_l_lean_parser_attr_grindgen_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_3 "Lean.Parser.Attr.grindGen._closed_3" = { s("andthen") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_4 "Lean.Parser.Attr.grindGen._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindgen_closed_3();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_5 "Lean.Parser.Attr.grindGen._closed_5" = { s("ppSpace") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_6 "Lean.Parser.Attr.grindGen._closed_6" = {
        let x_1 = c_l_lean_parser_attr_grindgen_closed_5();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_7 "Lean.Parser.Attr.grindGen._closed_7" = {
        let x_1 = c_l_lean_parser_attr_grindgen_closed_6();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_8 "Lean.Parser.Attr.grindGen._closed_8" = { s("gen") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_9 "Lean.Parser.Attr.grindGen._closed_9" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindgen_closed_8();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_10 "Lean.Parser.Attr.grindGen._closed_10" = {
        let x_1 = c_l_lean_parser_attr_grindgen_closed_9();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_7();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindgen_closed_11 "Lean.Parser.Attr.grindGen._closed_11" = {
        let x_1 = c_l_lean_parser_attr_grindgen_closed_10();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_2();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindHom", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindhom "Lean.Parser.Attr.grindHom" = { c_l_lean_parser_attr_grindhom_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhom_closed_0 "Lean.Parser.Attr.grindHom._closed_0" = { s("grindHom") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhom_closed_1 "Lean.Parser.Attr.grindHom._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindhom_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhom_closed_2 "Lean.Parser.Attr.grindHom._closed_2" = { s("hom") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhom_closed_3 "Lean.Parser.Attr.grindHom._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindhom_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhom_closed_4 "Lean.Parser.Attr.grindHom._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindhom_closed_3();
        let x_2 = c_l_lean_parser_attr_grindhom_closed_1();
        let x_3 = c_l_lean_parser_attr_grindhom_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindHomPred", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindhompred "Lean.Parser.Attr.grindHomPred" = { c_l_lean_parser_attr_grindhompred_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhompred_closed_0 "Lean.Parser.Attr.grindHomPred._closed_0" = { s("grindHomPred") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhompred_closed_1 "Lean.Parser.Attr.grindHomPred._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindhompred_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhompred_closed_2 "Lean.Parser.Attr.grindHomPred._closed_2" = { s("hom_pred") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhompred_closed_3 "Lean.Parser.Attr.grindHomPred._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindhompred_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindhompred_closed_4 "Lean.Parser.Attr.grindHomPred._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindhompred_closed_3();
        let x_2 = c_l_lean_parser_attr_grindhompred_closed_1();
        let x_3 = c_l_lean_parser_attr_grindhompred_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindInj", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindinj "Lean.Parser.Attr.grindInj" = { c_l_lean_parser_attr_grindinj_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindinj_closed_0 "Lean.Parser.Attr.grindInj._closed_0" = { s("grindInj") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindinj_closed_1 "Lean.Parser.Attr.grindInj._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindinj_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindinj_closed_2 "Lean.Parser.Attr.grindInj._closed_2" = { s("inj") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindinj_closed_3 "Lean.Parser.Attr.grindInj._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindinj_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindinj_closed_4 "Lean.Parser.Attr.grindInj._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindinj_closed_3();
        let x_2 = c_l_lean_parser_attr_grindinj_closed_1();
        let x_3 = c_l_lean_parser_attr_grindinj_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindIntro", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindintro "Lean.Parser.Attr.grindIntro" = { c_l_lean_parser_attr_grindintro_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindintro_closed_0 "Lean.Parser.Attr.grindIntro._closed_0" = { s("grindIntro") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindintro_closed_1 "Lean.Parser.Attr.grindIntro._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindintro_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindintro_closed_2 "Lean.Parser.Attr.grindIntro._closed_2" = { s("intro") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindintro_closed_3 "Lean.Parser.Attr.grindIntro._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindintro_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindintro_closed_4 "Lean.Parser.Attr.grindIntro._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindintro_closed_3();
        let x_2 = c_l_lean_parser_attr_grindintro_closed_1();
        let x_3 = c_l_lean_parser_attr_grindintro_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindLR", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindlr "Lean.Parser.Attr.grindLR" = { c_l_lean_parser_attr_grindlr_closed_12() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_0 "Lean.Parser.Attr.grindLR._closed_0" = { s("grindLR") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_1 "Lean.Parser.Attr.grindLR._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindlr_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_2 "Lean.Parser.Attr.grindLR._closed_2" = { s("⇒") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_3 "Lean.Parser.Attr.grindLR._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grindlr_closed_2();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_4 "Lean.Parser.Attr.grindLR._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindlr_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_5 "Lean.Parser.Attr.grindLR._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grindlr_closed_4();
        let x_2 = c_l_lean_parser_attr_grindlr_closed_3();
        let x_3 = c_l_lean_parser_attr_grindlr_closed_2();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_6 "Lean.Parser.Attr.grindLR._closed_6" = { s("=>") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_7 "Lean.Parser.Attr.grindLR._closed_7" = {
        let x_1 = c_l_lean_parser_attr_grindlr_closed_6();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_8 "Lean.Parser.Attr.grindLR._closed_8" = {
        let x_1 = c_l_lean_parser_attr_grindlr_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_9 "Lean.Parser.Attr.grindLR._closed_9" = {
        let x_1 = c_l_lean_parser_attr_grindlr_closed_8();
        let x_2 = c_l_lean_parser_attr_grindlr_closed_7();
        let x_3 = c_l_lean_parser_attr_grindlr_closed_6();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_10 "Lean.Parser.Attr.grindLR._closed_10" = {
        let x_1 = c_l_lean_parser_attr_grindlr_closed_9();
        let x_2 = c_l_lean_parser_attr_grindlr_closed_5();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_11 "Lean.Parser.Attr.grindLR._closed_11" = {
        let x_1 = c_l_lean_parser_attr_grindlr_closed_10();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindlr_closed_12 "Lean.Parser.Attr.grindLR._closed_12" = {
        let x_1 = c_l_lean_parser_attr_grindlr_closed_11();
        let x_2 = c_l_lean_parser_attr_grindlr_closed_1();
        let x_3 = c_l_lean_parser_attr_grindlr_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindMod", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindmod "Lean.Parser.Attr.grindMod" = { c_l_lean_parser_attr_grindmod_closed_23() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_0 "Lean.Parser.Attr.grindMod._closed_0" = { s("grindMod") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_1 "Lean.Parser.Attr.grindMod._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_2 "Lean.Parser.Attr.grindMod._closed_2" = {
        let x_1 = c_l_lean_parser_attr_grinddef();
        let x_2 = c_l_lean_parser_attr_grindunfold();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_3 "Lean.Parser.Attr.grindMod._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_2();
        let x_2 = c_l_lean_parser_attr_grindnorm();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_4 "Lean.Parser.Attr.grindMod._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_3();
        let x_2 = c_l_lean_parser_attr_grindhom();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_5 "Lean.Parser.Attr.grindMod._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_4();
        let x_2 = c_l_lean_parser_attr_grindhompred();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_6 "Lean.Parser.Attr.grindMod._closed_6" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_5();
        let x_2 = c_l_lean_parser_attr_grindfuncc();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_7 "Lean.Parser.Attr.grindMod._closed_7" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_6();
        let x_2 = c_l_lean_parser_attr_grindinj();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_8 "Lean.Parser.Attr.grindMod._closed_8" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_7();
        let x_2 = c_l_lean_parser_attr_grindsym();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_9 "Lean.Parser.Attr.grindMod._closed_9" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_8();
        let x_2 = c_l_lean_parser_attr_grindgen();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_10 "Lean.Parser.Attr.grindMod._closed_10" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_9();
        let x_2 = c_l_lean_parser_attr_grindext();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_11 "Lean.Parser.Attr.grindMod._closed_11" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_10();
        let x_2 = c_l_lean_parser_attr_grindintro();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_12 "Lean.Parser.Attr.grindMod._closed_12" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_11();
        let x_2 = c_l_lean_parser_attr_grindcases();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_13 "Lean.Parser.Attr.grindMod._closed_13" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_12();
        let x_2 = c_l_lean_parser_attr_grindcaseseager();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_14 "Lean.Parser.Attr.grindMod._closed_14" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_13();
        let x_2 = c_l_lean_parser_attr_grindusr();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_15 "Lean.Parser.Attr.grindMod._closed_15" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_14();
        let x_2 = c_l_lean_parser_attr_grindlr();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_16 "Lean.Parser.Attr.grindMod._closed_16" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_15();
        let x_2 = c_l_lean_parser_attr_grindrl();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_17 "Lean.Parser.Attr.grindMod._closed_17" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_16();
        let x_2 = c_l_lean_parser_attr_grindfwd();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_18 "Lean.Parser.Attr.grindMod._closed_18" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_17();
        let x_2 = c_l_lean_parser_attr_grindbwd();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_19 "Lean.Parser.Attr.grindMod._closed_19" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_18();
        let x_2 = c_l_lean_parser_attr_grindeqbwd();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_20 "Lean.Parser.Attr.grindMod._closed_20" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_19();
        let x_2 = c_l_lean_parser_attr_grindeq();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_21 "Lean.Parser.Attr.grindMod._closed_21" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_20();
        let x_2 = c_l_lean_parser_attr_grindeqrhs();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_22 "Lean.Parser.Attr.grindMod._closed_22" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_21();
        let x_2 = c_l_lean_parser_attr_grindeqboth();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindmod_closed_23 "Lean.Parser.Attr.grindMod._closed_23" = {
        let x_1 = c_l_lean_parser_attr_grindmod_closed_22();
        let x_2 = c_l_lean_parser_attr_grindmod_closed_1();
        let x_3 = c_l_lean_parser_attr_grindmod_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindNorm", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindnorm "Lean.Parser.Attr.grindNorm" = { c_l_lean_parser_attr_grindnorm_closed_19() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_0 "Lean.Parser.Attr.grindNorm._closed_0" = { s("grindNorm") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_1 "Lean.Parser.Attr.grindNorm._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_2 "Lean.Parser.Attr.grindNorm._closed_2" = { s("norm") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_3 "Lean.Parser.Attr.grindNorm._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindnorm_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_4 "Lean.Parser.Attr.grindNorm._closed_4" = {
        let x_1 = G_L_LEAN_PARSER_TACTIC_SIMPPOST.get().clone();
        let x_2 = G_L_LEAN_PARSER_TACTIC_SIMPPRE.get().clone();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_5 "Lean.Parser.Attr.grindNorm._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_4();
        let x_2 = c_l_lean_parser_attr_grindeq_closed_5();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_6 "Lean.Parser.Attr.grindNorm._closed_6" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_5();
        let x_2 = c_l_lean_parser_attr_grindnorm_closed_3();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_7 "Lean.Parser.Attr.grindNorm._closed_7" = { s(" ←") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_8 "Lean.Parser.Attr.grindNorm._closed_8" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_7();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_9 "Lean.Parser.Attr.grindNorm._closed_9" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_7();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_10 "Lean.Parser.Attr.grindNorm._closed_10" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_9();
        let x_2 = c_l_lean_parser_attr_grindnorm_closed_8();
        let x_3 = c_l_lean_parser_attr_grindnorm_closed_7();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_11 "Lean.Parser.Attr.grindNorm._closed_11" = { s(" <-") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_12 "Lean.Parser.Attr.grindNorm._closed_12" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_11();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_13 "Lean.Parser.Attr.grindNorm._closed_13" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_11();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_14 "Lean.Parser.Attr.grindNorm._closed_14" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_13();
        let x_2 = c_l_lean_parser_attr_grindnorm_closed_12();
        let x_3 = c_l_lean_parser_attr_grindnorm_closed_11();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_15 "Lean.Parser.Attr.grindNorm._closed_15" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_14();
        let x_2 = c_l_lean_parser_attr_grindnorm_closed_10();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_16 "Lean.Parser.Attr.grindNorm._closed_16" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_15();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_17 "Lean.Parser.Attr.grindNorm._closed_17" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_16();
        let x_2 = c_l_lean_parser_attr_grindeq_closed_5();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_18 "Lean.Parser.Attr.grindNorm._closed_18" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_17();
        let x_2 = c_l_lean_parser_attr_grindnorm_closed_6();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindnorm_closed_19 "Lean.Parser.Attr.grindNorm._closed_19" = {
        let x_1 = c_l_lean_parser_attr_grindnorm_closed_18();
        let x_2 = c_l_lean_parser_attr_grindnorm_closed_1();
        let x_3 = c_l_lean_parser_attr_grindnorm_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindRL", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindrl "Lean.Parser.Attr.grindRL" = { c_l_lean_parser_attr_grindrl_closed_12() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_0 "Lean.Parser.Attr.grindRL._closed_0" = { s("grindRL") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_1 "Lean.Parser.Attr.grindRL._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindrl_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_2 "Lean.Parser.Attr.grindRL._closed_2" = { s("⇐") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_3 "Lean.Parser.Attr.grindRL._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grindrl_closed_2();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_4 "Lean.Parser.Attr.grindRL._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindrl_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_5 "Lean.Parser.Attr.grindRL._closed_5" = {
        let x_1 = c_l_lean_parser_attr_grindrl_closed_4();
        let x_2 = c_l_lean_parser_attr_grindrl_closed_3();
        let x_3 = c_l_lean_parser_attr_grindrl_closed_2();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_6 "Lean.Parser.Attr.grindRL._closed_6" = { s("<=") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_7 "Lean.Parser.Attr.grindRL._closed_7" = {
        let x_1 = c_l_lean_parser_attr_grindrl_closed_6();
        let x_2 = c_l_lean_parser_attr_grindbwd_closed_2();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_8 "Lean.Parser.Attr.grindRL._closed_8" = {
        let x_1 = c_l_lean_parser_attr_grindrl_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_9 "Lean.Parser.Attr.grindRL._closed_9" = {
        let x_1 = c_l_lean_parser_attr_grindrl_closed_8();
        let x_2 = c_l_lean_parser_attr_grindrl_closed_7();
        let x_3 = c_l_lean_parser_attr_grindrl_closed_6();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_10 "Lean.Parser.Attr.grindRL._closed_10" = {
        let x_1 = c_l_lean_parser_attr_grindrl_closed_9();
        let x_2 = c_l_lean_parser_attr_grindrl_closed_5();
        let x_3 = c_l_lean_parser_attr_grindeqbwd_closed_5();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_11 "Lean.Parser.Attr.grindRL._closed_11" = {
        let x_1 = c_l_lean_parser_attr_grindrl_closed_10();
        let x_2 = c_l_lean_parser_attr_grindeqbwd_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindrl_closed_12 "Lean.Parser.Attr.grindRL._closed_12" = {
        let x_1 = c_l_lean_parser_attr_grindrl_closed_11();
        let x_2 = c_l_lean_parser_attr_grindrl_closed_1();
        let x_3 = c_l_lean_parser_attr_grindrl_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindSym", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindsym "Lean.Parser.Attr.grindSym" = { c_l_lean_parser_attr_grindsym_closed_9() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindsym_closed_0 "Lean.Parser.Attr.grindSym._closed_0" = { s("grindSym") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindsym_closed_1 "Lean.Parser.Attr.grindSym._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindsym_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindsym_closed_2 "Lean.Parser.Attr.grindSym._closed_2" = { s("symbol") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindsym_closed_3 "Lean.Parser.Attr.grindSym._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindsym_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindsym_closed_4 "Lean.Parser.Attr.grindSym._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindgen_closed_7();
        let x_2 = c_l_lean_parser_attr_grindsym_closed_3();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindsym_closed_5 "Lean.Parser.Attr.grindSym._closed_5" = { s("prio") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindsym_closed_6 "Lean.Parser.Attr.grindSym._closed_6" = {
        let x_1 = c_l_lean_parser_attr_grindsym_closed_5();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindsym_closed_7 "Lean.Parser.Attr.grindSym._closed_7" = {
        let x_1 = nat(0);
        let x_2 = c_l_lean_parser_attr_grindsym_closed_6();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindsym_closed_8 "Lean.Parser.Attr.grindSym._closed_8" = {
        let x_1 = c_l_lean_parser_attr_grindsym_closed_7();
        let x_2 = c_l_lean_parser_attr_grindsym_closed_4();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindsym_closed_9 "Lean.Parser.Attr.grindSym._closed_9" = {
        let x_1 = c_l_lean_parser_attr_grindsym_closed_8();
        let x_2 = c_l_lean_parser_attr_grindsym_closed_1();
        let x_3 = c_l_lean_parser_attr_grindsym_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindUnfold", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindunfold "Lean.Parser.Attr.grindUnfold" = { c_l_lean_parser_attr_grindunfold_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindunfold_closed_0 "Lean.Parser.Attr.grindUnfold._closed_0" = { s("grindUnfold") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindunfold_closed_1 "Lean.Parser.Attr.grindUnfold._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindunfold_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindunfold_closed_2 "Lean.Parser.Attr.grindUnfold._closed_2" = { s("unfold") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindunfold_closed_3 "Lean.Parser.Attr.grindUnfold._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindunfold_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindunfold_closed_4 "Lean.Parser.Attr.grindUnfold._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindunfold_closed_3();
        let x_2 = c_l_lean_parser_attr_grindunfold_closed_1();
        let x_3 = c_l_lean_parser_attr_grindunfold_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.grindUsr", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_grindusr "Lean.Parser.Attr.grindUsr" = { c_l_lean_parser_attr_grindusr_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindusr_closed_0 "Lean.Parser.Attr.grindUsr._closed_0" = { s("grindUsr") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindusr_closed_1 "Lean.Parser.Attr.grindUsr._closed_1" = {
        let x_1 = c_l_lean_parser_attr_grindusr_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindusr_closed_2 "Lean.Parser.Attr.grindUsr._closed_2" = { s("usr") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindusr_closed_3 "Lean.Parser.Attr.grindUsr._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_grindusr_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_grindusr_closed_4 "Lean.Parser.Attr.grindUsr._closed_4" = {
        let x_1 = c_l_lean_parser_attr_grindusr_closed_3();
        let x_2 = c_l_lean_parser_attr_grindusr_closed_1();
        let x_3 = c_l_lean_parser_attr_grindusr_closed_0();
        let x_4 = ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.lia", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_lia "Lean.Parser.Attr.lia" = { c_l_lean_parser_attr_lia_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_closed_0 "Lean.Parser.Attr.lia._closed_0" = { s("lia") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_closed_1 "Lean.Parser.Attr.lia._closed_1" = {
        let x_1 = c_l_lean_parser_attr_lia_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_closed_2 "Lean.Parser.Attr.lia._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_lia_closed_0();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_closed_3 "Lean.Parser.Attr.lia._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grind_closed_4();
        let x_2 = c_l_lean_parser_attr_lia_closed_2();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_closed_4 "Lean.Parser.Attr.lia._closed_4" = {
        let x_1 = c_l_lean_parser_attr_lia_closed_3();
        let x_2 = nat(1022);
        let x_3 = c_l_lean_parser_attr_lia_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.lia!", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_lia_x21 "Lean.Parser.Attr.lia!" = { c_l_lean_parser_attr_lia_x21_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x21_closed_0 "Lean.Parser.Attr.lia!._closed_0" = { s("lia!") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x21_closed_1 "Lean.Parser.Attr.lia!._closed_1" = {
        let x_1 = c_l_lean_parser_attr_lia_x21_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x21_closed_2 "Lean.Parser.Attr.lia!._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_lia_x21_closed_0();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x21_closed_3 "Lean.Parser.Attr.lia!._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grind_closed_4();
        let x_2 = c_l_lean_parser_attr_lia_x21_closed_2();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x21_closed_4 "Lean.Parser.Attr.lia!._closed_4" = {
        let x_1 = c_l_lean_parser_attr_lia_x21_closed_3();
        let x_2 = nat(1022);
        let x_3 = c_l_lean_parser_attr_lia_x21_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.lia!?", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_lia_x21_x3f "Lean.Parser.Attr.lia!?" = { c_l_lean_parser_attr_lia_x21_x3f_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x21_x3f_closed_0 "Lean.Parser.Attr.lia!?._closed_0" = { s("lia!?") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x21_x3f_closed_1 "Lean.Parser.Attr.lia!?._closed_1" = {
        let x_1 = c_l_lean_parser_attr_lia_x21_x3f_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x21_x3f_closed_2 "Lean.Parser.Attr.lia!?._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_lia_x21_x3f_closed_0();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x21_x3f_closed_3 "Lean.Parser.Attr.lia!?._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grind_closed_4();
        let x_2 = c_l_lean_parser_attr_lia_x21_x3f_closed_2();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x21_x3f_closed_4 "Lean.Parser.Attr.lia!?._closed_4" = {
        let x_1 = c_l_lean_parser_attr_lia_x21_x3f_closed_3();
        let x_2 = nat(1022);
        let x_3 = c_l_lean_parser_attr_lia_x21_x3f_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.lia?", module = "Init.Grind.Attr")] pub c_l_lean_parser_attr_lia_x3f "Lean.Parser.Attr.lia?" = { c_l_lean_parser_attr_lia_x3f_closed_4() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x3f_closed_0 "Lean.Parser.Attr.lia?._closed_0" = { s("lia?") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x3f_closed_1 "Lean.Parser.Attr.lia?._closed_1" = {
        let x_1 = c_l_lean_parser_attr_lia_x3f_closed_0();
        let x_2 = c_l_lean_parser_attr_grindgen_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_4 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x3f_closed_2 "Lean.Parser.Attr.lia?._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_attr_lia_x3f_closed_0();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x3f_closed_3 "Lean.Parser.Attr.lia?._closed_3" = {
        let x_1 = c_l_lean_parser_attr_grind_closed_4();
        let x_2 = c_l_lean_parser_attr_lia_x3f_closed_2();
        let x_3 = c_l_lean_parser_attr_grindgen_closed_4();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_lia_x3f_closed_4 "Lean.Parser.Attr.lia?._closed_4" = {
        let x_1 = c_l_lean_parser_attr_lia_x3f_closed_3();
        let x_2 = nat(1022);
        let x_3 = c_l_lean_parser_attr_lia_x3f_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.resetGrindAttrs", module = "Init.Grind.Attr")] pub c_l_lean_parser_resetgrindattrs "Lean.Parser.resetGrindAttrs" = { c_l_lean_parser_resetgrindattrs_closed_6() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_resetgrindattrs_closed_0 "Lean.Parser.resetGrindAttrs._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_resetgrindattrs_closed_1 "Lean.Parser.resetGrindAttrs._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_resetgrindattrs_closed_2 "Lean.Parser.resetGrindAttrs._closed_2" = { s("resetGrindAttrs") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_resetgrindattrs_closed_3 "Lean.Parser.resetGrindAttrs._closed_3" = {
        let x_1 = c_l_lean_parser_resetgrindattrs_closed_2();
        let x_2 = c_l_lean_parser_resetgrindattrs_closed_1();
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_resetgrindattrs_closed_4 "Lean.Parser.resetGrindAttrs._closed_4" = { s("reset_grind_attrs%") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_resetgrindattrs_closed_5 "Lean.Parser.resetGrindAttrs._closed_5" = {
        let x_1 = c_l_lean_parser_resetgrindattrs_closed_4();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_resetgrindattrs_closed_6 "Lean.Parser.resetGrindAttrs._closed_6" = {
        let x_1 = c_l_lean_parser_resetgrindattrs_closed_5();
        let x_2 = nat(1024);
        let x_3 = c_l_lean_parser_resetgrindattrs_closed_3();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
}
