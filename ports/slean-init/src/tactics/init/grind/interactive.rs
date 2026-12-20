//! The closed constants of the Lean module this file stands for (spec 016).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
    }
    lean_obj::global! {
        pub static G_L_LEAN_BINDERIDENT: lean_obj::Obj = "l_Lean_binderIdent";
        pub static G_L_LEAN_PARSER_ATTR_GRINDMOD: lean_obj::Obj = "l_Lean_Parser_Attr_grindMod";
        pub static G_L_LEAN_PARSER_TACTIC_BVTYPES: lean_obj::Obj = "l_Lean_Parser_Tactic_bvTypes";
        pub static G_L_LEAN_PARSER_TACTIC_CASEARG: lean_obj::Obj = "l_Lean_Parser_Tactic_caseArg";
        pub static G_L_LEAN_PARSER_TACTIC_CONFIGITEM: lean_obj::Obj = "l_Lean_Parser_Tactic_configItem";
        pub static G_L_LEAN_PARSER_TACTIC_OPTCONFIG: lean_obj::Obj = "l_Lean_Parser_Tactic_optConfig";
        pub static G_L_LEAN_PARSER_TACTIC_RWRULESEQ: lean_obj::Obj = "l_Lean_Parser_Tactic_rwRuleSeq";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.grind", module = "Init.Grind.Interactive")] pub c_l_lean_parser_category_grind "Lean.Parser.Category.grind" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.grind_filter", module = "Init.Grind.Interactive")] pub c_l_lean_parser_category_grind_filter "Lean.Parser.Category.grind_filter" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.grind_ref", module = "Init.Grind.Interactive")] pub c_l_lean_parser_category_grind_ref "Lean.Parser.Category.grind_ref" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.anchor", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_anchor "Lean.Parser.Tactic.anchor" = {
        let v1984_x_1 = s("hexnum");
        let v1985_x_1 = f_l_lean_name_mkstr1(v1984_x_1.clone());
        let v1986_x_1 = ctor(0, [v1985_x_1.clone()], 0).finish();
        let v1982_x_1 = c_l_lean_parser_tactic_anchor_closed_11();
        let v1991_x_1 = s("#");
        let v1982_x_2 = ctor(5, [v1991_x_1.clone()], 0).finish();
        let v1982_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v1986_x_2 = ctor(2, [v1982_x_3.clone(), v1982_x_2.clone(), v1982_x_1.clone()], 0).finish();
        let v1986_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v1987_x_1 = ctor(2, [v1986_x_3.clone(), v1986_x_2.clone(), v1986_x_1.clone()], 0).finish();
        let v1988_x_1 = c_l_lean_parser_tactic_anchor_closed_0();
        let v1988_x_2 = c_l_lean_parser_tactic_anchor_closed_3();
        let v1988_x_3 = c_l_lean_parser_tactic_anchor_closed_2();
        let v1988_x_4 = c_l_lean_parser_tactic_anchor_closed_1();
        let v1987_x_2 = f_l_lean_name_mkstr4(v1988_x_4.clone(), v1988_x_3.clone(), v1988_x_2.clone(), v1988_x_1.clone());
        let v1987_x_3 = c_l_lean_parser_tactic_anchor_closed_0();
        ctor(9, [v1987_x_3.clone(), v1987_x_2.clone(), v1987_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_anchor_closed_0 "Lean.Parser.Tactic.anchor._closed_0" = { s("anchor") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_anchor_closed_1 "Lean.Parser.Tactic.anchor._closed_1" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_anchor_closed_11 "Lean.Parser.Tactic.anchor._closed_11" = {
        let v1981_x_1 = s("noWs");
        let x_1 = f_l_lean_name_mkstr1(v1981_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_anchor_closed_2 "Lean.Parser.Tactic.anchor._closed_2" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_anchor_closed_3 "Lean.Parser.Tactic.anchor._closed_3" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_anchor_closed_6 "Lean.Parser.Tactic.anchor._closed_6" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.ac", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_ac "Lean.Parser.Tactic.Grind.ac" = {
        let v2900_x_1 = 0u8;
        let v2900_x_2 = c_l_lean_parser_tactic_grind_ac_closed_0();
        let v2901_x_1 = ctor(6, [v2900_x_2.clone()], 1).u8(0, v2900_x_1).finish();
        let v2901_x_2 = nat(1024);
        let v2899_x_1 = c_l_lean_parser_tactic_grind_ac_closed_0();
        let v2899_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v2899_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v2899_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v2899_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v2901_x_3 = f_l_lean_name_mkstr5(v2899_x_5.clone(), v2899_x_4.clone(), v2899_x_3.clone(), v2899_x_2.clone(), v2899_x_1.clone());
        ctor(3, [v2901_x_3.clone(), v2901_x_2.clone(), v2901_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_ac_closed_0 "Lean.Parser.Tactic.Grind.ac._closed_0" = { s("ac") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.allGoals", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_allgoals "Lean.Parser.Tactic.Grind.allGoals" = {
        let v2906_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v2905_x_1 = 0u8;
        let v2905_x_2 = s("all_goals ");
        let v2906_x_2 = ctor(6, [v2905_x_2.clone()], 1).u8(0, v2905_x_1).finish();
        let v2906_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2907_x_1 = ctor(2, [v2906_x_3.clone(), v2906_x_2.clone(), v2906_x_1.clone()], 0).finish();
        let v2907_x_2 = nat(1022);
        let v2903_x_1 = s("allGoals");
        let v2903_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v2903_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v2903_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v2903_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v2907_x_3 = f_l_lean_name_mkstr5(v2903_x_5.clone(), v2903_x_4.clone(), v2903_x_3.clone(), v2903_x_2.clone(), v2903_x_1.clone());
        ctor(3, [v2907_x_3.clone(), v2907_x_2.clone(), v2907_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.anyGoals", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_anygoals "Lean.Parser.Tactic.Grind.anyGoals" = {
        let v2912_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v2911_x_1 = 0u8;
        let v2911_x_2 = s("any_goals ");
        let v2912_x_2 = ctor(6, [v2911_x_2.clone()], 1).u8(0, v2911_x_1).finish();
        let v2912_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2913_x_1 = ctor(2, [v2912_x_3.clone(), v2912_x_2.clone(), v2912_x_1.clone()], 0).finish();
        let v2913_x_2 = nat(1022);
        let v2909_x_1 = s("anyGoals");
        let v2909_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v2909_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v2909_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v2909_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v2913_x_3 = f_l_lean_name_mkstr5(v2909_x_5.clone(), v2909_x_4.clone(), v2909_x_3.clone(), v2909_x_2.clone(), v2909_x_1.clone());
        ctor(3, [v2913_x_3.clone(), v2913_x_2.clone(), v2913_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.bvCheck", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_bvcheck "Lean.Parser.Tactic.Grind.bvCheck" = {
        let v2922_x_1 = c_l_lean_parser_tactic_grind_fail_closed_5();
        let v2921_x_1 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v2920_x_1 = c_l_lean_parser_tactic_grind_bvnormalize_closed_5();
        let v2919_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2918_x_1 = 0u8;
        let v2918_x_2 = s("bv_check");
        let v2919_x_2 = ctor(6, [v2918_x_2.clone()], 1).u8(0, v2918_x_1).finish();
        let v2919_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2920_x_2 = ctor(2, [v2919_x_3.clone(), v2919_x_2.clone(), v2919_x_1.clone()], 0).finish();
        let v2920_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2921_x_2 = ctor(2, [v2920_x_3.clone(), v2920_x_2.clone(), v2920_x_1.clone()], 0).finish();
        let v2921_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2922_x_2 = ctor(2, [v2921_x_3.clone(), v2921_x_2.clone(), v2921_x_1.clone()], 0).finish();
        let v2922_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2923_x_1 = ctor(2, [v2922_x_3.clone(), v2922_x_2.clone(), v2922_x_1.clone()], 0).finish();
        let v2923_x_2 = nat(1022);
        let v2916_x_1 = s("bvCheck");
        let v2916_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v2916_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v2916_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v2916_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v2923_x_3 = f_l_lean_name_mkstr5(v2916_x_5.clone(), v2916_x_4.clone(), v2916_x_3.clone(), v2916_x_2.clone(), v2916_x_1.clone());
        ctor(3, [v2923_x_3.clone(), v2923_x_2.clone(), v2923_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.bvDecide", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_bvdecide "Lean.Parser.Tactic.Grind.bvDecide" = {
        let v2929_x_1 = c_l_lean_parser_tactic_grind_bvnormalize_closed_5();
        let v2928_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2927_x_1 = 0u8;
        let v2927_x_2 = s("bv_decide");
        let v2928_x_2 = ctor(6, [v2927_x_2.clone()], 1).u8(0, v2927_x_1).finish();
        let v2928_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2929_x_2 = ctor(2, [v2928_x_3.clone(), v2928_x_2.clone(), v2928_x_1.clone()], 0).finish();
        let v2929_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2930_x_1 = ctor(2, [v2929_x_3.clone(), v2929_x_2.clone(), v2929_x_1.clone()], 0).finish();
        let v2930_x_2 = nat(1022);
        let v2925_x_1 = s("bvDecide");
        let v2925_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v2925_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v2925_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v2925_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v2930_x_3 = f_l_lean_name_mkstr5(v2925_x_5.clone(), v2925_x_4.clone(), v2925_x_3.clone(), v2925_x_2.clone(), v2925_x_1.clone());
        ctor(3, [v2930_x_3.clone(), v2930_x_2.clone(), v2930_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.bvDecidePush", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_bvdecidepush "Lean.Parser.Tactic.Grind.bvDecidePush" = {
        let v2935_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2934_x_1 = 0u8;
        let v2934_x_2 = s("bv_decide_push");
        let v2935_x_2 = ctor(6, [v2934_x_2.clone()], 1).u8(0, v2934_x_1).finish();
        let v2935_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2936_x_1 = ctor(2, [v2935_x_3.clone(), v2935_x_2.clone(), v2935_x_1.clone()], 0).finish();
        let v2936_x_2 = nat(1022);
        let v2932_x_1 = s("bvDecidePush");
        let v2932_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v2932_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v2932_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v2932_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v2936_x_3 = f_l_lean_name_mkstr5(v2932_x_5.clone(), v2932_x_4.clone(), v2932_x_3.clone(), v2932_x_2.clone(), v2932_x_1.clone());
        ctor(3, [v2936_x_3.clone(), v2936_x_2.clone(), v2936_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.bvNormalize", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_bvnormalize "Lean.Parser.Tactic.Grind.bvNormalize" = {
        let v2942_x_1 = c_l_lean_parser_tactic_grind_bvnormalize_closed_5();
        let v2941_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2940_x_1 = 0u8;
        let v2940_x_2 = s("bv_normalize");
        let v2941_x_2 = ctor(6, [v2940_x_2.clone()], 1).u8(0, v2940_x_1).finish();
        let v2941_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2942_x_2 = ctor(2, [v2941_x_3.clone(), v2941_x_2.clone(), v2941_x_1.clone()], 0).finish();
        let v2942_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2943_x_1 = ctor(2, [v2942_x_3.clone(), v2942_x_2.clone(), v2942_x_1.clone()], 0).finish();
        let v2943_x_2 = nat(1022);
        let v2938_x_1 = s("bvNormalize");
        let v2938_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v2938_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v2938_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v2938_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v2943_x_3 = f_l_lean_name_mkstr5(v2938_x_5.clone(), v2938_x_4.clone(), v2938_x_3.clone(), v2938_x_2.clone(), v2938_x_1.clone());
        ctor(3, [v2943_x_3.clone(), v2943_x_2.clone(), v2943_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_bvnormalize_closed_5 "Lean.Parser.Tactic.Grind.bvNormalize._closed_5" = {
        let x_1 = G_L_LEAN_PARSER_TACTIC_BVTYPES.get().clone();
        let x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.bvTrace", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_bvtrace "Lean.Parser.Tactic.Grind.bvTrace" = {
        let v2949_x_1 = c_l_lean_parser_tactic_grind_bvnormalize_closed_5();
        let v2948_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2947_x_1 = 0u8;
        let v2947_x_2 = s("bv_decide?");
        let v2948_x_2 = ctor(6, [v2947_x_2.clone()], 1).u8(0, v2947_x_1).finish();
        let v2948_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2949_x_2 = ctor(2, [v2948_x_3.clone(), v2948_x_2.clone(), v2948_x_1.clone()], 0).finish();
        let v2949_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2950_x_1 = ctor(2, [v2949_x_3.clone(), v2949_x_2.clone(), v2949_x_1.clone()], 0).finish();
        let v2950_x_2 = nat(1022);
        let v2945_x_1 = s("bvTrace");
        let v2945_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v2945_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v2945_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v2945_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v2950_x_3 = f_l_lean_name_mkstr5(v2945_x_5.clone(), v2945_x_4.clone(), v2945_x_3.clone(), v2945_x_2.clone(), v2945_x_1.clone());
        ctor(3, [v2950_x_3.clone(), v2950_x_2.clone(), v2950_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.case", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_case "Lean.Parser.Tactic.Grind.case" = {
        let v2960_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v2959_x_1 = c_l_lean_parser_tactic_grind_nestedtacticcore_closed_5();
        let v2957_x_1 = 0u8;
        let v2956_x_1 = c_l_lean_parser_tactic_grind_case_closed_4();
        let v2957_x_2 = ctor(5, [v2956_x_1.clone()], 0).finish();
        let v2957_x_3 = c_l_lean_parser_tactic_grind_case_closed_4();
        let v2957_x_4 = G_L_LEAN_PARSER_TACTIC_CASEARG.get().clone();
        let v2958_x_1 = ctor(11, [v2957_x_4.clone(), v2957_x_3.clone(), v2957_x_2.clone()], 1).u8(0, v2957_x_1).finish();
        let v2955_x_1 = 0u8;
        let v2955_x_2 = s("case ");
        let v2958_x_2 = ctor(6, [v2955_x_2.clone()], 1).u8(0, v2955_x_1).finish();
        let v2958_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2959_x_2 = ctor(2, [v2958_x_3.clone(), v2958_x_2.clone(), v2958_x_1.clone()], 0).finish();
        let v2959_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2960_x_2 = ctor(2, [v2959_x_3.clone(), v2959_x_2.clone(), v2959_x_1.clone()], 0).finish();
        let v2960_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2953_x_1 = ctor(2, [v2960_x_3.clone(), v2960_x_2.clone(), v2960_x_1.clone()], 0).finish();
        let v2953_x_2 = nat(1022);
        let v2952_x_1 = s("case");
        let v2952_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v2952_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v2952_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v2952_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v2953_x_3 = f_l_lean_name_mkstr5(v2952_x_5.clone(), v2952_x_4.clone(), v2952_x_3.clone(), v2952_x_2.clone(), v2952_x_1.clone());
        ctor(3, [v2953_x_3.clone(), v2953_x_2.clone(), v2953_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_case_closed_4 "Lean.Parser.Tactic.Grind.case._closed_4" = { s(" | ") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.cases", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_cases "Lean.Parser.Tactic.Grind.cases" = {
        let v2965_x_1 = c_l_lean_parser_tactic_grind_grind_ref_quot_closed_5();
        let v2964_x_1 = 0u8;
        let v2964_x_2 = s("cases ");
        let v2965_x_2 = ctor(6, [v2964_x_2.clone()], 1).u8(0, v2964_x_1).finish();
        let v2965_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2966_x_1 = ctor(2, [v2965_x_3.clone(), v2965_x_2.clone(), v2965_x_1.clone()], 0).finish();
        let v2966_x_2 = nat(1022);
        let v2962_x_1 = s("cases");
        let v2962_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v2962_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v2962_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v2962_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v2966_x_3 = f_l_lean_name_mkstr5(v2962_x_5.clone(), v2962_x_4.clone(), v2962_x_3.clone(), v2962_x_2.clone(), v2962_x_1.clone());
        ctor(3, [v2966_x_3.clone(), v2966_x_2.clone(), v2966_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.casesNext", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_casesnext "Lean.Parser.Tactic.Grind.casesNext" = {
        let v2970_x_1 = 0u8;
        let v2970_x_2 = s("cases_next");
        let v2971_x_1 = ctor(6, [v2970_x_2.clone()], 1).u8(0, v2970_x_1).finish();
        let v2971_x_2 = nat(1024);
        let v2968_x_1 = s("casesNext");
        let v2968_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v2968_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v2968_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v2968_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v2971_x_3 = f_l_lean_name_mkstr5(v2968_x_5.clone(), v2968_x_4.clone(), v2968_x_3.clone(), v2968_x_2.clone(), v2968_x_1.clone());
        ctor(3, [v2971_x_3.clone(), v2971_x_2.clone(), v2971_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.casesTrace", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_casestrace "Lean.Parser.Tactic.Grind.casesTrace" = {
        let v2976_x_1 = c_l_lean_parser_tactic_grind_grindfilter();
        let v2975_x_1 = 0u8;
        let v2975_x_2 = s("cases?");
        let v2976_x_2 = ctor(6, [v2975_x_2.clone()], 1).u8(0, v2975_x_1).finish();
        let v2976_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v2977_x_1 = ctor(2, [v2976_x_3.clone(), v2976_x_2.clone(), v2976_x_1.clone()], 0).finish();
        let v2977_x_2 = nat(1022);
        let v2973_x_1 = s("casesTrace");
        let v2973_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v2973_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v2973_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v2973_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v2977_x_3 = f_l_lean_name_mkstr5(v2973_x_5.clone(), v2973_x_4.clone(), v2973_x_3.clone(), v2973_x_2.clone(), v2973_x_1.clone());
        ctor(3, [v2977_x_3.clone(), v2977_x_2.clone(), v2977_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.done", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_done "Lean.Parser.Tactic.Grind.done" = {
        let v3006_x_1 = 0u8;
        let v3006_x_2 = c_l_lean_parser_tactic_grind_done_closed_0();
        let v3007_x_1 = ctor(6, [v3006_x_2.clone()], 1).u8(0, v3006_x_1).finish();
        let v3007_x_2 = nat(1024);
        let v3005_x_1 = c_l_lean_parser_tactic_grind_done_closed_0();
        let v3005_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3005_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3005_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3005_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3007_x_3 = f_l_lean_name_mkstr5(v3005_x_5.clone(), v3005_x_4.clone(), v3005_x_3.clone(), v3005_x_2.clone(), v3005_x_1.clone());
        ctor(3, [v3007_x_3.clone(), v3007_x_2.clone(), v3007_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_done_closed_0 "Lean.Parser.Tactic.Grind.done._closed_0" = { s("done") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.exposeNames", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_exposenames "Lean.Parser.Tactic.Grind.exposeNames" = {
        let v3011_x_1 = 0u8;
        let v3011_x_2 = s("expose_names");
        let v3012_x_1 = ctor(6, [v3011_x_2.clone()], 1).u8(0, v3011_x_1).finish();
        let v3012_x_2 = nat(1024);
        let v3009_x_1 = s("exposeNames");
        let v3009_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3009_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3009_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3009_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3012_x_3 = f_l_lean_name_mkstr5(v3009_x_5.clone(), v3009_x_4.clone(), v3009_x_3.clone(), v3009_x_2.clone(), v3009_x_1.clone());
        ctor(3, [v3012_x_3.clone(), v3012_x_2.clone(), v3012_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.fail", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_fail "Lean.Parser.Tactic.Grind.fail" = {
        let v3017_x_1 = c_l_lean_parser_tactic_grind_fail_closed_5();
        let v3017_x_2 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3017_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3018_x_1 = ctor(2, [v3017_x_3.clone(), v3017_x_2.clone(), v3017_x_1.clone()], 0).finish();
        let v3018_x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        let v3019_x_1 = ctor(1, [v3018_x_2.clone(), v3018_x_1.clone()], 0).finish();
        let v3014_x_1 = 0u8;
        let v3014_x_2 = c_l_lean_parser_tactic_grind_fail_closed_0();
        let v3019_x_2 = ctor(6, [v3014_x_2.clone()], 1).u8(0, v3014_x_1).finish();
        let v3019_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3020_x_1 = ctor(2, [v3019_x_3.clone(), v3019_x_2.clone(), v3019_x_1.clone()], 0).finish();
        let v3020_x_2 = nat(1022);
        let v3013_x_1 = c_l_lean_parser_tactic_grind_fail_closed_0();
        let v3013_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3013_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3013_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3013_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3020_x_3 = f_l_lean_name_mkstr5(v3013_x_5.clone(), v3013_x_4.clone(), v3013_x_3.clone(), v3013_x_2.clone(), v3013_x_1.clone());
        ctor(3, [v3020_x_3.clone(), v3020_x_2.clone(), v3020_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_fail_closed_0 "Lean.Parser.Tactic.Grind.fail._closed_0" = { s("fail") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_fail_closed_5 "Lean.Parser.Tactic.Grind.fail._closed_5" = {
        let v3016_x_1 = s("str");
        let x_1 = f_l_lean_name_mkstr1(v3016_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.failIfSuccess", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_failifsuccess "Lean.Parser.Tactic.Grind.failIfSuccess" = {
        let v3025_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v3024_x_1 = 0u8;
        let v3024_x_2 = s("fail_if_success ");
        let v3025_x_2 = ctor(6, [v3024_x_2.clone()], 1).u8(0, v3024_x_1).finish();
        let v3025_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3026_x_1 = ctor(2, [v3025_x_3.clone(), v3025_x_2.clone(), v3025_x_1.clone()], 0).finish();
        let v3026_x_2 = nat(1022);
        let v3022_x_1 = s("failIfSuccess");
        let v3022_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3022_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3022_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3022_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3026_x_3 = f_l_lean_name_mkstr5(v3022_x_5.clone(), v3022_x_4.clone(), v3022_x_3.clone(), v3022_x_2.clone(), v3022_x_1.clone());
        ctor(3, [v3026_x_3.clone(), v3026_x_2.clone(), v3026_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.finish", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_finish "Lean.Parser.Tactic.Grind.finish" = {
        let v3033_x_1 = c_l_lean_parser_tactic_grind_finish_closed_16();
        let v3028_x_1 = c_l_lean_parser_tactic_grind_finish_closed_10();
        let v3038_x_1 = c_l_lean_parser_tactic_grind_finish_closed_6();
        let v3035_x_1 = 0u8;
        let v3035_x_2 = c_l_lean_parser_tactic_grind_finish_closed_0();
        let v3038_x_2 = ctor(6, [v3035_x_2.clone()], 1).u8(0, v3035_x_1).finish();
        let v3038_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3028_x_2 = ctor(2, [v3038_x_3.clone(), v3038_x_2.clone(), v3038_x_1.clone()], 0).finish();
        let v3028_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3033_x_2 = ctor(2, [v3028_x_3.clone(), v3028_x_2.clone(), v3028_x_1.clone()], 0).finish();
        let v3033_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3034_x_1 = ctor(2, [v3033_x_3.clone(), v3033_x_2.clone(), v3033_x_1.clone()], 0).finish();
        let v3034_x_2 = nat(1022);
        let v3027_x_1 = c_l_lean_parser_tactic_grind_finish_closed_0();
        let v3027_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3027_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3027_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3027_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3034_x_3 = f_l_lean_name_mkstr5(v3027_x_5.clone(), v3027_x_4.clone(), v3027_x_3.clone(), v3027_x_2.clone(), v3027_x_1.clone());
        ctor(3, [v3034_x_3.clone(), v3034_x_2.clone(), v3034_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_finish_closed_0 "Lean.Parser.Tactic.Grind.finish._closed_0" = { s("finish") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_finish_closed_10 "Lean.Parser.Tactic.Grind.finish._closed_10" = {
        let v3039_x_1 = 0u8;
        let v3039_x_2 = s("only");
        let v3040_x_1 = ctor(6, [v3039_x_2.clone()], 1).u8(0, v3039_x_1).finish();
        let v3040_x_2 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3040_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let x_1 = ctor(2, [v3040_x_3.clone(), v3040_x_2.clone(), v3040_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_finish_closed_16 "Lean.Parser.Tactic.Grind.finish._closed_16" = {
        let v3032_x_1 = c_l_lean_parser_tactic_grind_instantiate_closed_20();
        let v3029_x_1 = 0u8;
        let v3029_x_2 = c_l_lean_parser_tactic_grind_instantiate_closed_15();
        let v3029_x_3 = c_l_lean_parser_tactic_grind_instantiate_closed_13();
        let v3029_x_4 = c_l_lean_parser_tactic_grindparam();
        let v3030_x_1 = ctor(10, [v3029_x_4.clone(), v3029_x_3.clone(), v3029_x_2.clone()], 1).u8(0, v3029_x_1).finish();
        let v3030_x_2 = c_l_lean_parser_tactic_grind_grindseqbracketed_closed_5();
        let v3031_x_1 = ctor(1, [v3030_x_2.clone(), v3030_x_1.clone()], 0).finish();
        let v3031_x_2 = c_l_lean_parser_tactic_grind_instantiate_closed_12();
        let v3031_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3032_x_2 = ctor(2, [v3031_x_3.clone(), v3031_x_2.clone(), v3031_x_1.clone()], 0).finish();
        let v3032_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let x_1 = ctor(2, [v3032_x_3.clone(), v3032_x_2.clone(), v3032_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_finish_closed_4 "Lean.Parser.Tactic.Grind.finish._closed_4" = { let x_1 = s("many"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_finish_closed_6 "Lean.Parser.Tactic.Grind.finish._closed_6" = {
        let v3037_x_1 = G_L_LEAN_PARSER_TACTIC_CONFIGITEM.get().clone();
        let v3037_x_2 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3037_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let x_1 = ctor(2, [v3037_x_3.clone(), v3037_x_2.clone(), v3037_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_grind_finish_closed_4();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.finishTrace", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_finishtrace "Lean.Parser.Tactic.Grind.finishTrace" = {
        let v3047_x_1 = c_l_lean_parser_tactic_grind_finish_closed_16();
        let v3046_x_1 = c_l_lean_parser_tactic_grind_finish_closed_10();
        let v3045_x_1 = c_l_lean_parser_tactic_grind_finish_closed_6();
        let v3044_x_1 = 0u8;
        let v3044_x_2 = s("finish?");
        let v3045_x_2 = ctor(6, [v3044_x_2.clone()], 1).u8(0, v3044_x_1).finish();
        let v3045_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3046_x_2 = ctor(2, [v3045_x_3.clone(), v3045_x_2.clone(), v3045_x_1.clone()], 0).finish();
        let v3046_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3047_x_2 = ctor(2, [v3046_x_3.clone(), v3046_x_2.clone(), v3046_x_1.clone()], 0).finish();
        let v3047_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3048_x_1 = ctor(2, [v3047_x_3.clone(), v3047_x_2.clone(), v3047_x_1.clone()], 0).finish();
        let v3048_x_2 = nat(1022);
        let v3042_x_1 = s("finishTrace");
        let v3042_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3042_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3042_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3042_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3048_x_3 = f_l_lean_name_mkstr5(v3042_x_5.clone(), v3042_x_4.clone(), v3042_x_3.clone(), v3042_x_2.clone(), v3042_x_1.clone());
        ctor(3, [v3048_x_3.clone(), v3048_x_2.clone(), v3048_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.first", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_first "Lean.Parser.Tactic.Grind.first" = {
        let v3064_x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_10();
        let v3063_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v3062_x_1 = c_l_lean_parser_tactic_grind_first_closed_20();
        let v3058_x_1 = s("colGe");
        let v3059_x_1 = f_l_lean_name_mkstr1(v3058_x_1.clone());
        let v3060_x_1 = ctor(0, [v3059_x_1.clone()], 0).finish();
        let v3054_x_1 = s("ppLine");
        let v3055_x_1 = f_l_lean_name_mkstr1(v3054_x_1.clone());
        let v3056_x_1 = ctor(0, [v3055_x_1.clone()], 0).finish();
        let v3052_x_1 = s("ppDedent");
        let v3056_x_2 = f_l_lean_name_mkstr1(v3052_x_1.clone());
        let v3060_x_2 = ctor(1, [v3056_x_2.clone(), v3056_x_1.clone()], 0).finish();
        let v3060_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3062_x_2 = ctor(2, [v3060_x_3.clone(), v3060_x_2.clone(), v3060_x_1.clone()], 0).finish();
        let v3062_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3063_x_2 = ctor(2, [v3062_x_3.clone(), v3062_x_2.clone(), v3062_x_1.clone()], 0).finish();
        let v3063_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3064_x_2 = ctor(2, [v3063_x_3.clone(), v3063_x_2.clone(), v3063_x_1.clone()], 0).finish();
        let v3064_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3065_x_1 = ctor(2, [v3064_x_3.clone(), v3064_x_2.clone(), v3064_x_1.clone()], 0).finish();
        let v3075_x_1 = s("group");
        let v3065_x_2 = f_l_lean_name_mkstr1(v3075_x_1.clone());
        let v3066_x_1 = ctor(1, [v3065_x_2.clone(), v3065_x_1.clone()], 0).finish();
        let v3066_x_2 = c_l_lean_parser_tactic_grind_first_closed_7();
        let v3067_x_1 = ctor(1, [v3066_x_2.clone(), v3066_x_1.clone()], 0).finish();
        let v3072_x_1 = s("withPosition");
        let v3067_x_2 = f_l_lean_name_mkstr1(v3072_x_1.clone());
        let v3068_x_1 = ctor(1, [v3067_x_2.clone(), v3067_x_1.clone()], 0).finish();
        let v3070_x_1 = 0u8;
        let v3070_x_2 = s("first ");
        let v3068_x_2 = ctor(6, [v3070_x_2.clone()], 1).u8(0, v3070_x_1).finish();
        let v3068_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3069_x_1 = ctor(2, [v3068_x_3.clone(), v3068_x_2.clone(), v3068_x_1.clone()], 0).finish();
        let v3069_x_2 = nat(1022);
        let v3050_x_1 = s("first");
        let v3050_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3050_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3050_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3050_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3069_x_3 = f_l_lean_name_mkstr5(v3050_x_5.clone(), v3050_x_4.clone(), v3050_x_3.clone(), v3050_x_2.clone(), v3050_x_1.clone());
        ctor(3, [v3069_x_3.clone(), v3069_x_2.clone(), v3069_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_first_closed_20 "Lean.Parser.Tactic.Grind.first._closed_20" = {
        let x_1 = c_l_lean_parser_tactic_grind_grind_filter_x28_x29_closed_2();
        ctor(5, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_first_closed_7 "Lean.Parser.Tactic.Grind.first._closed_7" = { let x_1 = s("many1"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.focus", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_focus "Lean.Parser.Tactic.Grind.focus" = {
        let v3080_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v3079_x_1 = 0u8;
        let v3079_x_2 = s("focus ");
        let v3080_x_2 = ctor(6, [v3079_x_2.clone()], 1).u8(0, v3079_x_1).finish();
        let v3080_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3081_x_1 = ctor(2, [v3080_x_3.clone(), v3080_x_2.clone(), v3080_x_1.clone()], 0).finish();
        let v3081_x_2 = nat(1022);
        let v3077_x_1 = s("focus");
        let v3077_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3077_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3077_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3077_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3081_x_3 = f_l_lean_name_mkstr5(v3077_x_5.clone(), v3077_x_4.clone(), v3077_x_3.clone(), v3077_x_2.clone(), v3077_x_1.clone());
        ctor(3, [v3081_x_3.clone(), v3081_x_2.clone(), v3081_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_filter_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_filter "Lean.Parser.Tactic.Grind.grind_filter_" = {
        let v3084_x_1 = c_l_lean_parser_tactic_grinderase_closed_6();
        let v3084_x_2 = nat(1024);
        let v3083_x_1 = s("grind_filter_");
        let v3083_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3083_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3083_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3083_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3084_x_3 = f_l_lean_name_mkstr5(v3083_x_5.clone(), v3083_x_4.clone(), v3083_x_3.clone(), v3083_x_2.clone(), v3083_x_1.clone());
        ctor(3, [v3084_x_3.clone(), v3084_x_2.clone(), v3084_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_filter_00_closed_0 "Lean.Parser.Tactic.Grind.grind_filter_._closed_0" = { s("Grind") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_filter.quot", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_filter_quot "Lean.Parser.Tactic.Grind.grind_filter.quot" = {
        let v3086_x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_10();
        let v3086_x_2 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_8();
        let v3086_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3087_x_1 = ctor(2, [v3086_x_3.clone(), v3086_x_2.clone(), v3086_x_1.clone()], 0).finish();
        let v3092_x_1 = s("`(grind_filter| ");
        let v3087_x_2 = ctor(5, [v3092_x_1.clone()], 0).finish();
        let v3087_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3088_x_1 = ctor(2, [v3087_x_3.clone(), v3087_x_2.clone(), v3087_x_1.clone()], 0).finish();
        let v3088_x_2 = nat(1024);
        let v3090_x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_1();
        let v3090_x_2 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_3();
        let v3088_x_3 = f_l_lean_name_mkstr2(v3090_x_2.clone(), v3090_x_1.clone());
        let v3089_x_1 = ctor(3, [v3088_x_3.clone(), v3088_x_2.clone(), v3088_x_1.clone()], 0).finish();
        let v3089_x_2 = nat(1024);
        let v3089_x_3 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_2();
        ctor(3, [v3089_x_3.clone(), v3089_x_2.clone(), v3089_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_filter_quot_closed_1 "Lean.Parser.Tactic.Grind.grind_filter.quot._closed_1" = { s("quot") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_filter_quot_closed_10 "Lean.Parser.Tactic.Grind.grind_filter.quot._closed_10" = { let x_1 = s(")"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_filter_quot_closed_2 "Lean.Parser.Tactic.Grind.grind_filter.quot._closed_2" = {
        let x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_1();
        let x_2 = s("Term");
        let x_3 = c_l_lean_parser_tactic_anchor_closed_2();
        let x_4 = c_l_lean_parser_tactic_anchor_closed_1();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_filter_quot_closed_3 "Lean.Parser.Tactic.Grind.grind_filter.quot._closed_3" = { s("grind_filter") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_filter_quot_closed_7 "Lean.Parser.Tactic.Grind.grind_filter.quot._closed_7" = {
        let x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_3();
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_filter_quot_closed_8 "Lean.Parser.Tactic.Grind.grind_filter.quot._closed_8" = {
        let x_1 = nat(0);
        let x_2 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_7();
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_filter!_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_filter_x21 "Lean.Parser.Tactic.Grind.grind_filter!_" = {
        let v3097_x_1 = nat(40);
        let v3097_x_2 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_7();
        let v3098_x_1 = ctor(7, [v3097_x_2.clone(), v3097_x_1.clone()], 0).finish();
        let v3096_x_1 = 0u8;
        let v3096_x_2 = c_l_lean_parser_tactic_grindlemmamin_closed_2();
        let v3098_x_2 = ctor(6, [v3096_x_2.clone()], 1).u8(0, v3096_x_1).finish();
        let v3098_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3099_x_1 = ctor(2, [v3098_x_3.clone(), v3098_x_2.clone(), v3098_x_1.clone()], 0).finish();
        let v3099_x_2 = nat(1024);
        let v3095_x_1 = s("grind_filter!_");
        let v3095_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3095_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3095_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3095_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3099_x_3 = f_l_lean_name_mkstr5(v3095_x_5.clone(), v3095_x_4.clone(), v3095_x_3.clone(), v3095_x_2.clone(), v3095_x_1.clone());
        ctor(3, [v3099_x_3.clone(), v3099_x_2.clone(), v3099_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_filter_x28_x29_closed_2 "Lean.Parser.Tactic.Grind.«grind_filter(_)»._closed_2" = { s("(") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_filterGen≤_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_filtergen_u2264 "Lean.Parser.Tactic.Grind.«grind_filterGen≤_»" = {
        let v3106_x_1 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_9();
        let v3104_x_1 = s(" ≤ ");
        let v3105_x_1 = ctor(5, [v3104_x_1.clone()], 0).finish();
        let v3105_x_2 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_3();
        let v3105_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3106_x_2 = ctor(2, [v3105_x_3.clone(), v3105_x_2.clone(), v3105_x_1.clone()], 0).finish();
        let v3106_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3107_x_1 = ctor(2, [v3106_x_3.clone(), v3106_x_2.clone(), v3106_x_1.clone()], 0).finish();
        let v3107_x_2 = nat(1024);
        let v3102_x_1 = s("grind_filterGen≤_");
        let v3102_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3102_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3102_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3102_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3107_x_3 = f_l_lean_name_mkstr5(v3102_x_5.clone(), v3102_x_4.clone(), v3102_x_3.clone(), v3102_x_2.clone(), v3102_x_1.clone());
        ctor(3, [v3107_x_3.clone(), v3107_x_2.clone(), v3107_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_filterGen≥_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_filtergen_u2265 "Lean.Parser.Tactic.Grind.«grind_filterGen≥_»" = {
        let v3113_x_1 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_9();
        let v3111_x_1 = s(" ≥ ");
        let v3112_x_1 = ctor(5, [v3111_x_1.clone()], 0).finish();
        let v3112_x_2 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_3();
        let v3112_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3113_x_2 = ctor(2, [v3112_x_3.clone(), v3112_x_2.clone(), v3112_x_1.clone()], 0).finish();
        let v3113_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3114_x_1 = ctor(2, [v3113_x_3.clone(), v3113_x_2.clone(), v3113_x_1.clone()], 0).finish();
        let v3114_x_2 = nat(1024);
        let v3109_x_1 = s("grind_filterGen≥_");
        let v3109_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3109_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3109_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3109_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3114_x_3 = f_l_lean_name_mkstr5(v3109_x_5.clone(), v3109_x_4.clone(), v3109_x_3.clone(), v3109_x_2.clone(), v3109_x_1.clone());
        ctor(3, [v3114_x_3.clone(), v3114_x_2.clone(), v3114_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_filterGen!=_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_filtergen_x21_x3d "Lean.Parser.Tactic.Grind.«grind_filterGen!=_»" = {
        let v3120_x_1 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_9();
        let v3118_x_1 = s(" != ");
        let v3119_x_1 = ctor(5, [v3118_x_1.clone()], 0).finish();
        let v3119_x_2 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_3();
        let v3119_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3120_x_2 = ctor(2, [v3119_x_3.clone(), v3119_x_2.clone(), v3119_x_1.clone()], 0).finish();
        let v3120_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3121_x_1 = ctor(2, [v3120_x_3.clone(), v3120_x_2.clone(), v3120_x_1.clone()], 0).finish();
        let v3121_x_2 = nat(1024);
        let v3116_x_1 = s("grind_filterGen!=_");
        let v3116_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3116_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3116_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3116_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3121_x_3 = f_l_lean_name_mkstr5(v3116_x_5.clone(), v3116_x_4.clone(), v3116_x_3.clone(), v3116_x_2.clone(), v3116_x_1.clone());
        ctor(3, [v3121_x_3.clone(), v3121_x_2.clone(), v3121_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_filterGen<_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_filtergen_x3c "Lean.Parser.Tactic.Grind.«grind_filterGen<_»" = {
        let v3124_x_1 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_9();
        let v3128_x_1 = s(" < ");
        let v3129_x_1 = ctor(5, [v3128_x_1.clone()], 0).finish();
        let v3129_x_2 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_3();
        let v3129_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3124_x_2 = ctor(2, [v3129_x_3.clone(), v3129_x_2.clone(), v3129_x_1.clone()], 0).finish();
        let v3124_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3125_x_1 = ctor(2, [v3124_x_3.clone(), v3124_x_2.clone(), v3124_x_1.clone()], 0).finish();
        let v3125_x_2 = nat(1024);
        let v3123_x_1 = s("grind_filterGen<_");
        let v3123_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3123_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3123_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3123_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3125_x_3 = f_l_lean_name_mkstr5(v3123_x_5.clone(), v3123_x_4.clone(), v3123_x_3.clone(), v3123_x_2.clone(), v3123_x_1.clone());
        ctor(3, [v3125_x_3.clone(), v3125_x_2.clone(), v3125_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_3 "Lean.Parser.Tactic.Grind.«grind_filterGen<_»._closed_3" = {
        let x_1 = 0u8;
        let x_2 = s("gen");
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_9 "Lean.Parser.Tactic.Grind.«grind_filterGen<_»._closed_9" = {
        let v3131_x_1 = s("num");
        let x_1 = f_l_lean_name_mkstr1(v3131_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_filterGen<=_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_filtergen_x3c_x3d "Lean.Parser.Tactic.Grind.«grind_filterGen<=_»" = {
        let v3137_x_1 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_9();
        let v3135_x_1 = s(" <= ");
        let v3136_x_1 = ctor(5, [v3135_x_1.clone()], 0).finish();
        let v3136_x_2 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_3();
        let v3136_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3137_x_2 = ctor(2, [v3136_x_3.clone(), v3136_x_2.clone(), v3136_x_1.clone()], 0).finish();
        let v3137_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3138_x_1 = ctor(2, [v3137_x_3.clone(), v3137_x_2.clone(), v3137_x_1.clone()], 0).finish();
        let v3138_x_2 = nat(1024);
        let v3133_x_1 = s("grind_filterGen<=_");
        let v3133_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3133_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3133_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3133_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3138_x_3 = f_l_lean_name_mkstr5(v3133_x_5.clone(), v3133_x_4.clone(), v3133_x_3.clone(), v3133_x_2.clone(), v3133_x_1.clone());
        ctor(3, [v3138_x_3.clone(), v3138_x_2.clone(), v3138_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_filterGen=_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_filtergen_x3d "Lean.Parser.Tactic.Grind.«grind_filterGen=_»" = {
        let v3144_x_1 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_9();
        let v3142_x_1 = s(" = ");
        let v3143_x_1 = ctor(5, [v3142_x_1.clone()], 0).finish();
        let v3143_x_2 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_3();
        let v3143_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3144_x_2 = ctor(2, [v3143_x_3.clone(), v3143_x_2.clone(), v3143_x_1.clone()], 0).finish();
        let v3144_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3145_x_1 = ctor(2, [v3144_x_3.clone(), v3144_x_2.clone(), v3144_x_1.clone()], 0).finish();
        let v3145_x_2 = nat(1024);
        let v3140_x_1 = s("grind_filterGen=_");
        let v3140_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3140_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3140_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3140_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3145_x_3 = f_l_lean_name_mkstr5(v3140_x_5.clone(), v3140_x_4.clone(), v3140_x_3.clone(), v3140_x_2.clone(), v3140_x_1.clone());
        ctor(3, [v3145_x_3.clone(), v3145_x_2.clone(), v3145_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_filterGen>_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_filtergen_x3e "Lean.Parser.Tactic.Grind.«grind_filterGen>_»" = {
        let v3151_x_1 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_9();
        let v3149_x_1 = s(" > ");
        let v3150_x_1 = ctor(5, [v3149_x_1.clone()], 0).finish();
        let v3150_x_2 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_3();
        let v3150_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3151_x_2 = ctor(2, [v3150_x_3.clone(), v3150_x_2.clone(), v3150_x_1.clone()], 0).finish();
        let v3151_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3152_x_1 = ctor(2, [v3151_x_3.clone(), v3151_x_2.clone(), v3151_x_1.clone()], 0).finish();
        let v3152_x_2 = nat(1024);
        let v3147_x_1 = s("grind_filterGen>_");
        let v3147_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3147_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3147_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3147_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3152_x_3 = f_l_lean_name_mkstr5(v3147_x_5.clone(), v3147_x_4.clone(), v3147_x_3.clone(), v3147_x_2.clone(), v3147_x_1.clone());
        ctor(3, [v3152_x_3.clone(), v3152_x_2.clone(), v3152_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_filterGen>=_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_filtergen_x3e_x3d "Lean.Parser.Tactic.Grind.«grind_filterGen>=_»" = {
        let v3158_x_1 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_9();
        let v3156_x_1 = s(" >= ");
        let v3157_x_1 = ctor(5, [v3156_x_1.clone()], 0).finish();
        let v3157_x_2 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_3();
        let v3157_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3158_x_2 = ctor(2, [v3157_x_3.clone(), v3157_x_2.clone(), v3157_x_1.clone()], 0).finish();
        let v3158_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3159_x_1 = ctor(2, [v3158_x_3.clone(), v3158_x_2.clone(), v3158_x_1.clone()], 0).finish();
        let v3159_x_2 = nat(1024);
        let v3154_x_1 = s("grind_filterGen>=_");
        let v3154_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3154_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3154_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3154_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3159_x_3 = f_l_lean_name_mkstr5(v3154_x_5.clone(), v3154_x_4.clone(), v3154_x_3.clone(), v3154_x_2.clone(), v3154_x_1.clone());
        ctor(3, [v3159_x_3.clone(), v3159_x_2.clone(), v3159_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind.quot", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_quot "Lean.Parser.Tactic.Grind.grind.quot" = {
        let v3164_x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_10();
        let v3164_x_2 = c_l_lean_parser_tactic_grind_grind_quot_closed_5();
        let v3164_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3165_x_1 = ctor(2, [v3164_x_3.clone(), v3164_x_2.clone(), v3164_x_1.clone()], 0).finish();
        let v3162_x_1 = s("`(grind| ");
        let v3165_x_2 = ctor(5, [v3162_x_1.clone()], 0).finish();
        let v3165_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3166_x_1 = ctor(2, [v3165_x_3.clone(), v3165_x_2.clone(), v3165_x_1.clone()], 0).finish();
        let v3166_x_2 = nat(1024);
        let v3160_x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_1();
        let v3160_x_2 = c_l_lean_parser_tactic_grind_grind_quot_closed_0();
        let v3166_x_3 = f_l_lean_name_mkstr2(v3160_x_2.clone(), v3160_x_1.clone());
        let v3167_x_1 = ctor(3, [v3166_x_3.clone(), v3166_x_2.clone(), v3166_x_1.clone()], 0).finish();
        let v3167_x_2 = nat(1024);
        let v3167_x_3 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_2();
        ctor(3, [v3167_x_3.clone(), v3167_x_2.clone(), v3167_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_quot_closed_0 "Lean.Parser.Tactic.Grind.grind.quot._closed_0" = { s("grind") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_quot_closed_5 "Lean.Parser.Tactic.Grind.grind.quot._closed_5" = {
        let x_1 = nat(0);
        let v3163_x_1 = c_l_lean_parser_tactic_grind_grind_quot_closed_0();
        let x_2 = f_l_lean_name_mkstr1(v3163_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_ref_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_ref "Lean.Parser.Tactic.Grind.grind_ref_" = {
        let v3170_x_1 = c_l_lean_parser_tactic_anchor();
        let v3170_x_2 = nat(1024);
        let v3169_x_1 = s("grind_ref_");
        let v3169_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3169_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3169_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3169_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3170_x_3 = f_l_lean_name_mkstr5(v3169_x_5.clone(), v3169_x_4.clone(), v3169_x_3.clone(), v3169_x_2.clone(), v3169_x_1.clone());
        ctor(3, [v3170_x_3.clone(), v3170_x_2.clone(), v3170_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind_ref.quot", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_ref_quot "Lean.Parser.Tactic.Grind.grind_ref.quot" = {
        let v3175_x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_10();
        let v3175_x_2 = c_l_lean_parser_tactic_grind_grind_ref_quot_closed_5();
        let v3175_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3176_x_1 = ctor(2, [v3175_x_3.clone(), v3175_x_2.clone(), v3175_x_1.clone()], 0).finish();
        let v3173_x_1 = s("`(grind_ref| ");
        let v3176_x_2 = ctor(5, [v3173_x_1.clone()], 0).finish();
        let v3176_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3177_x_1 = ctor(2, [v3176_x_3.clone(), v3176_x_2.clone(), v3176_x_1.clone()], 0).finish();
        let v3177_x_2 = nat(1024);
        let v3171_x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_1();
        let v3171_x_2 = c_l_lean_parser_tactic_grind_grind_ref_quot_closed_0();
        let v3177_x_3 = f_l_lean_name_mkstr2(v3171_x_2.clone(), v3171_x_1.clone());
        let v3178_x_1 = ctor(3, [v3177_x_3.clone(), v3177_x_2.clone(), v3177_x_1.clone()], 0).finish();
        let v3178_x_2 = nat(1024);
        let v3178_x_3 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_2();
        ctor(3, [v3178_x_3.clone(), v3178_x_2.clone(), v3178_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_ref_quot_closed_0 "Lean.Parser.Tactic.Grind.grind_ref.quot._closed_0" = { s("grind_ref") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grind_ref_quot_closed_5 "Lean.Parser.Tactic.Grind.grind_ref.quot._closed_5" = {
        let x_1 = nat(0);
        let v3174_x_1 = c_l_lean_parser_tactic_grind_grind_ref_quot_closed_0();
        let x_2 = f_l_lean_name_mkstr1(v3174_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grind·_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grind_xb7 "Lean.Parser.Tactic.Grind.«grind·_»" = {
        let v3184_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v3183_x_1 = 0u8;
        let v3183_x_2 = s(". ");
        let v3183_x_3 = s("· ");
        let v3184_x_2 = ctor(12, [v3183_x_3.clone(), v3183_x_2.clone()], 1).u8(0, v3183_x_1).finish();
        let v3184_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3185_x_1 = ctor(2, [v3184_x_3.clone(), v3184_x_2.clone(), v3184_x_1.clone()], 0).finish();
        let v3185_x_2 = nat(1022);
        let v3180_x_1 = s("grind·_");
        let v3180_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3180_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3180_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3180_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3185_x_3 = f_l_lean_name_mkstr5(v3180_x_5.clone(), v3180_x_4.clone(), v3180_x_3.clone(), v3180_x_2.clone(), v3180_x_1.clone());
        ctor(3, [v3185_x_3.clone(), v3185_x_2.clone(), v3185_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grindAdmit", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grindadmit "Lean.Parser.Tactic.Grind.grindAdmit" = {
        let v3189_x_1 = 0u8;
        let v3189_x_2 = s("admit");
        let v3190_x_1 = ctor(6, [v3189_x_2.clone()], 1).u8(0, v3189_x_1).finish();
        let v3190_x_2 = nat(1024);
        let v3187_x_1 = s("grindAdmit");
        let v3187_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3187_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3187_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3187_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3190_x_3 = f_l_lean_name_mkstr5(v3187_x_5.clone(), v3187_x_4.clone(), v3187_x_3.clone(), v3187_x_2.clone(), v3187_x_1.clone());
        ctor(3, [v3190_x_3.clone(), v3190_x_2.clone(), v3190_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grindExact_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grindexact "Lean.Parser.Tactic.Grind.grindExact_" = {
        let v3195_x_1 = c_l_lean_parser_tactic_grindlemma_closed_13();
        let v3194_x_1 = 0u8;
        let v3194_x_2 = s("exact ");
        let v3195_x_2 = ctor(6, [v3194_x_2.clone()], 1).u8(0, v3194_x_1).finish();
        let v3195_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3196_x_1 = ctor(2, [v3195_x_3.clone(), v3195_x_2.clone(), v3195_x_1.clone()], 0).finish();
        let v3196_x_2 = nat(1022);
        let v3192_x_1 = s("grindExact_");
        let v3192_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3192_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3192_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3192_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3196_x_3 = f_l_lean_name_mkstr5(v3192_x_5.clone(), v3192_x_4.clone(), v3192_x_3.clone(), v3192_x_2.clone(), v3192_x_1.clone());
        ctor(3, [v3196_x_3.clone(), v3196_x_2.clone(), v3196_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grindFilter", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grindfilter "Lean.Parser.Tactic.Grind.grindFilter" = {
        let v3200_x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_8();
        let v3200_x_2 = c_l_lean_parser_tactic_grind_grindfilter_closed_4();
        let v3200_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3201_x_1 = ctor(2, [v3200_x_3.clone(), v3200_x_2.clone(), v3200_x_1.clone()], 0).finish();
        let v3201_x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        let v3202_x_1 = ctor(1, [v3201_x_2.clone(), v3201_x_1.clone()], 0).finish();
        let v3197_x_1 = c_l_lean_parser_tactic_grind_grindfilter_closed_0();
        let v3197_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3197_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3197_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3197_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3202_x_2 = f_l_lean_name_mkstr5(v3197_x_5.clone(), v3197_x_4.clone(), v3197_x_3.clone(), v3197_x_2.clone(), v3197_x_1.clone());
        let v3202_x_3 = c_l_lean_parser_tactic_grind_grindfilter_closed_0();
        ctor(9, [v3202_x_3.clone(), v3202_x_2.clone(), v3202_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grindfilter_closed_0 "Lean.Parser.Tactic.Grind.grindFilter._closed_0" = { s("grindFilter") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grindfilter_closed_4 "Lean.Parser.Tactic.Grind.grindFilter._closed_4" = {
        let v3199_x_1 = s("colGt");
        let x_1 = f_l_lean_name_mkstr1(v3199_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grindRepeat_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grindrepeat "Lean.Parser.Tactic.Grind.grindRepeat_" = {
        let v3207_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v3206_x_1 = 0u8;
        let v3206_x_2 = s("repeat ");
        let v3207_x_2 = ctor(6, [v3206_x_2.clone()], 1).u8(0, v3206_x_1).finish();
        let v3207_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3208_x_1 = ctor(2, [v3207_x_3.clone(), v3207_x_2.clone(), v3207_x_1.clone()], 0).finish();
        let v3208_x_2 = nat(1022);
        let v3204_x_1 = s("grindRepeat_");
        let v3204_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3204_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3204_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3204_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3208_x_3 = f_l_lean_name_mkstr5(v3204_x_5.clone(), v3204_x_4.clone(), v3204_x_3.clone(), v3204_x_2.clone(), v3204_x_1.clone());
        ctor(3, [v3208_x_3.clone(), v3208_x_2.clone(), v3208_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grindSeq", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grindseq "Lean.Parser.Tactic.Grind.grindSeq" = {
        let v3215_x_1 = c_l_lean_parser_tactic_grind_grindseq1indented();
        let v3215_x_2 = c_l_lean_parser_tactic_grind_grindseqbracketed();
        let v3215_x_3 = c_l_lean_parser_tactic_grindparam_closed_3();
        let v3216_x_1 = ctor(2, [v3215_x_3.clone(), v3215_x_2.clone(), v3215_x_1.clone()], 0).finish();
        let v3214_x_1 = c_l_lean_parser_tactic_grind_grindseq_closed_0();
        let v3214_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3214_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3214_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3214_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3216_x_2 = f_l_lean_name_mkstr5(v3214_x_5.clone(), v3214_x_4.clone(), v3214_x_3.clone(), v3214_x_2.clone(), v3214_x_1.clone());
        let v3216_x_3 = c_l_lean_parser_tactic_grind_grindseq_closed_0();
        ctor(9, [v3216_x_3.clone(), v3216_x_2.clone(), v3216_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grindSeq1Indented", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grindseq1indented "Lean.Parser.Tactic.Grind.grindSeq1Indented" = {
        let v3212_x_1 = c_l_lean_parser_tactic_grind_grindstep();
        let v3211_x_1 = s("sepBy1IndentSemicolon");
        let v3212_x_2 = f_l_lean_name_mkstr1(v3211_x_1.clone());
        let v3213_x_1 = ctor(1, [v3212_x_2.clone(), v3212_x_1.clone()], 0).finish();
        let v3209_x_1 = c_l_lean_parser_tactic_grind_grindseq1indented_closed_0();
        let v3209_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3209_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3209_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3209_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3213_x_2 = f_l_lean_name_mkstr5(v3209_x_5.clone(), v3209_x_4.clone(), v3209_x_3.clone(), v3209_x_2.clone(), v3209_x_1.clone());
        let v3213_x_3 = c_l_lean_parser_tactic_grind_grindseq1indented_closed_0();
        ctor(9, [v3213_x_3.clone(), v3213_x_2.clone(), v3213_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grindseq1indented_closed_0 "Lean.Parser.Tactic.Grind.grindSeq1Indented._closed_0" = { s("grindSeq1Indented") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grindseq_closed_0 "Lean.Parser.Tactic.Grind.grindSeq._closed_0" = { s("grindSeq") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grindSeqBracketed", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grindseqbracketed "Lean.Parser.Tactic.Grind.grindSeqBracketed" = {
        let v3220_x_1 = s("}");
        let v3221_x_1 = ctor(5, [v3220_x_1.clone()], 0).finish();
        let v3228_x_1 = c_l_lean_parser_tactic_grind_grindstep();
        let v3227_x_1 = s("sepByIndentSemicolon");
        let v3228_x_2 = f_l_lean_name_mkstr1(v3227_x_1.clone());
        let v3229_x_1 = ctor(1, [v3228_x_2.clone(), v3228_x_1.clone()], 0).finish();
        let v3229_x_2 = c_l_lean_parser_tactic_grind_grindseqbracketed_closed_5();
        let v3218_x_1 = ctor(1, [v3229_x_2.clone(), v3229_x_1.clone()], 0).finish();
        let v3224_x_1 = s("{");
        let v3218_x_2 = ctor(5, [v3224_x_1.clone()], 0).finish();
        let v3218_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3221_x_2 = ctor(2, [v3218_x_3.clone(), v3218_x_2.clone(), v3218_x_1.clone()], 0).finish();
        let v3221_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3222_x_1 = ctor(2, [v3221_x_3.clone(), v3221_x_2.clone(), v3221_x_1.clone()], 0).finish();
        let v3217_x_1 = c_l_lean_parser_tactic_grind_grindseqbracketed_closed_0();
        let v3217_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3217_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3217_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3217_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3222_x_2 = f_l_lean_name_mkstr5(v3217_x_5.clone(), v3217_x_4.clone(), v3217_x_3.clone(), v3217_x_2.clone(), v3217_x_1.clone());
        let v3222_x_3 = c_l_lean_parser_tactic_grind_grindseqbracketed_closed_0();
        ctor(9, [v3222_x_3.clone(), v3222_x_2.clone(), v3222_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grindseqbracketed_closed_0 "Lean.Parser.Tactic.Grind.grindSeqBracketed._closed_0" = { s("grindSeqBracketed") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grindseqbracketed_closed_5 "Lean.Parser.Tactic.Grind.grindSeqBracketed._closed_5" = {
        let x_1 = s("withoutPosition");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grindStep", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grindstep "Lean.Parser.Tactic.Grind.grindStep" = {
        let v3237_x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_8();
        let v3236_x_1 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3236_x_2 = c_l_lean_parser_tactic_grind_grindfilter_closed_4();
        let v3236_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3237_x_2 = ctor(2, [v3236_x_3.clone(), v3236_x_2.clone(), v3236_x_1.clone()], 0).finish();
        let v3237_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3238_x_1 = ctor(2, [v3237_x_3.clone(), v3237_x_2.clone(), v3237_x_1.clone()], 0).finish();
        let v3238_x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        let v3239_x_1 = ctor(1, [v3238_x_2.clone(), v3238_x_1.clone()], 0).finish();
        let v3234_x_1 = s("|");
        let v3235_x_1 = ctor(5, [v3234_x_1.clone()], 0).finish();
        let v3235_x_2 = c_l_lean_parser_tactic_grind_grindfilter_closed_4();
        let v3235_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3239_x_2 = ctor(2, [v3235_x_3.clone(), v3235_x_2.clone(), v3235_x_1.clone()], 0).finish();
        let v3239_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3240_x_1 = ctor(2, [v3239_x_3.clone(), v3239_x_2.clone(), v3239_x_1.clone()], 0).finish();
        let v3240_x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        let v3231_x_1 = ctor(1, [v3240_x_2.clone(), v3240_x_1.clone()], 0).finish();
        let v3231_x_2 = c_l_lean_parser_tactic_grind_grind_quot_closed_5();
        let v3231_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3232_x_1 = ctor(2, [v3231_x_3.clone(), v3231_x_2.clone(), v3231_x_1.clone()], 0).finish();
        let v3230_x_1 = c_l_lean_parser_tactic_grind_grindstep_closed_0();
        let v3230_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3230_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3230_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3230_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3232_x_2 = f_l_lean_name_mkstr5(v3230_x_5.clone(), v3230_x_4.clone(), v3230_x_3.clone(), v3230_x_2.clone(), v3230_x_1.clone());
        let v3232_x_3 = c_l_lean_parser_tactic_grind_grindstep_closed_0();
        ctor(9, [v3232_x_3.clone(), v3232_x_2.clone(), v3232_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_grindstep_closed_0 "Lean.Parser.Tactic.Grind.grindStep._closed_0" = { s("grindStep") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.grindTry_", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_grindtry "Lean.Parser.Tactic.Grind.grindTry_" = {
        let v3245_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v3244_x_1 = 0u8;
        let v3244_x_2 = s("try ");
        let v3245_x_2 = ctor(6, [v3244_x_2.clone()], 1).u8(0, v3244_x_1).finish();
        let v3245_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3246_x_1 = ctor(2, [v3245_x_3.clone(), v3245_x_2.clone(), v3245_x_1.clone()], 0).finish();
        let v3246_x_2 = nat(1022);
        let v3242_x_1 = s("grindTry_");
        let v3242_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3242_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3242_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3242_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3246_x_3 = f_l_lean_name_mkstr5(v3242_x_5.clone(), v3242_x_4.clone(), v3242_x_3.clone(), v3242_x_2.clone(), v3242_x_1.clone());
        ctor(3, [v3246_x_3.clone(), v3246_x_2.clone(), v3246_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.have", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_have "Lean.Parser.Tactic.Grind.have" = {
        let v3249_x_1 = s("letDecl");
        let v3250_x_1 = f_l_lean_name_mkstr1(v3249_x_1.clone());
        let v3251_x_1 = ctor(0, [v3250_x_1.clone()], 0).finish();
        let v3251_x_2 = c_l_lean_parser_tactic_grind_have_closed_2();
        let v3251_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3252_x_1 = ctor(2, [v3251_x_3.clone(), v3251_x_2.clone(), v3251_x_1.clone()], 0).finish();
        let v3252_x_2 = nat(1022);
        let v3247_x_1 = c_l_lean_parser_tactic_grind_have_closed_0();
        let v3247_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3247_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3247_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3247_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3252_x_3 = f_l_lean_name_mkstr5(v3247_x_5.clone(), v3247_x_4.clone(), v3247_x_3.clone(), v3247_x_2.clone(), v3247_x_1.clone());
        ctor(3, [v3252_x_3.clone(), v3252_x_2.clone(), v3252_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_have_closed_0 "Lean.Parser.Tactic.Grind.have._closed_0" = { s("have") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_have_closed_2 "Lean.Parser.Tactic.Grind.have._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_grind_have_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.haveSilent", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_havesilent "Lean.Parser.Tactic.Grind.haveSilent" = {
        let v3263_x_1 = c_l_lean_parser_tactic_grindlemma_closed_13();
        let v3261_x_1 = s(": ");
        let v3262_x_1 = ctor(5, [v3261_x_1.clone()], 0).finish();
        let v3259_x_1 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3256_x_1 = c_l_lean_parser_tactic_grinderase_closed_6();
        let v3256_x_2 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3256_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3257_x_1 = ctor(2, [v3256_x_3.clone(), v3256_x_2.clone(), v3256_x_1.clone()], 0).finish();
        let v3257_x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        let v3258_x_1 = ctor(1, [v3257_x_2.clone(), v3257_x_1.clone()], 0).finish();
        let v3258_x_2 = c_l_lean_parser_tactic_grind_have_closed_2();
        let v3258_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3259_x_2 = ctor(2, [v3258_x_3.clone(), v3258_x_2.clone(), v3258_x_1.clone()], 0).finish();
        let v3259_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3262_x_2 = ctor(2, [v3259_x_3.clone(), v3259_x_2.clone(), v3259_x_1.clone()], 0).finish();
        let v3262_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3263_x_2 = ctor(2, [v3262_x_3.clone(), v3262_x_2.clone(), v3262_x_1.clone()], 0).finish();
        let v3263_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3255_x_1 = ctor(2, [v3263_x_3.clone(), v3263_x_2.clone(), v3263_x_1.clone()], 0).finish();
        let v3255_x_2 = nat(1022);
        let v3254_x_1 = s("haveSilent");
        let v3254_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3254_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3254_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3254_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3255_x_3 = f_l_lean_name_mkstr5(v3254_x_5.clone(), v3254_x_4.clone(), v3254_x_3.clone(), v3254_x_2.clone(), v3254_x_1.clone());
        ctor(3, [v3255_x_3.clone(), v3255_x_2.clone(), v3255_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.instantiate", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_instantiate "Lean.Parser.Tactic.Grind.instantiate" = {
        let v3272_x_1 = c_l_lean_parser_tactic_grind_instantiate_closed_20();
        let v3269_x_1 = c_l_lean_parser_tactic_grind_instantiate_closed_17();
        let v3269_x_2 = c_l_lean_parser_tactic_grind_instantiate_closed_12();
        let v3269_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3272_x_2 = ctor(2, [v3269_x_3.clone(), v3269_x_2.clone(), v3269_x_1.clone()], 0).finish();
        let v3272_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3273_x_1 = ctor(2, [v3272_x_3.clone(), v3272_x_2.clone(), v3272_x_1.clone()], 0).finish();
        let v3273_x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        let v3274_x_1 = ctor(1, [v3273_x_2.clone(), v3273_x_1.clone()], 0).finish();
        let v3281_x_1 = 0u8;
        let v3281_x_2 = s(" approx");
        let v3282_x_1 = ctor(6, [v3281_x_2.clone()], 1).u8(0, v3281_x_1).finish();
        let v3282_x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        let v3265_x_1 = ctor(1, [v3282_x_2.clone(), v3282_x_1.clone()], 0).finish();
        let v3277_x_1 = 0u8;
        let v3277_x_2 = s(" only");
        let v3278_x_1 = ctor(6, [v3277_x_2.clone()], 1).u8(0, v3277_x_1).finish();
        let v3278_x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        let v3279_x_1 = ctor(1, [v3278_x_2.clone(), v3278_x_1.clone()], 0).finish();
        let v3271_x_1 = 0u8;
        let v3271_x_2 = c_l_lean_parser_tactic_grind_instantiate_closed_0();
        let v3279_x_2 = ctor(6, [v3271_x_2.clone()], 1).u8(0, v3271_x_1).finish();
        let v3279_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3265_x_2 = ctor(2, [v3279_x_3.clone(), v3279_x_2.clone(), v3279_x_1.clone()], 0).finish();
        let v3265_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3274_x_2 = ctor(2, [v3265_x_3.clone(), v3265_x_2.clone(), v3265_x_1.clone()], 0).finish();
        let v3274_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3275_x_1 = ctor(2, [v3274_x_3.clone(), v3274_x_2.clone(), v3274_x_1.clone()], 0).finish();
        let v3275_x_2 = nat(1022);
        let v3264_x_1 = c_l_lean_parser_tactic_grind_instantiate_closed_0();
        let v3264_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3264_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3264_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3264_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3275_x_3 = f_l_lean_name_mkstr5(v3264_x_5.clone(), v3264_x_4.clone(), v3264_x_3.clone(), v3264_x_2.clone(), v3264_x_1.clone());
        ctor(3, [v3275_x_3.clone(), v3275_x_2.clone(), v3275_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_instantiate_closed_0 "Lean.Parser.Tactic.Grind.instantiate._closed_0" = { s("instantiate") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_instantiate_closed_12 "Lean.Parser.Tactic.Grind.instantiate._closed_12" = { let x_1 = s(" ["); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_instantiate_closed_13 "Lean.Parser.Tactic.Grind.instantiate._closed_13" = { s(",") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_instantiate_closed_15 "Lean.Parser.Tactic.Grind.instantiate._closed_15" = { let x_1 = s(", "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_instantiate_closed_17 "Lean.Parser.Tactic.Grind.instantiate._closed_17" = {
        let v3268_x_1 = 1u8;
        let v3268_x_2 = c_l_lean_parser_tactic_grind_instantiate_closed_15();
        let v3268_x_3 = c_l_lean_parser_tactic_grind_instantiate_closed_13();
        let v3268_x_4 = c_l_lean_parser_tactic_grind_thm();
        let x_1 = ctor(10, [v3268_x_4.clone(), v3268_x_3.clone(), v3268_x_2.clone()], 1).u8(0, v3268_x_1).finish();
        let x_2 = c_l_lean_parser_tactic_grind_grindseqbracketed_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_instantiate_closed_20 "Lean.Parser.Tactic.Grind.instantiate._closed_20" = { let x_1 = s("]"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.lia", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_lia "Lean.Parser.Tactic.Grind.lia" = {
        let v3284_x_1 = 0u8;
        let v3284_x_2 = c_l_lean_parser_tactic_grind_lia_closed_0();
        let v3285_x_1 = ctor(6, [v3284_x_2.clone()], 1).u8(0, v3284_x_1).finish();
        let v3285_x_2 = nat(1024);
        let v3283_x_1 = c_l_lean_parser_tactic_grind_lia_closed_0();
        let v3283_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3283_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3283_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3283_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3285_x_3 = f_l_lean_name_mkstr5(v3283_x_5.clone(), v3283_x_4.clone(), v3283_x_3.clone(), v3283_x_2.clone(), v3283_x_1.clone());
        ctor(3, [v3285_x_3.clone(), v3285_x_2.clone(), v3285_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_lia_closed_0 "Lean.Parser.Tactic.Grind.lia._closed_0" = { s("lia") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.linarith", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_linarith "Lean.Parser.Tactic.Grind.linarith" = {
        let v3288_x_1 = 0u8;
        let v3288_x_2 = c_l_lean_parser_tactic_grind_linarith_closed_0();
        let v3290_x_1 = ctor(6, [v3288_x_2.clone()], 1).u8(0, v3288_x_1).finish();
        let v3290_x_2 = nat(1024);
        let v3286_x_1 = c_l_lean_parser_tactic_grind_linarith_closed_0();
        let v3286_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3286_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3286_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3286_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3290_x_3 = f_l_lean_name_mkstr5(v3286_x_5.clone(), v3286_x_4.clone(), v3286_x_3.clone(), v3286_x_2.clone(), v3286_x_1.clone());
        ctor(3, [v3290_x_3.clone(), v3290_x_2.clone(), v3290_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_linarith_closed_0 "Lean.Parser.Tactic.Grind.linarith._closed_0" = { s("linarith") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.mbtc", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_mbtc "Lean.Parser.Tactic.Grind.mbtc" = {
        let v3294_x_1 = 0u8;
        let v3294_x_2 = c_l_lean_parser_tactic_grind_mbtc_closed_0();
        let v3295_x_1 = ctor(6, [v3294_x_2.clone()], 1).u8(0, v3294_x_1).finish();
        let v3295_x_2 = nat(1024);
        let v3293_x_1 = c_l_lean_parser_tactic_grind_mbtc_closed_0();
        let v3293_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3293_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3293_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3293_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3295_x_3 = f_l_lean_name_mkstr5(v3293_x_5.clone(), v3293_x_4.clone(), v3293_x_3.clone(), v3293_x_2.clone(), v3293_x_1.clone());
        ctor(3, [v3295_x_3.clone(), v3295_x_2.clone(), v3295_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_mbtc_closed_0 "Lean.Parser.Tactic.Grind.mbtc._closed_0" = { s("mbtc") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.nestedTacticCore", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_nestedtacticcore "Lean.Parser.Tactic.Grind.nestedTacticCore" = {
        let v3305_x_1 = s("tacticSeq");
        let v3306_x_1 = f_l_lean_name_mkstr1(v3305_x_1.clone());
        let v3298_x_1 = ctor(0, [v3306_x_1.clone()], 0).finish();
        let v3303_x_1 = c_l_lean_parser_tactic_grind_nestedtacticcore_closed_5();
        let v3301_x_1 = 0u8;
        let v3301_x_2 = s("tactic");
        let v3303_x_2 = ctor(6, [v3301_x_2.clone()], 1).u8(0, v3301_x_1).finish();
        let v3303_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3298_x_2 = ctor(2, [v3303_x_3.clone(), v3303_x_2.clone(), v3303_x_1.clone()], 0).finish();
        let v3298_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3299_x_1 = ctor(2, [v3298_x_3.clone(), v3298_x_2.clone(), v3298_x_1.clone()], 0).finish();
        let v3299_x_2 = nat(1022);
        let v3297_x_1 = s("nestedTacticCore");
        let v3297_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3297_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3297_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3297_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3299_x_3 = f_l_lean_name_mkstr5(v3297_x_5.clone(), v3297_x_4.clone(), v3297_x_3.clone(), v3297_x_2.clone(), v3297_x_1.clone());
        ctor(3, [v3299_x_3.clone(), v3299_x_2.clone(), v3299_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_nestedtacticcore_closed_5 "Lean.Parser.Tactic.Grind.nestedTacticCore._closed_5" = { let x_1 = s(" => "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.next", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_next "Lean.Parser.Tactic.Grind.next" = {
        let v3314_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v3313_x_1 = c_l_lean_parser_tactic_grind_nestedtacticcore_closed_5();
        let v3311_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v3311_x_2 = c_l_lean_parser_tactic_grind_finish_closed_4();
        let v3312_x_1 = ctor(1, [v3311_x_2.clone(), v3311_x_1.clone()], 0).finish();
        let v3310_x_1 = 0u8;
        let v3310_x_2 = s("next ");
        let v3312_x_2 = ctor(6, [v3310_x_2.clone()], 1).u8(0, v3310_x_1).finish();
        let v3312_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3313_x_2 = ctor(2, [v3312_x_3.clone(), v3312_x_2.clone(), v3312_x_1.clone()], 0).finish();
        let v3313_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3314_x_2 = ctor(2, [v3313_x_3.clone(), v3313_x_2.clone(), v3313_x_1.clone()], 0).finish();
        let v3314_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3315_x_1 = ctor(2, [v3314_x_3.clone(), v3314_x_2.clone(), v3314_x_1.clone()], 0).finish();
        let v3315_x_2 = nat(1022);
        let v3308_x_1 = s("next");
        let v3308_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3308_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3308_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3308_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3315_x_3 = f_l_lean_name_mkstr5(v3308_x_5.clone(), v3308_x_4.clone(), v3308_x_3.clone(), v3308_x_2.clone(), v3308_x_1.clone());
        ctor(3, [v3315_x_3.clone(), v3315_x_2.clone(), v3315_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.paren", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_paren "Lean.Parser.Tactic.Grind.paren" = {
        let v3324_x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_10();
        let v3322_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v3322_x_2 = c_l_lean_parser_tactic_grind_grindseqbracketed_closed_5();
        let v3323_x_1 = ctor(1, [v3322_x_2.clone(), v3322_x_1.clone()], 0).finish();
        let v3100_x_1 = 0u8;
        let v3100_x_2 = c_l_lean_parser_tactic_grind_grind_filter_x28_x29_closed_2();
        let v3323_x_2 = ctor(6, [v3100_x_2.clone()], 1).u8(0, v3100_x_1).finish();
        let v3323_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3324_x_2 = ctor(2, [v3323_x_3.clone(), v3323_x_2.clone(), v3323_x_1.clone()], 0).finish();
        let v3324_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3325_x_1 = ctor(2, [v3324_x_3.clone(), v3324_x_2.clone(), v3324_x_1.clone()], 0).finish();
        let v3325_x_2 = nat(1024);
        let v3321_x_1 = s("paren");
        let v3321_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3321_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3321_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3321_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3325_x_3 = f_l_lean_name_mkstr5(v3321_x_5.clone(), v3321_x_4.clone(), v3321_x_3.clone(), v3321_x_2.clone(), v3321_x_1.clone());
        ctor(3, [v3325_x_3.clone(), v3325_x_2.clone(), v3325_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.renameI", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_renamei "Lean.Parser.Tactic.Grind.renameI" = {
        let v3330_x_1 = c_l_lean_parser_tactic_grind_renamei_closed_5();
        let v3330_x_2 = c_l_lean_parser_tactic_grind_first_closed_7();
        let v3331_x_1 = ctor(1, [v3330_x_2.clone(), v3330_x_1.clone()], 0).finish();
        let v3329_x_1 = 0u8;
        let v3329_x_2 = s("rename_i");
        let v3331_x_2 = ctor(6, [v3329_x_2.clone()], 1).u8(0, v3329_x_1).finish();
        let v3331_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3332_x_1 = ctor(2, [v3331_x_3.clone(), v3331_x_2.clone(), v3331_x_1.clone()], 0).finish();
        let v3332_x_2 = nat(1022);
        let v3327_x_1 = s("renameI");
        let v3327_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3327_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3327_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3327_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3332_x_3 = f_l_lean_name_mkstr5(v3327_x_5.clone(), v3327_x_4.clone(), v3327_x_3.clone(), v3327_x_2.clone(), v3327_x_1.clone());
        ctor(3, [v3332_x_3.clone(), v3332_x_2.clone(), v3332_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_renamei_closed_4 "Lean.Parser.Tactic.Grind.renameI._closed_4" = {
        let x_1 = c_l_lean_parser_tactic_grind_grindfilter_closed_4();
        let x_2 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_renamei_closed_5 "Lean.Parser.Tactic.Grind.renameI._closed_5" = {
        let x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let x_2 = c_l_lean_parser_tactic_grind_renamei_closed_4();
        let x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.ring", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_ring "Lean.Parser.Tactic.Grind.ring" = {
        let v3334_x_1 = 0u8;
        let v3334_x_2 = c_l_lean_parser_tactic_grind_ring_closed_0();
        let v3335_x_1 = ctor(6, [v3334_x_2.clone()], 1).u8(0, v3334_x_1).finish();
        let v3335_x_2 = nat(1024);
        let v3333_x_1 = c_l_lean_parser_tactic_grind_ring_closed_0();
        let v3333_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3333_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3333_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3333_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3335_x_3 = f_l_lean_name_mkstr5(v3333_x_5.clone(), v3333_x_4.clone(), v3333_x_3.clone(), v3333_x_2.clone(), v3333_x_1.clone());
        ctor(3, [v3335_x_3.clone(), v3335_x_2.clone(), v3335_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_ring_closed_0 "Lean.Parser.Tactic.Grind.ring._closed_0" = { s("ring") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.setConfig", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_setconfig "Lean.Parser.Tactic.Grind.setConfig" = {
        let v3343_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v3342_x_1 = c_l_lean_parser_tactic_grind_setoption_closed_18();
        let v3340_x_1 = G_L_LEAN_PARSER_TACTIC_CONFIGITEM.get().clone();
        let v3340_x_2 = c_l_lean_parser_tactic_grind_first_closed_7();
        let v3341_x_1 = ctor(1, [v3340_x_2.clone(), v3340_x_1.clone()], 0).finish();
        let v3339_x_1 = 0u8;
        let v3339_x_2 = s("set_config ");
        let v3341_x_2 = ctor(6, [v3339_x_2.clone()], 1).u8(0, v3339_x_1).finish();
        let v3341_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3342_x_2 = ctor(2, [v3341_x_3.clone(), v3341_x_2.clone(), v3341_x_1.clone()], 0).finish();
        let v3342_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3343_x_2 = ctor(2, [v3342_x_3.clone(), v3342_x_2.clone(), v3342_x_1.clone()], 0).finish();
        let v3343_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3344_x_1 = ctor(2, [v3343_x_3.clone(), v3343_x_2.clone(), v3343_x_1.clone()], 0).finish();
        let v3344_x_2 = nat(1022);
        let v3337_x_1 = s("setConfig");
        let v3337_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3337_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3337_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3337_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3344_x_3 = f_l_lean_name_mkstr5(v3337_x_5.clone(), v3337_x_4.clone(), v3337_x_3.clone(), v3337_x_2.clone(), v3337_x_1.clone());
        ctor(3, [v3344_x_3.clone(), v3344_x_2.clone(), v3344_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.setOption", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_setoption "Lean.Parser.Tactic.Grind.setOption" = {
        let v3357_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v3355_x_1 = c_l_lean_parser_tactic_grind_setoption_closed_18();
        let v3351_x_1 = s("optionValue");
        let v3352_x_1 = f_l_lean_name_mkstr1(v3351_x_1.clone());
        let v3353_x_1 = ctor(0, [v3352_x_1.clone()], 0).finish();
        let v3349_x_1 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3364_x_1 = c_l_lean_parser_tactic_grinderase_closed_6();
        let v3363_x_1 = c_l_lean_parser_tactic_anchor_closed_11();
        let v3361_x_1 = s(".");
        let v3362_x_1 = ctor(5, [v3361_x_1.clone()], 0).finish();
        let v3362_x_2 = c_l_lean_parser_tactic_anchor_closed_11();
        let v3362_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3363_x_2 = ctor(2, [v3362_x_3.clone(), v3362_x_2.clone(), v3362_x_1.clone()], 0).finish();
        let v3363_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3364_x_2 = ctor(2, [v3363_x_3.clone(), v3363_x_2.clone(), v3363_x_1.clone()], 0).finish();
        let v3364_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3365_x_1 = ctor(2, [v3364_x_3.clone(), v3364_x_2.clone(), v3364_x_1.clone()], 0).finish();
        let v3365_x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        let v3347_x_1 = ctor(1, [v3365_x_2.clone(), v3365_x_1.clone()], 0).finish();
        let v3347_x_2 = c_l_lean_parser_tactic_grinderase_closed_6();
        let v3347_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3348_x_1 = ctor(2, [v3347_x_3.clone(), v3347_x_2.clone(), v3347_x_1.clone()], 0).finish();
        let v3359_x_1 = 0u8;
        let v3359_x_2 = s("set_option ");
        let v3348_x_2 = ctor(6, [v3359_x_2.clone()], 1).u8(0, v3359_x_1).finish();
        let v3348_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3349_x_2 = ctor(2, [v3348_x_3.clone(), v3348_x_2.clone(), v3348_x_1.clone()], 0).finish();
        let v3349_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3353_x_2 = ctor(2, [v3349_x_3.clone(), v3349_x_2.clone(), v3349_x_1.clone()], 0).finish();
        let v3353_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3355_x_2 = ctor(2, [v3353_x_3.clone(), v3353_x_2.clone(), v3353_x_1.clone()], 0).finish();
        let v3355_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3357_x_2 = ctor(2, [v3355_x_3.clone(), v3355_x_2.clone(), v3355_x_1.clone()], 0).finish();
        let v3357_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3358_x_1 = ctor(2, [v3357_x_3.clone(), v3357_x_2.clone(), v3357_x_1.clone()], 0).finish();
        let v3358_x_2 = nat(1022);
        let v3346_x_1 = s("setOption");
        let v3346_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3346_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3346_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3346_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3358_x_3 = f_l_lean_name_mkstr5(v3346_x_5.clone(), v3346_x_4.clone(), v3346_x_3.clone(), v3346_x_2.clone(), v3346_x_1.clone());
        ctor(3, [v3358_x_3.clone(), v3358_x_2.clone(), v3358_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_setoption_closed_18 "Lean.Parser.Tactic.Grind.setOption._closed_18" = { let x_1 = s(" in "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.showAsserted", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_showasserted "Lean.Parser.Tactic.Grind.showAsserted" = {
        let v3371_x_1 = c_l_lean_parser_tactic_grind_grindfilter();
        let v3370_x_1 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3369_x_1 = 0u8;
        let v3369_x_2 = s("show_asserted");
        let v3370_x_2 = ctor(6, [v3369_x_2.clone()], 1).u8(0, v3369_x_1).finish();
        let v3370_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3371_x_2 = ctor(2, [v3370_x_3.clone(), v3370_x_2.clone(), v3370_x_1.clone()], 0).finish();
        let v3371_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3372_x_1 = ctor(2, [v3371_x_3.clone(), v3371_x_2.clone(), v3371_x_1.clone()], 0).finish();
        let v3372_x_2 = nat(1022);
        let v3367_x_1 = s("showAsserted");
        let v3367_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3367_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3367_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3367_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3372_x_3 = f_l_lean_name_mkstr5(v3367_x_5.clone(), v3367_x_4.clone(), v3367_x_3.clone(), v3367_x_2.clone(), v3367_x_1.clone());
        ctor(3, [v3372_x_3.clone(), v3372_x_2.clone(), v3372_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.showCases", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_showcases "Lean.Parser.Tactic.Grind.showCases" = {
        let v3378_x_1 = c_l_lean_parser_tactic_grind_grindfilter();
        let v3377_x_1 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3376_x_1 = 0u8;
        let v3376_x_2 = s("show_cases");
        let v3377_x_2 = ctor(6, [v3376_x_2.clone()], 1).u8(0, v3376_x_1).finish();
        let v3377_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3378_x_2 = ctor(2, [v3377_x_3.clone(), v3377_x_2.clone(), v3377_x_1.clone()], 0).finish();
        let v3378_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3379_x_1 = ctor(2, [v3378_x_3.clone(), v3378_x_2.clone(), v3378_x_1.clone()], 0).finish();
        let v3379_x_2 = nat(1022);
        let v3374_x_1 = s("showCases");
        let v3374_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3374_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3374_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3374_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3379_x_3 = f_l_lean_name_mkstr5(v3374_x_5.clone(), v3374_x_4.clone(), v3374_x_3.clone(), v3374_x_2.clone(), v3374_x_1.clone());
        ctor(3, [v3379_x_3.clone(), v3379_x_2.clone(), v3379_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.showEqcs", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_showeqcs "Lean.Parser.Tactic.Grind.showEqcs" = {
        let v3385_x_1 = c_l_lean_parser_tactic_grind_grindfilter();
        let v3384_x_1 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3383_x_1 = 0u8;
        let v3383_x_2 = s("show_eqcs");
        let v3384_x_2 = ctor(6, [v3383_x_2.clone()], 1).u8(0, v3383_x_1).finish();
        let v3384_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3385_x_2 = ctor(2, [v3384_x_3.clone(), v3384_x_2.clone(), v3384_x_1.clone()], 0).finish();
        let v3385_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3386_x_1 = ctor(2, [v3385_x_3.clone(), v3385_x_2.clone(), v3385_x_1.clone()], 0).finish();
        let v3386_x_2 = nat(1022);
        let v3381_x_1 = s("showEqcs");
        let v3381_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3381_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3381_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3381_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3386_x_3 = f_l_lean_name_mkstr5(v3381_x_5.clone(), v3381_x_4.clone(), v3381_x_3.clone(), v3381_x_2.clone(), v3381_x_1.clone());
        ctor(3, [v3386_x_3.clone(), v3386_x_2.clone(), v3386_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.showFalse", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_showfalse "Lean.Parser.Tactic.Grind.showFalse" = {
        let v3392_x_1 = c_l_lean_parser_tactic_grind_grindfilter();
        let v3391_x_1 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3390_x_1 = 0u8;
        let v3390_x_2 = s("show_false");
        let v3391_x_2 = ctor(6, [v3390_x_2.clone()], 1).u8(0, v3390_x_1).finish();
        let v3391_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3392_x_2 = ctor(2, [v3391_x_3.clone(), v3391_x_2.clone(), v3391_x_1.clone()], 0).finish();
        let v3392_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3393_x_1 = ctor(2, [v3392_x_3.clone(), v3392_x_2.clone(), v3392_x_1.clone()], 0).finish();
        let v3393_x_2 = nat(1022);
        let v3388_x_1 = s("showFalse");
        let v3388_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3388_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3388_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3388_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3393_x_3 = f_l_lean_name_mkstr5(v3388_x_5.clone(), v3388_x_4.clone(), v3388_x_3.clone(), v3388_x_2.clone(), v3388_x_1.clone());
        ctor(3, [v3393_x_3.clone(), v3393_x_2.clone(), v3393_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.showGoals", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_showgoals "Lean.Parser.Tactic.Grind.showGoals" = {
        let v3397_x_1 = 0u8;
        let v3397_x_2 = s("show_goals");
        let v3398_x_1 = ctor(6, [v3397_x_2.clone()], 1).u8(0, v3397_x_1).finish();
        let v3398_x_2 = nat(1024);
        let v3395_x_1 = s("showGoals");
        let v3395_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3395_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3395_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3395_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3398_x_3 = f_l_lean_name_mkstr5(v3395_x_5.clone(), v3395_x_4.clone(), v3395_x_3.clone(), v3395_x_2.clone(), v3395_x_1.clone());
        ctor(3, [v3398_x_3.clone(), v3398_x_2.clone(), v3398_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.showLocalThms", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_showlocalthms "Lean.Parser.Tactic.Grind.showLocalThms" = {
        let v3402_x_1 = 0u8;
        let v3402_x_2 = s("show_local_thms");
        let v3403_x_1 = ctor(6, [v3402_x_2.clone()], 1).u8(0, v3402_x_1).finish();
        let v3403_x_2 = nat(1024);
        let v3400_x_1 = s("showLocalThms");
        let v3400_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3400_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3400_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3400_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3403_x_3 = f_l_lean_name_mkstr5(v3400_x_5.clone(), v3400_x_4.clone(), v3400_x_3.clone(), v3400_x_2.clone(), v3400_x_1.clone());
        ctor(3, [v3403_x_3.clone(), v3403_x_2.clone(), v3403_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.showState", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_showstate "Lean.Parser.Tactic.Grind.showState" = {
        let v3409_x_1 = c_l_lean_parser_tactic_grind_grindfilter();
        let v3408_x_1 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3407_x_1 = 0u8;
        let v3407_x_2 = s("show_state");
        let v3408_x_2 = ctor(6, [v3407_x_2.clone()], 1).u8(0, v3407_x_1).finish();
        let v3408_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3409_x_2 = ctor(2, [v3408_x_3.clone(), v3408_x_2.clone(), v3408_x_1.clone()], 0).finish();
        let v3409_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3410_x_1 = ctor(2, [v3409_x_3.clone(), v3409_x_2.clone(), v3409_x_1.clone()], 0).finish();
        let v3410_x_2 = nat(1022);
        let v3405_x_1 = s("showState");
        let v3405_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3405_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3405_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3405_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3410_x_3 = f_l_lean_name_mkstr5(v3405_x_5.clone(), v3405_x_4.clone(), v3405_x_3.clone(), v3405_x_2.clone(), v3405_x_1.clone());
        ctor(3, [v3410_x_3.clone(), v3410_x_2.clone(), v3410_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.showTerm", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_showterm "Lean.Parser.Tactic.Grind.showTerm" = {
        let v3415_x_1 = c_l_lean_parser_tactic_grind_grindseq();
        let v3414_x_1 = 0u8;
        let v3414_x_2 = s("show_term ");
        let v3415_x_2 = ctor(6, [v3414_x_2.clone()], 1).u8(0, v3414_x_1).finish();
        let v3415_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3416_x_1 = ctor(2, [v3415_x_3.clone(), v3415_x_2.clone(), v3415_x_1.clone()], 0).finish();
        let v3416_x_2 = nat(1022);
        let v3412_x_1 = s("showTerm");
        let v3412_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3412_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3412_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3412_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3416_x_3 = f_l_lean_name_mkstr5(v3412_x_5.clone(), v3412_x_4.clone(), v3412_x_3.clone(), v3412_x_2.clone(), v3412_x_1.clone());
        ctor(3, [v3416_x_3.clone(), v3416_x_2.clone(), v3416_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.showTrue", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_showtrue "Lean.Parser.Tactic.Grind.showTrue" = {
        let v3422_x_1 = c_l_lean_parser_tactic_grind_grindfilter();
        let v3421_x_1 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3420_x_1 = 0u8;
        let v3420_x_2 = s("show_true");
        let v3421_x_2 = ctor(6, [v3420_x_2.clone()], 1).u8(0, v3420_x_1).finish();
        let v3421_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3422_x_2 = ctor(2, [v3421_x_3.clone(), v3421_x_2.clone(), v3421_x_1.clone()], 0).finish();
        let v3422_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3423_x_1 = ctor(2, [v3422_x_3.clone(), v3422_x_2.clone(), v3422_x_1.clone()], 0).finish();
        let v3423_x_2 = nat(1022);
        let v3418_x_1 = s("showTrue");
        let v3418_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3418_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3418_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3418_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3423_x_3 = f_l_lean_name_mkstr5(v3418_x_5.clone(), v3418_x_4.clone(), v3418_x_3.clone(), v3418_x_2.clone(), v3418_x_1.clone());
        ctor(3, [v3423_x_3.clone(), v3423_x_2.clone(), v3423_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.skip", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_skip "Lean.Parser.Tactic.Grind.skip" = {
        let v3425_x_1 = 0u8;
        let v3425_x_2 = c_l_lean_parser_tactic_grind_skip_closed_0();
        let v3426_x_1 = ctor(6, [v3425_x_2.clone()], 1).u8(0, v3425_x_1).finish();
        let v3426_x_2 = nat(1024);
        let v3424_x_1 = c_l_lean_parser_tactic_grind_skip_closed_0();
        let v3424_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3424_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3424_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3424_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3426_x_3 = f_l_lean_name_mkstr5(v3424_x_5.clone(), v3424_x_4.clone(), v3424_x_3.clone(), v3424_x_2.clone(), v3424_x_1.clone());
        ctor(3, [v3426_x_3.clone(), v3426_x_2.clone(), v3426_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_skip_closed_0 "Lean.Parser.Tactic.Grind.skip._closed_0" = { s("skip") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.sorry", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_sorry "Lean.Parser.Tactic.Grind.sorry" = {
        let v3428_x_1 = 0u8;
        let v3428_x_2 = c_l_lean_parser_tactic_grind_sorry_closed_0();
        let v3429_x_1 = ctor(6, [v3428_x_2.clone()], 1).u8(0, v3428_x_1).finish();
        let v3429_x_2 = nat(1024);
        let v3427_x_1 = c_l_lean_parser_tactic_grind_sorry_closed_0();
        let v3427_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3427_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3427_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3427_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3429_x_3 = f_l_lean_name_mkstr5(v3427_x_5.clone(), v3427_x_4.clone(), v3427_x_3.clone(), v3427_x_2.clone(), v3427_x_1.clone());
        ctor(3, [v3429_x_3.clone(), v3429_x_2.clone(), v3429_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_sorry_closed_0 "Lean.Parser.Tactic.Grind.sorry._closed_0" = { s("sorry") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symApply", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symapply "Lean.Parser.Tactic.Grind.symApply" = {
        let v3434_x_1 = c_l_lean_parser_tactic_grindlemma_closed_13();
        let v3433_x_1 = 0u8;
        let v3433_x_2 = s("apply ");
        let v3434_x_2 = ctor(6, [v3433_x_2.clone()], 1).u8(0, v3433_x_1).finish();
        let v3434_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3435_x_1 = ctor(2, [v3434_x_3.clone(), v3434_x_2.clone(), v3434_x_1.clone()], 0).finish();
        let v3435_x_2 = nat(1022);
        let v3431_x_1 = s("symApply");
        let v3431_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3431_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3431_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3431_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3435_x_3 = f_l_lean_name_mkstr5(v3431_x_5.clone(), v3431_x_4.clone(), v3431_x_3.clone(), v3431_x_2.clone(), v3431_x_1.clone());
        ctor(3, [v3435_x_3.clone(), v3435_x_2.clone(), v3435_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symByContra", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symbycontra "Lean.Parser.Tactic.Grind.symByContra" = {
        let v3439_x_1 = 0u8;
        let v3439_x_2 = s("by_contra");
        let v3440_x_1 = ctor(6, [v3439_x_2.clone()], 1).u8(0, v3439_x_1).finish();
        let v3440_x_2 = nat(1024);
        let v3437_x_1 = s("symByContra");
        let v3437_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3437_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3437_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3437_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3440_x_3 = f_l_lean_name_mkstr5(v3437_x_5.clone(), v3437_x_4.clone(), v3437_x_3.clone(), v3437_x_2.clone(), v3437_x_1.clone());
        ctor(3, [v3440_x_3.clone(), v3440_x_2.clone(), v3440_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symCbv", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symcbv "Lean.Parser.Tactic.Grind.symCbv" = {
        let v3444_x_1 = 0u8;
        let v3444_x_2 = s("cbv");
        let v3445_x_1 = ctor(6, [v3444_x_2.clone()], 1).u8(0, v3444_x_1).finish();
        let v3445_x_2 = nat(1024);
        let v3442_x_1 = s("symCbv");
        let v3442_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3442_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3442_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3442_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3445_x_3 = f_l_lean_name_mkstr5(v3442_x_5.clone(), v3442_x_4.clone(), v3442_x_3.clone(), v3442_x_2.clone(), v3442_x_1.clone());
        ctor(3, [v3445_x_3.clone(), v3445_x_2.clone(), v3445_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symDSimp", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symdsimp "Lean.Parser.Tactic.Grind.symDSimp" = {
        let v3450_x_1 = c_l_lean_parser_tactic_grind_instantiate_closed_20();
        let v3448_x_1 = 0u8;
        let v3448_x_2 = c_l_lean_parser_tactic_grind_instantiate_closed_15();
        let v3448_x_3 = c_l_lean_parser_tactic_grind_instantiate_closed_13();
        let v3460_x_1 = c_l_lean_parser_tactic_grinderase_closed_6();
        let v3458_x_1 = c_l_lean_parser_tactic_grind_symdsimp_closed_5();
        let v3459_x_1 = ctor(5, [v3458_x_1.clone()], 0).finish();
        let v3457_x_1 = c_l_lean_parser_tactic_grind_symdsimp_closed_5();
        let v3457_x_2 = c_l_lean_parser_tactic_grind_symintro_closed_12();
        let v3459_x_2 = f_l_lean_name_mkstr2(v3457_x_2.clone(), v3457_x_1.clone());
        let v3459_x_3 = c_l_lean_parser_tactic_grind_symdsimp_closed_5();
        let v3460_x_2 = ctor(9, [v3459_x_3.clone(), v3459_x_2.clone(), v3459_x_1.clone()], 0).finish();
        let v3460_x_3 = c_l_lean_parser_tactic_grindparam_closed_3();
        let v3448_x_4 = ctor(2, [v3460_x_3.clone(), v3460_x_2.clone(), v3460_x_1.clone()], 0).finish();
        let v3449_x_1 = ctor(10, [v3448_x_4.clone(), v3448_x_3.clone(), v3448_x_2.clone()], 1).u8(0, v3448_x_1).finish();
        let v3449_x_2 = c_l_lean_parser_tactic_grind_instantiate_closed_12();
        let v3449_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3450_x_2 = ctor(2, [v3449_x_3.clone(), v3449_x_2.clone(), v3449_x_1.clone()], 0).finish();
        let v3450_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3451_x_1 = ctor(2, [v3450_x_3.clone(), v3450_x_2.clone(), v3450_x_1.clone()], 0).finish();
        let v3451_x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        let v3452_x_1 = ctor(1, [v3451_x_2.clone(), v3451_x_1.clone()], 0).finish();
        let v3456_x_1 = c_l_lean_parser_tactic_grind_symsimp_closed_5();
        let v3455_x_1 = 0u8;
        let v3455_x_2 = s("dsimp");
        let v3456_x_2 = ctor(6, [v3455_x_2.clone()], 1).u8(0, v3455_x_1).finish();
        let v3456_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3452_x_2 = ctor(2, [v3456_x_3.clone(), v3456_x_2.clone(), v3456_x_1.clone()], 0).finish();
        let v3452_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3453_x_1 = ctor(2, [v3452_x_3.clone(), v3452_x_2.clone(), v3452_x_1.clone()], 0).finish();
        let v3453_x_2 = nat(1022);
        let v3447_x_1 = s("symDSimp");
        let v3447_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3447_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3447_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3447_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3453_x_3 = f_l_lean_name_mkstr5(v3447_x_5.clone(), v3447_x_4.clone(), v3447_x_3.clone(), v3447_x_2.clone(), v3447_x_1.clone());
        ctor(3, [v3453_x_3.clone(), v3453_x_2.clone(), v3453_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symdsimp_closed_5 "Lean.Parser.Tactic.Grind.symDSimp._closed_5" = { s("*") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symInternalize", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_syminternalize "Lean.Parser.Tactic.Grind.symInternalize" = {
        let v3463_x_1 = c_l_lean_parser_tactic_grind_grind_filtergen_x3c_00_closed_9();
        let v3463_x_2 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3463_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3464_x_1 = ctor(2, [v3463_x_3.clone(), v3463_x_2.clone(), v3463_x_1.clone()], 0).finish();
        let v3464_x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        let v3465_x_1 = ctor(1, [v3464_x_2.clone(), v3464_x_1.clone()], 0).finish();
        let v3465_x_2 = c_l_lean_parser_tactic_grind_symintro_closed_6();
        let v3465_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3466_x_1 = ctor(2, [v3465_x_3.clone(), v3465_x_2.clone(), v3465_x_1.clone()], 0).finish();
        let v3466_x_2 = nat(1022);
        let v3462_x_1 = s("symInternalize");
        let v3462_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3462_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3462_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3462_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3466_x_3 = f_l_lean_name_mkstr5(v3462_x_5.clone(), v3462_x_4.clone(), v3462_x_3.clone(), v3462_x_2.clone(), v3462_x_1.clone());
        ctor(3, [v3466_x_3.clone(), v3466_x_2.clone(), v3466_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symInternalizeAll", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_syminternalizeall "Lean.Parser.Tactic.Grind.symInternalizeAll" = {
        let v3470_x_1 = 0u8;
        let v3470_x_2 = s("internalize_all");
        let v3471_x_1 = ctor(6, [v3470_x_2.clone()], 1).u8(0, v3470_x_1).finish();
        let v3471_x_2 = nat(1024);
        let v3468_x_1 = s("symInternalizeAll");
        let v3468_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3468_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3468_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3468_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3471_x_3 = f_l_lean_name_mkstr5(v3468_x_5.clone(), v3468_x_4.clone(), v3468_x_3.clone(), v3468_x_2.clone(), v3468_x_1.clone());
        ctor(3, [v3471_x_3.clone(), v3471_x_2.clone(), v3471_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symIntro", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symintro "Lean.Parser.Tactic.Grind.symIntro" = {
        let v3486_x_1 = c_l_lean_parser_tactic_grind_symintro_closed_25();
        let v3485_x_1 = c_l_lean_parser_tactic_grind_symintro_closed_23();
        let v3485_x_2 = c_l_lean_parser_tactic_grind_symintro_closed_3();
        let v3485_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3486_x_2 = ctor(2, [v3485_x_3.clone(), v3485_x_2.clone(), v3485_x_1.clone()], 0).finish();
        let v3486_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3487_x_1 = ctor(2, [v3486_x_3.clone(), v3486_x_2.clone(), v3486_x_1.clone()], 0).finish();
        let v3487_x_2 = nat(1022);
        let v3473_x_1 = s("symIntro");
        let v3473_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3473_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3473_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3473_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3487_x_3 = f_l_lean_name_mkstr5(v3473_x_5.clone(), v3473_x_4.clone(), v3473_x_3.clone(), v3473_x_2.clone(), v3473_x_1.clone());
        ctor(3, [v3487_x_3.clone(), v3487_x_2.clone(), v3487_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symintro_closed_11 "Lean.Parser.Tactic.Grind.symIntro._closed_11" = { s("true") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symintro_closed_12 "Lean.Parser.Tactic.Grind.symIntro._closed_12" = { s("token") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symintro_closed_16 "Lean.Parser.Tactic.Grind.symIntro._closed_16" = { s("false") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symintro_closed_23 "Lean.Parser.Tactic.Grind.symIntro._closed_23" = {
        let v3484_x_1 = c_l_lean_parser_tactic_grind_grind_filter_quot_closed_10();
        let v3479_x_1 = 0u8;
        let v3479_x_2 = c_l_lean_parser_tactic_grind_symintro_closed_16();
        let v3480_x_1 = ctor(6, [v3479_x_2.clone()], 1).u8(0, v3479_x_1).finish();
        let v3478_x_1 = c_l_lean_parser_tactic_grind_symintro_closed_16();
        let v3478_x_2 = c_l_lean_parser_tactic_grind_symintro_closed_12();
        let v3480_x_2 = f_l_lean_name_mkstr2(v3478_x_2.clone(), v3478_x_1.clone());
        let v3480_x_3 = c_l_lean_parser_tactic_grind_symintro_closed_16();
        let v3482_x_1 = ctor(9, [v3480_x_3.clone(), v3480_x_2.clone(), v3480_x_1.clone()], 0).finish();
        let v3476_x_1 = 0u8;
        let v3476_x_2 = c_l_lean_parser_tactic_grind_symintro_closed_11();
        let v3477_x_1 = ctor(6, [v3476_x_2.clone()], 1).u8(0, v3476_x_1).finish();
        let v3475_x_1 = c_l_lean_parser_tactic_grind_symintro_closed_11();
        let v3475_x_2 = c_l_lean_parser_tactic_grind_symintro_closed_12();
        let v3477_x_2 = f_l_lean_name_mkstr2(v3475_x_2.clone(), v3475_x_1.clone());
        let v3477_x_3 = c_l_lean_parser_tactic_grind_symintro_closed_11();
        let v3482_x_2 = ctor(9, [v3477_x_3.clone(), v3477_x_2.clone(), v3477_x_1.clone()], 0).finish();
        let v3482_x_3 = c_l_lean_parser_tactic_grindparam_closed_3();
        let v3483_x_1 = ctor(2, [v3482_x_3.clone(), v3482_x_2.clone(), v3482_x_1.clone()], 0).finish();
        let v3492_x_1 = s(" := ");
        let v3474_x_1 = ctor(5, [v3492_x_1.clone()], 0).finish();
        let v3490_x_1 = c_l_lean_parser_tactic_grind_symintro_closed_6();
        let v3488_x_1 = c_l_lean_parser_tactic_grind_first_closed_20();
        let v3488_x_2 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3488_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3490_x_2 = ctor(2, [v3488_x_3.clone(), v3488_x_2.clone(), v3488_x_1.clone()], 0).finish();
        let v3490_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3474_x_2 = ctor(2, [v3490_x_3.clone(), v3490_x_2.clone(), v3490_x_1.clone()], 0).finish();
        let v3474_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3483_x_2 = ctor(2, [v3474_x_3.clone(), v3474_x_2.clone(), v3474_x_1.clone()], 0).finish();
        let v3483_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3484_x_2 = ctor(2, [v3483_x_3.clone(), v3483_x_2.clone(), v3483_x_1.clone()], 0).finish();
        let v3484_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let x_1 = ctor(2, [v3484_x_3.clone(), v3484_x_2.clone(), v3484_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symintro_closed_25 "Lean.Parser.Tactic.Grind.symIntro._closed_25" = {
        let x_1 = c_l_lean_parser_tactic_grind_renamei_closed_5();
        let x_2 = c_l_lean_parser_tactic_grind_finish_closed_4();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symintro_closed_3 "Lean.Parser.Tactic.Grind.symIntro._closed_3" = {
        let x_1 = 0u8;
        let x_2 = s("intro");
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symintro_closed_6 "Lean.Parser.Tactic.Grind.symIntro._closed_6" = {
        let x_1 = 0u8;
        let x_2 = s("internalize");
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symIntroLight", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symintrolight "Lean.Parser.Tactic.Grind.symIntroLight" = {
        let v3498_x_1 = c_l_lean_parser_tactic_grind_symintro_closed_25();
        let v3497_x_1 = c_l_lean_parser_tactic_grind_symintrolight_closed_4();
        let v3495_x_1 = c_l_lean_parser_tactic_anchor_closed_11();
        let v3495_x_2 = c_l_lean_parser_tactic_grind_symintro_closed_3();
        let v3495_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3497_x_2 = ctor(2, [v3495_x_3.clone(), v3495_x_2.clone(), v3495_x_1.clone()], 0).finish();
        let v3497_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3498_x_2 = ctor(2, [v3497_x_3.clone(), v3497_x_2.clone(), v3497_x_1.clone()], 0).finish();
        let v3498_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3499_x_1 = ctor(2, [v3498_x_3.clone(), v3498_x_2.clone(), v3498_x_1.clone()], 0).finish();
        let v3499_x_2 = nat(1022);
        let v3494_x_1 = s("symIntroLight");
        let v3494_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3494_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3494_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3494_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3499_x_3 = f_l_lean_name_mkstr5(v3494_x_5.clone(), v3494_x_4.clone(), v3494_x_3.clone(), v3494_x_2.clone(), v3494_x_1.clone());
        ctor(3, [v3499_x_3.clone(), v3499_x_2.clone(), v3499_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symintrolight_closed_4 "Lean.Parser.Tactic.Grind.symIntroLight._closed_4" = { let x_1 = s("~"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symIntros", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symintros "Lean.Parser.Tactic.Grind.symIntros" = {
        let v3503_x_1 = c_l_lean_parser_tactic_grind_symintro_closed_23();
        let v3503_x_2 = c_l_lean_parser_tactic_grind_symintros_closed_3();
        let v3503_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3504_x_1 = ctor(2, [v3503_x_3.clone(), v3503_x_2.clone(), v3503_x_1.clone()], 0).finish();
        let v3504_x_2 = nat(1022);
        let v3501_x_1 = s("symIntros");
        let v3501_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3501_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3501_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3501_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3504_x_3 = f_l_lean_name_mkstr5(v3501_x_5.clone(), v3501_x_4.clone(), v3501_x_3.clone(), v3501_x_2.clone(), v3501_x_1.clone());
        ctor(3, [v3504_x_3.clone(), v3504_x_2.clone(), v3504_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symintros_closed_3 "Lean.Parser.Tactic.Grind.symIntros._closed_3" = {
        let x_1 = 0u8;
        let x_2 = s("intros");
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symIntrosLight", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symintroslight "Lean.Parser.Tactic.Grind.symIntrosLight" = {
        let v3508_x_1 = c_l_lean_parser_tactic_grind_symintrolight_closed_4();
        let v3507_x_1 = c_l_lean_parser_tactic_anchor_closed_11();
        let v3507_x_2 = c_l_lean_parser_tactic_grind_symintros_closed_3();
        let v3507_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3508_x_2 = ctor(2, [v3507_x_3.clone(), v3507_x_2.clone(), v3507_x_1.clone()], 0).finish();
        let v3508_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3509_x_1 = ctor(2, [v3508_x_3.clone(), v3508_x_2.clone(), v3508_x_1.clone()], 0).finish();
        let v3509_x_2 = nat(1024);
        let v3506_x_1 = s("symIntrosLight");
        let v3506_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3506_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3506_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3506_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3509_x_3 = f_l_lean_name_mkstr5(v3506_x_5.clone(), v3506_x_4.clone(), v3506_x_3.clone(), v3506_x_2.clone(), v3506_x_1.clone());
        ctor(3, [v3509_x_3.clone(), v3509_x_2.clone(), v3509_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symLetToHave", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symlettohave "Lean.Parser.Tactic.Grind.symLetToHave" = {
        let v3513_x_1 = 0u8;
        let v3513_x_2 = s("let_to_have");
        let v3514_x_1 = ctor(6, [v3513_x_2.clone()], 1).u8(0, v3513_x_1).finish();
        let v3514_x_2 = nat(1024);
        let v3511_x_1 = s("symLetToHave");
        let v3511_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3511_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3511_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3511_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3514_x_3 = f_l_lean_name_mkstr5(v3511_x_5.clone(), v3511_x_4.clone(), v3511_x_3.clone(), v3511_x_2.clone(), v3511_x_1.clone());
        ctor(3, [v3514_x_3.clone(), v3514_x_2.clone(), v3514_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symLiftLets", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symliftlets "Lean.Parser.Tactic.Grind.symLiftLets" = {
        let v3518_x_1 = 0u8;
        let v3518_x_2 = s("lift_lets");
        let v3519_x_1 = ctor(6, [v3518_x_2.clone()], 1).u8(0, v3518_x_1).finish();
        let v3519_x_2 = nat(1024);
        let v3516_x_1 = s("symLiftLets");
        let v3516_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3516_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3516_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3516_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3519_x_3 = f_l_lean_name_mkstr5(v3516_x_5.clone(), v3516_x_4.clone(), v3516_x_3.clone(), v3516_x_2.clone(), v3516_x_1.clone());
        ctor(3, [v3519_x_3.clone(), v3519_x_2.clone(), v3519_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symRw", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symrw "Lean.Parser.Tactic.Grind.symRw" = {
        let v3524_x_1 = G_L_LEAN_PARSER_TACTIC_RWRULESEQ.get().clone();
        let v3523_x_1 = 0u8;
        let v3523_x_2 = s("rw ");
        let v3524_x_2 = ctor(6, [v3523_x_2.clone()], 1).u8(0, v3523_x_1).finish();
        let v3524_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3525_x_1 = ctor(2, [v3524_x_3.clone(), v3524_x_2.clone(), v3524_x_1.clone()], 0).finish();
        let v3525_x_2 = nat(1022);
        let v3521_x_1 = s("symRw");
        let v3521_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3521_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3521_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3521_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3525_x_3 = f_l_lean_name_mkstr5(v3521_x_5.clone(), v3521_x_4.clone(), v3521_x_3.clone(), v3521_x_2.clone(), v3521_x_1.clone());
        ctor(3, [v3525_x_3.clone(), v3525_x_2.clone(), v3525_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symSimp", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symsimp "Lean.Parser.Tactic.Grind.symSimp" = {
        let v3537_x_1 = c_l_lean_parser_tactic_grind_instantiate_closed_20();
        let v3535_x_1 = 0u8;
        let v3535_x_2 = c_l_lean_parser_tactic_grind_instantiate_closed_15();
        let v3535_x_3 = c_l_lean_parser_tactic_grind_instantiate_closed_13();
        let v3535_x_4 = c_l_lean_parser_tactic_grinderase_closed_6();
        let v3536_x_1 = ctor(10, [v3535_x_4.clone(), v3535_x_3.clone(), v3535_x_2.clone()], 1).u8(0, v3535_x_1).finish();
        let v3536_x_2 = c_l_lean_parser_tactic_grind_instantiate_closed_12();
        let v3536_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3537_x_2 = ctor(2, [v3536_x_3.clone(), v3536_x_2.clone(), v3536_x_1.clone()], 0).finish();
        let v3537_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3528_x_1 = ctor(2, [v3537_x_3.clone(), v3537_x_2.clone(), v3537_x_1.clone()], 0).finish();
        let v3528_x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        let v3529_x_1 = ctor(1, [v3528_x_2.clone(), v3528_x_1.clone()], 0).finish();
        let v3534_x_1 = c_l_lean_parser_tactic_grind_symsimp_closed_5();
        let v3532_x_1 = 0u8;
        let v3532_x_2 = s("simp");
        let v3534_x_2 = ctor(6, [v3532_x_2.clone()], 1).u8(0, v3532_x_1).finish();
        let v3534_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3529_x_2 = ctor(2, [v3534_x_3.clone(), v3534_x_2.clone(), v3534_x_1.clone()], 0).finish();
        let v3529_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3530_x_1 = ctor(2, [v3529_x_3.clone(), v3529_x_2.clone(), v3529_x_1.clone()], 0).finish();
        let v3530_x_2 = nat(1022);
        let v3527_x_1 = s("symSimp");
        let v3527_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3527_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3527_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3527_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3530_x_3 = f_l_lean_name_mkstr5(v3527_x_5.clone(), v3527_x_4.clone(), v3527_x_3.clone(), v3527_x_2.clone(), v3527_x_1.clone());
        ctor(3, [v3530_x_3.clone(), v3530_x_2.clone(), v3530_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symsimp_closed_5 "Lean.Parser.Tactic.Grind.symSimp._closed_5" = {
        let v3533_x_1 = c_l_lean_parser_tactic_grinderase_closed_6();
        let v3533_x_2 = c_l_lean_parser_tactic_grind_renamei_closed_4();
        let v3533_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let x_1 = ctor(2, [v3533_x_3.clone(), v3533_x_2.clone(), v3533_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.thm", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_thm "Lean.Parser.Tactic.Grind.thm" = {
        let v3539_x_1 = c_l_lean_parser_tactic_grindlemma();
        let v3539_x_2 = c_l_lean_parser_tactic_grindlemmamin();
        let v3539_x_3 = c_l_lean_parser_tactic_grindparam_closed_3();
        let v3540_x_1 = ctor(2, [v3539_x_3.clone(), v3539_x_2.clone(), v3539_x_1.clone()], 0).finish();
        let v3540_x_2 = c_l_lean_parser_tactic_grind_thmns();
        let v3540_x_3 = c_l_lean_parser_tactic_grindparam_closed_3();
        let v3541_x_1 = ctor(2, [v3540_x_3.clone(), v3540_x_2.clone(), v3540_x_1.clone()], 0).finish();
        let v3541_x_2 = c_l_lean_parser_tactic_anchor();
        let v3541_x_3 = c_l_lean_parser_tactic_grindparam_closed_3();
        let v3542_x_1 = ctor(2, [v3541_x_3.clone(), v3541_x_2.clone(), v3541_x_1.clone()], 0).finish();
        let v3538_x_1 = c_l_lean_parser_tactic_grind_thm_closed_0();
        let v3538_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3538_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3538_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3538_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3542_x_2 = f_l_lean_name_mkstr5(v3538_x_5.clone(), v3538_x_4.clone(), v3538_x_3.clone(), v3538_x_2.clone(), v3538_x_1.clone());
        let v3542_x_3 = c_l_lean_parser_tactic_grind_thm_closed_0();
        ctor(9, [v3542_x_3.clone(), v3542_x_2.clone(), v3542_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_thm_closed_0 "Lean.Parser.Tactic.Grind.thm._closed_0" = { s("thm") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.thmNs", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_thmns "Lean.Parser.Tactic.Grind.thmNs" = {
        let v3546_x_1 = c_l_lean_parser_tactic_grinderase_closed_6();
        let v3545_x_1 = 0u8;
        let v3545_x_2 = s("namespace");
        let v3546_x_2 = ctor(6, [v3545_x_2.clone()], 1).u8(0, v3545_x_1).finish();
        let v3546_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3547_x_1 = ctor(2, [v3546_x_3.clone(), v3546_x_2.clone(), v3546_x_1.clone()], 0).finish();
        let v3543_x_1 = c_l_lean_parser_tactic_grind_thmns_closed_0();
        let v3543_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3543_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3543_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3543_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3547_x_2 = f_l_lean_name_mkstr5(v3543_x_5.clone(), v3543_x_4.clone(), v3543_x_3.clone(), v3543_x_2.clone(), v3543_x_1.clone());
        let v3547_x_3 = c_l_lean_parser_tactic_grind_thmns_closed_0();
        ctor(9, [v3547_x_3.clone(), v3547_x_2.clone(), v3547_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_thmns_closed_0 "Lean.Parser.Tactic.Grind.thmNs._closed_0" = { s("thmNs") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.use", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_use "Lean.Parser.Tactic.Grind.use" = {
        let v3552_x_1 = c_l_lean_parser_tactic_grind_instantiate_closed_20();
        let v3551_x_1 = c_l_lean_parser_tactic_grind_instantiate_closed_17();
        let v3550_x_1 = c_l_lean_parser_tactic_grind_instantiate_closed_12();
        let v3549_x_1 = 0u8;
        let v3549_x_2 = c_l_lean_parser_tactic_grind_use_closed_0();
        let v3550_x_2 = ctor(6, [v3549_x_2.clone()], 1).u8(0, v3549_x_1).finish();
        let v3550_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3551_x_2 = ctor(2, [v3550_x_3.clone(), v3550_x_2.clone(), v3550_x_1.clone()], 0).finish();
        let v3551_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3552_x_2 = ctor(2, [v3551_x_3.clone(), v3551_x_2.clone(), v3551_x_1.clone()], 0).finish();
        let v3552_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3553_x_1 = ctor(2, [v3552_x_3.clone(), v3552_x_2.clone(), v3552_x_1.clone()], 0).finish();
        let v3553_x_2 = nat(1024);
        let v3548_x_1 = c_l_lean_parser_tactic_grind_use_closed_0();
        let v3548_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3548_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3548_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3548_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3553_x_3 = f_l_lean_name_mkstr5(v3548_x_5.clone(), v3548_x_4.clone(), v3548_x_3.clone(), v3548_x_2.clone(), v3548_x_1.clone());
        ctor(3, [v3553_x_3.clone(), v3553_x_2.clone(), v3553_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_use_closed_0 "Lean.Parser.Tactic.Grind.use._closed_0" = { s("use") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.withAnnotateState", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_withannotatestate "Lean.Parser.Tactic.Grind.withAnnotateState" = {
        let v3567_x_1 = c_l_lean_parser_tactic_grind_grind_quot_closed_5();
        let v3566_x_1 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3564_x_1 = nat(0);
        let v3563_x_1 = s("rawStx");
        let v3564_x_2 = f_l_lean_name_mkstr1(v3563_x_1.clone());
        let v3565_x_1 = ctor(7, [v3564_x_2.clone(), v3564_x_1.clone()], 0).finish();
        let v3561_x_1 = 0u8;
        let v3561_x_2 = s("with_annotate_state ");
        let v3565_x_2 = ctor(6, [v3561_x_2.clone()], 1).u8(0, v3561_x_1).finish();
        let v3565_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3566_x_2 = ctor(2, [v3565_x_3.clone(), v3565_x_2.clone(), v3565_x_1.clone()], 0).finish();
        let v3566_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3567_x_2 = ctor(2, [v3566_x_3.clone(), v3566_x_2.clone(), v3566_x_1.clone()], 0).finish();
        let v3567_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3559_x_1 = ctor(2, [v3567_x_3.clone(), v3567_x_2.clone(), v3567_x_1.clone()], 0).finish();
        let v3559_x_2 = nat(1022);
        let v3558_x_1 = s("withAnnotateState");
        let v3558_x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let v3558_x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3558_x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3558_x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3559_x_3 = f_l_lean_name_mkstr5(v3558_x_5.clone(), v3558_x_4.clone(), v3558_x_3.clone(), v3558_x_2.clone(), v3558_x_1.clone());
        ctor(3, [v3559_x_3.clone(), v3559_x_2.clone(), v3559_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.grindErase", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grinderase "Lean.Parser.Tactic.grindErase" = {
        let v3573_x_1 = c_l_lean_parser_tactic_grinderase_closed_6();
        let v3570_x_1 = s("-");
        let v3573_x_2 = ctor(5, [v3570_x_1.clone()], 0).finish();
        let v3573_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3574_x_1 = ctor(2, [v3573_x_3.clone(), v3573_x_2.clone(), v3573_x_1.clone()], 0).finish();
        let v3568_x_1 = c_l_lean_parser_tactic_grinderase_closed_0();
        let v3568_x_2 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3568_x_3 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3568_x_4 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3574_x_2 = f_l_lean_name_mkstr4(v3568_x_4.clone(), v3568_x_3.clone(), v3568_x_2.clone(), v3568_x_1.clone());
        let v3574_x_3 = c_l_lean_parser_tactic_grinderase_closed_0();
        ctor(9, [v3574_x_3.clone(), v3574_x_2.clone(), v3574_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grinderase_closed_0 "Lean.Parser.Tactic.grindErase._closed_0" = { s("grindErase") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grinderase_closed_6 "Lean.Parser.Tactic.grindErase._closed_6" = {
        let v3572_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v3572_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.grindLemma", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grindlemma "Lean.Parser.Tactic.grindLemma" = {
        let v3578_x_1 = c_l_lean_parser_tactic_grindlemma_closed_13();
        let v3578_x_2 = c_l_lean_parser_tactic_grindlemma_closed_10();
        let v3578_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3579_x_1 = ctor(2, [v3578_x_3.clone(), v3578_x_2.clone(), v3578_x_1.clone()], 0).finish();
        let v3579_x_2 = c_l_lean_parser_tactic_grindlemma_closed_3();
        let v3580_x_1 = ctor(1, [v3579_x_2.clone(), v3579_x_1.clone()], 0).finish();
        let v3575_x_1 = c_l_lean_parser_tactic_grindlemma_closed_0();
        let v3575_x_2 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3575_x_3 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3575_x_4 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3580_x_2 = f_l_lean_name_mkstr4(v3575_x_4.clone(), v3575_x_3.clone(), v3575_x_2.clone(), v3575_x_1.clone());
        let v3580_x_3 = c_l_lean_parser_tactic_grindlemma_closed_0();
        ctor(9, [v3580_x_3.clone(), v3580_x_2.clone(), v3580_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindlemma_closed_0 "Lean.Parser.Tactic.grindLemma._closed_0" = { s("grindLemma") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindlemma_closed_10 "Lean.Parser.Tactic.grindLemma._closed_10" = {
        let v3585_x_1 = c_l_lean_parser_tactic_grindlemma_closed_8();
        let v3585_x_2 = G_L_LEAN_PARSER_ATTR_GRINDMOD.get().clone();
        let v3585_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let x_1 = ctor(2, [v3585_x_3.clone(), v3585_x_2.clone(), v3585_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_grindlemma_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindlemma_closed_13 "Lean.Parser.Tactic.grindLemma._closed_13" = {
        let x_1 = nat(0);
        let v3577_x_1 = s("term");
        let x_2 = f_l_lean_name_mkstr1(v3577_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindlemma_closed_3 "Lean.Parser.Tactic.grindLemma._closed_3" = { let x_1 = s("ppGroup"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindlemma_closed_5 "Lean.Parser.Tactic.grindLemma._closed_5" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindlemma_closed_8 "Lean.Parser.Tactic.grindLemma._closed_8" = {
        let v3584_x_1 = s("ppSpace");
        let x_1 = f_l_lean_name_mkstr1(v3584_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.grindLemmaMin", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grindlemmamin "Lean.Parser.Tactic.grindLemmaMin" = {
        let v3589_x_1 = c_l_lean_parser_tactic_grindlemma_closed_13();
        let v3588_x_1 = c_l_lean_parser_tactic_grindlemma_closed_10();
        let v3587_x_1 = c_l_lean_parser_tactic_grindlemmamin_closed_2();
        let v3588_x_2 = ctor(5, [v3587_x_1.clone()], 0).finish();
        let v3588_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3589_x_2 = ctor(2, [v3588_x_3.clone(), v3588_x_2.clone(), v3588_x_1.clone()], 0).finish();
        let v3589_x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let v3590_x_1 = ctor(2, [v3589_x_3.clone(), v3589_x_2.clone(), v3589_x_1.clone()], 0).finish();
        let v3590_x_2 = c_l_lean_parser_tactic_grindlemma_closed_3();
        let v3591_x_1 = ctor(1, [v3590_x_2.clone(), v3590_x_1.clone()], 0).finish();
        let v3586_x_1 = c_l_lean_parser_tactic_grindlemmamin_closed_0();
        let v3586_x_2 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3586_x_3 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3586_x_4 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3591_x_2 = f_l_lean_name_mkstr4(v3586_x_4.clone(), v3586_x_3.clone(), v3586_x_2.clone(), v3586_x_1.clone());
        let v3591_x_3 = c_l_lean_parser_tactic_grindlemmamin_closed_0();
        ctor(9, [v3591_x_3.clone(), v3591_x_2.clone(), v3591_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindlemmamin_closed_0 "Lean.Parser.Tactic.grindLemmaMin._closed_0" = { s("grindLemmaMin") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindlemmamin_closed_2 "Lean.Parser.Tactic.grindLemmaMin._closed_2" = { s("!") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.grindParam", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grindparam "Lean.Parser.Tactic.grindParam" = {
        // v4.37: `grindErase <|> grindLemmaMin <|> atomic(anchor) <|> grindLemma`.
        let v3614_x_1 = c_l_lean_parser_tactic_anchor();
        let v3614_x_2 = c_l_lean_parser_tactic_grindparam_closed_5();
        let v3614_x_3 = ctor(1, [v3614_x_2.clone(), v3614_x_1.clone()], 0).finish();
        let v3615_x_1 = c_l_lean_parser_tactic_grindlemma();
        let v3615_x_3 = c_l_lean_parser_tactic_grindparam_closed_3();
        let v3616_x_1 = ctor(2, [v3615_x_3.clone(), v3614_x_3.clone(), v3615_x_1.clone()], 0).finish();
        let v3616_x_2 = c_l_lean_parser_tactic_grindlemmamin();
        let v3616_x_3 = c_l_lean_parser_tactic_grindparam_closed_3();
        let v3617_x_1 = ctor(2, [v3616_x_3.clone(), v3616_x_2.clone(), v3616_x_1.clone()], 0).finish();
        let v3617_x_2 = c_l_lean_parser_tactic_grinderase();
        let v3617_x_3 = c_l_lean_parser_tactic_grindparam_closed_3();
        let v3618_x_1 = ctor(2, [v3617_x_3.clone(), v3617_x_2.clone(), v3617_x_1.clone()], 0).finish();
        let v3613_x_1 = c_l_lean_parser_tactic_grindparam_closed_0();
        let v3613_x_2 = c_l_lean_parser_tactic_anchor_closed_3();
        let v3613_x_3 = c_l_lean_parser_tactic_anchor_closed_2();
        let v3613_x_4 = c_l_lean_parser_tactic_anchor_closed_1();
        let v3618_x_2 = f_l_lean_name_mkstr4(v3613_x_4.clone(), v3613_x_3.clone(), v3613_x_2.clone(), v3613_x_1.clone());
        let v3618_x_3 = c_l_lean_parser_tactic_grindparam_closed_0();
        ctor(9, [v3618_x_3.clone(), v3618_x_2.clone(), v3618_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindparam_closed_0 "Lean.Parser.Tactic.grindParam._closed_0" = { s("grindParam") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindparam_closed_3 "Lean.Parser.Tactic.grindParam._closed_3" = { let x_1 = s("orelse"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindparam_closed_5 "Lean.Parser.Tactic.grindParam._closed_5" = { let x_1 = s("atomic"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.symRefine", module = "Init.Grind.Interactive")] pub c_l_lean_parser_tactic_grind_symrefine "Lean.Parser.Tactic.Grind.symRefine" = {
        let x_1 = c_l_lean_parser_tactic_grind_symrefine_closed_5();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symrefine_closed_0 "Lean.Parser.Tactic.Grind.symRefine._closed_0" = {
        let x_1 = s("symRefine");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symrefine_closed_1 "Lean.Parser.Tactic.Grind.symRefine._closed_1" = {
        let x_1 = c_l_lean_parser_tactic_grind_symrefine_closed_0();
        let x_2 = c_l_lean_parser_tactic_grind_grind_filter_00_closed_0();
        let x_3 = c_l_lean_parser_tactic_anchor_closed_3();
        let x_4 = c_l_lean_parser_tactic_anchor_closed_2();
        let x_5 = c_l_lean_parser_tactic_anchor_closed_1();
        let x_6 = f_l_lean_name_mkstr5(x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_6
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symrefine_closed_2 "Lean.Parser.Tactic.Grind.symRefine._closed_2" = {
        let x_1 = s("refine ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symrefine_closed_3 "Lean.Parser.Tactic.Grind.symRefine._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_grind_symrefine_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symrefine_closed_4 "Lean.Parser.Tactic.Grind.symRefine._closed_4" = {
        let x_1 = c_l_lean_parser_tactic_grindlemma_closed_13();
        let x_2 = c_l_lean_parser_tactic_grind_symrefine_closed_3();
        let x_3 = c_l_lean_parser_tactic_anchor_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grind_symrefine_closed_5 "Lean.Parser.Tactic.Grind.symRefine._closed_5" = {
        let x_1 = c_l_lean_parser_tactic_grind_symrefine_closed_4();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_parser_tactic_grind_symrefine_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_anchor_closed_5 "Lean.Parser.Tactic.anchor._closed_5" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindlemma_closed_11 "Lean.Parser.Tactic.grindLemma._closed_11" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_grindlemma_closed_12 "Lean.Parser.Tactic.grindLemma._closed_12" = {
        let x_1 = c_l_lean_parser_tactic_grindlemma_closed_11();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
}
