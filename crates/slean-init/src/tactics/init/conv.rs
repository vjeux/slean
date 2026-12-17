//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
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
        pub static G_L_LEAN_PARSER_TACTIC_CASEARG: lean_obj::Obj = "l_Lean_Parser_Tactic_caseArg";
        pub static G_L_LEAN_PARSER_TACTIC_DISCHARGER: lean_obj::Obj = "l_Lean_Parser_Tactic_discharger";
        pub static G_L_LEAN_PARSER_TACTIC_DSIMPARGS: lean_obj::Obj = "l_Lean_Parser_Tactic_dsimpArgs";
        pub static G_L_LEAN_PARSER_TACTIC_OPTCONFIG: lean_obj::Obj = "l_Lean_Parser_Tactic_optConfig";
        pub static G_L_LEAN_PARSER_TACTIC_RWRULESEQ: lean_obj::Obj = "l_Lean_Parser_Tactic_rwRuleSeq";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPARGS: lean_obj::Obj = "l_Lean_Parser_Tactic_simpArgs";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPERASE: lean_obj::Obj = "l_Lean_Parser_Tactic_simpErase";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPLEMMA: lean_obj::Obj = "l_Lean_Parser_Tactic_simpLemma";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPSTAR: lean_obj::Obj = "l_Lean_Parser_Tactic_simpStar";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.conv", module = "Init.Conv")] pub c_l_lean_parser_category_conv "Lean.Parser.Category.conv" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.allGoals", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_allgoals "Lean.Parser.Tactic.Conv.allGoals" = {
        let v2238_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2237_x_1 = 0u8;
        let v2237_x_2 = s("all_goals ");
        let v2238_x_2 = ctor(6, [v2237_x_2.clone()], 1).u8(0, v2237_x_1).finish();
        let v2238_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2239_x_1 = ctor(2, [v2238_x_3.clone(), v2238_x_2.clone(), v2238_x_1.clone()], 0).finish();
        let v2239_x_2 = nat(1022);
        let v2235_x_1 = s("allGoals");
        let v2235_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2235_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2235_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2235_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2239_x_3 = f_l_lean_name_mkstr5(v2235_x_5.clone(), v2235_x_4.clone(), v2235_x_3.clone(), v2235_x_2.clone(), v2235_x_1.clone());
        ctor(3, [v2239_x_3.clone(), v2239_x_2.clone(), v2239_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.anyGoals", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_anygoals "Lean.Parser.Tactic.Conv.anyGoals" = {
        let v2244_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2243_x_1 = 0u8;
        let v2243_x_2 = s("any_goals ");
        let v2244_x_2 = ctor(6, [v2243_x_2.clone()], 1).u8(0, v2243_x_1).finish();
        let v2244_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2245_x_1 = ctor(2, [v2244_x_3.clone(), v2244_x_2.clone(), v2244_x_1.clone()], 0).finish();
        let v2245_x_2 = nat(1022);
        let v2241_x_1 = s("anyGoals");
        let v2241_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2241_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2241_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2241_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2245_x_3 = f_l_lean_name_mkstr5(v2241_x_5.clone(), v2241_x_4.clone(), v2241_x_3.clone(), v2241_x_2.clone(), v2241_x_1.clone());
        ctor(3, [v2245_x_3.clone(), v2245_x_2.clone(), v2245_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.arg", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_arg "Lean.Parser.Tactic.Conv.arg" = {
        let v2250_x_1 = c_l_lean_parser_tactic_conv_argarg();
        let v2249_x_1 = 0u8;
        let v2249_x_2 = s("arg ");
        let v2250_x_2 = ctor(6, [v2249_x_2.clone()], 1).u8(0, v2249_x_1).finish();
        let v2250_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2251_x_1 = ctor(2, [v2250_x_3.clone(), v2250_x_2.clone(), v2250_x_1.clone()], 0).finish();
        let v2251_x_2 = nat(1022);
        let v2247_x_1 = s("arg");
        let v2247_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2247_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2247_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2247_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2251_x_3 = f_l_lean_name_mkstr5(v2247_x_5.clone(), v2247_x_4.clone(), v2247_x_3.clone(), v2247_x_2.clone(), v2247_x_1.clone());
        ctor(3, [v2251_x_3.clone(), v2251_x_2.clone(), v2251_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.argArg", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_argarg "Lean.Parser.Tactic.Conv.argArg" = {
        let v2254_x_1 = c_l_lean_parser_tactic_conv_occsindexed_closed_6();
        let v2261_x_1 = s("-");
        let v2262_x_1 = ctor(5, [v2261_x_1.clone()], 0).finish();
        let v2262_x_2 = c_l_lean_parser_tactic_conv_argarg_closed_3();
        let v2253_x_1 = ctor(1, [v2262_x_2.clone(), v2262_x_1.clone()], 0).finish();
        let v2258_x_1 = s("@");
        let v2259_x_1 = ctor(5, [v2258_x_1.clone()], 0).finish();
        let v2259_x_2 = c_l_lean_parser_tactic_conv_argarg_closed_3();
        let v2253_x_2 = ctor(1, [v2259_x_2.clone(), v2259_x_1.clone()], 0).finish();
        let v2253_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2254_x_2 = ctor(2, [v2253_x_3.clone(), v2253_x_2.clone(), v2253_x_1.clone()], 0).finish();
        let v2254_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2255_x_1 = ctor(2, [v2254_x_3.clone(), v2254_x_2.clone(), v2254_x_1.clone()], 0).finish();
        let v2252_x_1 = c_l_lean_parser_tactic_conv_argarg_closed_0();
        let v2252_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2252_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2252_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2252_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2255_x_2 = f_l_lean_name_mkstr5(v2252_x_5.clone(), v2252_x_4.clone(), v2252_x_3.clone(), v2252_x_2.clone(), v2252_x_1.clone());
        let v2255_x_3 = c_l_lean_parser_tactic_conv_argarg_closed_0();
        ctor(9, [v2255_x_3.clone(), v2255_x_2.clone(), v2255_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_argarg_closed_0 "Lean.Parser.Tactic.Conv.argArg._closed_0" = { s("argArg") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_argarg_closed_3 "Lean.Parser.Tactic.Conv.argArg._closed_3" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.case", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_case "Lean.Parser.Tactic.Conv.case" = {
        let v2272_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2271_x_1 = c_l_lean_parser_tactic_conv_nestedtacticcore_closed_5();
        let v2270_x_1 = c_l_lean_parser_tactic_conv_case_closed_6();
        let v2268_x_1 = 0u8;
        let v2268_x_2 = s("case ");
        let v2270_x_2 = ctor(6, [v2268_x_2.clone()], 1).u8(0, v2268_x_1).finish();
        let v2270_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2271_x_2 = ctor(2, [v2270_x_3.clone(), v2270_x_2.clone(), v2270_x_1.clone()], 0).finish();
        let v2271_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2272_x_2 = ctor(2, [v2271_x_3.clone(), v2271_x_2.clone(), v2271_x_1.clone()], 0).finish();
        let v2272_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2266_x_1 = ctor(2, [v2272_x_3.clone(), v2272_x_2.clone(), v2272_x_1.clone()], 0).finish();
        let v2266_x_2 = nat(1022);
        let v2265_x_1 = s("case");
        let v2265_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2265_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2265_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2265_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2266_x_3 = f_l_lean_name_mkstr5(v2265_x_5.clone(), v2265_x_4.clone(), v2265_x_3.clone(), v2265_x_2.clone(), v2265_x_1.clone());
        ctor(3, [v2266_x_3.clone(), v2266_x_2.clone(), v2266_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_case_closed_4 "Lean.Parser.Tactic.Conv.case._closed_4" = { s("|") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_case_closed_6 "Lean.Parser.Tactic.Conv.case._closed_6" = {
        let x_1 = 0u8;
        let v2269_x_1 = c_l_lean_parser_tactic_conv_case_closed_4();
        let x_2 = ctor(5, [v2269_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_parser_tactic_conv_case_closed_4();
        let x_4 = G_L_LEAN_PARSER_TACTIC_CASEARG.get().clone();
        ctor(11, [x_4.clone(), x_3.clone(), x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.case'", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_case_x27 "Lean.Parser.Tactic.Conv.case'" = {
        let v2279_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2278_x_1 = c_l_lean_parser_tactic_conv_nestedtacticcore_closed_5();
        let v2277_x_1 = c_l_lean_parser_tactic_conv_case_closed_6();
        let v2276_x_1 = 0u8;
        let v2276_x_2 = s("case' ");
        let v2277_x_2 = ctor(6, [v2276_x_2.clone()], 1).u8(0, v2276_x_1).finish();
        let v2277_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2278_x_2 = ctor(2, [v2277_x_3.clone(), v2277_x_2.clone(), v2277_x_1.clone()], 0).finish();
        let v2278_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2279_x_2 = ctor(2, [v2278_x_3.clone(), v2278_x_2.clone(), v2278_x_1.clone()], 0).finish();
        let v2279_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2280_x_1 = ctor(2, [v2279_x_3.clone(), v2279_x_2.clone(), v2279_x_1.clone()], 0).finish();
        let v2280_x_2 = nat(1022);
        let v2274_x_1 = s("case'");
        let v2274_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2274_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2274_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2274_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2280_x_3 = f_l_lean_name_mkstr5(v2274_x_5.clone(), v2274_x_4.clone(), v2274_x_3.clone(), v2274_x_2.clone(), v2274_x_1.clone());
        ctor(3, [v2280_x_3.clone(), v2280_x_2.clone(), v2280_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.cbv", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_cbv "Lean.Parser.Tactic.Conv.cbv" = {
        let v2282_x_1 = 0u8;
        let v2282_x_2 = c_l_lean_parser_tactic_conv_cbv_closed_0();
        let v2283_x_1 = ctor(6, [v2282_x_2.clone()], 1).u8(0, v2282_x_1).finish();
        let v2283_x_2 = nat(1024);
        let v2281_x_1 = c_l_lean_parser_tactic_conv_cbv_closed_0();
        let v2281_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2281_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2281_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2281_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2283_x_3 = f_l_lean_name_mkstr5(v2281_x_5.clone(), v2281_x_4.clone(), v2281_x_3.clone(), v2281_x_2.clone(), v2281_x_1.clone());
        ctor(3, [v2283_x_3.clone(), v2283_x_2.clone(), v2283_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_cbv_closed_0 "Lean.Parser.Tactic.Conv.cbv._closed_0" = { s("cbv") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.change", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_change "Lean.Parser.Tactic.Conv.change" = {
        let v2289_x_1 = c_l_lean_parser_tactic_conv_change_closed_6();
        let v2287_x_1 = 0u8;
        let v2287_x_2 = s("change ");
        let v2289_x_2 = ctor(6, [v2287_x_2.clone()], 1).u8(0, v2287_x_1).finish();
        let v2289_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2290_x_1 = ctor(2, [v2289_x_3.clone(), v2289_x_2.clone(), v2289_x_1.clone()], 0).finish();
        let v2290_x_2 = nat(1022);
        let v2285_x_1 = s("change");
        let v2285_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2285_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2285_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2285_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2290_x_3 = f_l_lean_name_mkstr5(v2285_x_5.clone(), v2285_x_4.clone(), v2285_x_3.clone(), v2285_x_2.clone(), v2285_x_1.clone());
        ctor(3, [v2290_x_3.clone(), v2290_x_2.clone(), v2290_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_change_closed_5 "Lean.Parser.Tactic.Conv.change._closed_5" = { let x_1 = s("term"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_change_closed_6 "Lean.Parser.Tactic.Conv.change._closed_6" = {
        let x_1 = nat(0);
        let x_2 = c_l_lean_parser_tactic_conv_change_closed_5();
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.clear", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_clear "Lean.Parser.Tactic.Conv.clear" = {
        let v2293_x_1 = nat(1024);
        let v2293_x_2 = c_l_lean_parser_tactic_conv_change_closed_5();
        let v2294_x_1 = ctor(7, [v2293_x_2.clone(), v2293_x_1.clone()], 0).finish();
        let v2294_x_2 = c_l_lean_parser_tactic_conv_ext_closed_8();
        let v2294_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2295_x_1 = ctor(2, [v2294_x_3.clone(), v2294_x_2.clone(), v2294_x_1.clone()], 0).finish();
        let v2295_x_2 = c_l_lean_parser_tactic_conv_occsindexed_closed_3();
        let v2296_x_1 = ctor(1, [v2295_x_2.clone(), v2295_x_1.clone()], 0).finish();
        let v2292_x_1 = 0u8;
        let v2292_x_2 = c_l_lean_parser_tactic_conv_clear_closed_0();
        let v2296_x_2 = ctor(6, [v2292_x_2.clone()], 1).u8(0, v2292_x_1).finish();
        let v2296_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2297_x_1 = ctor(2, [v2296_x_3.clone(), v2296_x_2.clone(), v2296_x_1.clone()], 0).finish();
        let v2297_x_2 = nat(1022);
        let v2291_x_1 = c_l_lean_parser_tactic_conv_clear_closed_0();
        let v2291_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2291_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2291_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2291_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2297_x_3 = f_l_lean_name_mkstr5(v2291_x_5.clone(), v2291_x_4.clone(), v2291_x_3.clone(), v2291_x_2.clone(), v2291_x_1.clone());
        ctor(3, [v2297_x_3.clone(), v2297_x_2.clone(), v2297_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_clear_closed_0 "Lean.Parser.Tactic.Conv.clear._closed_0" = { s("clear") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.congr", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_congr "Lean.Parser.Tactic.Conv.congr" = {
        let v2299_x_1 = 0u8;
        let v2299_x_2 = c_l_lean_parser_tactic_conv_congr_closed_0();
        let v2300_x_1 = ctor(6, [v2299_x_2.clone()], 1).u8(0, v2299_x_1).finish();
        let v2300_x_2 = nat(1024);
        let v2298_x_1 = c_l_lean_parser_tactic_conv_congr_closed_0();
        let v2298_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2298_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2298_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2298_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2300_x_3 = f_l_lean_name_mkstr5(v2298_x_5.clone(), v2298_x_4.clone(), v2298_x_3.clone(), v2298_x_2.clone(), v2298_x_1.clone());
        ctor(3, [v2300_x_3.clone(), v2300_x_2.clone(), v2300_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_congr_closed_0 "Lean.Parser.Tactic.Conv.congr._closed_0" = { s("congr") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.conv", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_conv "Lean.Parser.Tactic.Conv.conv" = {
        let v2306_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2305_x_1 = c_l_lean_parser_tactic_conv_nestedtacticcore_closed_5();
        let v2315_x_1 = c_l_lean_parser_tactic_conv_change_closed_6();
        let v2314_x_1 = c_l_lean_parser_tactic_conv_pattern_closed_4();
        let v2313_x_1 = s(" in ");
        let v2314_x_2 = ctor(5, [v2313_x_1.clone()], 0).finish();
        let v2314_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2315_x_2 = ctor(2, [v2314_x_3.clone(), v2314_x_2.clone(), v2314_x_1.clone()], 0).finish();
        let v2315_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2303_x_1 = ctor(2, [v2315_x_3.clone(), v2315_x_2.clone(), v2315_x_1.clone()], 0).finish();
        let v2303_x_2 = c_l_lean_parser_tactic_conv_argarg_closed_3();
        let v2304_x_1 = ctor(1, [v2303_x_2.clone(), v2303_x_1.clone()], 0).finish();
        let v2309_x_1 = c_l_lean_parser_tactic_conv_delta_closed_5();
        let v2308_x_1 = s(" at ");
        let v2309_x_2 = ctor(5, [v2308_x_1.clone()], 0).finish();
        let v2309_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2310_x_1 = ctor(2, [v2309_x_3.clone(), v2309_x_2.clone(), v2309_x_1.clone()], 0).finish();
        let v2310_x_2 = c_l_lean_parser_tactic_conv_argarg_closed_3();
        let v2311_x_1 = ctor(1, [v2310_x_2.clone(), v2310_x_1.clone()], 0).finish();
        let v2311_x_2 = c_l_lean_parser_tactic_conv_convconvseq_closed_2();
        let v2311_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2304_x_2 = ctor(2, [v2311_x_3.clone(), v2311_x_2.clone(), v2311_x_1.clone()], 0).finish();
        let v2304_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2305_x_2 = ctor(2, [v2304_x_3.clone(), v2304_x_2.clone(), v2304_x_1.clone()], 0).finish();
        let v2305_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2306_x_2 = ctor(2, [v2305_x_3.clone(), v2305_x_2.clone(), v2305_x_1.clone()], 0).finish();
        let v2306_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2307_x_1 = ctor(2, [v2306_x_3.clone(), v2306_x_2.clone(), v2306_x_1.clone()], 0).finish();
        let v2307_x_2 = nat(1022);
        let v2301_x_1 = c_l_lean_parser_tactic_conv_conv_quot_closed_5();
        let v2301_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2301_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2301_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2301_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2307_x_3 = f_l_lean_name_mkstr5(v2301_x_5.clone(), v2301_x_4.clone(), v2301_x_3.clone(), v2301_x_2.clone(), v2301_x_1.clone());
        ctor(3, [v2307_x_3.clone(), v2307_x_2.clone(), v2307_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.conv.quot", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_conv_quot "Lean.Parser.Tactic.Conv.conv.quot" = {
        let v2319_x_1 = c_l_lean_parser_tactic_conv_conv_quot_closed_14();
        let v2319_x_2 = c_l_lean_parser_tactic_conv_conv_quot_closed_12();
        let v2319_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2320_x_1 = ctor(2, [v2319_x_3.clone(), v2319_x_2.clone(), v2319_x_1.clone()], 0).finish();
        let v2316_x_1 = s("`(conv| ");
        let v2320_x_2 = ctor(5, [v2316_x_1.clone()], 0).finish();
        let v2320_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2321_x_1 = ctor(2, [v2320_x_3.clone(), v2320_x_2.clone(), v2320_x_1.clone()], 0).finish();
        let v2321_x_2 = nat(1024);
        let v2325_x_1 = c_l_lean_parser_tactic_conv_conv_quot_closed_3();
        let v2325_x_2 = c_l_lean_parser_tactic_conv_conv_quot_closed_5();
        let v2321_x_3 = f_l_lean_name_mkstr2(v2325_x_2.clone(), v2325_x_1.clone());
        let v2322_x_1 = ctor(3, [v2321_x_3.clone(), v2321_x_2.clone(), v2321_x_1.clone()], 0).finish();
        let v2322_x_2 = nat(1024);
        let v2324_x_1 = c_l_lean_parser_tactic_conv_conv_quot_closed_3();
        let v2324_x_2 = s("Term");
        let v2324_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2324_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2322_x_3 = f_l_lean_name_mkstr4(v2324_x_4.clone(), v2324_x_3.clone(), v2324_x_2.clone(), v2324_x_1.clone());
        ctor(3, [v2322_x_3.clone(), v2322_x_2.clone(), v2322_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_conv_quot_closed_0 "Lean.Parser.Tactic.Conv.conv.quot._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_conv_quot_closed_1 "Lean.Parser.Tactic.Conv.conv.quot._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_conv_quot_closed_12 "Lean.Parser.Tactic.Conv.conv.quot._closed_12" = {
        let x_1 = nat(0);
        let v2317_x_1 = c_l_lean_parser_tactic_conv_conv_quot_closed_5();
        let x_2 = f_l_lean_name_mkstr1(v2317_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_conv_quot_closed_14 "Lean.Parser.Tactic.Conv.conv.quot._closed_14" = { let x_1 = s(")"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_conv_quot_closed_3 "Lean.Parser.Tactic.Conv.conv.quot._closed_3" = { s("quot") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_conv_quot_closed_5 "Lean.Parser.Tactic.Conv.conv.quot._closed_5" = { s("conv") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_conv_quot_closed_8 "Lean.Parser.Tactic.Conv.conv.quot._closed_8" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.conv·_", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_conv_xb7 "Lean.Parser.Tactic.Conv.«conv·_»" = {
        let v2333_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2332_x_1 = 0u8;
        let v2332_x_2 = s(". ");
        let v2332_x_3 = s("· ");
        let v2333_x_2 = ctor(12, [v2332_x_3.clone(), v2332_x_2.clone()], 1).u8(0, v2332_x_1).finish();
        let v2333_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2334_x_1 = ctor(2, [v2333_x_3.clone(), v2333_x_2.clone(), v2333_x_1.clone()], 0).finish();
        let v2334_x_2 = nat(1022);
        let v2329_x_1 = s("conv·_");
        let v2329_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2329_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2329_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2329_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2334_x_3 = f_l_lean_name_mkstr5(v2329_x_5.clone(), v2329_x_4.clone(), v2329_x_3.clone(), v2329_x_2.clone(), v2329_x_1.clone());
        ctor(3, [v2334_x_3.clone(), v2334_x_2.clone(), v2334_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convApply_", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convapply "Lean.Parser.Tactic.Conv.convApply_" = {
        let v2339_x_1 = c_l_lean_parser_tactic_conv_change_closed_6();
        let v2338_x_1 = 0u8;
        let v2338_x_2 = s("apply ");
        let v2339_x_2 = ctor(6, [v2338_x_2.clone()], 1).u8(0, v2338_x_1).finish();
        let v2339_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2340_x_1 = ctor(2, [v2339_x_3.clone(), v2339_x_2.clone(), v2339_x_1.clone()], 0).finish();
        let v2340_x_2 = nat(1022);
        let v2336_x_1 = s("convApply_");
        let v2336_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2336_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2336_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2336_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2340_x_3 = f_l_lean_name_mkstr5(v2336_x_5.clone(), v2336_x_4.clone(), v2336_x_3.clone(), v2336_x_2.clone(), v2336_x_1.clone());
        ctor(3, [v2340_x_3.clone(), v2340_x_2.clone(), v2340_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convArgs", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convargs "Lean.Parser.Tactic.Conv.convArgs" = {
        let v2344_x_1 = 0u8;
        let v2344_x_2 = s("args");
        let v2345_x_1 = ctor(6, [v2344_x_2.clone()], 1).u8(0, v2344_x_1).finish();
        let v2345_x_2 = nat(1024);
        let v2342_x_1 = s("convArgs");
        let v2342_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2342_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2342_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2342_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2345_x_3 = f_l_lean_name_mkstr5(v2342_x_5.clone(), v2342_x_4.clone(), v2342_x_3.clone(), v2342_x_2.clone(), v2342_x_1.clone());
        ctor(3, [v2345_x_3.clone(), v2345_x_2.clone(), v2345_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convConvSeq", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convconvseq "Lean.Parser.Tactic.Conv.convConvSeq" = {
        let v2349_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2348_x_1 = c_l_lean_parser_tactic_conv_nestedtacticcore_closed_5();
        let v2348_x_2 = c_l_lean_parser_tactic_conv_convconvseq_closed_2();
        let v2348_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2349_x_2 = ctor(2, [v2348_x_3.clone(), v2348_x_2.clone(), v2348_x_1.clone()], 0).finish();
        let v2349_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2350_x_1 = ctor(2, [v2349_x_3.clone(), v2349_x_2.clone(), v2349_x_1.clone()], 0).finish();
        let v2350_x_2 = nat(1022);
        let v2347_x_1 = s("convConvSeq");
        let v2347_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2347_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2347_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2347_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2350_x_3 = f_l_lean_name_mkstr5(v2347_x_5.clone(), v2347_x_4.clone(), v2347_x_3.clone(), v2347_x_2.clone(), v2347_x_1.clone());
        ctor(3, [v2350_x_3.clone(), v2350_x_2.clone(), v2350_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_convconvseq_closed_2 "Lean.Parser.Tactic.Conv.convConvSeq._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_conv_conv_quot_closed_5();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convDone", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convdone "Lean.Parser.Tactic.Conv.convDone" = {
        let v2354_x_1 = 0u8;
        let v2354_x_2 = s("done");
        let v2355_x_1 = ctor(6, [v2354_x_2.clone()], 1).u8(0, v2354_x_1).finish();
        let v2355_x_2 = nat(1024);
        let v2352_x_1 = s("convDone");
        let v2352_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2352_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2352_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2352_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2355_x_3 = f_l_lean_name_mkstr5(v2352_x_5.clone(), v2352_x_4.clone(), v2352_x_3.clone(), v2352_x_2.clone(), v2352_x_1.clone());
        ctor(3, [v2355_x_3.clone(), v2355_x_2.clone(), v2355_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convErw__", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_converw "Lean.Parser.Tactic.Conv.convErw__" = {
        let v2361_x_1 = G_L_LEAN_PARSER_TACTIC_RWRULESEQ.get().clone();
        let v2360_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2359_x_1 = 0u8;
        let v2359_x_2 = s("erw");
        let v2360_x_2 = ctor(6, [v2359_x_2.clone()], 1).u8(0, v2359_x_1).finish();
        let v2360_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2361_x_2 = ctor(2, [v2360_x_3.clone(), v2360_x_2.clone(), v2360_x_1.clone()], 0).finish();
        let v2361_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2362_x_1 = ctor(2, [v2361_x_3.clone(), v2361_x_2.clone(), v2361_x_1.clone()], 0).finish();
        let v2362_x_2 = nat(1022);
        let v2357_x_1 = s("convErw__");
        let v2357_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2357_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2357_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2357_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2362_x_3 = f_l_lean_name_mkstr5(v2357_x_5.clone(), v2357_x_4.clone(), v2357_x_3.clone(), v2357_x_2.clone(), v2357_x_1.clone());
        ctor(3, [v2362_x_3.clone(), v2362_x_2.clone(), v2362_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convIntro___", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convintro "Lean.Parser.Tactic.Conv.convIntro___" = {
        let v2367_x_1 = c_l_lean_parser_tactic_conv_ext_closed_10();
        let v2366_x_1 = 0u8;
        let v2366_x_2 = s("intro");
        let v2367_x_2 = ctor(6, [v2366_x_2.clone()], 1).u8(0, v2366_x_1).finish();
        let v2367_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2368_x_1 = ctor(2, [v2367_x_3.clone(), v2367_x_2.clone(), v2367_x_1.clone()], 0).finish();
        let v2368_x_2 = nat(1022);
        let v2364_x_1 = s("convIntro___");
        let v2364_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2364_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2364_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2364_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2368_x_3 = f_l_lean_name_mkstr5(v2364_x_5.clone(), v2364_x_4.clone(), v2364_x_3.clone(), v2364_x_2.clone(), v2364_x_1.clone());
        ctor(3, [v2368_x_3.clone(), v2368_x_2.clone(), v2368_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convLeft", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convleft "Lean.Parser.Tactic.Conv.convLeft" = {
        let v2372_x_1 = 0u8;
        let v2372_x_2 = s("left");
        let v2373_x_1 = ctor(6, [v2372_x_2.clone()], 1).u8(0, v2372_x_1).finish();
        let v2373_x_2 = nat(1024);
        let v2370_x_1 = s("convLeft");
        let v2370_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2370_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2370_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2370_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2373_x_3 = f_l_lean_name_mkstr5(v2370_x_5.clone(), v2370_x_4.clone(), v2370_x_3.clone(), v2370_x_2.clone(), v2370_x_1.clone());
        ctor(3, [v2373_x_3.clone(), v2373_x_2.clone(), v2373_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convNext__=>_", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convnext_x3d_x3e "Lean.Parser.Tactic.Conv.«convNext__=>_»" = {
        let v2382_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2381_x_1 = c_l_lean_parser_tactic_conv_nestedtacticcore_closed_5();
        let v2378_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v2378_x_2 = c_l_lean_parser_tactic_conv_withannotatestate_closed_10();
        let v2378_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2379_x_1 = ctor(2, [v2378_x_3.clone(), v2378_x_2.clone(), v2378_x_1.clone()], 0).finish();
        let v2379_x_2 = c_l_lean_parser_tactic_conv_ext_closed_4();
        let v2380_x_1 = ctor(1, [v2379_x_2.clone(), v2379_x_1.clone()], 0).finish();
        let v2377_x_1 = 0u8;
        let v2377_x_2 = s("next");
        let v2380_x_2 = ctor(6, [v2377_x_2.clone()], 1).u8(0, v2377_x_1).finish();
        let v2380_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2381_x_2 = ctor(2, [v2380_x_3.clone(), v2380_x_2.clone(), v2380_x_1.clone()], 0).finish();
        let v2381_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2382_x_2 = ctor(2, [v2381_x_3.clone(), v2381_x_2.clone(), v2381_x_1.clone()], 0).finish();
        let v2382_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2383_x_1 = ctor(2, [v2382_x_3.clone(), v2382_x_2.clone(), v2382_x_1.clone()], 0).finish();
        let v2383_x_2 = nat(1022);
        let v2375_x_1 = s("convNext__=>_");
        let v2375_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2375_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2375_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2375_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2383_x_3 = f_l_lean_name_mkstr5(v2375_x_5.clone(), v2375_x_4.clone(), v2375_x_3.clone(), v2375_x_2.clone(), v2375_x_1.clone());
        ctor(3, [v2383_x_3.clone(), v2383_x_2.clone(), v2383_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convRepeat_", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convrepeat "Lean.Parser.Tactic.Conv.convRepeat_" = {
        let v2388_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2387_x_1 = 0u8;
        let v2387_x_2 = s("repeat ");
        let v2388_x_2 = ctor(6, [v2387_x_2.clone()], 1).u8(0, v2387_x_1).finish();
        let v2388_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2389_x_1 = ctor(2, [v2388_x_3.clone(), v2388_x_2.clone(), v2388_x_1.clone()], 0).finish();
        let v2389_x_2 = nat(1022);
        let v2385_x_1 = s("convRepeat_");
        let v2385_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2385_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2385_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2385_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2389_x_3 = f_l_lean_name_mkstr5(v2385_x_5.clone(), v2385_x_4.clone(), v2385_x_3.clone(), v2385_x_2.clone(), v2385_x_1.clone());
        ctor(3, [v2389_x_3.clone(), v2389_x_2.clone(), v2389_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convRfl", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convrfl "Lean.Parser.Tactic.Conv.convRfl" = {
        let v2393_x_1 = 0u8;
        let v2393_x_2 = s("rfl");
        let v2394_x_1 = ctor(6, [v2393_x_2.clone()], 1).u8(0, v2393_x_1).finish();
        let v2394_x_2 = nat(1024);
        let v2391_x_1 = s("convRfl");
        let v2391_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2391_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2391_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2391_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2394_x_3 = f_l_lean_name_mkstr5(v2391_x_5.clone(), v2391_x_4.clone(), v2391_x_3.clone(), v2391_x_2.clone(), v2391_x_1.clone());
        ctor(3, [v2394_x_3.clone(), v2394_x_2.clone(), v2394_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convRight", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convright "Lean.Parser.Tactic.Conv.convRight" = {
        let v2398_x_1 = 0u8;
        let v2398_x_2 = s("right");
        let v2399_x_1 = ctor(6, [v2398_x_2.clone()], 1).u8(0, v2398_x_1).finish();
        let v2399_x_2 = nat(1024);
        let v2396_x_1 = s("convRight");
        let v2396_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2396_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2396_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2396_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2399_x_3 = f_l_lean_name_mkstr5(v2396_x_5.clone(), v2396_x_4.clone(), v2396_x_3.clone(), v2396_x_2.clone(), v2396_x_1.clone());
        ctor(3, [v2399_x_3.clone(), v2399_x_2.clone(), v2399_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convRw__", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convrw "Lean.Parser.Tactic.Conv.convRw__" = {
        let v2405_x_1 = G_L_LEAN_PARSER_TACTIC_RWRULESEQ.get().clone();
        let v2404_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2403_x_1 = 0u8;
        let v2403_x_2 = s("rw");
        let v2404_x_2 = ctor(6, [v2403_x_2.clone()], 1).u8(0, v2403_x_1).finish();
        let v2404_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2405_x_2 = ctor(2, [v2404_x_3.clone(), v2404_x_2.clone(), v2404_x_1.clone()], 0).finish();
        let v2405_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2406_x_1 = ctor(2, [v2405_x_3.clone(), v2405_x_2.clone(), v2405_x_1.clone()], 0).finish();
        let v2406_x_2 = nat(1022);
        let v2401_x_1 = s("convRw__");
        let v2401_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2401_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2401_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2401_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2406_x_3 = f_l_lean_name_mkstr5(v2401_x_5.clone(), v2401_x_4.clone(), v2401_x_3.clone(), v2401_x_2.clone(), v2401_x_1.clone());
        ctor(3, [v2406_x_3.clone(), v2406_x_2.clone(), v2406_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convSeq", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convseq "Lean.Parser.Tactic.Conv.convSeq" = {
        let v2414_x_1 = c_l_lean_parser_tactic_conv_convseq1indented();
        let v2414_x_2 = c_l_lean_parser_tactic_conv_convseqbracketed();
        let v2414_x_3 = c_l_lean_parser_tactic_conv_convseq_closed_3();
        let v2415_x_1 = ctor(2, [v2414_x_3.clone(), v2414_x_2.clone(), v2414_x_1.clone()], 0).finish();
        let v2412_x_1 = c_l_lean_parser_tactic_conv_convseq_closed_0();
        let v2412_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2412_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2412_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2412_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2415_x_2 = f_l_lean_name_mkstr5(v2412_x_5.clone(), v2412_x_4.clone(), v2412_x_3.clone(), v2412_x_2.clone(), v2412_x_1.clone());
        let v2415_x_3 = c_l_lean_parser_tactic_conv_convseq_closed_0();
        ctor(9, [v2415_x_3.clone(), v2415_x_2.clone(), v2415_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convSeq1Indented", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convseq1indented "Lean.Parser.Tactic.Conv.convSeq1Indented" = {
        let v2410_x_1 = c_l_lean_parser_tactic_conv_conv_quot_closed_12();
        let v2409_x_1 = s("sepBy1IndentSemicolon");
        let v2410_x_2 = f_l_lean_name_mkstr1(v2409_x_1.clone());
        let v2411_x_1 = ctor(1, [v2410_x_2.clone(), v2410_x_1.clone()], 0).finish();
        let v2407_x_1 = c_l_lean_parser_tactic_conv_convseq1indented_closed_0();
        let v2407_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2407_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2407_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2407_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2411_x_2 = f_l_lean_name_mkstr5(v2407_x_5.clone(), v2407_x_4.clone(), v2407_x_3.clone(), v2407_x_2.clone(), v2407_x_1.clone());
        let v2411_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_0();
        ctor(9, [v2411_x_3.clone(), v2411_x_2.clone(), v2411_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_convseq1indented_closed_0 "Lean.Parser.Tactic.Conv.convSeq1Indented._closed_0" = { s("convSeq1Indented") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_convseq1indented_closed_1 "Lean.Parser.Tactic.Conv.convSeq1Indented._closed_1" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_convseq1indented_closed_2 "Lean.Parser.Tactic.Conv.convSeq1Indented._closed_2" = { s("Conv") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_convseq_closed_0 "Lean.Parser.Tactic.Conv.convSeq._closed_0" = { s("convSeq") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_convseq_closed_3 "Lean.Parser.Tactic.Conv.convSeq._closed_3" = { let x_1 = s("orelse"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convSeqBracketed", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convseqbracketed "Lean.Parser.Tactic.Conv.convSeqBracketed" = {
        let v2419_x_1 = s("}");
        let v2420_x_1 = ctor(5, [v2419_x_1.clone()], 0).finish();
        let v2427_x_1 = c_l_lean_parser_tactic_conv_conv_quot_closed_12();
        let v2426_x_1 = s("sepByIndentSemicolon");
        let v2427_x_2 = f_l_lean_name_mkstr1(v2426_x_1.clone());
        let v2428_x_1 = ctor(1, [v2427_x_2.clone(), v2427_x_1.clone()], 0).finish();
        let v2428_x_2 = c_l_lean_parser_tactic_conv_convseqbracketed_closed_5();
        let v2417_x_1 = ctor(1, [v2428_x_2.clone(), v2428_x_1.clone()], 0).finish();
        let v2423_x_1 = s("{");
        let v2417_x_2 = ctor(5, [v2423_x_1.clone()], 0).finish();
        let v2417_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2420_x_2 = ctor(2, [v2417_x_3.clone(), v2417_x_2.clone(), v2417_x_1.clone()], 0).finish();
        let v2420_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2421_x_1 = ctor(2, [v2420_x_3.clone(), v2420_x_2.clone(), v2420_x_1.clone()], 0).finish();
        let v2416_x_1 = c_l_lean_parser_tactic_conv_convseqbracketed_closed_0();
        let v2416_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2416_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2416_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2416_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2421_x_2 = f_l_lean_name_mkstr5(v2416_x_5.clone(), v2416_x_4.clone(), v2416_x_3.clone(), v2416_x_2.clone(), v2416_x_1.clone());
        let v2421_x_3 = c_l_lean_parser_tactic_conv_convseqbracketed_closed_0();
        ctor(9, [v2421_x_3.clone(), v2421_x_2.clone(), v2421_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_convseqbracketed_closed_0 "Lean.Parser.Tactic.Conv.convSeqBracketed._closed_0" = { s("convSeqBracketed") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_convseqbracketed_closed_5 "Lean.Parser.Tactic.Conv.convSeqBracketed._closed_5" = { let x_1 = s("withoutPosition"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convTactic", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convtactic "Lean.Parser.Tactic.Conv.convTactic" = {
        let v2434_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2433_x_1 = c_l_lean_parser_tactic_conv_nestedtacticcore_closed_5();
        let v2432_x_1 = 0u8;
        let v2432_x_2 = s("conv'");
        let v2433_x_2 = ctor(6, [v2432_x_2.clone()], 1).u8(0, v2432_x_1).finish();
        let v2433_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2434_x_2 = ctor(2, [v2433_x_3.clone(), v2433_x_2.clone(), v2433_x_1.clone()], 0).finish();
        let v2434_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2435_x_1 = ctor(2, [v2434_x_3.clone(), v2434_x_2.clone(), v2434_x_1.clone()], 0).finish();
        let v2435_x_2 = nat(1022);
        let v2430_x_1 = s("convTactic");
        let v2430_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2430_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2430_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2430_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2435_x_3 = f_l_lean_name_mkstr5(v2430_x_5.clone(), v2430_x_4.clone(), v2430_x_3.clone(), v2430_x_2.clone(), v2430_x_1.clone());
        ctor(3, [v2435_x_3.clone(), v2435_x_2.clone(), v2435_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convTrace_state", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convtrace_state "Lean.Parser.Tactic.Conv.convTrace_state" = {
        let v2439_x_1 = 0u8;
        let v2439_x_2 = s("trace_state");
        let v2440_x_1 = ctor(6, [v2439_x_2.clone()], 1).u8(0, v2439_x_1).finish();
        let v2440_x_2 = nat(1024);
        let v2437_x_1 = s("convTrace_state");
        let v2437_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2437_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2437_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2437_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2440_x_3 = f_l_lean_name_mkstr5(v2437_x_5.clone(), v2437_x_4.clone(), v2437_x_3.clone(), v2437_x_2.clone(), v2437_x_1.clone());
        ctor(3, [v2440_x_3.clone(), v2440_x_2.clone(), v2440_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.convTry_", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_convtry "Lean.Parser.Tactic.Conv.convTry_" = {
        let v2445_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2444_x_1 = 0u8;
        let v2444_x_2 = s("try ");
        let v2445_x_2 = ctor(6, [v2444_x_2.clone()], 1).u8(0, v2444_x_1).finish();
        let v2445_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2446_x_1 = ctor(2, [v2445_x_3.clone(), v2445_x_2.clone(), v2445_x_1.clone()], 0).finish();
        let v2446_x_2 = nat(1022);
        let v2442_x_1 = s("convTry_");
        let v2442_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2442_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2442_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2442_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2446_x_3 = f_l_lean_name_mkstr5(v2442_x_5.clone(), v2442_x_4.clone(), v2442_x_3.clone(), v2442_x_2.clone(), v2442_x_1.clone());
        ctor(3, [v2446_x_3.clone(), v2446_x_2.clone(), v2446_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.delta", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_delta "Lean.Parser.Tactic.Conv.delta" = {
        let v2452_x_1 = c_l_lean_parser_tactic_conv_delta_closed_7();
        let v2448_x_1 = 0u8;
        let v2448_x_2 = c_l_lean_parser_tactic_conv_delta_closed_0();
        let v2452_x_2 = ctor(6, [v2448_x_2.clone()], 1).u8(0, v2448_x_1).finish();
        let v2452_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2453_x_1 = ctor(2, [v2452_x_3.clone(), v2452_x_2.clone(), v2452_x_1.clone()], 0).finish();
        let v2453_x_2 = nat(1022);
        let v2447_x_1 = c_l_lean_parser_tactic_conv_delta_closed_0();
        let v2447_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2447_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2447_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2447_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2453_x_3 = f_l_lean_name_mkstr5(v2447_x_5.clone(), v2447_x_4.clone(), v2447_x_3.clone(), v2447_x_2.clone(), v2447_x_1.clone());
        ctor(3, [v2453_x_3.clone(), v2453_x_2.clone(), v2453_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_delta_closed_0 "Lean.Parser.Tactic.Conv.delta._closed_0" = { s("delta") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_delta_closed_5 "Lean.Parser.Tactic.Conv.delta._closed_5" = {
        let v2450_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v2450_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_delta_closed_7 "Lean.Parser.Tactic.Conv.delta._closed_7" = {
        let v2451_x_1 = c_l_lean_parser_tactic_conv_delta_closed_5();
        let v2451_x_2 = c_l_lean_parser_tactic_conv_ext_closed_8();
        let v2451_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let x_1 = ctor(2, [v2451_x_3.clone(), v2451_x_2.clone(), v2451_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_conv_occsindexed_closed_3();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.dsimp", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_dsimp "Lean.Parser.Tactic.Conv.dsimp" = {
        let v2465_x_1 = c_l_lean_parser_tactic_conv_simp_closed_21();
        let v2462_x_1 = 0u8;
        let v2462_x_2 = c_l_lean_parser_tactic_conv_simp_closed_16();
        let v2462_x_3 = c_l_lean_parser_tactic_conv_simp_closed_14();
        let v2462_x_4 = c_l_lean_parser_tactic_conv_simp_closed_12();
        let v2463_x_1 = ctor(10, [v2462_x_4.clone(), v2462_x_3.clone(), v2462_x_2.clone()], 1).u8(0, v2462_x_1).finish();
        let v2463_x_2 = c_l_lean_parser_tactic_conv_convseqbracketed_closed_5();
        let v2464_x_1 = ctor(1, [v2463_x_2.clone(), v2463_x_1.clone()], 0).finish();
        let v2464_x_2 = c_l_lean_parser_tactic_conv_simp_closed_11();
        let v2464_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2465_x_2 = ctor(2, [v2464_x_3.clone(), v2464_x_2.clone(), v2464_x_1.clone()], 0).finish();
        let v2465_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2455_x_1 = ctor(2, [v2465_x_3.clone(), v2465_x_2.clone(), v2465_x_1.clone()], 0).finish();
        let v2455_x_2 = c_l_lean_parser_tactic_conv_argarg_closed_3();
        let v2456_x_1 = ctor(1, [v2455_x_2.clone(), v2455_x_1.clone()], 0).finish();
        let v2461_x_1 = c_l_lean_parser_tactic_conv_simp_closed_8();
        let v2460_x_1 = c_l_lean_parser_tactic_conv_simp_closed_4();
        let v2459_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2458_x_1 = 0u8;
        let v2458_x_2 = c_l_lean_parser_tactic_conv_dsimp_closed_0();
        let v2459_x_2 = ctor(6, [v2458_x_2.clone()], 1).u8(0, v2458_x_1).finish();
        let v2459_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2460_x_2 = ctor(2, [v2459_x_3.clone(), v2459_x_2.clone(), v2459_x_1.clone()], 0).finish();
        let v2460_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2461_x_2 = ctor(2, [v2460_x_3.clone(), v2460_x_2.clone(), v2460_x_1.clone()], 0).finish();
        let v2461_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2456_x_2 = ctor(2, [v2461_x_3.clone(), v2461_x_2.clone(), v2461_x_1.clone()], 0).finish();
        let v2456_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2457_x_1 = ctor(2, [v2456_x_3.clone(), v2456_x_2.clone(), v2456_x_1.clone()], 0).finish();
        let v2457_x_2 = nat(1022);
        let v2454_x_1 = c_l_lean_parser_tactic_conv_dsimp_closed_0();
        let v2454_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2454_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2454_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2454_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2457_x_3 = f_l_lean_name_mkstr5(v2454_x_5.clone(), v2454_x_4.clone(), v2454_x_3.clone(), v2454_x_2.clone(), v2454_x_1.clone());
        ctor(3, [v2457_x_3.clone(), v2457_x_2.clone(), v2457_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_dsimp_closed_0 "Lean.Parser.Tactic.Conv.dsimp._closed_0" = { s("dsimp") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.dsimpTrace", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_dsimptrace "Lean.Parser.Tactic.Conv.dsimpTrace" = {
        let v2472_x_1 = G_L_LEAN_PARSER_TACTIC_DSIMPARGS.get().clone();
        let v2472_x_2 = c_l_lean_parser_tactic_conv_argarg_closed_3();
        let v2473_x_1 = ctor(1, [v2472_x_2.clone(), v2472_x_1.clone()], 0).finish();
        let v2471_x_1 = c_l_lean_parser_tactic_conv_simp_closed_8();
        let v2470_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2469_x_1 = 0u8;
        let v2469_x_2 = s("dsimp?");
        let v2470_x_2 = ctor(6, [v2469_x_2.clone()], 1).u8(0, v2469_x_1).finish();
        let v2470_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2471_x_2 = ctor(2, [v2470_x_3.clone(), v2470_x_2.clone(), v2470_x_1.clone()], 0).finish();
        let v2471_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2473_x_2 = ctor(2, [v2471_x_3.clone(), v2471_x_2.clone(), v2471_x_1.clone()], 0).finish();
        let v2473_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2474_x_1 = ctor(2, [v2473_x_3.clone(), v2473_x_2.clone(), v2473_x_1.clone()], 0).finish();
        let v2474_x_2 = nat(1022);
        let v2467_x_1 = s("dsimpTrace");
        let v2467_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2467_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2467_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2467_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2474_x_3 = f_l_lean_name_mkstr5(v2467_x_5.clone(), v2467_x_4.clone(), v2467_x_3.clone(), v2467_x_2.clone(), v2467_x_1.clone());
        ctor(3, [v2474_x_3.clone(), v2474_x_2.clone(), v2474_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.enter", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_enter "Lean.Parser.Tactic.Conv.enter" = {
        let v2481_x_1 = c_l_lean_parser_tactic_conv_simp_closed_21();
        let v2478_x_1 = 0u8;
        let v2478_x_2 = c_l_lean_parser_tactic_conv_simp_closed_16();
        let v2478_x_3 = c_l_lean_parser_tactic_conv_simp_closed_14();
        let v2478_x_4 = c_l_lean_parser_tactic_conv_enterarg();
        let v2479_x_1 = ctor(11, [v2478_x_4.clone(), v2478_x_3.clone(), v2478_x_2.clone()], 1).u8(0, v2478_x_1).finish();
        let v2479_x_2 = c_l_lean_parser_tactic_conv_convseqbracketed_closed_5();
        let v2480_x_1 = ctor(1, [v2479_x_2.clone(), v2479_x_1.clone()], 0).finish();
        let v2477_x_1 = c_l_lean_parser_tactic_conv_simp_closed_11();
        let v2476_x_1 = 0u8;
        let v2476_x_2 = c_l_lean_parser_tactic_conv_enter_closed_0();
        let v2477_x_2 = ctor(6, [v2476_x_2.clone()], 1).u8(0, v2476_x_1).finish();
        let v2477_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2480_x_2 = ctor(2, [v2477_x_3.clone(), v2477_x_2.clone(), v2477_x_1.clone()], 0).finish();
        let v2480_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2481_x_2 = ctor(2, [v2480_x_3.clone(), v2480_x_2.clone(), v2480_x_1.clone()], 0).finish();
        let v2481_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2482_x_1 = ctor(2, [v2481_x_3.clone(), v2481_x_2.clone(), v2481_x_1.clone()], 0).finish();
        let v2482_x_2 = nat(1024);
        let v2475_x_1 = c_l_lean_parser_tactic_conv_enter_closed_0();
        let v2475_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2475_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2475_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2475_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2482_x_3 = f_l_lean_name_mkstr5(v2475_x_5.clone(), v2475_x_4.clone(), v2475_x_3.clone(), v2475_x_2.clone(), v2475_x_1.clone());
        ctor(3, [v2482_x_3.clone(), v2482_x_2.clone(), v2482_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_enter_closed_0 "Lean.Parser.Tactic.Conv.enter._closed_0" = { s("enter") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.enterArg", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_enterarg "Lean.Parser.Tactic.Conv.enterArg" = {
        let v2484_x_1 = c_l_lean_parser_tactic_conv_enterpattern();
        let v2484_x_2 = c_l_lean_parser_tactic_conv_argarg();
        let v2484_x_3 = c_l_lean_parser_tactic_conv_convseq_closed_3();
        let v2485_x_1 = ctor(2, [v2484_x_3.clone(), v2484_x_2.clone(), v2484_x_1.clone()], 0).finish();
        let v2485_x_2 = G_L_LEAN_BINDERIDENT.get().clone();
        let v2485_x_3 = c_l_lean_parser_tactic_conv_convseq_closed_3();
        let v2486_x_1 = ctor(2, [v2485_x_3.clone(), v2485_x_2.clone(), v2485_x_1.clone()], 0).finish();
        let v2483_x_1 = c_l_lean_parser_tactic_conv_enterarg_closed_0();
        let v2483_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2483_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2483_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2483_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2486_x_2 = f_l_lean_name_mkstr5(v2483_x_5.clone(), v2483_x_4.clone(), v2483_x_3.clone(), v2483_x_2.clone(), v2483_x_1.clone());
        let v2486_x_3 = c_l_lean_parser_tactic_conv_enterarg_closed_0();
        ctor(9, [v2486_x_3.clone(), v2486_x_2.clone(), v2486_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_enterarg_closed_0 "Lean.Parser.Tactic.Conv.enterArg._closed_0" = { s("enterArg") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.enterPattern", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_enterpattern "Lean.Parser.Tactic.Conv.enterPattern" = {
        let v2491_x_1 = c_l_lean_parser_tactic_conv_change_closed_6();
        let v2490_x_1 = c_l_lean_parser_tactic_conv_pattern_closed_4();
        let v2489_x_1 = s("in ");
        let v2490_x_2 = ctor(5, [v2489_x_1.clone()], 0).finish();
        let v2490_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2491_x_2 = ctor(2, [v2490_x_3.clone(), v2490_x_2.clone(), v2490_x_1.clone()], 0).finish();
        let v2491_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2492_x_1 = ctor(2, [v2491_x_3.clone(), v2491_x_2.clone(), v2491_x_1.clone()], 0).finish();
        let v2487_x_1 = c_l_lean_parser_tactic_conv_enterpattern_closed_0();
        let v2487_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2487_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2487_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2487_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2492_x_2 = f_l_lean_name_mkstr5(v2487_x_5.clone(), v2487_x_4.clone(), v2487_x_3.clone(), v2487_x_2.clone(), v2487_x_1.clone());
        let v2492_x_3 = c_l_lean_parser_tactic_conv_enterpattern_closed_0();
        ctor(9, [v2492_x_3.clone(), v2492_x_2.clone(), v2492_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_enterpattern_closed_0 "Lean.Parser.Tactic.Conv.enterPattern._closed_0" = { s("enterPattern") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.ext", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_ext "Lean.Parser.Tactic.Conv.ext" = {
        let v2494_x_1 = c_l_lean_parser_tactic_conv_ext_closed_10();
        let v2496_x_1 = 0u8;
        let v2496_x_2 = c_l_lean_parser_tactic_conv_ext_closed_0();
        let v2494_x_2 = ctor(6, [v2496_x_2.clone()], 1).u8(0, v2496_x_1).finish();
        let v2494_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2495_x_1 = ctor(2, [v2494_x_3.clone(), v2494_x_2.clone(), v2494_x_1.clone()], 0).finish();
        let v2495_x_2 = nat(1022);
        let v2493_x_1 = c_l_lean_parser_tactic_conv_ext_closed_0();
        let v2493_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2493_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2493_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2493_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2495_x_3 = f_l_lean_name_mkstr5(v2493_x_5.clone(), v2493_x_4.clone(), v2493_x_3.clone(), v2493_x_2.clone(), v2493_x_1.clone());
        ctor(3, [v2495_x_3.clone(), v2495_x_2.clone(), v2495_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_ext_closed_0 "Lean.Parser.Tactic.Conv.ext._closed_0" = { s("ext") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_ext_closed_10 "Lean.Parser.Tactic.Conv.ext._closed_10" = {
        let v2501_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v2501_x_2 = c_l_lean_parser_tactic_conv_ext_closed_8();
        let v2501_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let x_1 = ctor(2, [v2501_x_3.clone(), v2501_x_2.clone(), v2501_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_conv_ext_closed_4();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_ext_closed_4 "Lean.Parser.Tactic.Conv.ext._closed_4" = { let x_1 = s("many"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_ext_closed_8 "Lean.Parser.Tactic.Conv.ext._closed_8" = {
        let v2499_x_1 = s("colGt");
        let v2500_x_1 = f_l_lean_name_mkstr1(v2499_x_1.clone());
        let x_1 = ctor(0, [v2500_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_conv_withannotatestate_closed_10();
        let x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.extractLets", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_extractlets "Lean.Parser.Tactic.Conv.extractLets" = {
        let v2509_x_1 = s("hole");
        let v2510_x_1 = f_l_lean_name_mkstr1(v2509_x_1.clone());
        let v2511_x_1 = ctor(0, [v2510_x_1.clone()], 0).finish();
        let v2511_x_2 = c_l_lean_parser_tactic_conv_delta_closed_5();
        let v2511_x_3 = c_l_lean_parser_tactic_conv_convseq_closed_3();
        let v2512_x_1 = ctor(2, [v2511_x_3.clone(), v2511_x_2.clone(), v2511_x_1.clone()], 0).finish();
        let v2512_x_2 = c_l_lean_parser_tactic_conv_ext_closed_8();
        let v2512_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2513_x_1 = ctor(2, [v2512_x_3.clone(), v2512_x_2.clone(), v2512_x_1.clone()], 0).finish();
        let v2513_x_2 = c_l_lean_parser_tactic_conv_ext_closed_4();
        let v2504_x_1 = ctor(1, [v2513_x_2.clone(), v2513_x_1.clone()], 0).finish();
        let v2508_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2507_x_1 = 0u8;
        let v2507_x_2 = s("extract_lets ");
        let v2508_x_2 = ctor(6, [v2507_x_2.clone()], 1).u8(0, v2507_x_1).finish();
        let v2508_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2504_x_2 = ctor(2, [v2508_x_3.clone(), v2508_x_2.clone(), v2508_x_1.clone()], 0).finish();
        let v2504_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2505_x_1 = ctor(2, [v2504_x_3.clone(), v2504_x_2.clone(), v2504_x_1.clone()], 0).finish();
        let v2505_x_2 = nat(1022);
        let v2503_x_1 = s("extractLets");
        let v2503_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2503_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2503_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2503_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2505_x_3 = f_l_lean_name_mkstr5(v2503_x_5.clone(), v2503_x_4.clone(), v2503_x_3.clone(), v2503_x_2.clone(), v2503_x_1.clone());
        ctor(3, [v2505_x_3.clone(), v2505_x_2.clone(), v2505_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.failIfSuccess", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_failifsuccess "Lean.Parser.Tactic.Conv.failIfSuccess" = {
        let v2518_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2517_x_1 = 0u8;
        let v2517_x_2 = s("fail_if_success ");
        let v2518_x_2 = ctor(6, [v2517_x_2.clone()], 1).u8(0, v2517_x_1).finish();
        let v2518_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2519_x_1 = ctor(2, [v2518_x_3.clone(), v2518_x_2.clone(), v2518_x_1.clone()], 0).finish();
        let v2519_x_2 = nat(1022);
        let v2515_x_1 = s("failIfSuccess");
        let v2515_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2515_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2515_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2515_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2519_x_3 = f_l_lean_name_mkstr5(v2515_x_5.clone(), v2515_x_4.clone(), v2515_x_3.clone(), v2515_x_2.clone(), v2515_x_1.clone());
        ctor(3, [v2519_x_3.clone(), v2519_x_2.clone(), v2519_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.first", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_first "Lean.Parser.Tactic.Conv.first" = {
        let v2534_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2531_x_1 = s("| ");
        let v2533_x_1 = ctor(5, [v2531_x_1.clone()], 0).finish();
        let v2527_x_1 = s("colGe");
        let v2528_x_1 = f_l_lean_name_mkstr1(v2527_x_1.clone());
        let v2529_x_1 = ctor(0, [v2528_x_1.clone()], 0).finish();
        let v2523_x_1 = s("ppLine");
        let v2524_x_1 = f_l_lean_name_mkstr1(v2523_x_1.clone());
        let v2525_x_1 = ctor(0, [v2524_x_1.clone()], 0).finish();
        let v2546_x_1 = s("ppDedent");
        let v2525_x_2 = f_l_lean_name_mkstr1(v2546_x_1.clone());
        let v2529_x_2 = ctor(1, [v2525_x_2.clone(), v2525_x_1.clone()], 0).finish();
        let v2529_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2533_x_2 = ctor(2, [v2529_x_3.clone(), v2529_x_2.clone(), v2529_x_1.clone()], 0).finish();
        let v2533_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2534_x_2 = ctor(2, [v2533_x_3.clone(), v2533_x_2.clone(), v2533_x_1.clone()], 0).finish();
        let v2534_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2535_x_1 = ctor(2, [v2534_x_3.clone(), v2534_x_2.clone(), v2534_x_1.clone()], 0).finish();
        let v2544_x_1 = s("group");
        let v2535_x_2 = f_l_lean_name_mkstr1(v2544_x_1.clone());
        let v2536_x_1 = ctor(1, [v2535_x_2.clone(), v2535_x_1.clone()], 0).finish();
        let v2536_x_2 = c_l_lean_parser_tactic_conv_occsindexed_closed_3();
        let v2537_x_1 = ctor(1, [v2536_x_2.clone(), v2536_x_1.clone()], 0).finish();
        let v2542_x_1 = s("withPosition");
        let v2537_x_2 = f_l_lean_name_mkstr1(v2542_x_1.clone());
        let v2538_x_1 = ctor(1, [v2537_x_2.clone(), v2537_x_1.clone()], 0).finish();
        let v2540_x_1 = 0u8;
        let v2540_x_2 = s("first ");
        let v2538_x_2 = ctor(6, [v2540_x_2.clone()], 1).u8(0, v2540_x_1).finish();
        let v2538_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2539_x_1 = ctor(2, [v2538_x_3.clone(), v2538_x_2.clone(), v2538_x_1.clone()], 0).finish();
        let v2539_x_2 = nat(1022);
        let v2521_x_1 = s("first");
        let v2521_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2521_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2521_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2521_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2539_x_3 = f_l_lean_name_mkstr5(v2521_x_5.clone(), v2521_x_4.clone(), v2521_x_3.clone(), v2521_x_2.clone(), v2521_x_1.clone());
        ctor(3, [v2539_x_3.clone(), v2539_x_2.clone(), v2539_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.focus", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_focus "Lean.Parser.Tactic.Conv.focus" = {
        let v2551_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2550_x_1 = 0u8;
        let v2550_x_2 = s("focus ");
        let v2551_x_2 = ctor(6, [v2550_x_2.clone()], 1).u8(0, v2550_x_1).finish();
        let v2551_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2552_x_1 = ctor(2, [v2551_x_3.clone(), v2551_x_2.clone(), v2551_x_1.clone()], 0).finish();
        let v2552_x_2 = nat(1022);
        let v2548_x_1 = s("focus");
        let v2548_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2548_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2548_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2548_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2552_x_3 = f_l_lean_name_mkstr5(v2548_x_5.clone(), v2548_x_4.clone(), v2548_x_3.clone(), v2548_x_2.clone(), v2548_x_1.clone());
        ctor(3, [v2552_x_3.clone(), v2552_x_2.clone(), v2552_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.fun", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_fun "Lean.Parser.Tactic.Conv.fun" = {
        let v2554_x_1 = 0u8;
        let v2554_x_2 = c_l_lean_parser_tactic_conv_fun_closed_0();
        let v2555_x_1 = ctor(6, [v2554_x_2.clone()], 1).u8(0, v2554_x_1).finish();
        let v2555_x_2 = nat(1024);
        let v2553_x_1 = c_l_lean_parser_tactic_conv_fun_closed_0();
        let v2553_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2553_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2553_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2553_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2555_x_3 = f_l_lean_name_mkstr5(v2553_x_5.clone(), v2553_x_4.clone(), v2553_x_3.clone(), v2553_x_2.clone(), v2553_x_1.clone());
        ctor(3, [v2555_x_3.clone(), v2555_x_2.clone(), v2555_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_fun_closed_0 "Lean.Parser.Tactic.Conv.fun._closed_0" = { s("fun") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.letToHave", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_lettohave "Lean.Parser.Tactic.Conv.letToHave" = {
        let v2559_x_1 = 0u8;
        let v2559_x_2 = s("let_to_have");
        let v2560_x_1 = ctor(6, [v2559_x_2.clone()], 1).u8(0, v2559_x_1).finish();
        let v2560_x_2 = nat(1024);
        let v2557_x_1 = s("letToHave");
        let v2557_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2557_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2557_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2557_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2560_x_3 = f_l_lean_name_mkstr5(v2557_x_5.clone(), v2557_x_4.clone(), v2557_x_3.clone(), v2557_x_2.clone(), v2557_x_1.clone());
        ctor(3, [v2560_x_3.clone(), v2560_x_2.clone(), v2560_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.lhs", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_lhs "Lean.Parser.Tactic.Conv.lhs" = {
        let v2562_x_1 = 0u8;
        let v2562_x_2 = c_l_lean_parser_tactic_conv_lhs_closed_0();
        let v2563_x_1 = ctor(6, [v2562_x_2.clone()], 1).u8(0, v2562_x_1).finish();
        let v2563_x_2 = nat(1024);
        let v2561_x_1 = c_l_lean_parser_tactic_conv_lhs_closed_0();
        let v2561_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2561_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2561_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2561_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2563_x_3 = f_l_lean_name_mkstr5(v2561_x_5.clone(), v2561_x_4.clone(), v2561_x_3.clone(), v2561_x_2.clone(), v2561_x_1.clone());
        ctor(3, [v2563_x_3.clone(), v2563_x_2.clone(), v2563_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_lhs_closed_0 "Lean.Parser.Tactic.Conv.lhs._closed_0" = { s("lhs") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.liftLets", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_liftlets "Lean.Parser.Tactic.Conv.liftLets" = {
        let v2568_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2567_x_1 = 0u8;
        let v2567_x_2 = s("lift_lets ");
        let v2568_x_2 = ctor(6, [v2567_x_2.clone()], 1).u8(0, v2567_x_1).finish();
        let v2568_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2569_x_1 = ctor(2, [v2568_x_3.clone(), v2568_x_2.clone(), v2568_x_1.clone()], 0).finish();
        let v2569_x_2 = nat(1022);
        let v2565_x_1 = s("liftLets");
        let v2565_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2565_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2565_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2565_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2569_x_3 = f_l_lean_name_mkstr5(v2565_x_5.clone(), v2565_x_4.clone(), v2565_x_3.clone(), v2565_x_2.clone(), v2565_x_1.clone());
        ctor(3, [v2569_x_3.clone(), v2569_x_2.clone(), v2569_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.nestedConv", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_nestedconv "Lean.Parser.Tactic.Conv.nestedConv" = {
        let v2572_x_1 = c_l_lean_parser_tactic_conv_convseqbracketed();
        let v2572_x_2 = nat(1022);
        let v2571_x_1 = s("nestedConv");
        let v2571_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2571_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2571_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2571_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2572_x_3 = f_l_lean_name_mkstr5(v2571_x_5.clone(), v2571_x_4.clone(), v2571_x_3.clone(), v2571_x_2.clone(), v2571_x_1.clone());
        ctor(3, [v2572_x_3.clone(), v2572_x_2.clone(), v2572_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.nestedTactic", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_nestedtactic "Lean.Parser.Tactic.Conv.nestedTactic" = {
        let v2578_x_1 = c_l_lean_parser_tactic_conv_nestedtacticcore_closed_9();
        let v2577_x_1 = c_l_lean_parser_tactic_conv_nestedtacticcore_closed_5();
        let v2576_x_1 = 0u8;
        let v2576_x_2 = s("tactic");
        let v2577_x_2 = ctor(6, [v2576_x_2.clone()], 1).u8(0, v2576_x_1).finish();
        let v2577_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2578_x_2 = ctor(2, [v2577_x_3.clone(), v2577_x_2.clone(), v2577_x_1.clone()], 0).finish();
        let v2578_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2579_x_1 = ctor(2, [v2578_x_3.clone(), v2578_x_2.clone(), v2578_x_1.clone()], 0).finish();
        let v2579_x_2 = nat(1022);
        let v2574_x_1 = s("nestedTactic");
        let v2574_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2574_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2574_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2574_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2579_x_3 = f_l_lean_name_mkstr5(v2574_x_5.clone(), v2574_x_4.clone(), v2574_x_3.clone(), v2574_x_2.clone(), v2574_x_1.clone());
        ctor(3, [v2579_x_3.clone(), v2579_x_2.clone(), v2579_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.nestedTacticCore", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_nestedtacticcore "Lean.Parser.Tactic.Conv.nestedTacticCore" = {
        let v2582_x_1 = c_l_lean_parser_tactic_conv_nestedtacticcore_closed_9();
        let v2587_x_1 = c_l_lean_parser_tactic_conv_nestedtacticcore_closed_5();
        let v2585_x_1 = 0u8;
        let v2585_x_2 = s("tactic'");
        let v2587_x_2 = ctor(6, [v2585_x_2.clone()], 1).u8(0, v2585_x_1).finish();
        let v2587_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2582_x_2 = ctor(2, [v2587_x_3.clone(), v2587_x_2.clone(), v2587_x_1.clone()], 0).finish();
        let v2582_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2583_x_1 = ctor(2, [v2582_x_3.clone(), v2582_x_2.clone(), v2582_x_1.clone()], 0).finish();
        let v2583_x_2 = nat(1022);
        let v2581_x_1 = s("nestedTacticCore");
        let v2581_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2581_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2581_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2581_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2583_x_3 = f_l_lean_name_mkstr5(v2581_x_5.clone(), v2581_x_4.clone(), v2581_x_3.clone(), v2581_x_2.clone(), v2581_x_1.clone());
        ctor(3, [v2583_x_3.clone(), v2583_x_2.clone(), v2583_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_nestedtacticcore_closed_5 "Lean.Parser.Tactic.Conv.nestedTacticCore._closed_5" = { let x_1 = s(" => "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_nestedtacticcore_closed_9 "Lean.Parser.Tactic.Conv.nestedTacticCore._closed_9" = {
        let v2589_x_1 = s("tacticSeq");
        let x_1 = f_l_lean_name_mkstr1(v2589_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.normCast", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_normcast "Lean.Parser.Tactic.Conv.normCast" = {
        let v2593_x_1 = 0u8;
        let v2593_x_2 = s("norm_cast");
        let v2594_x_1 = ctor(6, [v2593_x_2.clone()], 1).u8(0, v2593_x_1).finish();
        let v2594_x_2 = nat(1024);
        let v2591_x_1 = s("normCast");
        let v2591_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2591_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2591_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2591_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2594_x_3 = f_l_lean_name_mkstr5(v2591_x_5.clone(), v2591_x_4.clone(), v2591_x_3.clone(), v2591_x_2.clone(), v2591_x_1.clone());
        ctor(3, [v2594_x_3.clone(), v2594_x_2.clone(), v2594_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.occs", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_occs "Lean.Parser.Tactic.Conv.occs" = {
        let v2601_x_1 = s(") ");
        let v2602_x_1 = ctor(5, [v2601_x_1.clone()], 0).finish();
        let v2598_x_1 = c_l_lean_parser_tactic_conv_occsindexed();
        let v2598_x_2 = c_l_lean_parser_tactic_conv_occswildcard();
        let v2598_x_3 = c_l_lean_parser_tactic_conv_convseq_closed_3();
        let v2599_x_1 = ctor(2, [v2598_x_3.clone(), v2598_x_2.clone(), v2598_x_1.clone()], 0).finish();
        let v2596_x_1 = s(" := ");
        let v2597_x_1 = ctor(5, [v2596_x_1.clone()], 0).finish();
        let v2607_x_1 = 0u8;
        let v2607_x_2 = c_l_lean_parser_tactic_conv_occs_closed_0();
        let v2608_x_1 = ctor(6, [v2607_x_2.clone()], 1).u8(0, v2607_x_1).finish();
        let v2606_x_1 = c_l_lean_parser_tactic_conv_occs_closed_4();
        let v2608_x_2 = ctor(5, [v2606_x_1.clone()], 0).finish();
        let v2608_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2609_x_1 = ctor(2, [v2608_x_3.clone(), v2608_x_2.clone(), v2608_x_1.clone()], 0).finish();
        let v2605_x_1 = s("atomic");
        let v2609_x_2 = f_l_lean_name_mkstr1(v2605_x_1.clone());
        let v2597_x_2 = ctor(1, [v2609_x_2.clone(), v2609_x_1.clone()], 0).finish();
        let v2597_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2599_x_2 = ctor(2, [v2597_x_3.clone(), v2597_x_2.clone(), v2597_x_1.clone()], 0).finish();
        let v2599_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2602_x_2 = ctor(2, [v2599_x_3.clone(), v2599_x_2.clone(), v2599_x_1.clone()], 0).finish();
        let v2602_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2603_x_1 = ctor(2, [v2602_x_3.clone(), v2602_x_2.clone(), v2602_x_1.clone()], 0).finish();
        let v2595_x_1 = c_l_lean_parser_tactic_conv_occs_closed_0();
        let v2595_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2595_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2595_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2595_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2603_x_2 = f_l_lean_name_mkstr5(v2595_x_5.clone(), v2595_x_4.clone(), v2595_x_3.clone(), v2595_x_2.clone(), v2595_x_1.clone());
        let v2603_x_3 = c_l_lean_parser_tactic_conv_occs_closed_0();
        ctor(9, [v2603_x_3.clone(), v2603_x_2.clone(), v2603_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_occs_closed_0 "Lean.Parser.Tactic.Conv.occs._closed_0" = { s("occs") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_occs_closed_4 "Lean.Parser.Tactic.Conv.occs._closed_4" = { s("(") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.occsIndexed", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_occsindexed "Lean.Parser.Tactic.Conv.occsIndexed" = {
        let v2615_x_1 = c_l_lean_parser_tactic_conv_occsindexed_closed_6();
        let v2615_x_2 = c_l_lean_parser_tactic_conv_occsindexed_closed_3();
        let v2616_x_1 = ctor(1, [v2615_x_2.clone(), v2615_x_1.clone()], 0).finish();
        let v2611_x_1 = c_l_lean_parser_tactic_conv_occsindexed_closed_0();
        let v2611_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2611_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2611_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2611_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2616_x_2 = f_l_lean_name_mkstr5(v2611_x_5.clone(), v2611_x_4.clone(), v2611_x_3.clone(), v2611_x_2.clone(), v2611_x_1.clone());
        let v2616_x_3 = c_l_lean_parser_tactic_conv_occsindexed_closed_0();
        ctor(9, [v2616_x_3.clone(), v2616_x_2.clone(), v2616_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_occsindexed_closed_0 "Lean.Parser.Tactic.Conv.occsIndexed._closed_0" = { s("occsIndexed") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_occsindexed_closed_3 "Lean.Parser.Tactic.Conv.occsIndexed._closed_3" = { let x_1 = s("many1"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_occsindexed_closed_6 "Lean.Parser.Tactic.Conv.occsIndexed._closed_6" = {
        let v2614_x_1 = s("num");
        let x_1 = f_l_lean_name_mkstr1(v2614_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.occsWildcard", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_occswildcard "Lean.Parser.Tactic.Conv.occsWildcard" = {
        let v2619_x_1 = s("*");
        let v2620_x_1 = ctor(5, [v2619_x_1.clone()], 0).finish();
        let v2617_x_1 = c_l_lean_parser_tactic_conv_occswildcard_closed_0();
        let v2617_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2617_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2617_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2617_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2620_x_2 = f_l_lean_name_mkstr5(v2617_x_5.clone(), v2617_x_4.clone(), v2617_x_3.clone(), v2617_x_2.clone(), v2617_x_1.clone());
        let v2620_x_3 = c_l_lean_parser_tactic_conv_occswildcard_closed_0();
        ctor(9, [v2620_x_3.clone(), v2620_x_2.clone(), v2620_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_occswildcard_closed_0 "Lean.Parser.Tactic.Conv.occsWildcard._closed_0" = { s("occsWildcard") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.paren", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_paren "Lean.Parser.Tactic.Conv.paren" = {
        let v2626_x_1 = c_l_lean_parser_tactic_conv_conv_quot_closed_14();
        let v2624_x_1 = c_l_lean_parser_tactic_conv_convseq();
        let v2624_x_2 = c_l_lean_parser_tactic_conv_convseqbracketed_closed_5();
        let v2625_x_1 = ctor(1, [v2624_x_2.clone(), v2624_x_1.clone()], 0).finish();
        let v2623_x_1 = 0u8;
        let v2623_x_2 = c_l_lean_parser_tactic_conv_occs_closed_4();
        let v2625_x_2 = ctor(6, [v2623_x_2.clone()], 1).u8(0, v2623_x_1).finish();
        let v2625_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2626_x_2 = ctor(2, [v2625_x_3.clone(), v2625_x_2.clone(), v2625_x_1.clone()], 0).finish();
        let v2626_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2627_x_1 = ctor(2, [v2626_x_3.clone(), v2626_x_2.clone(), v2626_x_1.clone()], 0).finish();
        let v2627_x_2 = nat(1024);
        let v2622_x_1 = s("paren");
        let v2622_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2622_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2622_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2622_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2627_x_3 = f_l_lean_name_mkstr5(v2622_x_5.clone(), v2622_x_4.clone(), v2622_x_3.clone(), v2622_x_2.clone(), v2622_x_1.clone());
        ctor(3, [v2627_x_3.clone(), v2627_x_2.clone(), v2627_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.pattern", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_pattern "Lean.Parser.Tactic.Conv.pattern" = {
        let v2633_x_1 = c_l_lean_parser_tactic_conv_change_closed_6();
        let v2632_x_1 = c_l_lean_parser_tactic_conv_pattern_closed_4();
        let v2631_x_1 = 0u8;
        let v2631_x_2 = s("pattern ");
        let v2632_x_2 = ctor(6, [v2631_x_2.clone()], 1).u8(0, v2631_x_1).finish();
        let v2632_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2633_x_2 = ctor(2, [v2632_x_3.clone(), v2632_x_2.clone(), v2632_x_1.clone()], 0).finish();
        let v2633_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2634_x_1 = ctor(2, [v2633_x_3.clone(), v2633_x_2.clone(), v2633_x_1.clone()], 0).finish();
        let v2634_x_2 = nat(1022);
        let v2629_x_1 = s("pattern");
        let v2629_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2629_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2629_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2629_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2634_x_3 = f_l_lean_name_mkstr5(v2629_x_5.clone(), v2629_x_4.clone(), v2629_x_3.clone(), v2629_x_2.clone(), v2629_x_1.clone());
        ctor(3, [v2634_x_3.clone(), v2634_x_2.clone(), v2634_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_pattern_closed_4 "Lean.Parser.Tactic.Conv.pattern._closed_4" = {
        let x_1 = c_l_lean_parser_tactic_conv_occs();
        let x_2 = c_l_lean_parser_tactic_conv_argarg_closed_3();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.reduce", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_reduce "Lean.Parser.Tactic.Conv.reduce" = {
        let v2636_x_1 = 0u8;
        let v2636_x_2 = c_l_lean_parser_tactic_conv_reduce_closed_0();
        let v2637_x_1 = ctor(6, [v2636_x_2.clone()], 1).u8(0, v2636_x_1).finish();
        let v2637_x_2 = nat(1024);
        let v2635_x_1 = c_l_lean_parser_tactic_conv_reduce_closed_0();
        let v2635_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2635_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2635_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2635_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2637_x_3 = f_l_lean_name_mkstr5(v2635_x_5.clone(), v2635_x_4.clone(), v2635_x_3.clone(), v2635_x_2.clone(), v2635_x_1.clone());
        ctor(3, [v2637_x_3.clone(), v2637_x_2.clone(), v2637_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_reduce_closed_0 "Lean.Parser.Tactic.Conv.reduce._closed_0" = { s("reduce") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.rewrite", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_rewrite "Lean.Parser.Tactic.Conv.rewrite" = {
        let v2641_x_1 = G_L_LEAN_PARSER_TACTIC_RWRULESEQ.get().clone();
        let v2640_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2639_x_1 = 0u8;
        let v2639_x_2 = c_l_lean_parser_tactic_conv_rewrite_closed_0();
        let v2640_x_2 = ctor(6, [v2639_x_2.clone()], 1).u8(0, v2639_x_1).finish();
        let v2640_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2641_x_2 = ctor(2, [v2640_x_3.clone(), v2640_x_2.clone(), v2640_x_1.clone()], 0).finish();
        let v2641_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2642_x_1 = ctor(2, [v2641_x_3.clone(), v2641_x_2.clone(), v2641_x_1.clone()], 0).finish();
        let v2642_x_2 = nat(1022);
        let v2638_x_1 = c_l_lean_parser_tactic_conv_rewrite_closed_0();
        let v2638_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2638_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2638_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2638_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2642_x_3 = f_l_lean_name_mkstr5(v2638_x_5.clone(), v2638_x_4.clone(), v2638_x_3.clone(), v2638_x_2.clone(), v2638_x_1.clone());
        ctor(3, [v2642_x_3.clone(), v2642_x_2.clone(), v2642_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_rewrite_closed_0 "Lean.Parser.Tactic.Conv.rewrite._closed_0" = { s("rewrite") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.rhs", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_rhs "Lean.Parser.Tactic.Conv.rhs" = {
        let v2644_x_1 = 0u8;
        let v2644_x_2 = c_l_lean_parser_tactic_conv_rhs_closed_0();
        let v2645_x_1 = ctor(6, [v2644_x_2.clone()], 1).u8(0, v2644_x_1).finish();
        let v2645_x_2 = nat(1024);
        let v2643_x_1 = c_l_lean_parser_tactic_conv_rhs_closed_0();
        let v2643_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2643_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2643_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2643_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2645_x_3 = f_l_lean_name_mkstr5(v2643_x_5.clone(), v2643_x_4.clone(), v2643_x_3.clone(), v2643_x_2.clone(), v2643_x_1.clone());
        ctor(3, [v2645_x_3.clone(), v2645_x_2.clone(), v2645_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_rhs_closed_0 "Lean.Parser.Tactic.Conv.rhs._closed_0" = { s("rhs") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.simp", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_simp "Lean.Parser.Tactic.Conv.simp" = {
        let v2655_x_1 = c_l_lean_parser_tactic_conv_simp_closed_21();
        let v2650_x_1 = 0u8;
        let v2650_x_2 = c_l_lean_parser_tactic_conv_simp_closed_16();
        let v2650_x_3 = c_l_lean_parser_tactic_conv_simp_closed_14();
        let v2648_x_1 = c_l_lean_parser_tactic_conv_simp_closed_12();
        let v2648_x_2 = G_L_LEAN_PARSER_TACTIC_SIMPSTAR.get().clone();
        let v2648_x_3 = c_l_lean_parser_tactic_conv_convseq_closed_3();
        let v2650_x_4 = ctor(2, [v2648_x_3.clone(), v2648_x_2.clone(), v2648_x_1.clone()], 0).finish();
        let v2651_x_1 = ctor(10, [v2650_x_4.clone(), v2650_x_3.clone(), v2650_x_2.clone()], 1).u8(0, v2650_x_1).finish();
        let v2651_x_2 = c_l_lean_parser_tactic_conv_convseqbracketed_closed_5();
        let v2652_x_1 = ctor(1, [v2651_x_2.clone(), v2651_x_1.clone()], 0).finish();
        let v2652_x_2 = c_l_lean_parser_tactic_conv_simp_closed_11();
        let v2652_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2655_x_2 = ctor(2, [v2652_x_3.clone(), v2652_x_2.clone(), v2652_x_1.clone()], 0).finish();
        let v2655_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2656_x_1 = ctor(2, [v2655_x_3.clone(), v2655_x_2.clone(), v2655_x_1.clone()], 0).finish();
        let v2656_x_2 = c_l_lean_parser_tactic_conv_argarg_closed_3();
        let v2657_x_1 = ctor(1, [v2656_x_2.clone(), v2656_x_1.clone()], 0).finish();
        let v2663_x_1 = c_l_lean_parser_tactic_conv_simp_closed_8();
        let v2660_x_1 = c_l_lean_parser_tactic_conv_simp_closed_4();
        let v2659_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2653_x_1 = 0u8;
        let v2653_x_2 = c_l_lean_parser_tactic_conv_simp_closed_0();
        let v2659_x_2 = ctor(6, [v2653_x_2.clone()], 1).u8(0, v2653_x_1).finish();
        let v2659_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2660_x_2 = ctor(2, [v2659_x_3.clone(), v2659_x_2.clone(), v2659_x_1.clone()], 0).finish();
        let v2660_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2663_x_2 = ctor(2, [v2660_x_3.clone(), v2660_x_2.clone(), v2660_x_1.clone()], 0).finish();
        let v2663_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2657_x_2 = ctor(2, [v2663_x_3.clone(), v2663_x_2.clone(), v2663_x_1.clone()], 0).finish();
        let v2657_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2658_x_1 = ctor(2, [v2657_x_3.clone(), v2657_x_2.clone(), v2657_x_1.clone()], 0).finish();
        let v2658_x_2 = nat(1022);
        let v2646_x_1 = c_l_lean_parser_tactic_conv_simp_closed_0();
        let v2646_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2646_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2646_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2646_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2658_x_3 = f_l_lean_name_mkstr5(v2646_x_5.clone(), v2646_x_4.clone(), v2646_x_3.clone(), v2646_x_2.clone(), v2646_x_1.clone());
        ctor(3, [v2658_x_3.clone(), v2658_x_2.clone(), v2658_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_simp_closed_0 "Lean.Parser.Tactic.Conv.simp._closed_0" = { s("simp") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_simp_closed_11 "Lean.Parser.Tactic.Conv.simp._closed_11" = { let x_1 = s(" ["); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_simp_closed_12 "Lean.Parser.Tactic.Conv.simp._closed_12" = {
        let x_1 = G_L_LEAN_PARSER_TACTIC_SIMPLEMMA.get().clone();
        let x_2 = G_L_LEAN_PARSER_TACTIC_SIMPERASE.get().clone();
        let x_3 = c_l_lean_parser_tactic_conv_convseq_closed_3();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_simp_closed_14 "Lean.Parser.Tactic.Conv.simp._closed_14" = { s(",") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_simp_closed_16 "Lean.Parser.Tactic.Conv.simp._closed_16" = { let x_1 = s(", "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_simp_closed_21 "Lean.Parser.Tactic.Conv.simp._closed_21" = { let x_1 = s("]"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_simp_closed_4 "Lean.Parser.Tactic.Conv.simp._closed_4" = {
        let x_1 = G_L_LEAN_PARSER_TACTIC_DISCHARGER.get().clone();
        let x_2 = c_l_lean_parser_tactic_conv_argarg_closed_3();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_simp_closed_8 "Lean.Parser.Tactic.Conv.simp._closed_8" = {
        let v2662_x_1 = 0u8;
        let v2662_x_2 = s(" only");
        let x_1 = ctor(6, [v2662_x_2.clone()], 1).u8(0, v2662_x_1).finish();
        let x_2 = c_l_lean_parser_tactic_conv_argarg_closed_3();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.simpMatch", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_simpmatch "Lean.Parser.Tactic.Conv.simpMatch" = {
        let v2667_x_1 = 0u8;
        let v2667_x_2 = s("simp_match");
        let v2668_x_1 = ctor(6, [v2667_x_2.clone()], 1).u8(0, v2667_x_1).finish();
        let v2668_x_2 = nat(1024);
        let v2665_x_1 = s("simpMatch");
        let v2665_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2665_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2665_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2665_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2668_x_3 = f_l_lean_name_mkstr5(v2665_x_5.clone(), v2665_x_4.clone(), v2665_x_3.clone(), v2665_x_2.clone(), v2665_x_1.clone());
        ctor(3, [v2668_x_3.clone(), v2668_x_2.clone(), v2668_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.simpTrace", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_simptrace "Lean.Parser.Tactic.Conv.simpTrace" = {
        let v2676_x_1 = G_L_LEAN_PARSER_TACTIC_SIMPARGS.get().clone();
        let v2676_x_2 = c_l_lean_parser_tactic_conv_argarg_closed_3();
        let v2677_x_1 = ctor(1, [v2676_x_2.clone(), v2676_x_1.clone()], 0).finish();
        let v2675_x_1 = c_l_lean_parser_tactic_conv_simp_closed_8();
        let v2674_x_1 = c_l_lean_parser_tactic_conv_simp_closed_4();
        let v2673_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v2672_x_1 = 0u8;
        let v2672_x_2 = s("simp?");
        let v2673_x_2 = ctor(6, [v2672_x_2.clone()], 1).u8(0, v2672_x_1).finish();
        let v2673_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2674_x_2 = ctor(2, [v2673_x_3.clone(), v2673_x_2.clone(), v2673_x_1.clone()], 0).finish();
        let v2674_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2675_x_2 = ctor(2, [v2674_x_3.clone(), v2674_x_2.clone(), v2674_x_1.clone()], 0).finish();
        let v2675_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2677_x_2 = ctor(2, [v2675_x_3.clone(), v2675_x_2.clone(), v2675_x_1.clone()], 0).finish();
        let v2677_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2678_x_1 = ctor(2, [v2677_x_3.clone(), v2677_x_2.clone(), v2677_x_1.clone()], 0).finish();
        let v2678_x_2 = nat(1022);
        let v2670_x_1 = s("simpTrace");
        let v2670_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2670_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2670_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2670_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2678_x_3 = f_l_lean_name_mkstr5(v2670_x_5.clone(), v2670_x_4.clone(), v2670_x_3.clone(), v2670_x_2.clone(), v2670_x_1.clone());
        ctor(3, [v2678_x_3.clone(), v2678_x_2.clone(), v2678_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.skip", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_skip "Lean.Parser.Tactic.Conv.skip" = {
        let v2680_x_1 = 0u8;
        let v2680_x_2 = c_l_lean_parser_tactic_conv_skip_closed_0();
        let v2681_x_1 = ctor(6, [v2680_x_2.clone()], 1).u8(0, v2680_x_1).finish();
        let v2681_x_2 = nat(1024);
        let v2679_x_1 = c_l_lean_parser_tactic_conv_skip_closed_0();
        let v2679_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2679_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2679_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2679_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2681_x_3 = f_l_lean_name_mkstr5(v2679_x_5.clone(), v2679_x_4.clone(), v2679_x_3.clone(), v2679_x_2.clone(), v2679_x_1.clone());
        ctor(3, [v2681_x_3.clone(), v2681_x_2.clone(), v2681_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_skip_closed_0 "Lean.Parser.Tactic.Conv.skip._closed_0" = { s("skip") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.unfold", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_unfold "Lean.Parser.Tactic.Conv.unfold" = {
        let v2684_x_1 = c_l_lean_parser_tactic_conv_delta_closed_7();
        let v2683_x_1 = 0u8;
        let v2683_x_2 = c_l_lean_parser_tactic_conv_unfold_closed_0();
        let v2684_x_2 = ctor(6, [v2683_x_2.clone()], 1).u8(0, v2683_x_1).finish();
        let v2684_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2685_x_1 = ctor(2, [v2684_x_3.clone(), v2684_x_2.clone(), v2684_x_1.clone()], 0).finish();
        let v2685_x_2 = nat(1022);
        let v2682_x_1 = c_l_lean_parser_tactic_conv_unfold_closed_0();
        let v2682_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2682_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2682_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2682_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2685_x_3 = f_l_lean_name_mkstr5(v2682_x_5.clone(), v2682_x_4.clone(), v2682_x_3.clone(), v2682_x_2.clone(), v2682_x_1.clone());
        ctor(3, [v2685_x_3.clone(), v2685_x_2.clone(), v2685_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_unfold_closed_0 "Lean.Parser.Tactic.Conv.unfold._closed_0" = { s("unfold") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.whnf", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_whnf "Lean.Parser.Tactic.Conv.whnf" = {
        let v2687_x_1 = 0u8;
        let v2687_x_2 = c_l_lean_parser_tactic_conv_whnf_closed_0();
        let v2688_x_1 = ctor(6, [v2687_x_2.clone()], 1).u8(0, v2687_x_1).finish();
        let v2688_x_2 = nat(1024);
        let v2686_x_1 = c_l_lean_parser_tactic_conv_whnf_closed_0();
        let v2686_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2686_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2686_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2686_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2688_x_3 = f_l_lean_name_mkstr5(v2686_x_5.clone(), v2686_x_4.clone(), v2686_x_3.clone(), v2686_x_2.clone(), v2686_x_1.clone());
        ctor(3, [v2688_x_3.clone(), v2688_x_2.clone(), v2688_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_whnf_closed_0 "Lean.Parser.Tactic.Conv.whnf._closed_0" = { s("whnf") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.withAnnotateState", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_withannotatestate "Lean.Parser.Tactic.Conv.withAnnotateState" = {
        let v2692_x_1 = c_l_lean_parser_tactic_conv_conv_quot_closed_12();
        let v2691_x_1 = c_l_lean_parser_tactic_conv_withannotatestate_closed_10();
        let v2698_x_1 = nat(0);
        let v2697_x_1 = s("rawStx");
        let v2698_x_2 = f_l_lean_name_mkstr1(v2697_x_1.clone());
        let v2699_x_1 = ctor(7, [v2698_x_2.clone(), v2698_x_1.clone()], 0).finish();
        let v2695_x_1 = 0u8;
        let v2695_x_2 = s("with_annotate_state ");
        let v2699_x_2 = ctor(6, [v2695_x_2.clone()], 1).u8(0, v2695_x_1).finish();
        let v2699_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2691_x_2 = ctor(2, [v2699_x_3.clone(), v2699_x_2.clone(), v2699_x_1.clone()], 0).finish();
        let v2691_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2692_x_2 = ctor(2, [v2691_x_3.clone(), v2691_x_2.clone(), v2691_x_1.clone()], 0).finish();
        let v2692_x_3 = c_l_lean_parser_tactic_conv_conv_quot_closed_8();
        let v2693_x_1 = ctor(2, [v2692_x_3.clone(), v2692_x_2.clone(), v2692_x_1.clone()], 0).finish();
        let v2693_x_2 = nat(1022);
        let v2690_x_1 = s("withAnnotateState");
        let v2690_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2690_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2690_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2690_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2693_x_3 = f_l_lean_name_mkstr5(v2690_x_5.clone(), v2690_x_4.clone(), v2690_x_3.clone(), v2690_x_2.clone(), v2690_x_1.clone());
        ctor(3, [v2693_x_3.clone(), v2693_x_2.clone(), v2693_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_withannotatestate_closed_10 "Lean.Parser.Tactic.Conv.withAnnotateState._closed_10" = {
        let v2701_x_1 = s("ppSpace");
        let x_1 = f_l_lean_name_mkstr1(v2701_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Conv.zeta", module = "Init.Conv")] pub c_l_lean_parser_tactic_conv_zeta "Lean.Parser.Tactic.Conv.zeta" = {
        let v2703_x_1 = 0u8;
        let v2703_x_2 = c_l_lean_parser_tactic_conv_zeta_closed_0();
        let v2704_x_1 = ctor(6, [v2703_x_2.clone()], 1).u8(0, v2703_x_1).finish();
        let v2704_x_2 = nat(1024);
        let v2702_x_1 = c_l_lean_parser_tactic_conv_zeta_closed_0();
        let v2702_x_2 = c_l_lean_parser_tactic_conv_convseq1indented_closed_2();
        let v2702_x_3 = c_l_lean_parser_tactic_conv_convseq1indented_closed_1();
        let v2702_x_4 = c_l_lean_parser_tactic_conv_conv_quot_closed_1();
        let v2702_x_5 = c_l_lean_parser_tactic_conv_conv_quot_closed_0();
        let v2704_x_3 = f_l_lean_name_mkstr5(v2702_x_5.clone(), v2702_x_4.clone(), v2702_x_3.clone(), v2702_x_2.clone(), v2702_x_1.clone());
        ctor(3, [v2704_x_3.clone(), v2704_x_2.clone(), v2704_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_conv_zeta_closed_0 "Lean.Parser.Tactic.Conv.zeta._closed_0" = { s("zeta") } }
}
