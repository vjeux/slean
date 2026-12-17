//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::global! {
        pub static G_L_LEAN_PARSER_TACTIC_OPTCONFIG: lean_obj::Obj = "l_Lean_Parser_Tactic_optConfig";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Command.registerTryTactic", module = "Init.Try")] pub c_l_lean_parser_command_registertrytactic "Lean.Parser.Command.registerTryTactic" = {
        let v1844_x_1 = c_l_lean_parser_tactic_trytracewith_closed_7();
        let v1840_x_1 = s(")");
        let v1841_x_1 = ctor(5, [v1840_x_1.clone()], 0).finish();
        let v1836_x_1 = s("num");
        let v1837_x_1 = f_l_lean_name_mkstr1(v1836_x_1.clone());
        let v1838_x_1 = ctor(0, [v1837_x_1.clone()], 0).finish();
        let v1832_x_1 = s(":=");
        let v1833_x_1 = ctor(5, [v1832_x_1.clone()], 0).finish();
        let v1829_x_1 = 0u8;
        let v1829_x_2 = s("priority");
        let v1830_x_1 = ctor(6, [v1829_x_2.clone()], 1).u8(0, v1829_x_1).finish();
        let v1827_x_1 = s("(");
        let v1830_x_2 = ctor(5, [v1827_x_1.clone()], 0).finish();
        let v1830_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v1833_x_2 = ctor(2, [v1830_x_3.clone(), v1830_x_2.clone(), v1830_x_1.clone()], 0).finish();
        let v1833_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v1838_x_2 = ctor(2, [v1833_x_3.clone(), v1833_x_2.clone(), v1833_x_1.clone()], 0).finish();
        let v1838_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v1841_x_2 = ctor(2, [v1838_x_3.clone(), v1838_x_2.clone(), v1838_x_1.clone()], 0).finish();
        let v1841_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v1842_x_1 = ctor(2, [v1841_x_3.clone(), v1841_x_2.clone(), v1841_x_1.clone()], 0).finish();
        let v1842_x_2 = c_l_lean_parser_command_registertrytactic_closed_4();
        let v1843_x_1 = ctor(1, [v1842_x_2.clone(), v1842_x_1.clone()], 0).finish();
        let v1824_x_1 = s("register_try?_tactic");
        let v1825_x_1 = ctor(5, [v1824_x_1.clone()], 0).finish();
        let v1848_x_1 = s("docComment");
        let v1849_x_1 = f_l_lean_name_mkstr1(v1848_x_1.clone());
        let v1850_x_1 = ctor(0, [v1849_x_1.clone()], 0).finish();
        let v1850_x_2 = c_l_lean_parser_command_registertrytactic_closed_4();
        let v1825_x_2 = ctor(1, [v1850_x_2.clone(), v1850_x_1.clone()], 0).finish();
        let v1825_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v1843_x_2 = ctor(2, [v1825_x_3.clone(), v1825_x_2.clone(), v1825_x_1.clone()], 0).finish();
        let v1843_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v1844_x_2 = ctor(2, [v1843_x_3.clone(), v1843_x_2.clone(), v1843_x_1.clone()], 0).finish();
        let v1844_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v1846_x_1 = ctor(2, [v1844_x_3.clone(), v1844_x_2.clone(), v1844_x_1.clone()], 0).finish();
        let v1846_x_2 = nat(1022);
        let v1834_x_1 = s("registerTryTactic");
        let v1834_x_2 = s("Command");
        let v1834_x_3 = c_l_lean_parser_tactic_trytrace_closed_1();
        let v1834_x_4 = c_l_lean_parser_tactic_trytrace_closed_0();
        let v1846_x_3 = f_l_lean_name_mkstr4(v1834_x_4.clone(), v1834_x_3.clone(), v1834_x_2.clone(), v1834_x_1.clone());
        ctor(3, [v1846_x_3.clone(), v1846_x_2.clone(), v1846_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_registertrytactic_closed_4 "Lean.Parser.Command.registerTryTactic._closed_4" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.attemptAll", module = "Init.Try")] pub c_l_lean_parser_tactic_attemptall "Lean.Parser.Tactic.attemptAll" = {
        let v2067_x_1 = c_l_lean_parser_tactic_attemptall_closed_26();
        let v2069_x_1 = 0u8;
        let v2069_x_2 = s("attempt_all ");
        let v2067_x_2 = ctor(6, [v2069_x_2.clone()], 1).u8(0, v2069_x_1).finish();
        let v2067_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v2068_x_1 = ctor(2, [v2067_x_3.clone(), v2067_x_2.clone(), v2067_x_1.clone()], 0).finish();
        let v2068_x_2 = nat(1022);
        let v2049_x_1 = s("attemptAll");
        let v2049_x_2 = c_l_lean_parser_tactic_trytrace_closed_2();
        let v2049_x_3 = c_l_lean_parser_tactic_trytrace_closed_1();
        let v2049_x_4 = c_l_lean_parser_tactic_trytrace_closed_0();
        let v2068_x_3 = f_l_lean_name_mkstr4(v2049_x_4.clone(), v2049_x_3.clone(), v2049_x_2.clone(), v2049_x_1.clone());
        ctor(3, [v2068_x_3.clone(), v2068_x_2.clone(), v2068_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_attemptall_closed_26 "Lean.Parser.Tactic.attemptAll._closed_26" = {
        let v2064_x_1 = c_l_lean_parser_tactic_trytracewith_closed_7();
        let v2062_x_1 = s("| ");
        let v2063_x_1 = ctor(5, [v2062_x_1.clone()], 0).finish();
        let v2057_x_1 = s("colGe");
        let v2058_x_1 = f_l_lean_name_mkstr1(v2057_x_1.clone());
        let v2059_x_1 = ctor(0, [v2058_x_1.clone()], 0).finish();
        let v2053_x_1 = s("ppLine");
        let v2054_x_1 = f_l_lean_name_mkstr1(v2053_x_1.clone());
        let v2055_x_1 = ctor(0, [v2054_x_1.clone()], 0).finish();
        let v2051_x_1 = s("ppDedent");
        let v2055_x_2 = f_l_lean_name_mkstr1(v2051_x_1.clone());
        let v2059_x_2 = ctor(1, [v2055_x_2.clone(), v2055_x_1.clone()], 0).finish();
        let v2059_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v2063_x_2 = ctor(2, [v2059_x_3.clone(), v2059_x_2.clone(), v2059_x_1.clone()], 0).finish();
        let v2063_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v2064_x_2 = ctor(2, [v2063_x_3.clone(), v2063_x_2.clone(), v2063_x_1.clone()], 0).finish();
        let v2064_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v2065_x_1 = ctor(2, [v2064_x_3.clone(), v2064_x_2.clone(), v2064_x_1.clone()], 0).finish();
        let v2075_x_1 = s("group");
        let v2065_x_2 = f_l_lean_name_mkstr1(v2075_x_1.clone());
        let v2066_x_1 = ctor(1, [v2065_x_2.clone(), v2065_x_1.clone()], 0).finish();
        let v2073_x_1 = s("many1");
        let v2066_x_2 = f_l_lean_name_mkstr1(v2073_x_1.clone());
        let x_1 = ctor(1, [v2066_x_2.clone(), v2066_x_1.clone()], 0).finish();
        let v2071_x_1 = s("withPosition");
        let x_2 = f_l_lean_name_mkstr1(v2071_x_1.clone());
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.attemptAllPar", module = "Init.Try")] pub c_l_lean_parser_tactic_attemptallpar "Lean.Parser.Tactic.attemptAllPar" = {
        let v2080_x_1 = c_l_lean_parser_tactic_attemptall_closed_26();
        let v2079_x_1 = 0u8;
        let v2079_x_2 = s("attempt_all_par ");
        let v2080_x_2 = ctor(6, [v2079_x_2.clone()], 1).u8(0, v2079_x_1).finish();
        let v2080_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v2081_x_1 = ctor(2, [v2080_x_3.clone(), v2080_x_2.clone(), v2080_x_1.clone()], 0).finish();
        let v2081_x_2 = nat(1022);
        let v2077_x_1 = s("attemptAllPar");
        let v2077_x_2 = c_l_lean_parser_tactic_trytrace_closed_2();
        let v2077_x_3 = c_l_lean_parser_tactic_trytrace_closed_1();
        let v2077_x_4 = c_l_lean_parser_tactic_trytrace_closed_0();
        let v2081_x_3 = f_l_lean_name_mkstr4(v2077_x_4.clone(), v2077_x_3.clone(), v2077_x_2.clone(), v2077_x_1.clone());
        ctor(3, [v2081_x_3.clone(), v2081_x_2.clone(), v2081_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.firstPar", module = "Init.Try")] pub c_l_lean_parser_tactic_firstpar "Lean.Parser.Tactic.firstPar" = {
        let v2847_x_1 = c_l_lean_parser_tactic_attemptall_closed_26();
        let v2846_x_1 = 0u8;
        let v2846_x_2 = s("first_par ");
        let v2847_x_2 = ctor(6, [v2846_x_2.clone()], 1).u8(0, v2846_x_1).finish();
        let v2847_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v2848_x_1 = ctor(2, [v2847_x_3.clone(), v2847_x_2.clone(), v2847_x_1.clone()], 0).finish();
        let v2848_x_2 = nat(1022);
        let v2844_x_1 = s("firstPar");
        let v2844_x_2 = c_l_lean_parser_tactic_trytrace_closed_2();
        let v2844_x_3 = c_l_lean_parser_tactic_trytrace_closed_1();
        let v2844_x_4 = c_l_lean_parser_tactic_trytrace_closed_0();
        let v2848_x_3 = f_l_lean_name_mkstr4(v2844_x_4.clone(), v2844_x_3.clone(), v2844_x_2.clone(), v2844_x_1.clone());
        ctor(3, [v2848_x_3.clone(), v2848_x_2.clone(), v2848_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tryResult", module = "Init.Try")] pub c_l_lean_parser_tactic_tryresult "Lean.Parser.Tactic.tryResult" = {
        let v4928_x_1 = nat(0);
        let v4927_x_1 = s("tactic");
        let v4928_x_2 = f_l_lean_name_mkstr1(v4927_x_1.clone());
        let v4929_x_1 = ctor(7, [v4928_x_2.clone(), v4928_x_1.clone()], 0).finish();
        let v4925_x_1 = s("many");
        let v4929_x_2 = f_l_lean_name_mkstr1(v4925_x_1.clone());
        let v4920_x_1 = ctor(1, [v4929_x_2.clone(), v4929_x_1.clone()], 0).finish();
        let v4923_x_1 = 0u8;
        let v4923_x_2 = s("try_suggestions ");
        let v4920_x_2 = ctor(6, [v4923_x_2.clone()], 1).u8(0, v4923_x_1).finish();
        let v4920_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v4921_x_1 = ctor(2, [v4920_x_3.clone(), v4920_x_2.clone(), v4920_x_1.clone()], 0).finish();
        let v4921_x_2 = nat(1022);
        let v4919_x_1 = s("tryResult");
        let v4919_x_2 = c_l_lean_parser_tactic_trytrace_closed_2();
        let v4919_x_3 = c_l_lean_parser_tactic_trytrace_closed_1();
        let v4919_x_4 = c_l_lean_parser_tactic_trytrace_closed_0();
        let v4921_x_3 = f_l_lean_name_mkstr4(v4919_x_4.clone(), v4919_x_3.clone(), v4919_x_2.clone(), v4919_x_1.clone());
        ctor(3, [v4921_x_3.clone(), v4921_x_2.clone(), v4921_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tryTrace", module = "Init.Try")] pub c_l_lean_parser_tactic_trytrace "Lean.Parser.Tactic.tryTrace" = {
        let v4930_x_1 = c_l_lean_parser_tactic_trytrace_closed_9();
        let v4930_x_2 = nat(1022);
        let v4932_x_1 = s("tryTrace");
        let v4932_x_2 = c_l_lean_parser_tactic_trytrace_closed_2();
        let v4932_x_3 = c_l_lean_parser_tactic_trytrace_closed_1();
        let v4932_x_4 = c_l_lean_parser_tactic_trytrace_closed_0();
        let v4930_x_3 = f_l_lean_name_mkstr4(v4932_x_4.clone(), v4932_x_3.clone(), v4932_x_2.clone(), v4932_x_1.clone());
        ctor(3, [v4930_x_3.clone(), v4930_x_2.clone(), v4930_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_trytrace_closed_0 "Lean.Parser.Tactic.tryTrace._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_trytrace_closed_1 "Lean.Parser.Tactic.tryTrace._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_trytrace_closed_2 "Lean.Parser.Tactic.tryTrace._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_trytrace_closed_6 "Lean.Parser.Tactic.tryTrace._closed_6" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_trytrace_closed_9 "Lean.Parser.Tactic.tryTrace._closed_9" = {
        let x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v4935_x_1 = 0u8;
        let v4935_x_2 = s("try?");
        let x_2 = ctor(6, [v4935_x_2.clone()], 1).u8(0, v4935_x_1).finish();
        let x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tryTraceWith", module = "Init.Try")] pub c_l_lean_parser_tactic_trytracewith "Lean.Parser.Tactic.tryTraceWith" = {
        let v4943_x_1 = c_l_lean_parser_tactic_trytracewith_closed_7();
        let v4939_x_1 = s(" => ");
        let v4940_x_1 = ctor(5, [v4939_x_1.clone()], 0).finish();
        let v4940_x_2 = c_l_lean_parser_tactic_trytrace_closed_9();
        let v4940_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v4943_x_2 = ctor(2, [v4940_x_3.clone(), v4940_x_2.clone(), v4940_x_1.clone()], 0).finish();
        let v4943_x_3 = c_l_lean_parser_tactic_trytrace_closed_6();
        let v4944_x_1 = ctor(2, [v4943_x_3.clone(), v4943_x_2.clone(), v4943_x_1.clone()], 0).finish();
        let v4944_x_2 = nat(1022);
        let v4937_x_1 = s("tryTraceWith");
        let v4937_x_2 = c_l_lean_parser_tactic_trytrace_closed_2();
        let v4937_x_3 = c_l_lean_parser_tactic_trytrace_closed_1();
        let v4937_x_4 = c_l_lean_parser_tactic_trytrace_closed_0();
        let v4944_x_3 = f_l_lean_name_mkstr4(v4937_x_4.clone(), v4937_x_3.clone(), v4937_x_2.clone(), v4937_x_1.clone());
        ctor(3, [v4944_x_3.clone(), v4944_x_2.clone(), v4944_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_trytracewith_closed_7 "Lean.Parser.Tactic.tryTraceWith._closed_7" = {
        let v4942_x_1 = s("tacticSeq");
        let x_1 = f_l_lean_name_mkstr1(v4942_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("tactic∎", module = "Init.Try")] pub c_l_tactic_u220e "«tactic∎»" = {
        let v8074_x_1 = 0u8;
        let v8074_x_2 = c_l_tactic_u220e_closed_2();
        let v8075_x_1 = ctor(6, [v8074_x_2.clone()], 1).u8(0, v8074_x_1).finish();
        let v8075_x_2 = nat(1024);
        let v8073_x_1 = s("tactic∎");
        let v8075_x_3 = f_l_lean_name_mkstr1(v8073_x_1.clone());
        ctor(3, [v8075_x_3.clone(), v8075_x_2.clone(), v8075_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_tactic_u220e_closed_2 "«tactic∎»._closed_2" = { s("∎") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("term∎", module = "Init.Try")] pub c_l_term_u220e "«term∎»" = {
        let v8122_x_1 = c_l_tactic_u220e_closed_2();
        let v8123_x_1 = ctor(5, [v8122_x_1.clone()], 0).finish();
        let v8123_x_2 = nat(1024);
        let v8121_x_1 = s("term∎");
        let v8123_x_3 = f_l_lean_name_mkstr1(v8121_x_1.clone());
        ctor(3, [v8123_x_3.clone(), v8123_x_2.clone(), v8123_x_1.clone()], 0).finish()
    } }
}
