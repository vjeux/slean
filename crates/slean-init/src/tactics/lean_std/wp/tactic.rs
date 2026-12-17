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
        pub static G_L_LEAN_CDOTTK: lean_obj::Obj = "l_Lean_cdotTk";
        pub static G_L_LEAN_PARSER_TACTIC_CASEARG: lean_obj::Obj = "l_Lean_Parser_Tactic_caseArg";
        pub static G_L_LEAN_PARSER_TACTIC_OPTCONFIG: lean_obj::Obj = "l_Lean_Parser_Tactic_optConfig";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPERASE: lean_obj::Obj = "l_Lean_Parser_Tactic_simpErase";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPLEMMA: lean_obj::Obj = "l_Lean_Parser_Tactic_simpLemma";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPSTAR: lean_obj::Obj = "l_Lean_Parser_Tactic_simpStar";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.spec", module = "Std.WP.Tactic")] pub c_l_lean_parser_attr_spec "Lean.Parser.Attr.spec" = {
        let v1645_x_1 = nat(0);
        let v1644_x_1 = s("prio");
        let v1645_x_2 = f_l_lean_name_mkstr1(v1644_x_1.clone());
        let v1646_x_1 = ctor(7, [v1645_x_2.clone(), v1645_x_1.clone()], 0).finish();
        let v1646_x_2 = c_l_lean_parser_attr_spec_closed_12();
        let v1646_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v1647_x_1 = ctor(2, [v1646_x_3.clone(), v1646_x_2.clone(), v1646_x_1.clone()], 0).finish();
        let v1647_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v1648_x_1 = ctor(1, [v1647_x_2.clone(), v1647_x_1.clone()], 0).finish();
        let v1653_x_1 = 0u8;
        let v1653_x_2 = c_l_lean_parser_attr_spec_closed_3();
        let v1648_x_2 = ctor(6, [v1653_x_2.clone()], 1).u8(0, v1653_x_1).finish();
        let v1648_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v1649_x_1 = ctor(2, [v1648_x_3.clone(), v1648_x_2.clone(), v1648_x_1.clone()], 0).finish();
        let v1649_x_2 = nat(1022);
        let v1651_x_1 = c_l_lean_parser_attr_spec_closed_3();
        let v1651_x_2 = s("Attr");
        let v1651_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v1651_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v1649_x_3 = f_l_lean_name_mkstr4(v1651_x_4.clone(), v1651_x_3.clone(), v1651_x_2.clone(), v1651_x_1.clone());
        ctor(3, [v1649_x_3.clone(), v1649_x_2.clone(), v1649_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_spec_closed_0 "Lean.Parser.Attr.spec._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_spec_closed_1 "Lean.Parser.Attr.spec._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_spec_closed_12 "Lean.Parser.Attr.spec._closed_12" = {
        let v1642_x_1 = s("ppSpace");
        let x_1 = f_l_lean_name_mkstr1(v1642_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_spec_closed_3 "Lean.Parser.Attr.spec._closed_3" = { s("spec") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_spec_closed_6 "Lean.Parser.Attr.spec._closed_6" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_spec_closed_9 "Lean.Parser.Attr.spec._closed_9" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.vcgenDischarge", module = "Std.WP.Tactic")] pub c_l_lean_parser_category_vcgendischarge "Lean.Parser.Category.vcgenDischarge" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.frameAlt", module = "Std.WP.Tactic")] pub c_l_lean_parser_tactic_framealt "Lean.Parser.Tactic.frameAlt" = {
        let v2860_x_1 = c_l_lean_parser_tactic_invariantdotalt_closed_16();
        let v2859_x_1 = c_l_lean_parser_tactic_invariantcasealt_closed_7();
        let v2856_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v2856_x_2 = c_l_lean_parser_tactic_framealt_closed_9();
        let v2856_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v2857_x_1 = ctor(2, [v2856_x_3.clone(), v2856_x_2.clone(), v2856_x_1.clone()], 0).finish();
        let v2857_x_2 = c_l_lean_parser_tactic_invariantalts_closed_5();
        let v2858_x_1 = ctor(1, [v2857_x_2.clone(), v2857_x_1.clone()], 0).finish();
        let v2864_x_1 = c_l_lean_parser_tactic_framealt_closed_4();
        let v2864_x_2 = c_l_lean_parser_tactic_invariantcasealt_closed_4();
        let v2864_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v2858_x_2 = ctor(2, [v2864_x_3.clone(), v2864_x_2.clone(), v2864_x_1.clone()], 0).finish();
        let v2858_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v2859_x_2 = ctor(2, [v2858_x_3.clone(), v2858_x_2.clone(), v2858_x_1.clone()], 0).finish();
        let v2859_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v2860_x_2 = ctor(2, [v2859_x_3.clone(), v2859_x_2.clone(), v2859_x_1.clone()], 0).finish();
        let v2860_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v2861_x_1 = ctor(2, [v2860_x_3.clone(), v2860_x_2.clone(), v2860_x_1.clone()], 0).finish();
        let v2855_x_1 = c_l_lean_parser_tactic_framealt_closed_0();
        let v2855_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v2855_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v2855_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v2861_x_2 = f_l_lean_name_mkstr4(v2855_x_4.clone(), v2855_x_3.clone(), v2855_x_2.clone(), v2855_x_1.clone());
        let v2861_x_3 = c_l_lean_parser_tactic_framealt_closed_0();
        ctor(9, [v2861_x_3.clone(), v2861_x_2.clone(), v2861_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_framealt_closed_0 "Lean.Parser.Tactic.frameAlt._closed_0" = { s("frameAlt") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_framealt_closed_4 "Lean.Parser.Tactic.frameAlt._closed_4" = {
        let v2863_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v2863_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_framealt_closed_9 "Lean.Parser.Tactic.frameAlt._closed_9" = {
        let v2866_x_1 = s("colGt");
        let v2867_x_1 = f_l_lean_name_mkstr1(v2866_x_1.clone());
        let x_1 = ctor(0, [v2867_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_attr_spec_closed_12();
        let x_3 = c_l_lean_parser_attr_spec_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.Grind.vcgen", module = "Std.WP.Tactic")] pub c_l_lean_parser_tactic_grind_vcgen "Lean.Parser.Tactic.Grind.vcgen" = {
        let v3556_x_1 = c_l_lean_parser_tactic_vcgen_closed_51();
        let v3556_x_2 = nat(1022);
        let v3555_x_1 = c_l_lean_parser_tactic_vcgen_closed_0();
        let v3555_x_2 = s("Grind");
        let v3555_x_3 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v3555_x_4 = c_l_lean_parser_attr_spec_closed_1();
        let v3555_x_5 = c_l_lean_parser_attr_spec_closed_0();
        let v3556_x_3 = f_l_lean_name_mkstr5(v3555_x_5.clone(), v3555_x_4.clone(), v3555_x_3.clone(), v3555_x_2.clone(), v3555_x_1.clone());
        ctor(3, [v3556_x_3.clone(), v3556_x_2.clone(), v3556_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.invariantAlts", module = "Std.WP.Tactic")] pub c_l_lean_parser_tactic_invariantalts "Lean.Parser.Tactic.invariantAlts" = {
        let v3719_x_1 = c_l_lean_parser_tactic_invariantcasealt();
        let v3719_x_2 = c_l_lean_parser_tactic_invariantdotalt();
        let v3719_x_3 = c_l_lean_parser_tactic_invariantskw_closed_3();
        let v3720_x_1 = ctor(2, [v3719_x_3.clone(), v3719_x_2.clone(), v3719_x_1.clone()], 0).finish();
        let v3720_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_12();
        let v3720_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3721_x_1 = ctor(2, [v3720_x_3.clone(), v3720_x_2.clone(), v3720_x_1.clone()], 0).finish();
        let v3721_x_2 = c_l_lean_parser_tactic_invariantalts_closed_5();
        let v3722_x_1 = ctor(1, [v3721_x_2.clone(), v3721_x_1.clone()], 0).finish();
        let v3722_x_2 = c_l_lean_parser_tactic_invariantalts_closed_3();
        let v3715_x_1 = ctor(1, [v3722_x_2.clone(), v3722_x_1.clone()], 0).finish();
        let v3715_x_2 = c_l_lean_parser_tactic_invariantskw();
        let v3715_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3716_x_1 = ctor(2, [v3715_x_3.clone(), v3715_x_2.clone(), v3715_x_1.clone()], 0).finish();
        let v3714_x_1 = c_l_lean_parser_tactic_invariantalts_closed_0();
        let v3714_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v3714_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v3714_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v3716_x_2 = f_l_lean_name_mkstr4(v3714_x_4.clone(), v3714_x_3.clone(), v3714_x_2.clone(), v3714_x_1.clone());
        let v3716_x_3 = c_l_lean_parser_tactic_invariantalts_closed_0();
        ctor(9, [v3716_x_3.clone(), v3716_x_2.clone(), v3716_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantalts_closed_0 "Lean.Parser.Tactic.invariantAlts._closed_0" = { s("invariantAlts") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantalts_closed_3 "Lean.Parser.Tactic.invariantAlts._closed_3" = { let x_1 = s("withPosition"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantalts_closed_5 "Lean.Parser.Tactic.invariantAlts._closed_5" = { let x_1 = s("many"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.invariantCaseAlt", module = "Std.WP.Tactic")] pub c_l_lean_parser_tactic_invariantcasealt "Lean.Parser.Tactic.invariantCaseAlt" = {
        let v3730_x_1 = c_l_lean_parser_tactic_invariantdotalt_closed_16();
        let v3729_x_1 = c_l_lean_parser_tactic_invariantcasealt_closed_7();
        let v3727_x_1 = G_L_LEAN_PARSER_TACTIC_CASEARG.get().clone();
        let v3727_x_2 = c_l_lean_parser_tactic_invariantcasealt_closed_4();
        let v3727_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3729_x_2 = ctor(2, [v3727_x_3.clone(), v3727_x_2.clone(), v3727_x_1.clone()], 0).finish();
        let v3729_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3730_x_2 = ctor(2, [v3729_x_3.clone(), v3729_x_2.clone(), v3729_x_1.clone()], 0).finish();
        let v3730_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3724_x_1 = ctor(2, [v3730_x_3.clone(), v3730_x_2.clone(), v3730_x_1.clone()], 0).finish();
        let v3723_x_1 = c_l_lean_parser_tactic_invariantcasealt_closed_0();
        let v3723_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v3723_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v3723_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v3724_x_2 = f_l_lean_name_mkstr4(v3723_x_4.clone(), v3723_x_3.clone(), v3723_x_2.clone(), v3723_x_1.clone());
        let v3724_x_3 = c_l_lean_parser_tactic_invariantcasealt_closed_0();
        ctor(9, [v3724_x_3.clone(), v3724_x_2.clone(), v3724_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantcasealt_closed_0 "Lean.Parser.Tactic.invariantCaseAlt._closed_0" = { s("invariantCaseAlt") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantcasealt_closed_4 "Lean.Parser.Tactic.invariantCaseAlt._closed_4" = {
        let v3726_x_1 = s("| ");
        let x_1 = ctor(5, [v3726_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_8();
        let x_3 = c_l_lean_parser_attr_spec_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantcasealt_closed_7 "Lean.Parser.Tactic.invariantCaseAlt._closed_7" = { let x_1 = s(" => "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.invariantDotAlt", module = "Std.WP.Tactic")] pub c_l_lean_parser_tactic_invariantdotalt "Lean.Parser.Tactic.invariantDotAlt" = {
        let v3735_x_1 = c_l_lean_parser_tactic_invariantdotalt_closed_16();
        let v3743_x_1 = G_L_LEAN_CDOTTK.get().clone();
        let v3743_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_8();
        let v3743_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3735_x_2 = ctor(2, [v3743_x_3.clone(), v3743_x_2.clone(), v3743_x_1.clone()], 0).finish();
        let v3735_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v3736_x_1 = ctor(2, [v3735_x_3.clone(), v3735_x_2.clone(), v3735_x_1.clone()], 0).finish();
        let v3737_x_1 = c_l_lean_parser_tactic_invariantdotalt_closed_0();
        let v3737_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v3737_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v3737_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v3736_x_2 = f_l_lean_name_mkstr4(v3737_x_4.clone(), v3737_x_3.clone(), v3737_x_2.clone(), v3737_x_1.clone());
        let v3736_x_3 = c_l_lean_parser_tactic_invariantdotalt_closed_0();
        ctor(9, [v3736_x_3.clone(), v3736_x_2.clone(), v3736_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantdotalt_closed_0 "Lean.Parser.Tactic.invariantDotAlt._closed_0" = { s("invariantDotAlt") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantdotalt_closed_1 "Lean.Parser.Tactic.invariantDotAlt._closed_1" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantdotalt_closed_12 "Lean.Parser.Tactic.invariantDotAlt._closed_12" = {
        let v3732_x_1 = s("colGe");
        let x_1 = f_l_lean_name_mkstr1(v3732_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantdotalt_closed_15 "Lean.Parser.Tactic.invariantDotAlt._closed_15" = {
        let x_1 = nat(0);
        let v3734_x_1 = s("term");
        let x_2 = f_l_lean_name_mkstr1(v3734_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantdotalt_closed_16 "Lean.Parser.Tactic.invariantDotAlt._closed_16" = {
        let x_1 = c_l_lean_parser_tactic_invariantdotalt_closed_15();
        let x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_12();
        let x_3 = c_l_lean_parser_attr_spec_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantdotalt_closed_8 "Lean.Parser.Tactic.invariantDotAlt._closed_8" = {
        let v3741_x_1 = s("ppLine");
        let v3742_x_1 = f_l_lean_name_mkstr1(v3741_x_1.clone());
        let x_1 = ctor(0, [v3742_x_1.clone()], 0).finish();
        let v3739_x_1 = s("ppDedent");
        let x_2 = f_l_lean_name_mkstr1(v3739_x_1.clone());
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.invariantsKW", module = "Std.WP.Tactic")] pub c_l_lean_parser_tactic_invariantskw "Lean.Parser.Tactic.invariantsKW" = {
        let v3746_x_1 = 0u8;
        let v3746_x_2 = c_l_lean_parser_tactic_invariantskw_closed_9();
        let v3747_x_1 = ctor(6, [v3746_x_2.clone()], 1).u8(0, v3746_x_1).finish();
        let v3745_x_1 = c_l_lean_parser_tactic_invariantskw_closed_9();
        let v3745_x_2 = c_l_lean_parser_tactic_invariantskw_closed_5();
        let v3747_x_2 = f_l_lean_name_mkstr2(v3745_x_2.clone(), v3745_x_1.clone());
        let v3747_x_3 = c_l_lean_parser_tactic_invariantskw_closed_9();
        let v3748_x_1 = ctor(9, [v3747_x_3.clone(), v3747_x_2.clone(), v3747_x_1.clone()], 0).finish();
        let v3752_x_1 = 0u8;
        let v3752_x_2 = c_l_lean_parser_tactic_invariantskw_closed_4();
        let v3753_x_1 = ctor(6, [v3752_x_2.clone()], 1).u8(0, v3752_x_1).finish();
        let v3751_x_1 = c_l_lean_parser_tactic_invariantskw_closed_4();
        let v3751_x_2 = c_l_lean_parser_tactic_invariantskw_closed_5();
        let v3753_x_2 = f_l_lean_name_mkstr2(v3751_x_2.clone(), v3751_x_1.clone());
        let v3753_x_3 = c_l_lean_parser_tactic_invariantskw_closed_4();
        let v3748_x_2 = ctor(9, [v3753_x_3.clone(), v3753_x_2.clone(), v3753_x_1.clone()], 0).finish();
        let v3748_x_3 = c_l_lean_parser_tactic_invariantskw_closed_3();
        let v3749_x_1 = ctor(2, [v3748_x_3.clone(), v3748_x_2.clone(), v3748_x_1.clone()], 0).finish();
        let v3744_x_1 = c_l_lean_parser_tactic_invariantskw_closed_0();
        let v3744_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v3744_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v3744_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v3749_x_2 = f_l_lean_name_mkstr4(v3744_x_4.clone(), v3744_x_3.clone(), v3744_x_2.clone(), v3744_x_1.clone());
        let v3749_x_3 = c_l_lean_parser_tactic_invariantskw_closed_0();
        ctor(9, [v3749_x_3.clone(), v3749_x_2.clone(), v3749_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantskw_closed_0 "Lean.Parser.Tactic.invariantsKW._closed_0" = { s("invariantsKW") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantskw_closed_3 "Lean.Parser.Tactic.invariantsKW._closed_3" = { let x_1 = s("orelse"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantskw_closed_4 "Lean.Parser.Tactic.invariantsKW._closed_4" = { s("invariants ") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantskw_closed_5 "Lean.Parser.Tactic.invariantsKW._closed_5" = { s("token") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_invariantskw_closed_9 "Lean.Parser.Tactic.invariantsKW._closed_9" = { s("invariants? ") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.vcgen", module = "Std.WP.Tactic")] pub c_l_lean_parser_tactic_vcgen "Lean.Parser.Tactic.vcgen" = {
        let v5047_x_1 = c_l_lean_parser_tactic_vcgendischarge_quot_closed_8();
        let v5046_x_1 = 0u8;
        let v5046_x_2 = s(" with ");
        let v5047_x_2 = ctor(6, [v5046_x_2.clone()], 1).u8(0, v5046_x_1).finish();
        let v5047_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5048_x_1 = ctor(2, [v5047_x_3.clone(), v5047_x_2.clone(), v5047_x_1.clone()], 0).finish();
        let v5048_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5049_x_1 = ctor(1, [v5048_x_2.clone(), v5048_x_1.clone()], 0).finish();
        let v5049_x_2 = c_l_lean_parser_tactic_vcgen_closed_51();
        let v5049_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5050_x_1 = ctor(2, [v5049_x_3.clone(), v5049_x_2.clone(), v5049_x_1.clone()], 0).finish();
        let v5050_x_2 = nat(1022);
        let v5002_x_1 = c_l_lean_parser_tactic_vcgen_closed_0();
        let v5002_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v5002_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v5002_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v5050_x_3 = f_l_lean_name_mkstr4(v5002_x_4.clone(), v5002_x_3.clone(), v5002_x_2.clone(), v5002_x_1.clone());
        ctor(3, [v5050_x_3.clone(), v5050_x_2.clone(), v5050_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgen_closed_0 "Lean.Parser.Tactic.vcgen._closed_0" = { s("vcgen") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgen_closed_10 "Lean.Parser.Tactic.vcgen._closed_10" = { s(",") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgen_closed_12 "Lean.Parser.Tactic.vcgen._closed_12" = { let x_1 = s(", "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgen_closed_5 "Lean.Parser.Tactic.vcgen._closed_5" = { let x_1 = s(" ["); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgen_closed_51 "Lean.Parser.Tactic.vcgen._closed_51" = {
        let v5040_x_1 = s("]");
        let v5041_x_1 = ctor(5, [v5040_x_1.clone()], 0).finish();
        let v5037_x_1 = 0u8;
        let v5037_x_2 = c_l_lean_parser_tactic_vcgen_closed_12();
        let v5037_x_3 = c_l_lean_parser_tactic_vcgen_closed_10();
        let v5037_x_4 = c_l_lean_parser_tactic_framealt_closed_4();
        let v5038_x_1 = ctor(10, [v5037_x_4.clone(), v5037_x_3.clone(), v5037_x_2.clone()], 1).u8(0, v5037_x_1).finish();
        let v5038_x_2 = c_l_lean_parser_tactic_vcgen_closed_5();
        let v5038_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5041_x_2 = ctor(2, [v5038_x_3.clone(), v5038_x_2.clone(), v5038_x_1.clone()], 0).finish();
        let v5041_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5042_x_1 = ctor(2, [v5041_x_3.clone(), v5041_x_2.clone(), v5041_x_1.clone()], 0).finish();
        let v5042_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5043_x_1 = ctor(1, [v5042_x_2.clone(), v5042_x_1.clone()], 0).finish();
        let v5034_x_1 = c_l_lean_parser_tactic_framealt_closed_4();
        let v5034_x_2 = c_l_lean_parser_tactic_framealt_closed_9();
        let v5034_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5035_x_1 = ctor(2, [v5034_x_3.clone(), v5034_x_2.clone(), v5034_x_1.clone()], 0).finish();
        let v5035_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5036_x_1 = ctor(1, [v5035_x_2.clone(), v5035_x_1.clone()], 0).finish();
        let v5032_x_1 = 0u8;
        let v5032_x_2 = s(" simplifying_assumptions");
        let v5036_x_2 = ctor(6, [v5032_x_2.clone()], 1).u8(0, v5032_x_1).finish();
        let v5036_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5043_x_2 = ctor(2, [v5036_x_3.clone(), v5036_x_2.clone(), v5036_x_1.clone()], 0).finish();
        let v5043_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5044_x_1 = ctor(2, [v5043_x_3.clone(), v5043_x_2.clone(), v5043_x_1.clone()], 0).finish();
        let v5044_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let x_1 = ctor(1, [v5044_x_2.clone(), v5044_x_1.clone()], 0).finish();
        let v5029_x_1 = c_l_lean_parser_tactic_invariantalts();
        let v5029_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5030_x_1 = ctor(1, [v5029_x_2.clone(), v5029_x_1.clone()], 0).finish();
        let v5023_x_1 = c_l_lean_parser_tactic_framealt();
        let v5023_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_12();
        let v5023_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5024_x_1 = ctor(2, [v5023_x_3.clone(), v5023_x_2.clone(), v5023_x_1.clone()], 0).finish();
        let v5021_x_1 = s("many1");
        let v5024_x_2 = f_l_lean_name_mkstr1(v5021_x_1.clone());
        let v5025_x_1 = ctor(1, [v5024_x_2.clone(), v5024_x_1.clone()], 0).finish();
        let v5025_x_2 = c_l_lean_parser_tactic_invariantalts_closed_3();
        let v5026_x_1 = ctor(1, [v5025_x_2.clone(), v5025_x_1.clone()], 0).finish();
        let v5019_x_1 = 0u8;
        let v5019_x_2 = s(" frames ");
        let v5026_x_2 = ctor(6, [v5019_x_2.clone()], 1).u8(0, v5019_x_1).finish();
        let v5026_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5027_x_1 = ctor(2, [v5026_x_3.clone(), v5026_x_2.clone(), v5026_x_1.clone()], 0).finish();
        let v5027_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5028_x_1 = ctor(1, [v5027_x_2.clone(), v5027_x_1.clone()], 0).finish();
        let v5015_x_1 = c_l_lean_parser_tactic_invariantdotalt_closed_15();
        let v5014_x_1 = 0u8;
        let v5014_x_2 = s(" until ");
        let v5015_x_2 = ctor(6, [v5014_x_2.clone()], 1).u8(0, v5014_x_1).finish();
        let v5015_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5016_x_1 = ctor(2, [v5015_x_3.clone(), v5015_x_2.clone(), v5015_x_1.clone()], 0).finish();
        let v5016_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5017_x_1 = ctor(1, [v5016_x_2.clone(), v5016_x_1.clone()], 0).finish();
        let v5008_x_1 = s("] ");
        let v5009_x_1 = ctor(5, [v5008_x_1.clone()], 0).finish();
        let v5004_x_1 = 1u8;
        let v5004_x_2 = c_l_lean_parser_tactic_vcgen_closed_12();
        let v5004_x_3 = c_l_lean_parser_tactic_vcgen_closed_10();
        let v5053_x_1 = G_L_LEAN_PARSER_TACTIC_SIMPLEMMA.get().clone();
        let v5053_x_2 = G_L_LEAN_PARSER_TACTIC_SIMPERASE.get().clone();
        let v5053_x_3 = c_l_lean_parser_tactic_invariantskw_closed_3();
        let v5054_x_1 = ctor(2, [v5053_x_3.clone(), v5053_x_2.clone(), v5053_x_1.clone()], 0).finish();
        let v5054_x_2 = G_L_LEAN_PARSER_TACTIC_SIMPSTAR.get().clone();
        let v5054_x_3 = c_l_lean_parser_tactic_invariantskw_closed_3();
        let v5004_x_4 = ctor(2, [v5054_x_3.clone(), v5054_x_2.clone(), v5054_x_1.clone()], 0).finish();
        let v5005_x_1 = ctor(10, [v5004_x_4.clone(), v5004_x_3.clone(), v5004_x_2.clone()], 1).u8(0, v5004_x_1).finish();
        let v5052_x_1 = s("withoutPosition");
        let v5005_x_2 = f_l_lean_name_mkstr1(v5052_x_1.clone());
        let v5006_x_1 = ctor(1, [v5005_x_2.clone(), v5005_x_1.clone()], 0).finish();
        let v5006_x_2 = c_l_lean_parser_tactic_vcgen_closed_5();
        let v5006_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5009_x_2 = ctor(2, [v5006_x_3.clone(), v5006_x_2.clone(), v5006_x_1.clone()], 0).finish();
        let v5009_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5010_x_1 = ctor(2, [v5009_x_3.clone(), v5009_x_2.clone(), v5009_x_1.clone()], 0).finish();
        let v5010_x_2 = c_l_lean_parser_attr_spec_closed_9();
        let v5012_x_1 = ctor(1, [v5010_x_2.clone(), v5010_x_1.clone()], 0).finish();
        let v5022_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v5011_x_1 = 0u8;
        let v5011_x_2 = c_l_lean_parser_tactic_vcgen_closed_0();
        let v5022_x_2 = ctor(6, [v5011_x_2.clone()], 1).u8(0, v5011_x_1).finish();
        let v5022_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5012_x_2 = ctor(2, [v5022_x_3.clone(), v5022_x_2.clone(), v5022_x_1.clone()], 0).finish();
        let v5012_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5017_x_2 = ctor(2, [v5012_x_3.clone(), v5012_x_2.clone(), v5012_x_1.clone()], 0).finish();
        let v5017_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5028_x_2 = ctor(2, [v5017_x_3.clone(), v5017_x_2.clone(), v5017_x_1.clone()], 0).finish();
        let v5028_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5030_x_2 = ctor(2, [v5028_x_3.clone(), v5028_x_2.clone(), v5028_x_1.clone()], 0).finish();
        let v5030_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let x_2 = ctor(2, [v5030_x_3.clone(), v5030_x_2.clone(), v5030_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_parser_attr_spec_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.vcgenDischarge.quot", module = "Std.WP.Tactic")] pub c_l_lean_parser_tactic_vcgendischarge_quot "Lean.Parser.Tactic.vcgenDischarge.quot" = {
        let v5056_x_1 = s(")");
        let v5057_x_1 = ctor(5, [v5056_x_1.clone()], 0).finish();
        let v5057_x_2 = c_l_lean_parser_tactic_vcgendischarge_quot_closed_8();
        let v5057_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5058_x_1 = ctor(2, [v5057_x_3.clone(), v5057_x_2.clone(), v5057_x_1.clone()], 0).finish();
        let v5064_x_1 = s("`(vcgenDischarge| ");
        let v5058_x_2 = ctor(5, [v5064_x_1.clone()], 0).finish();
        let v5058_x_3 = c_l_lean_parser_attr_spec_closed_6();
        let v5059_x_1 = ctor(2, [v5058_x_3.clone(), v5058_x_2.clone(), v5058_x_1.clone()], 0).finish();
        let v5059_x_2 = nat(1024);
        let v5062_x_1 = c_l_lean_parser_tactic_vcgendischarge_quot_closed_1();
        let v5062_x_2 = c_l_lean_parser_tactic_vcgendischarge_quot_closed_3();
        let v5059_x_3 = f_l_lean_name_mkstr2(v5062_x_2.clone(), v5062_x_1.clone());
        let v5060_x_1 = ctor(3, [v5059_x_3.clone(), v5059_x_2.clone(), v5059_x_1.clone()], 0).finish();
        let v5060_x_2 = nat(1024);
        let v5061_x_1 = c_l_lean_parser_tactic_vcgendischarge_quot_closed_1();
        let v5061_x_2 = s("Term");
        let v5061_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v5061_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v5060_x_3 = f_l_lean_name_mkstr4(v5061_x_4.clone(), v5061_x_3.clone(), v5061_x_2.clone(), v5061_x_1.clone());
        ctor(3, [v5060_x_3.clone(), v5060_x_2.clone(), v5060_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgendischarge_quot_closed_1 "Lean.Parser.Tactic.vcgenDischarge.quot._closed_1" = { s("quot") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgendischarge_quot_closed_3 "Lean.Parser.Tactic.vcgenDischarge.quot._closed_3" = { s("vcgenDischarge") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_vcgendischarge_quot_closed_8 "Lean.Parser.Tactic.vcgenDischarge.quot._closed_8" = {
        let x_1 = nat(0);
        let v5065_x_1 = c_l_lean_parser_tactic_vcgendischarge_quot_closed_3();
        let x_2 = f_l_lean_name_mkstr1(v5065_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.vcgenDischargeGrind", module = "Std.WP.Tactic")] pub c_l_lean_parser_tactic_vcgendischargegrind "Lean.Parser.Tactic.vcgenDischargeGrind" = {
        let v5071_x_1 = nat(0);
        let v5070_x_1 = s("grind");
        let v5071_x_2 = f_l_lean_name_mkstr1(v5070_x_1.clone());
        let v5072_x_1 = ctor(7, [v5071_x_2.clone(), v5071_x_1.clone()], 0).finish();
        let v5072_x_2 = nat(1022);
        let v5068_x_1 = s("vcgenDischargeGrind");
        let v5068_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v5068_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v5068_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v5072_x_3 = f_l_lean_name_mkstr4(v5068_x_4.clone(), v5068_x_3.clone(), v5068_x_2.clone(), v5068_x_1.clone());
        ctor(3, [v5072_x_3.clone(), v5072_x_2.clone(), v5072_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.vcgenDischargeTactic", module = "Std.WP.Tactic")] pub c_l_lean_parser_tactic_vcgendischargetactic "Lean.Parser.Tactic.vcgenDischargeTactic" = {
        let v5077_x_1 = nat(0);
        let v5076_x_1 = s("tactic");
        let v5077_x_2 = f_l_lean_name_mkstr1(v5076_x_1.clone());
        let v5078_x_1 = ctor(7, [v5077_x_2.clone(), v5077_x_1.clone()], 0).finish();
        let v5078_x_2 = nat(1022);
        let v5074_x_1 = s("vcgenDischargeTactic");
        let v5074_x_2 = c_l_lean_parser_tactic_invariantdotalt_closed_1();
        let v5074_x_3 = c_l_lean_parser_attr_spec_closed_1();
        let v5074_x_4 = c_l_lean_parser_attr_spec_closed_0();
        let v5078_x_3 = f_l_lean_name_mkstr4(v5074_x_4.clone(), v5074_x_3.clone(), v5074_x_2.clone(), v5074_x_1.clone());
        ctor(3, [v5078_x_3.clone(), v5078_x_2.clone(), v5078_x_1.clone()], 0).finish()
    } }
}
