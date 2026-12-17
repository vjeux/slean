//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::global! {
        pub static G_L_LEAN_BINDERIDENT: lean_obj::Obj = "l_Lean_binderIdent";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.bracketedExplicitBinders", module = "Init.NotationExtra")] pub c_l_lean_bracketedexplicitbinders "Lean.bracketedExplicitBinders" = {
        let v805_x_1 = s(")");
        let v806_x_1 = ctor(5, [v805_x_1.clone()], 0).finish();
        let v801_x_1 = c_l_lean_unbracketedexplicitbinders_closed_18();
        let v815_x_1 = s(": ");
        let v800_x_1 = ctor(5, [v815_x_1.clone()], 0).finish();
        let v812_x_1 = c_l_lean_unbracketedexplicitbinders_closed_9();
        let v812_x_2 = G_L_LEAN_BINDERIDENT.get().clone();
        let v812_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v813_x_1 = ctor(2, [v812_x_3.clone(), v812_x_2.clone(), v812_x_1.clone()], 0).finish();
        let v813_x_2 = c_l_lean_unbracketedexplicitbinders_closed_6();
        let v800_x_2 = ctor(1, [v813_x_2.clone(), v813_x_1.clone()], 0).finish();
        let v800_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v801_x_2 = ctor(2, [v800_x_3.clone(), v800_x_2.clone(), v800_x_1.clone()], 0).finish();
        let v801_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v802_x_1 = ctor(2, [v801_x_3.clone(), v801_x_2.clone(), v801_x_1.clone()], 0).finish();
        let v811_x_1 = s("withoutPosition");
        let v802_x_2 = f_l_lean_name_mkstr1(v811_x_1.clone());
        let v803_x_1 = ctor(1, [v802_x_2.clone(), v802_x_1.clone()], 0).finish();
        let v809_x_1 = s("(");
        let v803_x_2 = ctor(5, [v809_x_1.clone()], 0).finish();
        let v803_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v806_x_2 = ctor(2, [v803_x_3.clone(), v803_x_2.clone(), v803_x_1.clone()], 0).finish();
        let v806_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v807_x_1 = ctor(2, [v806_x_3.clone(), v806_x_2.clone(), v806_x_1.clone()], 0).finish();
        let v799_x_1 = c_l_lean_bracketedexplicitbinders_closed_0();
        let v799_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v807_x_2 = f_l_lean_name_mkstr2(v799_x_2.clone(), v799_x_1.clone());
        let v807_x_3 = c_l_lean_bracketedexplicitbinders_closed_0();
        ctor(9, [v807_x_3.clone(), v807_x_2.clone(), v807_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_bracketedexplicitbinders_closed_0 "Lean.bracketedExplicitBinders._closed_0" = { s("bracketedExplicitBinders") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.calc", module = "Init.NotationExtra")] pub c_l_lean_calc "Lean.calc" = {
        let v830_x_1 = c_l_lean_calcsteps();
        let v829_x_1 = c_l_lean_calc_closed_0();
        let v830_x_2 = ctor(5, [v829_x_1.clone()], 0).finish();
        let v830_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v831_x_1 = ctor(2, [v830_x_3.clone(), v830_x_2.clone(), v830_x_1.clone()], 0).finish();
        let v831_x_2 = nat(1022);
        let v828_x_1 = c_l_lean_calc_closed_0();
        let v828_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v831_x_3 = f_l_lean_name_mkstr2(v828_x_2.clone(), v828_x_1.clone());
        ctor(3, [v831_x_3.clone(), v831_x_2.clone(), v831_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_calc_closed_0 "Lean.calc._closed_0" = { s("calc") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.calcFirstStep", module = "Init.NotationExtra")] pub c_l_lean_calcfirststep "Lean.calcFirstStep" = {
        let v837_x_1 = c_l_lean_unbracketedexplicitbinders_closed_18();
        let v837_x_2 = c_l_lean_calcfirststep_closed_6();
        let v837_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v838_x_1 = ctor(2, [v837_x_3.clone(), v837_x_2.clone(), v837_x_1.clone()], 0).finish();
        let v838_x_2 = c_l_lean_unbracketedexplicitbinders_closed_13();
        let v839_x_1 = ctor(1, [v838_x_2.clone(), v838_x_1.clone()], 0).finish();
        let v839_x_2 = c_l_lean_calcfirststep_closed_4();
        let v839_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v833_x_1 = ctor(2, [v839_x_3.clone(), v839_x_2.clone(), v839_x_1.clone()], 0).finish();
        let v833_x_2 = c_l_lean_calcfirststep_closed_3();
        let v834_x_1 = ctor(1, [v833_x_2.clone(), v833_x_1.clone()], 0).finish();
        let v832_x_1 = c_l_lean_calcfirststep_closed_0();
        let v832_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v834_x_2 = f_l_lean_name_mkstr2(v832_x_2.clone(), v832_x_1.clone());
        let v834_x_3 = c_l_lean_calcfirststep_closed_0();
        ctor(9, [v834_x_3.clone(), v834_x_2.clone(), v834_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_calcfirststep_closed_0 "Lean.calcFirstStep._closed_0" = { s("calcFirstStep") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_calcfirststep_closed_3 "Lean.calcFirstStep._closed_3" = { let x_1 = s("ppIndent"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_calcfirststep_closed_4 "Lean.calcFirstStep._closed_4" = {
        let x_1 = c_l_lean_unbracketedexplicitbinders_closed_18();
        let x_2 = c_l_lean_unifconstraintelem_closed_4();
        let x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_calcfirststep_closed_6 "Lean.calcFirstStep._closed_6" = { let x_1 = s(" := "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.calcStep", module = "Init.NotationExtra")] pub c_l_lean_calcstep "Lean.calcStep" = {
        let v842_x_1 = c_l_lean_unbracketedexplicitbinders_closed_18();
        let v841_x_1 = c_l_lean_calcfirststep_closed_6();
        let v841_x_2 = c_l_lean_calcfirststep_closed_4();
        let v841_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v842_x_2 = ctor(2, [v841_x_3.clone(), v841_x_2.clone(), v841_x_1.clone()], 0).finish();
        let v842_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v843_x_1 = ctor(2, [v842_x_3.clone(), v842_x_2.clone(), v842_x_1.clone()], 0).finish();
        let v843_x_2 = c_l_lean_calcfirststep_closed_3();
        let v844_x_1 = ctor(1, [v843_x_2.clone(), v843_x_1.clone()], 0).finish();
        let v840_x_1 = c_l_lean_calcstep_closed_0();
        let v840_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v844_x_2 = f_l_lean_name_mkstr2(v840_x_2.clone(), v840_x_1.clone());
        let v844_x_3 = c_l_lean_calcstep_closed_0();
        ctor(9, [v844_x_3.clone(), v844_x_2.clone(), v844_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_calcstep_closed_0 "Lean.calcStep._closed_0" = { s("calcStep") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.calcSteps", module = "Init.NotationExtra")] pub c_l_lean_calcsteps "Lean.calcSteps" = {
        let v847_x_1 = c_l_lean_calcstep();
        let v857_x_1 = s("linebreak");
        let v858_x_1 = f_l_lean_name_mkstr1(v857_x_1.clone());
        let v846_x_1 = ctor(0, [v858_x_1.clone()], 0).finish();
        let v846_x_2 = c_l_lean_calcsteps_closed_4();
        let v846_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v847_x_2 = ctor(2, [v846_x_3.clone(), v846_x_2.clone(), v846_x_1.clone()], 0).finish();
        let v847_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v848_x_1 = ctor(2, [v847_x_3.clone(), v847_x_2.clone(), v847_x_1.clone()], 0).finish();
        let v848_x_2 = c_l_lean_command_unif_hint_where_x7c_x2d_u22a2_00_closed_20();
        let v849_x_1 = ctor(1, [v848_x_2.clone(), v848_x_1.clone()], 0).finish();
        let v849_x_2 = c_l_lean_command_unif_hint_where_x7c_x2d_u22a2_00_closed_31();
        let v850_x_1 = ctor(1, [v849_x_2.clone(), v849_x_1.clone()], 0).finish();
        let v854_x_1 = c_l_lean_calcfirststep();
        let v854_x_2 = c_l_lean_command_unif_hint_where_x7c_x2d_u22a2_00_closed_31();
        let v855_x_1 = ctor(1, [v854_x_2.clone(), v854_x_1.clone()], 0).finish();
        let v855_x_2 = c_l_lean_calcsteps_closed_4();
        let v855_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v850_x_2 = ctor(2, [v855_x_3.clone(), v855_x_2.clone(), v855_x_1.clone()], 0).finish();
        let v850_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v851_x_1 = ctor(2, [v850_x_3.clone(), v850_x_2.clone(), v850_x_1.clone()], 0).finish();
        let v845_x_1 = c_l_lean_calcsteps_closed_0();
        let v845_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v851_x_2 = f_l_lean_name_mkstr2(v845_x_2.clone(), v845_x_1.clone());
        let v851_x_3 = c_l_lean_calcsteps_closed_0();
        ctor(9, [v851_x_3.clone(), v851_x_2.clone(), v851_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_calcsteps_closed_0 "Lean.calcSteps._closed_0" = { s("calcSteps") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_calcsteps_closed_4 "Lean.calcSteps._closed_4" = { let v853_x_1 = s("ppLine"); let x_1 = f_l_lean_name_mkstr1(v853_x_1.clone()); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.calcTactic", module = "Init.NotationExtra")] pub c_l_lean_calctactic "Lean.calcTactic" = {
        let v862_x_1 = c_l_lean_calctactic_closed_3();
        let v862_x_2 = nat(1022);
        let v860_x_1 = s("calcTactic");
        let v860_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v862_x_3 = f_l_lean_name_mkstr2(v860_x_2.clone(), v860_x_1.clone());
        ctor(3, [v862_x_3.clone(), v862_x_2.clone(), v862_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_calctactic_closed_3 "Lean.calcTactic._closed_3" = {
        let x_1 = c_l_lean_calcsteps();
        let v861_x_1 = 0u8;
        let v861_x_2 = c_l_lean_calc_closed_0();
        let x_2 = ctor(6, [v861_x_2.clone()], 1).u8(0, v861_x_1).finish();
        let x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.cdot", module = "Init.NotationExtra")] pub c_l_lean_cdot "Lean.cdot" = {
        let v866_x_1 = s("tacticSeqIndentGt");
        let v867_x_1 = f_l_lean_name_mkstr1(v866_x_1.clone());
        let v868_x_1 = ctor(0, [v867_x_1.clone()], 0).finish();
        let v868_x_2 = c_l_lean_cdottk();
        let v868_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v869_x_1 = ctor(2, [v868_x_3.clone(), v868_x_2.clone(), v868_x_1.clone()], 0).finish();
        let v869_x_2 = nat(1022);
        let v864_x_1 = s("cdot");
        let v864_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v869_x_3 = f_l_lean_name_mkstr2(v864_x_2.clone(), v864_x_1.clone());
        ctor(3, [v869_x_3.clone(), v869_x_2.clone(), v869_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.cdotTk", module = "Init.NotationExtra")] pub c_l_lean_cdottk "Lean.cdotTk" = {
        let v873_x_1 = 0u8;
        let v873_x_2 = s(". ");
        let v873_x_3 = s("· ");
        let v874_x_1 = ctor(12, [v873_x_3.clone(), v873_x_2.clone()], 1).u8(0, v873_x_1).finish();
        let v870_x_1 = c_l_lean_cdottk_closed_0();
        let v870_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v874_x_2 = f_l_lean_name_mkstr2(v870_x_2.clone(), v870_x_1.clone());
        let v874_x_3 = c_l_lean_cdottk_closed_0();
        ctor(9, [v874_x_3.clone(), v874_x_2.clone(), v874_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_cdottk_closed_0 "Lean.cdotTk._closed_0" = { s("cdotTk") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_command_unif_hint_where_x7c_x2d_u22a2_00_closed_20 "Lean.«command__Unif_hint____Where_|_-⊢__»._closed_20" = {
        let x_1 = s("many");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_command_unif_hint_where_x7c_x2d_u22a2_00_closed_31 "Lean.«command__Unif_hint____Where_|_-⊢__»._closed_31" = {
        let x_1 = s("withPosition");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_command_unif_hint_where_x7c_x2d_u22a2_00_closed_38 "Lean.«command__Unif_hint____Where_|_-⊢__»._closed_38" = {
        let x_1 = s("group");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.convCalc_", module = "Init.NotationExtra")] pub c_l_lean_convcalc "Lean.convCalc_" = {
        let v887_x_1 = c_l_lean_calctactic_closed_3();
        let v887_x_2 = nat(1022);
        let v886_x_1 = s("convCalc_");
        let v886_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v887_x_3 = f_l_lean_name_mkstr2(v886_x_2.clone(), v886_x_1.clone());
        ctor(3, [v887_x_3.clone(), v887_x_2.clone(), v887_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.explicitBinders", module = "Init.NotationExtra")] pub c_l_lean_explicitbinders "Lean.explicitBinders" = {
        let v936_x_1 = c_l_lean_unbracketedexplicitbinders();
        let v934_x_1 = c_l_lean_bracketedexplicitbinders();
        let v934_x_2 = c_l_lean_unbracketedexplicitbinders_closed_9();
        let v934_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v935_x_1 = ctor(2, [v934_x_3.clone(), v934_x_2.clone(), v934_x_1.clone()], 0).finish();
        let v935_x_2 = c_l_lean_unbracketedexplicitbinders_closed_6();
        let v936_x_2 = ctor(1, [v935_x_2.clone(), v935_x_1.clone()], 0).finish();
        let v933_x_1 = s("orelse");
        let v936_x_3 = f_l_lean_name_mkstr1(v933_x_1.clone());
        let v937_x_1 = ctor(2, [v936_x_3.clone(), v936_x_2.clone(), v936_x_1.clone()], 0).finish();
        let v931_x_1 = c_l_lean_explicitbinders_closed_0();
        let v931_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v937_x_2 = f_l_lean_name_mkstr2(v931_x_2.clone(), v931_x_1.clone());
        let v937_x_3 = c_l_lean_explicitbinders_closed_0();
        ctor(9, [v937_x_3.clone(), v937_x_2.clone(), v937_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_explicitbinders_closed_0 "Lean.explicitBinders._closed_0" = { s("explicitBinders") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Command.classAbbrev", module = "Init.NotationExtra")] pub c_l_lean_parser_command_classabbrev "Lean.Parser.Command.classAbbrev" = {
        let v1749_x_1 = s(",");
        let v1750_x_1 = ctor(5, [v1749_x_1.clone()], 0).finish();
        let v1750_x_2 = c_l_lean_unbracketedexplicitbinders_closed_13();
        let v1751_x_1 = ctor(1, [v1750_x_2.clone(), v1750_x_1.clone()], 0).finish();
        let v1751_x_2 = c_l_lean_calcfirststep_closed_4();
        let v1751_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v1752_x_1 = ctor(2, [v1751_x_3.clone(), v1751_x_2.clone(), v1751_x_1.clone()], 0).finish();
        let v1752_x_2 = c_l_lean_command_unif_hint_where_x7c_x2d_u22a2_00_closed_38();
        let v1753_x_1 = ctor(1, [v1752_x_2.clone(), v1752_x_1.clone()], 0).finish();
        let v1753_x_2 = c_l_lean_command_unif_hint_where_x7c_x2d_u22a2_00_closed_20();
        let v1754_x_1 = ctor(1, [v1753_x_2.clone(), v1753_x_1.clone()], 0).finish();
        let v1754_x_2 = c_l_lean_command_unif_hint_where_x7c_x2d_u22a2_00_closed_31();
        let v1755_x_1 = ctor(1, [v1754_x_2.clone(), v1754_x_1.clone()], 0).finish();
        let v1746_x_1 = s(":=");
        let v1748_x_1 = ctor(5, [v1746_x_1.clone()], 0).finish();
        let v1743_x_1 = c_l_lean_unbracketedexplicitbinders_closed_18();
        let v1742_x_1 = s(":");
        let v1743_x_2 = ctor(5, [v1742_x_1.clone()], 0).finish();
        let v1743_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v1744_x_1 = ctor(2, [v1743_x_3.clone(), v1743_x_2.clone(), v1743_x_1.clone()], 0).finish();
        let v1744_x_2 = c_l_lean_unbracketedexplicitbinders_closed_13();
        let v1745_x_1 = ctor(1, [v1744_x_2.clone(), v1744_x_1.clone()], 0).finish();
        let v881_x_1 = s("bracketedBinder");
        let v882_x_1 = f_l_lean_name_mkstr1(v881_x_1.clone());
        let v1740_x_1 = ctor(0, [v882_x_1.clone()], 0).finish();
        let v1740_x_2 = c_l_lean_command_unif_hint_where_x7c_x2d_u22a2_00_closed_20();
        let v1741_x_1 = ctor(1, [v1740_x_2.clone(), v1740_x_1.clone()], 0).finish();
        let v1737_x_1 = s("declId");
        let v1738_x_1 = f_l_lean_name_mkstr1(v1737_x_1.clone());
        let v1739_x_1 = ctor(0, [v1738_x_1.clone()], 0).finish();
        let v1762_x_1 = s("abbrev ");
        let v1763_x_1 = ctor(5, [v1762_x_1.clone()], 0).finish();
        let v1759_x_1 = s("class ");
        let v1760_x_1 = ctor(5, [v1759_x_1.clone()], 0).finish();
        let v1747_x_1 = s("declModifiers");
        let v1757_x_1 = f_l_lean_name_mkstr1(v1747_x_1.clone());
        let v1760_x_2 = ctor(0, [v1757_x_1.clone()], 0).finish();
        let v1760_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v1763_x_2 = ctor(2, [v1760_x_3.clone(), v1760_x_2.clone(), v1760_x_1.clone()], 0).finish();
        let v1763_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v1739_x_2 = ctor(2, [v1763_x_3.clone(), v1763_x_2.clone(), v1763_x_1.clone()], 0).finish();
        let v1739_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v1741_x_2 = ctor(2, [v1739_x_3.clone(), v1739_x_2.clone(), v1739_x_1.clone()], 0).finish();
        let v1741_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v1745_x_2 = ctor(2, [v1741_x_3.clone(), v1741_x_2.clone(), v1741_x_1.clone()], 0).finish();
        let v1745_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v1748_x_2 = ctor(2, [v1745_x_3.clone(), v1745_x_2.clone(), v1745_x_1.clone()], 0).finish();
        let v1748_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v1755_x_2 = ctor(2, [v1748_x_3.clone(), v1748_x_2.clone(), v1748_x_1.clone()], 0).finish();
        let v1755_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v1756_x_1 = ctor(2, [v1755_x_3.clone(), v1755_x_2.clone(), v1755_x_1.clone()], 0).finish();
        let v1756_x_2 = nat(1022);
        let v1736_x_1 = s("classAbbrev");
        let v1736_x_2 = s("Command");
        let v1736_x_3 = s("Parser");
        let v1736_x_4 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v1756_x_3 = f_l_lean_name_mkstr4(v1736_x_4.clone(), v1736_x_3.clone(), v1736_x_2.clone(), v1736_x_1.clone());
        ctor(3, [v1756_x_3.clone(), v1756_x_2.clone(), v1756_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.solveTactic", module = "Init.NotationExtra")] pub c_l_lean_solvetactic "Lean.solveTactic" = {
        let v5200_x_1 = s("tacticSeq");
        let v5201_x_1 = f_l_lean_name_mkstr1(v5200_x_1.clone());
        let v5202_x_1 = ctor(0, [v5201_x_1.clone()], 0).finish();
        let v5215_x_1 = s("| ");
        let v5199_x_1 = ctor(5, [v5215_x_1.clone()], 0).finish();
        let v5213_x_1 = c_l_lean_unifconstraintelem_closed_4();
        let v5212_x_1 = c_l_lean_calcsteps_closed_4();
        let v5211_x_1 = s("ppDedent");
        let v5212_x_2 = f_l_lean_name_mkstr1(v5211_x_1.clone());
        let v5213_x_2 = ctor(1, [v5212_x_2.clone(), v5212_x_1.clone()], 0).finish();
        let v5213_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v5199_x_2 = ctor(2, [v5213_x_3.clone(), v5213_x_2.clone(), v5213_x_1.clone()], 0).finish();
        let v5199_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v5202_x_2 = ctor(2, [v5199_x_3.clone(), v5199_x_2.clone(), v5199_x_1.clone()], 0).finish();
        let v5202_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v5203_x_1 = ctor(2, [v5202_x_3.clone(), v5202_x_2.clone(), v5202_x_1.clone()], 0).finish();
        let v5203_x_2 = c_l_lean_command_unif_hint_where_x7c_x2d_u22a2_00_closed_38();
        let v5204_x_1 = ctor(1, [v5203_x_2.clone(), v5203_x_1.clone()], 0).finish();
        let v5204_x_2 = c_l_lean_unbracketedexplicitbinders_closed_6();
        let v5205_x_1 = ctor(1, [v5204_x_2.clone(), v5204_x_1.clone()], 0).finish();
        let v5205_x_2 = c_l_lean_command_unif_hint_where_x7c_x2d_u22a2_00_closed_31();
        let v5206_x_1 = ctor(1, [v5205_x_2.clone(), v5205_x_1.clone()], 0).finish();
        let v5209_x_1 = 0u8;
        let v5209_x_2 = s("solve");
        let v5206_x_2 = ctor(6, [v5209_x_2.clone()], 1).u8(0, v5209_x_1).finish();
        let v5206_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v5207_x_1 = ctor(2, [v5206_x_3.clone(), v5206_x_2.clone(), v5206_x_1.clone()], 0).finish();
        let v5207_x_2 = nat(1022);
        let v5198_x_1 = s("solveTactic");
        let v5198_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v5207_x_3 = f_l_lean_name_mkstr2(v5198_x_2.clone(), v5198_x_1.clone());
        ctor(3, [v5207_x_3.clone(), v5207_x_2.clone(), v5207_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.unbracketedExplicitBinders", module = "Init.NotationExtra")] pub c_l_lean_unbracketedexplicitbinders "Lean.unbracketedExplicitBinders" = {
        let v5238_x_1 = c_l_lean_unbracketedexplicitbinders_closed_18();
        let v5236_x_1 = s(" : ");
        let v5238_x_2 = ctor(5, [v5236_x_1.clone()], 0).finish();
        let v5238_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v5240_x_1 = ctor(2, [v5238_x_3.clone(), v5238_x_2.clone(), v5238_x_1.clone()], 0).finish();
        let v5240_x_2 = c_l_lean_unbracketedexplicitbinders_closed_13();
        let v5241_x_1 = ctor(1, [v5240_x_2.clone(), v5240_x_1.clone()], 0).finish();
        let v5232_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v5232_x_2 = c_l_lean_unbracketedexplicitbinders_closed_9();
        let v5232_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v5233_x_1 = ctor(2, [v5232_x_3.clone(), v5232_x_2.clone(), v5232_x_1.clone()], 0).finish();
        let v5233_x_2 = c_l_lean_unbracketedexplicitbinders_closed_6();
        let v5241_x_2 = ctor(1, [v5233_x_2.clone(), v5233_x_1.clone()], 0).finish();
        let v5241_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v5242_x_1 = ctor(2, [v5241_x_3.clone(), v5241_x_2.clone(), v5241_x_1.clone()], 0).finish();
        let v5239_x_1 = c_l_lean_unbracketedexplicitbinders_closed_0();
        let v5239_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v5242_x_2 = f_l_lean_name_mkstr2(v5239_x_2.clone(), v5239_x_1.clone());
        let v5242_x_3 = c_l_lean_unbracketedexplicitbinders_closed_0();
        ctor(9, [v5242_x_3.clone(), v5242_x_2.clone(), v5242_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unbracketedexplicitbinders_closed_0 "Lean.unbracketedExplicitBinders._closed_0" = { s("unbracketedExplicitBinders") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unbracketedexplicitbinders_closed_1 "Lean.unbracketedExplicitBinders._closed_1" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unbracketedexplicitbinders_closed_13 "Lean.unbracketedExplicitBinders._closed_13" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unbracketedexplicitbinders_closed_17 "Lean.unbracketedExplicitBinders._closed_17" = { let x_1 = s("term"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unbracketedexplicitbinders_closed_18 "Lean.unbracketedExplicitBinders._closed_18" = {
        let x_1 = nat(0);
        let x_2 = c_l_lean_unbracketedexplicitbinders_closed_17();
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unbracketedexplicitbinders_closed_4 "Lean.unbracketedExplicitBinders._closed_4" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unbracketedexplicitbinders_closed_6 "Lean.unbracketedExplicitBinders._closed_6" = { let x_1 = s("many1"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unbracketedexplicitbinders_closed_9 "Lean.unbracketedExplicitBinders._closed_9" = {
        let v5246_x_1 = s("ppSpace");
        let x_1 = f_l_lean_name_mkstr1(v5246_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.unifConstraint", module = "Init.NotationExtra")] pub c_l_lean_unifconstraint "Lean.unifConstraint" = {
        let v5252_x_1 = c_l_lean_unbracketedexplicitbinders_closed_18();
        let v5250_x_1 = 0u8;
        let v5250_x_2 = s(" =?= ");
        let v5250_x_3 = s(" ≟ ");
        let v5251_x_1 = ctor(12, [v5250_x_3.clone(), v5250_x_2.clone()], 1).u8(0, v5250_x_1).finish();
        let v5251_x_2 = c_l_lean_unbracketedexplicitbinders_closed_18();
        let v5251_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v5252_x_2 = ctor(2, [v5251_x_3.clone(), v5251_x_2.clone(), v5251_x_1.clone()], 0).finish();
        let v5252_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v5253_x_1 = ctor(2, [v5252_x_3.clone(), v5252_x_2.clone(), v5252_x_1.clone()], 0).finish();
        let v5247_x_1 = c_l_lean_unifconstraint_closed_0();
        let v5247_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v5253_x_2 = f_l_lean_name_mkstr2(v5247_x_2.clone(), v5247_x_1.clone());
        let v5253_x_3 = c_l_lean_unifconstraint_closed_0();
        ctor(9, [v5253_x_3.clone(), v5253_x_2.clone(), v5253_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unifconstraint_closed_0 "Lean.unifConstraint._closed_0" = { s("unifConstraint") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.unifConstraintElem", module = "Init.NotationExtra")] pub c_l_lean_unifconstraintelem "Lean.unifConstraintElem" = {
        let v5260_x_1 = c_l_lean_unifconstraintelem_closed_7();
        let v5260_x_2 = c_l_lean_unbracketedexplicitbinders_closed_13();
        let v5261_x_1 = ctor(1, [v5260_x_2.clone(), v5260_x_1.clone()], 0).finish();
        let v5258_x_1 = c_l_lean_unifconstraint();
        let v5258_x_2 = c_l_lean_unifconstraintelem_closed_4();
        let v5258_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v5261_x_2 = ctor(2, [v5258_x_3.clone(), v5258_x_2.clone(), v5258_x_1.clone()], 0).finish();
        let v5261_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v5255_x_1 = ctor(2, [v5261_x_3.clone(), v5261_x_2.clone(), v5261_x_1.clone()], 0).finish();
        let v5254_x_1 = c_l_lean_unifconstraintelem_closed_0();
        let v5254_x_2 = c_l_lean_unbracketedexplicitbinders_closed_1();
        let v5255_x_2 = f_l_lean_name_mkstr2(v5254_x_2.clone(), v5254_x_1.clone());
        let v5255_x_3 = c_l_lean_unifconstraintelem_closed_0();
        ctor(9, [v5255_x_3.clone(), v5255_x_2.clone(), v5255_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unifconstraintelem_closed_0 "Lean.unifConstraintElem._closed_0" = { s("unifConstraintElem") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unifconstraintelem_closed_4 "Lean.unifConstraintElem._closed_4" = {
        let v5257_x_1 = s("colGe");
        let x_1 = f_l_lean_name_mkstr1(v5257_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_unifconstraintelem_closed_7 "Lean.unifConstraintElem._closed_7" = { let x_1 = s(", "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("termΣ'_,_", module = "Init.NotationExtra")] pub c_l_term_u03a3_x27_x2c "«termΣ'_,_»" = {
        let v8097_x_1 = c_l_lean_unbracketedexplicitbinders_closed_18();
        let v8096_x_1 = c_l_lean_unifconstraintelem_closed_7();
        let v8095_x_1 = c_l_lean_explicitbinders();
        let v8094_x_1 = s("Σ'");
        let v8095_x_2 = ctor(5, [v8094_x_1.clone()], 0).finish();
        let v8095_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8096_x_2 = ctor(2, [v8095_x_3.clone(), v8095_x_2.clone(), v8095_x_1.clone()], 0).finish();
        let v8096_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8097_x_2 = ctor(2, [v8096_x_3.clone(), v8096_x_2.clone(), v8096_x_1.clone()], 0).finish();
        let v8097_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8098_x_1 = ctor(2, [v8097_x_3.clone(), v8097_x_2.clone(), v8097_x_1.clone()], 0).finish();
        let v8098_x_2 = nat(1022);
        let v8092_x_1 = s("termΣ'_,_");
        let v8098_x_3 = f_l_lean_name_mkstr1(v8092_x_1.clone());
        ctor(3, [v8098_x_3.clone(), v8098_x_2.clone(), v8098_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("termΣ_,_", module = "Init.NotationExtra")] pub c_l_term_u03a3_x2c "«termΣ_,_»" = {
        let v8105_x_1 = c_l_lean_unbracketedexplicitbinders_closed_18();
        let v8104_x_1 = c_l_lean_unifconstraintelem_closed_7();
        let v8103_x_1 = c_l_lean_explicitbinders();
        let v8102_x_1 = s("Σ");
        let v8103_x_2 = ctor(5, [v8102_x_1.clone()], 0).finish();
        let v8103_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8104_x_2 = ctor(2, [v8103_x_3.clone(), v8103_x_2.clone(), v8103_x_1.clone()], 0).finish();
        let v8104_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8105_x_2 = ctor(2, [v8104_x_3.clone(), v8104_x_2.clone(), v8104_x_1.clone()], 0).finish();
        let v8105_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8106_x_1 = ctor(2, [v8105_x_3.clone(), v8105_x_2.clone(), v8105_x_1.clone()], 0).finish();
        let v8106_x_2 = nat(1022);
        let v8100_x_1 = s("termΣ_,_");
        let v8106_x_3 = f_l_lean_name_mkstr1(v8100_x_1.clone());
        ctor(3, [v8106_x_3.clone(), v8106_x_2.clone(), v8106_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("term∃_,_", module = "Init.NotationExtra")] pub c_l_term_u2203_x2c "«term∃_,_»" = {
        let v8113_x_1 = c_l_lean_unbracketedexplicitbinders_closed_18();
        let v8112_x_1 = c_l_lean_unifconstraintelem_closed_7();
        let v8111_x_1 = c_l_lean_explicitbinders();
        let v8110_x_1 = s("∃");
        let v8111_x_2 = ctor(5, [v8110_x_1.clone()], 0).finish();
        let v8111_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8112_x_2 = ctor(2, [v8111_x_3.clone(), v8111_x_2.clone(), v8111_x_1.clone()], 0).finish();
        let v8112_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8113_x_2 = ctor(2, [v8112_x_3.clone(), v8112_x_2.clone(), v8112_x_1.clone()], 0).finish();
        let v8113_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8114_x_1 = ctor(2, [v8113_x_3.clone(), v8113_x_2.clone(), v8113_x_1.clone()], 0).finish();
        let v8114_x_2 = nat(1022);
        let v8108_x_1 = s("term∃_,_");
        let v8114_x_3 = f_l_lean_name_mkstr1(v8108_x_1.clone());
        ctor(3, [v8114_x_3.clone(), v8114_x_2.clone(), v8114_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("term_×__1", module = "Init.NotationExtra")] pub c_l_term_xd7_1 "«term_×__1»" = {
        let v8168_x_1 = c_l_term_xd7_1_closed_5();
        let v8166_x_1 = s(" × ");
        let v8167_x_1 = ctor(5, [v8166_x_1.clone()], 0).finish();
        let v8167_x_2 = c_l_lean_bracketedexplicitbinders();
        let v8167_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8168_x_2 = ctor(2, [v8167_x_3.clone(), v8167_x_2.clone(), v8167_x_1.clone()], 0).finish();
        let v8168_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8169_x_1 = ctor(2, [v8168_x_3.clone(), v8168_x_2.clone(), v8168_x_1.clone()], 0).finish();
        let v8169_x_2 = nat(35);
        let v8164_x_1 = s("term_×__1");
        let v8169_x_3 = f_l_lean_name_mkstr1(v8164_x_1.clone());
        ctor(3, [v8169_x_3.clone(), v8169_x_2.clone(), v8169_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_term_xd7_1_closed_5 "«term_×__1»._closed_5" = {
        let x_1 = nat(35);
        let x_2 = c_l_lean_unbracketedexplicitbinders_closed_17();
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("term_×'__1", module = "Init.NotationExtra")] pub c_l_term_xd7_x27_1 "«term_×'__1»" = {
        let v8175_x_1 = c_l_term_xd7_1_closed_5();
        let v8173_x_1 = s(" ×' ");
        let v8174_x_1 = ctor(5, [v8173_x_1.clone()], 0).finish();
        let v8174_x_2 = c_l_lean_bracketedexplicitbinders();
        let v8174_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8175_x_2 = ctor(2, [v8174_x_3.clone(), v8174_x_2.clone(), v8174_x_1.clone()], 0).finish();
        let v8175_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8176_x_1 = ctor(2, [v8175_x_3.clone(), v8175_x_2.clone(), v8175_x_1.clone()], 0).finish();
        let v8176_x_2 = nat(35);
        let v8171_x_1 = s("term_×'__1");
        let v8176_x_3 = f_l_lean_name_mkstr1(v8171_x_1.clone());
        ctor(3, [v8176_x_3.clone(), v8176_x_2.clone(), v8176_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("termExists_,_", module = "Init.NotationExtra")] pub c_l_termexists_x2c "«termExists_,_»" = {
        let v8209_x_1 = c_l_lean_unbracketedexplicitbinders_closed_18();
        let v8208_x_1 = c_l_lean_unifconstraintelem_closed_7();
        let v8207_x_1 = c_l_lean_explicitbinders();
        let v8206_x_1 = s("exists");
        let v8207_x_2 = ctor(5, [v8206_x_1.clone()], 0).finish();
        let v8207_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8208_x_2 = ctor(2, [v8207_x_3.clone(), v8207_x_2.clone(), v8207_x_1.clone()], 0).finish();
        let v8208_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8209_x_2 = ctor(2, [v8208_x_3.clone(), v8208_x_2.clone(), v8208_x_1.clone()], 0).finish();
        let v8209_x_3 = c_l_lean_unbracketedexplicitbinders_closed_4();
        let v8210_x_1 = ctor(2, [v8209_x_3.clone(), v8209_x_2.clone(), v8209_x_1.clone()], 0).finish();
        let v8210_x_2 = nat(1022);
        let v8204_x_1 = s("termExists_,_");
        let v8210_x_3 = f_l_lean_name_mkstr1(v8204_x_1.clone());
        ctor(3, [v8210_x_3.clone(), v8210_x_2.clone(), v8210_x_1.clone()], 0).finish()
    } }
}
