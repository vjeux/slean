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
        pub static G_L_LEAN_PARSER_TACTIC_CASEARG: lean_obj::Obj = "l_Lean_Parser_Tactic_caseArg";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.cbv_eval", module = "Init.Tactics")] pub c_l_lean_parser_attr_cbv_eval "Lean.Parser.Attr.cbv_eval" = {
        let v1368_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let v1368_x_2 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let v1368_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1369_x_1 = ctor(2, [v1368_x_3.clone(), v1368_x_2.clone(), v1368_x_1.clone()], 0).finish();
        let v1369_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v1370_x_1 = ctor(1, [v1369_x_2.clone(), v1369_x_1.clone()], 0).finish();
        let v1367_x_1 = c_l_lean_parser_attr_simp_closed_6();
        let v1366_x_1 = 0u8;
        let v1366_x_2 = c_l_lean_parser_attr_cbv_eval_closed_0();
        let v1367_x_2 = ctor(6, [v1366_x_2.clone()], 1).u8(0, v1366_x_1).finish();
        let v1367_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1370_x_2 = ctor(2, [v1367_x_3.clone(), v1367_x_2.clone(), v1367_x_1.clone()], 0).finish();
        let v1370_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1371_x_1 = ctor(2, [v1370_x_3.clone(), v1370_x_2.clone(), v1370_x_1.clone()], 0).finish();
        let v1371_x_2 = nat(1022);
        let v1365_x_1 = c_l_lean_parser_attr_cbv_eval_closed_0();
        let v1365_x_2 = c_l_lean_parser_attr_simp_closed_0();
        let v1365_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v1365_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v1371_x_3 = f_l_lean_name_mkstr4(v1365_x_4.clone(), v1365_x_3.clone(), v1365_x_2.clone(), v1365_x_1.clone());
        ctor(3, [v1371_x_3.clone(), v1371_x_2.clone(), v1371_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_cbv_eval_closed_0 "Lean.Parser.Attr.cbv_eval._closed_0" = { s("cbv_eval") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.method_specs_simp", module = "Init.Tactics")] pub c_l_lean_parser_attr_method_specs_simp "Lean.Parser.Attr.method_specs_simp" = {
        let v1584_x_1 = c_l_lean_parser_attr_simp_closed_12();
        let v1583_x_1 = c_l_lean_parser_attr_simp_closed_6();
        let v1582_x_1 = c_l_lean_parser_tactic_simplemma_closed_3();
        let v1581_x_1 = 0u8;
        let v1581_x_2 = c_l_lean_parser_attr_method_specs_simp_closed_0();
        let v1582_x_2 = ctor(6, [v1581_x_2.clone()], 1).u8(0, v1581_x_1).finish();
        let v1582_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1583_x_2 = ctor(2, [v1582_x_3.clone(), v1582_x_2.clone(), v1582_x_1.clone()], 0).finish();
        let v1583_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1584_x_2 = ctor(2, [v1583_x_3.clone(), v1583_x_2.clone(), v1583_x_1.clone()], 0).finish();
        let v1584_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1585_x_1 = ctor(2, [v1584_x_3.clone(), v1584_x_2.clone(), v1584_x_1.clone()], 0).finish();
        let v1585_x_2 = nat(1022);
        let v1580_x_1 = c_l_lean_parser_attr_method_specs_simp_closed_0();
        let v1580_x_2 = c_l_lean_parser_attr_simp_closed_0();
        let v1580_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v1580_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v1585_x_3 = f_l_lean_name_mkstr4(v1580_x_4.clone(), v1580_x_3.clone(), v1580_x_2.clone(), v1580_x_1.clone());
        ctor(3, [v1585_x_3.clone(), v1585_x_2.clone(), v1585_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_method_specs_simp_closed_0 "Lean.Parser.Attr.method_specs_simp._closed_0" = { s("method_specs_simp") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.norm_cast", module = "Init.Tactics")] pub c_l_lean_parser_attr_norm_cast "Lean.Parser.Attr.norm_cast" = {
        let v1590_x_1 = c_l_lean_parser_tactic_rotateleft_closed_10();
        let v1587_x_1 = c_l_lean_parser_attr_normcastlabel();
        let v1587_x_2 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let v1587_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1588_x_1 = ctor(2, [v1587_x_3.clone(), v1587_x_2.clone(), v1587_x_1.clone()], 0).finish();
        let v1588_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v1589_x_1 = ctor(1, [v1588_x_2.clone(), v1588_x_1.clone()], 0).finish();
        let v4799_x_1 = 0u8;
        let v4799_x_2 = c_l_lean_parser_tactic_tacticnorm_cast_00_closed_2();
        let v1589_x_2 = ctor(6, [v4799_x_2.clone()], 1).u8(0, v4799_x_1).finish();
        let v1589_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1590_x_2 = ctor(2, [v1589_x_3.clone(), v1589_x_2.clone(), v1589_x_1.clone()], 0).finish();
        let v1590_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1591_x_1 = ctor(2, [v1590_x_3.clone(), v1590_x_2.clone(), v1590_x_1.clone()], 0).finish();
        let v1591_x_2 = nat(1022);
        let v1586_x_1 = c_l_lean_parser_tactic_tacticnorm_cast_00_closed_2();
        let v1586_x_2 = c_l_lean_parser_attr_simp_closed_0();
        let v1586_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v1586_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v1591_x_3 = f_l_lean_name_mkstr4(v1586_x_4.clone(), v1586_x_3.clone(), v1586_x_2.clone(), v1586_x_1.clone());
        ctor(3, [v1591_x_3.clone(), v1591_x_2.clone(), v1591_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.normCastLabel", module = "Init.Tactics")] pub c_l_lean_parser_attr_normcastlabel "Lean.Parser.Attr.normCastLabel" = {
        let v1594_x_1 = 0u8;
        let v1594_x_2 = c_l_lean_parser_attr_normcastlabel_closed_9();
        let v1595_x_1 = ctor(6, [v1594_x_2.clone()], 1).u8(0, v1594_x_1).finish();
        let v1593_x_1 = c_l_lean_parser_attr_normcastlabel_closed_9();
        let v1593_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_11();
        let v1595_x_2 = f_l_lean_name_mkstr2(v1593_x_2.clone(), v1593_x_1.clone());
        let v1595_x_3 = c_l_lean_parser_attr_normcastlabel_closed_9();
        let v1596_x_1 = ctor(9, [v1595_x_3.clone(), v1595_x_2.clone(), v1595_x_1.clone()], 0).finish();
        let v1603_x_1 = 0u8;
        let v1603_x_2 = c_l_lean_parser_attr_normcastlabel_closed_5();
        let v1604_x_1 = ctor(6, [v1603_x_2.clone()], 1).u8(0, v1603_x_1).finish();
        let v1602_x_1 = c_l_lean_parser_attr_normcastlabel_closed_5();
        let v1602_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_11();
        let v1604_x_2 = f_l_lean_name_mkstr2(v1602_x_2.clone(), v1602_x_1.clone());
        let v1604_x_3 = c_l_lean_parser_attr_normcastlabel_closed_5();
        let v1596_x_2 = ctor(9, [v1604_x_3.clone(), v1604_x_2.clone(), v1604_x_1.clone()], 0).finish();
        let v1596_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v1597_x_1 = ctor(2, [v1596_x_3.clone(), v1596_x_2.clone(), v1596_x_1.clone()], 0).finish();
        let v1600_x_1 = 0u8;
        let v1600_x_2 = c_l_lean_parser_tactic_aux_init_tactics_macrorules_lean_parser_tactic_tacticexfalso_1_closed_6();
        let v1601_x_1 = ctor(6, [v1600_x_2.clone()], 1).u8(0, v1600_x_1).finish();
        let v1599_x_1 = c_l_lean_parser_tactic_aux_init_tactics_macrorules_lean_parser_tactic_tacticexfalso_1_closed_6();
        let v1599_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_11();
        let v1601_x_2 = f_l_lean_name_mkstr2(v1599_x_2.clone(), v1599_x_1.clone());
        let v1601_x_3 = c_l_lean_parser_tactic_aux_init_tactics_macrorules_lean_parser_tactic_tacticexfalso_1_closed_6();
        let v1597_x_2 = ctor(9, [v1601_x_3.clone(), v1601_x_2.clone(), v1601_x_1.clone()], 0).finish();
        let v1597_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v1598_x_1 = ctor(2, [v1597_x_3.clone(), v1597_x_2.clone(), v1597_x_1.clone()], 0).finish();
        let v1592_x_1 = c_l_lean_parser_attr_normcastlabel_closed_0();
        let v1592_x_2 = c_l_lean_parser_attr_simp_closed_0();
        let v1592_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v1592_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v1598_x_2 = f_l_lean_name_mkstr4(v1592_x_4.clone(), v1592_x_3.clone(), v1592_x_2.clone(), v1592_x_1.clone());
        let v1598_x_3 = c_l_lean_parser_attr_normcastlabel_closed_0();
        ctor(9, [v1598_x_3.clone(), v1598_x_2.clone(), v1598_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_normcastlabel_closed_0 "Lean.Parser.Attr.normCastLabel._closed_0" = { s("normCastLabel") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_normcastlabel_closed_5 "Lean.Parser.Attr.normCastLabel._closed_5" = { s("move") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_normcastlabel_closed_9 "Lean.Parser.Attr.normCastLabel._closed_9" = { s("squash") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.simp", module = "Init.Tactics")] pub c_l_lean_parser_attr_simp "Lean.Parser.Attr.simp" = {
        let v1620_x_1 = c_l_lean_parser_attr_simp_closed_12();
        let v1626_x_1 = c_l_lean_parser_attr_simp_closed_6();
        let v1622_x_1 = c_l_lean_parser_tactic_simplemma_closed_3();
        let v1622_x_2 = c_l_lean_parser_tactic_simp_closed_2();
        let v1622_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1626_x_2 = ctor(2, [v1622_x_3.clone(), v1622_x_2.clone(), v1622_x_1.clone()], 0).finish();
        let v1626_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1620_x_2 = ctor(2, [v1626_x_3.clone(), v1626_x_2.clone(), v1626_x_1.clone()], 0).finish();
        let v1620_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1621_x_1 = ctor(2, [v1620_x_3.clone(), v1620_x_2.clone(), v1620_x_1.clone()], 0).finish();
        let v1621_x_2 = nat(1022);
        let v1617_x_1 = c_l_lean_parser_tactic_simp_closed_0();
        let v1617_x_2 = c_l_lean_parser_attr_simp_closed_0();
        let v1617_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v1617_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v1621_x_3 = f_l_lean_name_mkstr4(v1617_x_4.clone(), v1617_x_3.clone(), v1617_x_2.clone(), v1617_x_1.clone());
        ctor(3, [v1621_x_3.clone(), v1621_x_2.clone(), v1621_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_simp_closed_0 "Lean.Parser.Attr.simp._closed_0" = { s("Attr") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_simp_closed_12 "Lean.Parser.Attr.simp._closed_12" = {
        let v1618_x_1 = nat(0);
        let v1628_x_1 = s("prio");
        let v1618_x_2 = f_l_lean_name_mkstr1(v1628_x_1.clone());
        let v1619_x_1 = ctor(7, [v1618_x_2.clone(), v1618_x_1.clone()], 0).finish();
        let v1619_x_2 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let v1619_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_1 = ctor(2, [v1619_x_3.clone(), v1619_x_2.clone(), v1619_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_simp_closed_6 "Lean.Parser.Attr.simp._closed_6" = {
        let v1625_x_1 = 0u8;
        let v1625_x_2 = s(" <-");
        let v1625_x_3 = s(" ←");
        let x_1 = ctor(12, [v1625_x_3.clone(), v1625_x_2.clone()], 1).u8(0, v1625_x_1).finish();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.wf_preprocess", module = "Init.Tactics")] pub c_l_lean_parser_attr_wf_preprocess "Lean.Parser.Attr.wf_preprocess" = {
        let v1659_x_1 = c_l_lean_parser_attr_simp_closed_12();
        let v1658_x_1 = c_l_lean_parser_attr_simp_closed_6();
        let v1657_x_1 = c_l_lean_parser_tactic_simplemma_closed_3();
        let v1656_x_1 = 0u8;
        let v1656_x_2 = c_l_lean_parser_attr_wf_preprocess_closed_0();
        let v1657_x_2 = ctor(6, [v1656_x_2.clone()], 1).u8(0, v1656_x_1).finish();
        let v1657_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1658_x_2 = ctor(2, [v1657_x_3.clone(), v1657_x_2.clone(), v1657_x_1.clone()], 0).finish();
        let v1658_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1659_x_2 = ctor(2, [v1658_x_3.clone(), v1658_x_2.clone(), v1658_x_1.clone()], 0).finish();
        let v1659_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1660_x_1 = ctor(2, [v1659_x_3.clone(), v1659_x_2.clone(), v1659_x_1.clone()], 0).finish();
        let v1660_x_2 = nat(1022);
        let v1655_x_1 = c_l_lean_parser_attr_wf_preprocess_closed_0();
        let v1655_x_2 = c_l_lean_parser_attr_simp_closed_0();
        let v1655_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v1655_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v1660_x_3 = f_l_lean_name_mkstr4(v1655_x_4.clone(), v1655_x_3.clone(), v1655_x_2.clone(), v1655_x_1.clone());
        ctor(3, [v1660_x_3.clone(), v1660_x_2.clone(), v1660_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_wf_preprocess_closed_0 "Lean.Parser.Attr.wf_preprocess._closed_0" = { s("wf_preprocess") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Syntax.exact?", module = "Init.Tactics")] pub c_l_lean_parser_syntax_exact_x3f "Lean.Parser.Syntax.exact?" = {
        let v1953_x_1 = s("exact?%");
        let v1954_x_1 = ctor(5, [v1953_x_1.clone()], 0).finish();
        let v1954_x_2 = nat(1024);
        let v1951_x_1 = c_l_lean_parser_tactic_exact_x3f_closed_0();
        let v1951_x_2 = s("Syntax");
        let v1951_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v1951_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v1954_x_3 = f_l_lean_name_mkstr4(v1951_x_4.clone(), v1951_x_3.clone(), v1951_x_2.clone(), v1951_x_1.clone());
        ctor(3, [v1954_x_3.clone(), v1954_x_2.clone(), v1954_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.acNf0", module = "Init.Tactics")] pub c_l_lean_parser_tactic_acnf0 "Lean.Parser.Tactic.acNf0" = {
        let v1968_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v1967_x_1 = 0u8;
        let v1967_x_2 = s("ac_nf0");
        let v1968_x_2 = ctor(6, [v1967_x_2.clone()], 1).u8(0, v1967_x_1).finish();
        let v1968_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1969_x_1 = ctor(2, [v1968_x_3.clone(), v1968_x_2.clone(), v1968_x_1.clone()], 0).finish();
        let v1969_x_2 = nat(1022);
        let v1965_x_1 = s("acNf0");
        let v1965_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v1965_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v1965_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v1969_x_3 = f_l_lean_name_mkstr4(v1965_x_4.clone(), v1965_x_3.clone(), v1965_x_2.clone(), v1965_x_1.clone());
        ctor(3, [v1969_x_3.clone(), v1969_x_2.clone(), v1969_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.acRfl", module = "Init.Tactics")] pub c_l_lean_parser_tactic_acrfl "Lean.Parser.Tactic.acRfl" = {
        let v1973_x_1 = 0u8;
        let v1973_x_2 = s("ac_rfl");
        let v1974_x_1 = ctor(6, [v1973_x_2.clone()], 1).u8(0, v1973_x_1).finish();
        let v1974_x_2 = nat(1024);
        let v1971_x_1 = s("acRfl");
        let v1971_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v1971_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v1971_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v1974_x_3 = f_l_lean_name_mkstr4(v1971_x_4.clone(), v1971_x_3.clone(), v1971_x_2.clone(), v1971_x_1.clone());
        ctor(3, [v1974_x_3.clone(), v1974_x_2.clone(), v1974_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.allGoals", module = "Init.Tactics")] pub c_l_lean_parser_tactic_allgoals "Lean.Parser.Tactic.allGoals" = {
        let v1979_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v1978_x_1 = 0u8;
        let v1978_x_2 = s("all_goals ");
        let v1979_x_2 = ctor(6, [v1978_x_2.clone()], 1).u8(0, v1978_x_1).finish();
        let v1979_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1980_x_1 = ctor(2, [v1979_x_3.clone(), v1979_x_2.clone(), v1979_x_1.clone()], 0).finish();
        let v1980_x_2 = nat(1022);
        let v1976_x_1 = s("allGoals");
        let v1976_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v1976_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v1976_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v1980_x_3 = f_l_lean_name_mkstr4(v1976_x_4.clone(), v1976_x_3.clone(), v1976_x_2.clone(), v1976_x_1.clone());
        ctor(3, [v1980_x_3.clone(), v1980_x_2.clone(), v1980_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.anyGoals", module = "Init.Tactics")] pub c_l_lean_parser_tactic_anygoals "Lean.Parser.Tactic.anyGoals" = {
        let v1997_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v1996_x_1 = 0u8;
        let v1996_x_2 = s("any_goals ");
        let v1997_x_2 = ctor(6, [v1996_x_2.clone()], 1).u8(0, v1996_x_1).finish();
        let v1997_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v1998_x_1 = ctor(2, [v1997_x_3.clone(), v1997_x_2.clone(), v1997_x_1.clone()], 0).finish();
        let v1998_x_2 = nat(1022);
        let v1994_x_1 = s("anyGoals");
        let v1994_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v1994_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v1994_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v1998_x_3 = f_l_lean_name_mkstr4(v1994_x_4.clone(), v1994_x_3.clone(), v1994_x_2.clone(), v1994_x_1.clone());
        ctor(3, [v1998_x_3.clone(), v1998_x_2.clone(), v1998_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.apply", module = "Init.Tactics")] pub c_l_lean_parser_tactic_apply "Lean.Parser.Tactic.apply" = {
        let v2003_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v2002_x_1 = 0u8;
        let v2002_x_2 = s("apply ");
        let v2003_x_2 = ctor(6, [v2002_x_2.clone()], 1).u8(0, v2002_x_1).finish();
        let v2003_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2004_x_1 = ctor(2, [v2003_x_3.clone(), v2003_x_2.clone(), v2003_x_1.clone()], 0).finish();
        let v2004_x_2 = nat(1022);
        let v2000_x_1 = s("apply");
        let v2000_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2000_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2000_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2004_x_3 = f_l_lean_name_mkstr4(v2000_x_4.clone(), v2000_x_3.clone(), v2000_x_2.clone(), v2000_x_1.clone());
        ctor(3, [v2004_x_3.clone(), v2004_x_2.clone(), v2004_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.apply?", module = "Init.Tactics")] pub c_l_lean_parser_tactic_apply_x3f "Lean.Parser.Tactic.apply?" = {
        let v2009_x_1 = 0u8;
        let v2009_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let v2009_x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let v2008_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v2008_x_2 = c_l_lean_parser_tactic_optconfig_closed_6();
        let v2008_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2009_x_4 = ctor(2, [v2008_x_3.clone(), v2008_x_2.clone(), v2008_x_1.clone()], 0).finish();
        let v2010_x_1 = ctor(11, [v2009_x_4.clone(), v2009_x_3.clone(), v2009_x_2.clone()], 1).u8(0, v2009_x_1).finish();
        let v2010_x_2 = c_l_lean_parser_tactic_simpaargsrest_closed_8();
        let v2010_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2011_x_1 = ctor(2, [v2010_x_3.clone(), v2010_x_2.clone(), v2010_x_1.clone()], 0).finish();
        let v2011_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v2012_x_1 = ctor(1, [v2011_x_2.clone(), v2011_x_1.clone()], 0).finish();
        let v2007_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2006_x_1 = 0u8;
        let v2006_x_2 = c_l_lean_parser_tactic_apply_x3f_closed_0();
        let v2007_x_2 = ctor(6, [v2006_x_2.clone()], 1).u8(0, v2006_x_1).finish();
        let v2007_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2012_x_2 = ctor(2, [v2007_x_3.clone(), v2007_x_2.clone(), v2007_x_1.clone()], 0).finish();
        let v2012_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2013_x_1 = ctor(2, [v2012_x_3.clone(), v2012_x_2.clone(), v2012_x_1.clone()], 0).finish();
        let v2013_x_2 = nat(1022);
        let v2005_x_1 = c_l_lean_parser_tactic_apply_x3f_closed_0();
        let v2005_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2005_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2005_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2013_x_3 = f_l_lean_name_mkstr4(v2005_x_4.clone(), v2005_x_3.clone(), v2005_x_2.clone(), v2005_x_1.clone());
        ctor(3, [v2013_x_3.clone(), v2013_x_2.clone(), v2013_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_apply_x3f_closed_0 "Lean.Parser.Tactic.apply?._closed_0" = { s("apply?") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.applyAssumption", module = "Init.Tactics")] pub c_l_lean_parser_tactic_applyassumption "Lean.Parser.Tactic.applyAssumption" = {
        let v2021_x_1 = c_l_lean_parser_tactic_solvebyelim_closed_10();
        let v2020_x_1 = c_l_lean_parser_tactic_solvebyelim_closed_8();
        let v2019_x_1 = c_l_lean_parser_tactic_simp_closed_8();
        let v2018_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2017_x_1 = 0u8;
        let v2017_x_2 = s("apply_assumption");
        let v2018_x_2 = ctor(6, [v2017_x_2.clone()], 1).u8(0, v2017_x_1).finish();
        let v2018_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2019_x_2 = ctor(2, [v2018_x_3.clone(), v2018_x_2.clone(), v2018_x_1.clone()], 0).finish();
        let v2019_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2020_x_2 = ctor(2, [v2019_x_3.clone(), v2019_x_2.clone(), v2019_x_1.clone()], 0).finish();
        let v2020_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2021_x_2 = ctor(2, [v2020_x_3.clone(), v2020_x_2.clone(), v2020_x_1.clone()], 0).finish();
        let v2021_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2022_x_1 = ctor(2, [v2021_x_3.clone(), v2021_x_2.clone(), v2021_x_1.clone()], 0).finish();
        let v2022_x_2 = nat(1022);
        let v2015_x_1 = s("applyAssumption");
        let v2015_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2015_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2015_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2022_x_3 = f_l_lean_name_mkstr4(v2015_x_4.clone(), v2015_x_3.clone(), v2015_x_2.clone(), v2015_x_1.clone());
        ctor(3, [v2022_x_3.clone(), v2022_x_2.clone(), v2022_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.applyRfl", module = "Init.Tactics")] pub c_l_lean_parser_tactic_applyrfl "Lean.Parser.Tactic.applyRfl" = {
        let v2026_x_1 = 0u8;
        let v2026_x_2 = s("apply_rfl");
        let v2027_x_1 = ctor(6, [v2026_x_2.clone()], 1).u8(0, v2026_x_1).finish();
        let v2027_x_2 = nat(1024);
        let v2024_x_1 = s("applyRfl");
        let v2024_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2024_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2024_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2027_x_3 = f_l_lean_name_mkstr4(v2024_x_4.clone(), v2024_x_3.clone(), v2024_x_2.clone(), v2024_x_1.clone());
        ctor(3, [v2027_x_3.clone(), v2027_x_2.clone(), v2027_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.applyRules", module = "Init.Tactics")] pub c_l_lean_parser_tactic_applyrules "Lean.Parser.Tactic.applyRules" = {
        let v2035_x_1 = c_l_lean_parser_tactic_solvebyelim_closed_10();
        let v2034_x_1 = c_l_lean_parser_tactic_solvebyelim_closed_8();
        let v2033_x_1 = c_l_lean_parser_tactic_simp_closed_8();
        let v2032_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2031_x_1 = 0u8;
        let v2031_x_2 = s("apply_rules");
        let v2032_x_2 = ctor(6, [v2031_x_2.clone()], 1).u8(0, v2031_x_1).finish();
        let v2032_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2033_x_2 = ctor(2, [v2032_x_3.clone(), v2032_x_2.clone(), v2032_x_1.clone()], 0).finish();
        let v2033_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2034_x_2 = ctor(2, [v2033_x_3.clone(), v2033_x_2.clone(), v2033_x_1.clone()], 0).finish();
        let v2034_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2035_x_2 = ctor(2, [v2034_x_3.clone(), v2034_x_2.clone(), v2034_x_1.clone()], 0).finish();
        let v2035_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2036_x_1 = ctor(2, [v2035_x_3.clone(), v2035_x_2.clone(), v2035_x_1.clone()], 0).finish();
        let v2036_x_2 = nat(1022);
        let v2029_x_1 = s("applyRules");
        let v2029_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2029_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2029_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2036_x_3 = f_l_lean_name_mkstr4(v2029_x_4.clone(), v2029_x_3.clone(), v2029_x_2.clone(), v2029_x_1.clone());
        ctor(3, [v2036_x_3.clone(), v2036_x_2.clone(), v2036_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.as_aux_lemma", module = "Init.Tactics")] pub c_l_lean_parser_tactic_as_aux_lemma "Lean.Parser.Tactic.as_aux_lemma" = {
        let v2044_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v2041_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_4();
        let v2039_x_1 = 0u8;
        let v2039_x_2 = c_l_lean_parser_tactic_as_aux_lemma_closed_0();
        let v2041_x_2 = ctor(6, [v2039_x_2.clone()], 1).u8(0, v2039_x_1).finish();
        let v2041_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2044_x_2 = ctor(2, [v2041_x_3.clone(), v2041_x_2.clone(), v2041_x_1.clone()], 0).finish();
        let v2044_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2038_x_1 = ctor(2, [v2044_x_3.clone(), v2044_x_2.clone(), v2044_x_1.clone()], 0).finish();
        let v2038_x_2 = nat(1022);
        let v2037_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_0();
        let v2037_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2037_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2037_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2038_x_3 = f_l_lean_name_mkstr4(v2037_x_4.clone(), v2037_x_3.clone(), v2037_x_2.clone(), v2037_x_1.clone());
        ctor(3, [v2038_x_3.clone(), v2038_x_2.clone(), v2038_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_as_aux_lemma_closed_0 "Lean.Parser.Tactic.as_aux_lemma._closed_0" = { s("as_aux_lemma") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_as_aux_lemma_closed_4 "Lean.Parser.Tactic.as_aux_lemma._closed_4" = { let x_1 = s(" => "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_as_aux_lemma_closed_8 "Lean.Parser.Tactic.as_aux_lemma._closed_8" = {
        let v2043_x_1 = s("tacticSeq");
        let x_1 = f_l_lean_name_mkstr1(v2043_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.assumption", module = "Init.Tactics")] pub c_l_lean_parser_tactic_assumption "Lean.Parser.Tactic.assumption" = {
        let v2046_x_1 = 0u8;
        let v2046_x_2 = c_l_lean_parser_tactic_assumption_closed_0();
        let v2047_x_1 = ctor(6, [v2046_x_2.clone()], 1).u8(0, v2046_x_1).finish();
        let v2047_x_2 = nat(1024);
        let v2045_x_1 = c_l_lean_parser_tactic_assumption_closed_0();
        let v2045_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2045_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2045_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2047_x_3 = f_l_lean_name_mkstr4(v2045_x_4.clone(), v2045_x_3.clone(), v2045_x_2.clone(), v2045_x_1.clone());
        ctor(3, [v2047_x_3.clone(), v2047_x_2.clone(), v2047_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_assumption_closed_0 "Lean.Parser.Tactic.assumption._closed_0" = { s("assumption") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_aux_init_tactics_macrorules_lean_parser_tactic_tacticexfalso_1_closed_6 "Lean.Parser.Tactic._aux_Init_Tactics___macroRules_Lean_Parser_Tactic_tacticExfalso_1._closed_6" = {
        s("elim")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.bvCheck", module = "Init.Tactics")] pub c_l_lean_parser_tactic_bvcheck "Lean.Parser.Tactic.bvCheck" = {
        let v2093_x_1 = c_l_lean_parser_tactic_tracemessage_closed_6();
        let v2092_x_1 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let v2091_x_1 = c_l_lean_parser_tactic_bvcheck_closed_5();
        let v2090_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2089_x_1 = 0u8;
        let v2089_x_2 = s("bv_check");
        let v2090_x_2 = ctor(6, [v2089_x_2.clone()], 1).u8(0, v2089_x_1).finish();
        let v2090_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2091_x_2 = ctor(2, [v2090_x_3.clone(), v2090_x_2.clone(), v2090_x_1.clone()], 0).finish();
        let v2091_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2092_x_2 = ctor(2, [v2091_x_3.clone(), v2091_x_2.clone(), v2091_x_1.clone()], 0).finish();
        let v2092_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2093_x_2 = ctor(2, [v2092_x_3.clone(), v2092_x_2.clone(), v2092_x_1.clone()], 0).finish();
        let v2093_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2094_x_1 = ctor(2, [v2093_x_3.clone(), v2093_x_2.clone(), v2093_x_1.clone()], 0).finish();
        let v2094_x_2 = nat(1022);
        let v2087_x_1 = s("bvCheck");
        let v2087_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2087_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2087_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2094_x_3 = f_l_lean_name_mkstr4(v2087_x_4.clone(), v2087_x_3.clone(), v2087_x_2.clone(), v2087_x_1.clone());
        ctor(3, [v2094_x_3.clone(), v2094_x_2.clone(), v2094_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_bvcheck_closed_5 "Lean.Parser.Tactic.bvCheck._closed_5" = {
        let x_1 = c_l_lean_parser_tactic_bvtypes();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.bvDecide", module = "Init.Tactics")] pub c_l_lean_parser_tactic_bvdecide "Lean.Parser.Tactic.bvDecide" = {
        let v2100_x_1 = c_l_lean_parser_tactic_bvcheck_closed_5();
        let v2099_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2098_x_1 = 0u8;
        let v2098_x_2 = s("bv_decide");
        let v2099_x_2 = ctor(6, [v2098_x_2.clone()], 1).u8(0, v2098_x_1).finish();
        let v2099_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2100_x_2 = ctor(2, [v2099_x_3.clone(), v2099_x_2.clone(), v2099_x_1.clone()], 0).finish();
        let v2100_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2101_x_1 = ctor(2, [v2100_x_3.clone(), v2100_x_2.clone(), v2100_x_1.clone()], 0).finish();
        let v2101_x_2 = nat(1022);
        let v2096_x_1 = s("bvDecide");
        let v2096_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2096_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2096_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2101_x_3 = f_l_lean_name_mkstr4(v2096_x_4.clone(), v2096_x_3.clone(), v2096_x_2.clone(), v2096_x_1.clone());
        ctor(3, [v2101_x_3.clone(), v2101_x_2.clone(), v2101_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.bvNormalize", module = "Init.Tactics")] pub c_l_lean_parser_tactic_bvnormalize "Lean.Parser.Tactic.bvNormalize" = {
        let v2107_x_1 = c_l_lean_parser_tactic_bvcheck_closed_5();
        let v2106_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2105_x_1 = 0u8;
        let v2105_x_2 = s("bv_normalize");
        let v2106_x_2 = ctor(6, [v2105_x_2.clone()], 1).u8(0, v2105_x_1).finish();
        let v2106_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2107_x_2 = ctor(2, [v2106_x_3.clone(), v2106_x_2.clone(), v2106_x_1.clone()], 0).finish();
        let v2107_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2108_x_1 = ctor(2, [v2107_x_3.clone(), v2107_x_2.clone(), v2107_x_1.clone()], 0).finish();
        let v2108_x_2 = nat(1022);
        let v2103_x_1 = s("bvNormalize");
        let v2103_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2103_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2103_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2108_x_3 = f_l_lean_name_mkstr4(v2103_x_4.clone(), v2103_x_3.clone(), v2103_x_2.clone(), v2103_x_1.clone());
        ctor(3, [v2108_x_3.clone(), v2108_x_2.clone(), v2108_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.bvTrace", module = "Init.Tactics")] pub c_l_lean_parser_tactic_bvtrace "Lean.Parser.Tactic.bvTrace" = {
        let v2114_x_1 = c_l_lean_parser_tactic_bvcheck_closed_5();
        let v2113_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2112_x_1 = 0u8;
        let v2112_x_2 = s("bv_decide?");
        let v2113_x_2 = ctor(6, [v2112_x_2.clone()], 1).u8(0, v2112_x_1).finish();
        let v2113_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2114_x_2 = ctor(2, [v2113_x_3.clone(), v2113_x_2.clone(), v2113_x_1.clone()], 0).finish();
        let v2114_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2115_x_1 = ctor(2, [v2114_x_3.clone(), v2114_x_2.clone(), v2114_x_1.clone()], 0).finish();
        let v2115_x_2 = nat(1022);
        let v2110_x_1 = s("bvTrace");
        let v2110_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2110_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2110_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2115_x_3 = f_l_lean_name_mkstr4(v2110_x_4.clone(), v2110_x_3.clone(), v2110_x_2.clone(), v2110_x_1.clone());
        ctor(3, [v2115_x_3.clone(), v2115_x_2.clone(), v2115_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.bvTypes", module = "Init.Tactics")] pub c_l_lean_parser_tactic_bvtypes "Lean.Parser.Tactic.bvTypes" = {
        let v2121_x_1 = c_l_lean_parser_tactic_rwruleseq_closed_11();
        let v2120_x_1 = c_l_lean_parser_tactic_solvebyelim_using_00_closed_2();
        let v2119_x_1 = c_l_lean_parser_tactic_rwruleseq_closed_3();
        let v2118_x_1 = 0u8;
        let v2118_x_2 = s(" types");
        let v2119_x_2 = ctor(6, [v2118_x_2.clone()], 1).u8(0, v2118_x_1).finish();
        let v2119_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2120_x_2 = ctor(2, [v2119_x_3.clone(), v2119_x_2.clone(), v2119_x_1.clone()], 0).finish();
        let v2120_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2121_x_2 = ctor(2, [v2120_x_3.clone(), v2120_x_2.clone(), v2120_x_1.clone()], 0).finish();
        let v2121_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2122_x_1 = ctor(2, [v2121_x_3.clone(), v2121_x_2.clone(), v2121_x_1.clone()], 0).finish();
        let v2116_x_1 = c_l_lean_parser_tactic_bvtypes_closed_0();
        let v2116_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2116_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2116_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2122_x_2 = f_l_lean_name_mkstr4(v2116_x_4.clone(), v2116_x_3.clone(), v2116_x_2.clone(), v2116_x_1.clone());
        let v2122_x_3 = c_l_lean_parser_tactic_bvtypes_closed_0();
        ctor(9, [v2122_x_3.clone(), v2122_x_2.clone(), v2122_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_bvtypes_closed_0 "Lean.Parser.Tactic.bvTypes._closed_0" = { s("bvTypes") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.by?", module = "Init.Tactics")] pub c_l_lean_parser_tactic_by_x3f "Lean.Parser.Tactic.by?" = {
        let v2125_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v2124_x_1 = c_l_lean_parser_tactic_by_x3f_closed_0();
        let v2125_x_2 = ctor(5, [v2124_x_1.clone()], 0).finish();
        let v2125_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2126_x_1 = ctor(2, [v2125_x_3.clone(), v2125_x_2.clone(), v2125_x_1.clone()], 0).finish();
        let v2126_x_2 = nat(1022);
        let v2123_x_1 = c_l_lean_parser_tactic_by_x3f_closed_0();
        let v2123_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2123_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2123_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2126_x_3 = f_l_lean_name_mkstr4(v2123_x_4.clone(), v2123_x_3.clone(), v2123_x_2.clone(), v2123_x_1.clone());
        ctor(3, [v2126_x_3.clone(), v2126_x_2.clone(), v2126_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_by_x3f_closed_0 "Lean.Parser.Tactic.by?._closed_0" = { s("by?") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.case", module = "Init.Tactics")] pub c_l_lean_parser_tactic_case "Lean.Parser.Tactic.case" = {
        let v2135_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v2134_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_4();
        let v2133_x_1 = c_l_lean_parser_tactic_case_closed_6();
        let v2131_x_1 = 0u8;
        let v2131_x_2 = s("case ");
        let v2133_x_2 = ctor(6, [v2131_x_2.clone()], 1).u8(0, v2131_x_1).finish();
        let v2133_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2134_x_2 = ctor(2, [v2133_x_3.clone(), v2133_x_2.clone(), v2133_x_1.clone()], 0).finish();
        let v2134_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2135_x_2 = ctor(2, [v2134_x_3.clone(), v2134_x_2.clone(), v2134_x_1.clone()], 0).finish();
        let v2135_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2129_x_1 = ctor(2, [v2135_x_3.clone(), v2135_x_2.clone(), v2135_x_1.clone()], 0).finish();
        let v2129_x_2 = nat(1022);
        let v2128_x_1 = s("case");
        let v2128_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2128_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2128_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2129_x_3 = f_l_lean_name_mkstr4(v2128_x_4.clone(), v2128_x_3.clone(), v2128_x_2.clone(), v2128_x_1.clone());
        ctor(3, [v2129_x_3.clone(), v2129_x_2.clone(), v2129_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_case_closed_4 "Lean.Parser.Tactic.case._closed_4" = { s(" | ") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_case_closed_6 "Lean.Parser.Tactic.case._closed_6" = {
        let x_1 = 0u8;
        let v2132_x_1 = c_l_lean_parser_tactic_case_closed_4();
        let x_2 = ctor(5, [v2132_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_parser_tactic_case_closed_4();
        let x_4 = G_L_LEAN_PARSER_TACTIC_CASEARG.get().clone();
        ctor(11, [x_4.clone(), x_3.clone(), x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.case'", module = "Init.Tactics")] pub c_l_lean_parser_tactic_case_x27 "Lean.Parser.Tactic.case'" = {
        let v2142_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v2141_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_4();
        let v2140_x_1 = c_l_lean_parser_tactic_case_closed_6();
        let v2139_x_1 = 0u8;
        let v2139_x_2 = s("case' ");
        let v2140_x_2 = ctor(6, [v2139_x_2.clone()], 1).u8(0, v2139_x_1).finish();
        let v2140_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2141_x_2 = ctor(2, [v2140_x_3.clone(), v2140_x_2.clone(), v2140_x_1.clone()], 0).finish();
        let v2141_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2142_x_2 = ctor(2, [v2141_x_3.clone(), v2141_x_2.clone(), v2141_x_1.clone()], 0).finish();
        let v2142_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2143_x_1 = ctor(2, [v2142_x_3.clone(), v2142_x_2.clone(), v2142_x_1.clone()], 0).finish();
        let v2143_x_2 = nat(1022);
        let v2137_x_1 = s("case'");
        let v2137_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2137_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2137_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2143_x_3 = f_l_lean_name_mkstr4(v2137_x_4.clone(), v2137_x_3.clone(), v2137_x_2.clone(), v2137_x_1.clone());
        ctor(3, [v2143_x_3.clone(), v2143_x_2.clone(), v2143_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.cases", module = "Init.Tactics")] pub c_l_lean_parser_tactic_cases "Lean.Parser.Tactic.cases" = {
        let v2158_x_1 = c_l_lean_parser_tactic_induction_closed_12();
        let v2157_x_1 = c_l_lean_parser_tactic_simpaargsrest_closed_10();
        let v2156_x_1 = c_l_lean_parser_tactic_induction_closed_4();
        let v2155_x_1 = 0u8;
        let v2155_x_2 = s("cases ");
        let v2156_x_2 = ctor(6, [v2155_x_2.clone()], 1).u8(0, v2155_x_1).finish();
        let v2156_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2157_x_2 = ctor(2, [v2156_x_3.clone(), v2156_x_2.clone(), v2156_x_1.clone()], 0).finish();
        let v2157_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2158_x_2 = ctor(2, [v2157_x_3.clone(), v2157_x_2.clone(), v2157_x_1.clone()], 0).finish();
        let v2158_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2159_x_1 = ctor(2, [v2158_x_3.clone(), v2158_x_2.clone(), v2158_x_1.clone()], 0).finish();
        let v2159_x_2 = nat(1022);
        let v2153_x_1 = s("cases");
        let v2153_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2153_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2153_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2159_x_3 = f_l_lean_name_mkstr4(v2153_x_4.clone(), v2153_x_3.clone(), v2153_x_2.clone(), v2153_x_1.clone());
        ctor(3, [v2159_x_3.clone(), v2159_x_2.clone(), v2159_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.cbv", module = "Init.Tactics")] pub c_l_lean_parser_tactic_cbv "Lean.Parser.Tactic.cbv" = {
        let v2162_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v2161_x_1 = 0u8;
        let v2161_x_2 = c_l_lean_parser_tactic_cbv_closed_0();
        let v2162_x_2 = ctor(6, [v2161_x_2.clone()], 1).u8(0, v2161_x_1).finish();
        let v2162_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2163_x_1 = ctor(2, [v2162_x_3.clone(), v2162_x_2.clone(), v2162_x_1.clone()], 0).finish();
        let v2163_x_2 = nat(1022);
        let v2160_x_1 = c_l_lean_parser_tactic_cbv_closed_0();
        let v2160_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2160_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2160_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2163_x_3 = f_l_lean_name_mkstr4(v2160_x_4.clone(), v2160_x_3.clone(), v2160_x_2.clone(), v2160_x_1.clone());
        ctor(3, [v2163_x_3.clone(), v2163_x_2.clone(), v2163_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_cbv_closed_0 "Lean.Parser.Tactic.cbv._closed_0" = { s("cbv") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.change", module = "Init.Tactics")] pub c_l_lean_parser_tactic_change "Lean.Parser.Tactic.change" = {
        let v2169_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v2168_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v2167_x_1 = 0u8;
        let v2167_x_2 = s("change ");
        let v2168_x_2 = ctor(6, [v2167_x_2.clone()], 1).u8(0, v2167_x_1).finish();
        let v2168_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2169_x_2 = ctor(2, [v2168_x_3.clone(), v2168_x_2.clone(), v2168_x_1.clone()], 0).finish();
        let v2169_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2170_x_1 = ctor(2, [v2169_x_3.clone(), v2169_x_2.clone(), v2169_x_1.clone()], 0).finish();
        let v2170_x_2 = nat(1022);
        let v2165_x_1 = s("change");
        let v2165_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2165_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2165_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2170_x_3 = f_l_lean_name_mkstr4(v2165_x_4.clone(), v2165_x_3.clone(), v2165_x_2.clone(), v2165_x_1.clone());
        ctor(3, [v2170_x_3.clone(), v2170_x_2.clone(), v2170_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_change_closed_5 "Lean.Parser.Tactic.change._closed_5" = {
        let x_1 = c_l_lean_parser_tactic_location();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.classical", module = "Init.Tactics")] pub c_l_lean_parser_tactic_classical "Lean.Parser.Tactic.classical" = {
        let v2173_x_1 = c_l_lean_parser_tactic_classical_closed_3();
        let v2172_x_1 = 0u8;
        let v2172_x_2 = c_l_lean_parser_tactic_classical_closed_0();
        let v2173_x_2 = ctor(6, [v2172_x_2.clone()], 1).u8(0, v2172_x_1).finish();
        let v2173_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2174_x_1 = ctor(2, [v2173_x_3.clone(), v2173_x_2.clone(), v2173_x_1.clone()], 0).finish();
        let v2174_x_2 = nat(1022);
        let v2171_x_1 = c_l_lean_parser_tactic_classical_closed_0();
        let v2171_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2171_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2171_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2174_x_3 = f_l_lean_name_mkstr4(v2171_x_4.clone(), v2171_x_3.clone(), v2171_x_2.clone(), v2171_x_1.clone());
        ctor(3, [v2174_x_3.clone(), v2174_x_2.clone(), v2174_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_classical_closed_0 "Lean.Parser.Tactic.classical._closed_0" = { s("classical") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_classical_closed_3 "Lean.Parser.Tactic.classical._closed_3" = {
        let x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let x_2 = c_l_lean_parser_tactic_first_closed_9();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.clear", module = "Init.Tactics")] pub c_l_lean_parser_tactic_clear "Lean.Parser.Tactic.clear" = {
        let v2177_x_1 = c_l_lean_parser_tactic_revert_closed_5();
        let v2176_x_1 = 0u8;
        let v2176_x_2 = c_l_lean_parser_tactic_clear_closed_0();
        let v2177_x_2 = ctor(6, [v2176_x_2.clone()], 1).u8(0, v2176_x_1).finish();
        let v2177_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2178_x_1 = ctor(2, [v2177_x_3.clone(), v2177_x_2.clone(), v2177_x_1.clone()], 0).finish();
        let v2178_x_2 = nat(1022);
        let v2175_x_1 = c_l_lean_parser_tactic_clear_closed_0();
        let v2175_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2175_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2175_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2178_x_3 = f_l_lean_name_mkstr4(v2175_x_4.clone(), v2175_x_3.clone(), v2175_x_2.clone(), v2175_x_1.clone());
        ctor(3, [v2178_x_3.clone(), v2178_x_2.clone(), v2178_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_clear_closed_0 "Lean.Parser.Tactic.clear._closed_0" = { s("clear") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.clearValue", module = "Init.Tactics")] pub c_l_lean_parser_tactic_clearvalue "Lean.Parser.Tactic.clearValue" = {
        let v2183_x_1 = c_l_lean_parser_tactic_clearvaluearg();
        let v2183_x_2 = c_l_lean_parser_tactic_intro_closed_7();
        let v2183_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2184_x_1 = ctor(2, [v2183_x_3.clone(), v2183_x_2.clone(), v2183_x_1.clone()], 0).finish();
        let v2184_x_2 = c_l_lean_parser_tactic_revert_closed_4();
        let v2185_x_1 = ctor(1, [v2184_x_2.clone(), v2184_x_1.clone()], 0).finish();
        let v2182_x_1 = 0u8;
        let v2182_x_2 = s("clear_value");
        let v2185_x_2 = ctor(6, [v2182_x_2.clone()], 1).u8(0, v2182_x_1).finish();
        let v2185_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2186_x_1 = ctor(2, [v2185_x_3.clone(), v2185_x_2.clone(), v2185_x_1.clone()], 0).finish();
        let v2186_x_2 = nat(1022);
        let v2180_x_1 = s("clearValue");
        let v2180_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2180_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2180_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2186_x_3 = f_l_lean_name_mkstr4(v2180_x_4.clone(), v2180_x_3.clone(), v2180_x_2.clone(), v2180_x_1.clone());
        ctor(3, [v2186_x_3.clone(), v2186_x_2.clone(), v2186_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.clearValueArg", module = "Init.Tactics")] pub c_l_lean_parser_tactic_clearvaluearg "Lean.Parser.Tactic.clearValueArg" = {
        let v2188_x_1 = c_l_lean_parser_tactic_intro_closed_8();
        let v2188_x_2 = c_l_lean_parser_tactic_clearvaluehyp();
        let v2188_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v2189_x_1 = ctor(2, [v2188_x_3.clone(), v2188_x_2.clone(), v2188_x_1.clone()], 0).finish();
        let v2189_x_2 = c_l_lean_parser_tactic_clearvaluestar();
        let v2189_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v2190_x_1 = ctor(2, [v2189_x_3.clone(), v2189_x_2.clone(), v2189_x_1.clone()], 0).finish();
        let v2187_x_1 = c_l_lean_parser_tactic_clearvaluearg_closed_0();
        let v2187_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2187_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2187_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2190_x_2 = f_l_lean_name_mkstr4(v2187_x_4.clone(), v2187_x_3.clone(), v2187_x_2.clone(), v2187_x_1.clone());
        let v2190_x_3 = c_l_lean_parser_tactic_clearvaluearg_closed_0();
        ctor(9, [v2190_x_3.clone(), v2190_x_2.clone(), v2190_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_clearvaluearg_closed_0 "Lean.Parser.Tactic.clearValueArg._closed_0" = { s("clearValueArg") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.clearValueHyp", module = "Init.Tactics")] pub c_l_lean_parser_tactic_clearvaluehyp "Lean.Parser.Tactic.clearValueHyp" = {
        let v2195_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_35();
        let v2194_x_1 = c_l_lean_parser_tactic_clearvaluehyp_closed_8();
        let v2193_x_1 = c_l_lean_parser_tactic_clearvaluehyp_closed_11();
        let v2201_x_1 = c_l_lean_parser_tactic_clearvaluehyp_closed_8();
        let v2200_x_1 = c_l_lean_parser_tactic_clearvaluehyp_closed_6();
        let v2198_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v2197_x_1 = c_l_lean_parser_tactic_clearvaluehyp_closed_2();
        let v2198_x_2 = ctor(5, [v2197_x_1.clone()], 0).finish();
        let v2198_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2200_x_2 = ctor(2, [v2198_x_3.clone(), v2198_x_2.clone(), v2198_x_1.clone()], 0).finish();
        let v2200_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2201_x_2 = ctor(2, [v2200_x_3.clone(), v2200_x_2.clone(), v2200_x_1.clone()], 0).finish();
        let v2201_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2193_x_2 = ctor(2, [v2201_x_3.clone(), v2201_x_2.clone(), v2201_x_1.clone()], 0).finish();
        let v2193_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2194_x_2 = ctor(2, [v2193_x_3.clone(), v2193_x_2.clone(), v2193_x_1.clone()], 0).finish();
        let v2194_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2195_x_2 = ctor(2, [v2194_x_3.clone(), v2194_x_2.clone(), v2194_x_1.clone()], 0).finish();
        let v2195_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2196_x_1 = ctor(2, [v2195_x_3.clone(), v2195_x_2.clone(), v2195_x_1.clone()], 0).finish();
        let v2191_x_1 = c_l_lean_parser_tactic_clearvaluehyp_closed_0();
        let v2191_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2191_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2191_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2196_x_2 = f_l_lean_name_mkstr4(v2191_x_4.clone(), v2191_x_3.clone(), v2191_x_2.clone(), v2191_x_1.clone());
        let v2196_x_3 = c_l_lean_parser_tactic_clearvaluehyp_closed_0();
        ctor(9, [v2196_x_3.clone(), v2196_x_2.clone(), v2196_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_clearvaluehyp_closed_0 "Lean.Parser.Tactic.clearValueHyp._closed_0" = { s("clearValueHyp") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_clearvaluehyp_closed_11 "Lean.Parser.Tactic.clearValueHyp._closed_11" = { let x_1 = s(" = "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_clearvaluehyp_closed_2 "Lean.Parser.Tactic.clearValueHyp._closed_2" = { s("(") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_clearvaluehyp_closed_6 "Lean.Parser.Tactic.clearValueHyp._closed_6" = { let x_1 = s(" : "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_clearvaluehyp_closed_8 "Lean.Parser.Tactic.clearValueHyp._closed_8" = {
        let x_1 = nat(51);
        let x_2 = c_l_lean_parser_tactic_valconfigitem_closed_30();
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.clearValueStar", module = "Init.Tactics")] pub c_l_lean_parser_tactic_clearvaluestar "Lean.Parser.Tactic.clearValueStar" = {
        let v2204_x_1 = c_l_lean_parser_tactic_clearvaluestar_closed_3();
        let v2202_x_1 = c_l_lean_parser_tactic_clearvaluestar_closed_0();
        let v2202_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2202_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2202_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2204_x_2 = f_l_lean_name_mkstr4(v2202_x_4.clone(), v2202_x_3.clone(), v2202_x_2.clone(), v2202_x_1.clone());
        let v2204_x_3 = c_l_lean_parser_tactic_clearvaluestar_closed_0();
        ctor(9, [v2204_x_3.clone(), v2204_x_2.clone(), v2204_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_clearvaluestar_closed_0 "Lean.Parser.Tactic.clearValueStar._closed_0" = { s("clearValueStar") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_clearvaluestar_closed_3 "Lean.Parser.Tactic.clearValueStar._closed_3" = { let x_1 = s("*"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.config", module = "Init.Tactics")] pub c_l_lean_parser_tactic_config "Lean.Parser.Tactic.config" = {
        let v2211_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_35();
        let v2210_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_32();
        let v2209_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_24();
        let v2206_x_1 = 0u8;
        let v2206_x_2 = c_l_lean_parser_tactic_config_closed_0();
        let v2207_x_1 = ctor(6, [v2206_x_2.clone()], 1).u8(0, v2206_x_1).finish();
        let v2207_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_5();
        let v2207_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2208_x_1 = ctor(2, [v2207_x_3.clone(), v2207_x_2.clone(), v2207_x_1.clone()], 0).finish();
        let v2208_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_3();
        let v2209_x_2 = ctor(1, [v2208_x_2.clone(), v2208_x_1.clone()], 0).finish();
        let v2209_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2210_x_2 = ctor(2, [v2209_x_3.clone(), v2209_x_2.clone(), v2209_x_1.clone()], 0).finish();
        let v2210_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2211_x_2 = ctor(2, [v2210_x_3.clone(), v2210_x_2.clone(), v2210_x_1.clone()], 0).finish();
        let v2211_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2212_x_1 = ctor(2, [v2211_x_3.clone(), v2211_x_2.clone(), v2211_x_1.clone()], 0).finish();
        let v2205_x_1 = c_l_lean_parser_tactic_config_closed_0();
        let v2205_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2205_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2205_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2212_x_2 = f_l_lean_name_mkstr4(v2205_x_4.clone(), v2205_x_3.clone(), v2205_x_2.clone(), v2205_x_1.clone());
        let v2212_x_3 = c_l_lean_parser_tactic_config_closed_0();
        ctor(9, [v2212_x_3.clone(), v2212_x_2.clone(), v2212_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_config_closed_0 "Lean.Parser.Tactic.config._closed_0" = { s("config") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.configItem", module = "Init.Tactics")] pub c_l_lean_parser_tactic_configitem "Lean.Parser.Tactic.configItem" = {
        let v2214_x_1 = c_l_lean_parser_tactic_valconfigitem();
        let v2214_x_2 = c_l_lean_parser_tactic_negconfigitem();
        let v2214_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v2215_x_1 = ctor(2, [v2214_x_3.clone(), v2214_x_2.clone(), v2214_x_1.clone()], 0).finish();
        let v2215_x_2 = c_l_lean_parser_tactic_posconfigitem();
        let v2215_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v2216_x_1 = ctor(2, [v2215_x_3.clone(), v2215_x_2.clone(), v2215_x_1.clone()], 0).finish();
        let v2213_x_1 = c_l_lean_parser_tactic_configitem_closed_0();
        let v2213_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2213_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2213_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2216_x_2 = f_l_lean_name_mkstr4(v2213_x_4.clone(), v2213_x_3.clone(), v2213_x_2.clone(), v2213_x_1.clone());
        let v2216_x_3 = c_l_lean_parser_tactic_configitem_closed_0();
        ctor(9, [v2216_x_3.clone(), v2216_x_2.clone(), v2216_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_configitem_closed_0 "Lean.Parser.Tactic.configItem._closed_0" = { s("configItem") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.congr", module = "Init.Tactics")] pub c_l_lean_parser_tactic_congr "Lean.Parser.Tactic.congr" = {
        let v2219_x_1 = c_l_lean_parser_tactic_rotateleft_closed_10();
        let v2218_x_1 = 0u8;
        let v2218_x_2 = c_l_lean_parser_tactic_congr_closed_0();
        let v2219_x_2 = ctor(6, [v2218_x_2.clone()], 1).u8(0, v2218_x_1).finish();
        let v2219_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2220_x_1 = ctor(2, [v2219_x_3.clone(), v2219_x_2.clone(), v2219_x_1.clone()], 0).finish();
        let v2220_x_2 = nat(1022);
        let v2217_x_1 = c_l_lean_parser_tactic_congr_closed_0();
        let v2217_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2217_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2217_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2220_x_3 = f_l_lean_name_mkstr4(v2217_x_4.clone(), v2217_x_3.clone(), v2217_x_2.clone(), v2217_x_1.clone());
        ctor(3, [v2220_x_3.clone(), v2220_x_2.clone(), v2220_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_congr_closed_0 "Lean.Parser.Tactic.congr._closed_0" = { s("congr") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.constructor", module = "Init.Tactics")] pub c_l_lean_parser_tactic_constructor "Lean.Parser.Tactic.constructor" = {
        let v2223_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2222_x_1 = 0u8;
        let v2222_x_2 = c_l_lean_parser_tactic_constructor_closed_0();
        let v2223_x_2 = ctor(6, [v2222_x_2.clone()], 1).u8(0, v2222_x_1).finish();
        let v2223_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2224_x_1 = ctor(2, [v2223_x_3.clone(), v2223_x_2.clone(), v2223_x_1.clone()], 0).finish();
        let v2224_x_2 = nat(1022);
        let v2221_x_1 = c_l_lean_parser_tactic_constructor_closed_0();
        let v2221_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2221_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2221_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2224_x_3 = f_l_lean_name_mkstr4(v2221_x_4.clone(), v2221_x_3.clone(), v2221_x_2.clone(), v2221_x_1.clone());
        ctor(3, [v2224_x_3.clone(), v2224_x_2.clone(), v2224_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_constructor_closed_0 "Lean.Parser.Tactic.constructor._closed_0" = { s("constructor") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.constructorBang", module = "Init.Tactics")] pub c_l_lean_parser_tactic_constructorbang "Lean.Parser.Tactic.constructorBang" = {
        let v2229_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2228_x_1 = 0u8;
        let v2228_x_2 = s("constructor!");
        let v2229_x_2 = ctor(6, [v2228_x_2.clone()], 1).u8(0, v2228_x_1).finish();
        let v2229_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2230_x_1 = ctor(2, [v2229_x_3.clone(), v2229_x_2.clone(), v2229_x_1.clone()], 0).finish();
        let v2230_x_2 = nat(1022);
        let v2226_x_1 = s("constructorBang");
        let v2226_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2226_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2226_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2230_x_3 = f_l_lean_name_mkstr4(v2226_x_4.clone(), v2226_x_3.clone(), v2226_x_2.clone(), v2226_x_1.clone());
        ctor(3, [v2230_x_3.clone(), v2230_x_2.clone(), v2230_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.contradiction", module = "Init.Tactics")] pub c_l_lean_parser_tactic_contradiction "Lean.Parser.Tactic.contradiction" = {
        let v2232_x_1 = 0u8;
        let v2232_x_2 = c_l_lean_parser_tactic_contradiction_closed_0();
        let v2233_x_1 = ctor(6, [v2232_x_2.clone()], 1).u8(0, v2232_x_1).finish();
        let v2233_x_2 = nat(1024);
        let v2231_x_1 = c_l_lean_parser_tactic_contradiction_closed_0();
        let v2231_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2231_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2231_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2233_x_3 = f_l_lean_name_mkstr4(v2231_x_4.clone(), v2231_x_3.clone(), v2231_x_2.clone(), v2231_x_1.clone());
        ctor(3, [v2233_x_3.clone(), v2233_x_2.clone(), v2233_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_contradiction_closed_0 "Lean.Parser.Tactic.contradiction._closed_0" = { s("contradiction") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.dbgTrace", module = "Init.Tactics")] pub c_l_lean_parser_tactic_dbgtrace "Lean.Parser.Tactic.dbgTrace" = {
        let v2713_x_1 = c_l_lean_parser_tactic_tracemessage_closed_6();
        let v2712_x_1 = 0u8;
        let v2712_x_2 = s("dbg_trace ");
        let v2713_x_2 = ctor(6, [v2712_x_2.clone()], 1).u8(0, v2712_x_1).finish();
        let v2713_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2714_x_1 = ctor(2, [v2713_x_3.clone(), v2713_x_2.clone(), v2713_x_1.clone()], 0).finish();
        let v2714_x_2 = nat(1022);
        let v2710_x_1 = s("dbgTrace");
        let v2710_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2710_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2710_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2714_x_3 = f_l_lean_name_mkstr4(v2710_x_4.clone(), v2710_x_3.clone(), v2710_x_2.clone(), v2710_x_1.clone());
        ctor(3, [v2714_x_3.clone(), v2714_x_2.clone(), v2714_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.decide", module = "Init.Tactics")] pub c_l_lean_parser_tactic_decide "Lean.Parser.Tactic.decide" = {
        let v2720_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2719_x_1 = 0u8;
        let v2719_x_2 = c_l_lean_parser_tactic_decide_closed_0();
        let v2720_x_2 = ctor(6, [v2719_x_2.clone()], 1).u8(0, v2719_x_1).finish();
        let v2720_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2721_x_1 = ctor(2, [v2720_x_3.clone(), v2720_x_2.clone(), v2720_x_1.clone()], 0).finish();
        let v2721_x_2 = nat(1022);
        let v2718_x_1 = c_l_lean_parser_tactic_decide_closed_0();
        let v2718_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2718_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2718_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2721_x_3 = f_l_lean_name_mkstr4(v2718_x_4.clone(), v2718_x_3.clone(), v2718_x_2.clone(), v2718_x_1.clone());
        ctor(3, [v2721_x_3.clone(), v2721_x_2.clone(), v2721_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.decide_cbv", module = "Init.Tactics")] pub c_l_lean_parser_tactic_decide_cbv "Lean.Parser.Tactic.decide_cbv" = {
        let v2716_x_1 = 0u8;
        let v2716_x_2 = c_l_lean_parser_tactic_decide_cbv_closed_0();
        let v2717_x_1 = ctor(6, [v2716_x_2.clone()], 1).u8(0, v2716_x_1).finish();
        let v2717_x_2 = nat(1024);
        let v2715_x_1 = c_l_lean_parser_tactic_decide_cbv_closed_0();
        let v2715_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2715_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2715_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2717_x_3 = f_l_lean_name_mkstr4(v2715_x_4.clone(), v2715_x_3.clone(), v2715_x_2.clone(), v2715_x_1.clone());
        ctor(3, [v2717_x_3.clone(), v2717_x_2.clone(), v2717_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_decide_cbv_closed_0 "Lean.Parser.Tactic.decide_cbv._closed_0" = { s("decide_cbv") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_decide_closed_0 "Lean.Parser.Tactic.decide._closed_0" = { s("decide") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.epr", module = "Init.Tactics")] pub c_l_lean_parser_tactic_epr "Lean.Parser.Tactic.epr" = {
        let x_1 = c_l_lean_parser_tactic_optconfig();
        let x_2 = ctor(6, [c_l_lean_parser_tactic_epr_closed_0()], 1).u8(0, 0u8).finish();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let binary = ctor(2, [x_3, x_2, x_1], 0).finish();
        let kind = f_l_lean_name_mkstr4(
            c_l_lean_parser_tactic_posconfigitem_closed_1(),
            c_l_lean_parser_tactic_posconfigitem_closed_2(),
            c_l_lean_parser_tactic_posconfigitem_closed_3(),
            c_l_lean_parser_tactic_epr_closed_0(),
        );
        ctor(3, [kind, nat(1022), binary], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_epr_closed_0 "Lean.Parser.Tactic.epr._closed_0" = { s("epr") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.delta", module = "Init.Tactics")] pub c_l_lean_parser_tactic_delta "Lean.Parser.Tactic.delta" = {
        let v2726_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v2725_x_1 = c_l_lean_parser_tactic_delta_closed_4();
        let v2723_x_1 = 0u8;
        let v2723_x_2 = c_l_lean_parser_tactic_delta_closed_0();
        let v2725_x_2 = ctor(6, [v2723_x_2.clone()], 1).u8(0, v2723_x_1).finish();
        let v2725_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2726_x_2 = ctor(2, [v2725_x_3.clone(), v2725_x_2.clone(), v2725_x_1.clone()], 0).finish();
        let v2726_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2727_x_1 = ctor(2, [v2726_x_3.clone(), v2726_x_2.clone(), v2726_x_1.clone()], 0).finish();
        let v2727_x_2 = nat(1022);
        let v2722_x_1 = c_l_lean_parser_tactic_delta_closed_0();
        let v2722_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2722_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2722_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2727_x_3 = f_l_lean_name_mkstr4(v2722_x_4.clone(), v2722_x_3.clone(), v2722_x_2.clone(), v2722_x_1.clone());
        ctor(3, [v2727_x_3.clone(), v2727_x_2.clone(), v2727_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_delta_closed_0 "Lean.Parser.Tactic.delta._closed_0" = { s("delta") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_delta_closed_4 "Lean.Parser.Tactic.delta._closed_4" = {
        let v2724_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let v2724_x_2 = c_l_lean_parser_tactic_intro_closed_7();
        let v2724_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_1 = ctor(2, [v2724_x_3.clone(), v2724_x_2.clone(), v2724_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_revert_closed_4();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.discharger", module = "Init.Tactics")] pub c_l_lean_parser_tactic_discharger "Lean.Parser.Tactic.discharger" = {
        let v2734_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_35();
        let v2733_x_1 = c_l_lean_parser_tactic_paren_closed_3();
        let v2732_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_24();
        let v2729_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_19();
        let v2729_x_2 = c_l_lean_parser_tactic_locationtype_closed_3();
        let v2730_x_1 = ctor(1, [v2729_x_2.clone(), v2729_x_1.clone()], 0).finish();
        let v2730_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_5();
        let v2730_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2731_x_1 = ctor(2, [v2730_x_3.clone(), v2730_x_2.clone(), v2730_x_1.clone()], 0).finish();
        let v2731_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_3();
        let v2732_x_2 = ctor(1, [v2731_x_2.clone(), v2731_x_1.clone()], 0).finish();
        let v2732_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2733_x_2 = ctor(2, [v2732_x_3.clone(), v2732_x_2.clone(), v2732_x_1.clone()], 0).finish();
        let v2733_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2734_x_2 = ctor(2, [v2733_x_3.clone(), v2733_x_2.clone(), v2733_x_1.clone()], 0).finish();
        let v2734_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2735_x_1 = ctor(2, [v2734_x_3.clone(), v2734_x_2.clone(), v2734_x_1.clone()], 0).finish();
        let v2728_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_10();
        let v2728_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2728_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2728_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2735_x_2 = f_l_lean_name_mkstr4(v2728_x_4.clone(), v2728_x_3.clone(), v2728_x_2.clone(), v2728_x_1.clone());
        let v2735_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_10();
        ctor(9, [v2735_x_3.clone(), v2735_x_2.clone(), v2735_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.done", module = "Init.Tactics")] pub c_l_lean_parser_tactic_done "Lean.Parser.Tactic.done" = {
        let v2737_x_1 = 0u8;
        let v2737_x_2 = c_l_lean_parser_tactic_done_closed_0();
        let v2738_x_1 = ctor(6, [v2737_x_2.clone()], 1).u8(0, v2737_x_1).finish();
        let v2738_x_2 = nat(1024);
        let v2736_x_1 = c_l_lean_parser_tactic_done_closed_0();
        let v2736_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2736_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2736_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2738_x_3 = f_l_lean_name_mkstr4(v2736_x_4.clone(), v2736_x_3.clone(), v2736_x_2.clone(), v2736_x_1.clone());
        ctor(3, [v2738_x_3.clone(), v2738_x_2.clone(), v2738_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_done_closed_0 "Lean.Parser.Tactic.done._closed_0" = { s("done") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.dsimp", module = "Init.Tactics")] pub c_l_lean_parser_tactic_dsimp "Lean.Parser.Tactic.dsimp" = {
        let v2745_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v2744_x_1 = c_l_lean_parser_tactic_simpall_closed_11();
        let v2743_x_1 = c_l_lean_parser_tactic_simp_closed_8();
        let v2742_x_1 = c_l_lean_parser_tactic_simp_closed_4();
        let v2741_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2740_x_1 = 0u8;
        let v2740_x_2 = c_l_lean_parser_tactic_dsimp_closed_0();
        let v2741_x_2 = ctor(6, [v2740_x_2.clone()], 1).u8(0, v2740_x_1).finish();
        let v2741_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2742_x_2 = ctor(2, [v2741_x_3.clone(), v2741_x_2.clone(), v2741_x_1.clone()], 0).finish();
        let v2742_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2743_x_2 = ctor(2, [v2742_x_3.clone(), v2742_x_2.clone(), v2742_x_1.clone()], 0).finish();
        let v2743_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2744_x_2 = ctor(2, [v2743_x_3.clone(), v2743_x_2.clone(), v2743_x_1.clone()], 0).finish();
        let v2744_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2745_x_2 = ctor(2, [v2744_x_3.clone(), v2744_x_2.clone(), v2744_x_1.clone()], 0).finish();
        let v2745_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2746_x_1 = ctor(2, [v2745_x_3.clone(), v2745_x_2.clone(), v2745_x_1.clone()], 0).finish();
        let v2746_x_2 = nat(1022);
        let v2739_x_1 = c_l_lean_parser_tactic_dsimp_closed_0();
        let v2739_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2739_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2739_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2746_x_3 = f_l_lean_name_mkstr4(v2739_x_4.clone(), v2739_x_3.clone(), v2739_x_2.clone(), v2739_x_1.clone());
        ctor(3, [v2746_x_3.clone(), v2746_x_2.clone(), v2746_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_dsimp_closed_0 "Lean.Parser.Tactic.dsimp._closed_0" = { s("dsimp") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.dsimpArg", module = "Init.Tactics")] pub c_l_lean_parser_tactic_dsimparg "Lean.Parser.Tactic.dsimpArg" = { c_l_lean_parser_tactic_simp_closed_10() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.dsimpArgs", module = "Init.Tactics")] pub c_l_lean_parser_tactic_dsimpargs "Lean.Parser.Tactic.dsimpArgs" = {
        let v2750_x_1 = c_l_lean_parser_tactic_rwruleseq_closed_11();
        let v2748_x_1 = 1u8;
        let v2748_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let v2748_x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let v2748_x_4 = c_l_lean_parser_tactic_dsimparg();
        let v2749_x_1 = ctor(10, [v2748_x_4.clone(), v2748_x_3.clone(), v2748_x_2.clone()], 1).u8(0, v2748_x_1).finish();
        let v2749_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_3();
        let v2749_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2750_x_2 = ctor(2, [v2749_x_3.clone(), v2749_x_2.clone(), v2749_x_1.clone()], 0).finish();
        let v2750_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2751_x_1 = ctor(2, [v2750_x_3.clone(), v2750_x_2.clone(), v2750_x_1.clone()], 0).finish();
        let v2747_x_1 = c_l_lean_parser_tactic_dsimpargs_closed_0();
        let v2747_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2747_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2747_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2751_x_2 = f_l_lean_name_mkstr4(v2747_x_4.clone(), v2747_x_3.clone(), v2747_x_2.clone(), v2747_x_1.clone());
        let v2751_x_3 = c_l_lean_parser_tactic_dsimpargs_closed_0();
        ctor(9, [v2751_x_3.clone(), v2751_x_2.clone(), v2751_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_dsimpargs_closed_0 "Lean.Parser.Tactic.dsimpArgs._closed_0" = { s("dsimpArgs") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.dsimpTrace", module = "Init.Tactics")] pub c_l_lean_parser_tactic_dsimptrace "Lean.Parser.Tactic.dsimpTrace" = {
        let v2757_x_1 = c_l_lean_parser_tactic_dsimptraceargsrest();
        let v2756_x_1 = c_l_lean_parser_tactic_simptrace_closed_6();
        let v2755_x_1 = 0u8;
        let v2755_x_2 = s("dsimp?");
        let v2756_x_2 = ctor(6, [v2755_x_2.clone()], 1).u8(0, v2755_x_1).finish();
        let v2756_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2757_x_2 = ctor(2, [v2756_x_3.clone(), v2756_x_2.clone(), v2756_x_1.clone()], 0).finish();
        let v2757_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2758_x_1 = ctor(2, [v2757_x_3.clone(), v2757_x_2.clone(), v2757_x_1.clone()], 0).finish();
        let v2758_x_2 = nat(1022);
        let v2753_x_1 = s("dsimpTrace");
        let v2753_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2753_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2753_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2758_x_3 = f_l_lean_name_mkstr4(v2753_x_4.clone(), v2753_x_3.clone(), v2753_x_2.clone(), v2753_x_1.clone());
        ctor(3, [v2758_x_3.clone(), v2758_x_2.clone(), v2758_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.dsimpTraceArgsRest", module = "Init.Tactics")] pub c_l_lean_parser_tactic_dsimptraceargsrest "Lean.Parser.Tactic.dsimpTraceArgsRest" = {
        let v2763_x_1 = c_l_lean_parser_tactic_dsimptraceargsrest_closed_5();
        let v2761_x_1 = c_l_lean_parser_tactic_simpalltraceargsrest_closed_2();
        let v2760_x_1 = c_l_lean_parser_tactic_simp_closed_8();
        let v2760_x_2 = c_l_lean_parser_tactic_optconfig();
        let v2760_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2761_x_2 = ctor(2, [v2760_x_3.clone(), v2760_x_2.clone(), v2760_x_1.clone()], 0).finish();
        let v2761_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2763_x_2 = ctor(2, [v2761_x_3.clone(), v2761_x_2.clone(), v2761_x_1.clone()], 0).finish();
        let v2763_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2764_x_1 = ctor(2, [v2763_x_3.clone(), v2763_x_2.clone(), v2763_x_1.clone()], 0).finish();
        let v2759_x_1 = c_l_lean_parser_tactic_dsimptraceargsrest_closed_0();
        let v2759_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2759_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2759_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2764_x_2 = f_l_lean_name_mkstr4(v2759_x_4.clone(), v2759_x_3.clone(), v2759_x_2.clone(), v2759_x_1.clone());
        let v2764_x_3 = c_l_lean_parser_tactic_dsimptraceargsrest_closed_0();
        ctor(9, [v2764_x_3.clone(), v2764_x_2.clone(), v2764_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_dsimptraceargsrest_closed_0 "Lean.Parser.Tactic.dsimpTraceArgsRest._closed_0" = { s("dsimpTraceArgsRest") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_dsimptraceargsrest_closed_5 "Lean.Parser.Tactic.dsimpTraceArgsRest._closed_5" = {
        let v2762_x_1 = c_l_lean_parser_tactic_location();
        let v2762_x_2 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let v2762_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_1 = ctor(2, [v2762_x_3.clone(), v2762_x_2.clone(), v2762_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.elimTarget", module = "Init.Tactics")] pub c_l_lean_parser_tactic_elimtarget "Lean.Parser.Tactic.elimTarget" = {
        let v2769_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v2766_x_1 = c_l_lean_parser_tactic_clearvaluehyp_closed_6();
        let v2766_x_2 = G_L_LEAN_BINDERIDENT.get().clone();
        let v2766_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2767_x_1 = ctor(2, [v2766_x_3.clone(), v2766_x_2.clone(), v2766_x_1.clone()], 0).finish();
        let v2767_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_3();
        let v2768_x_1 = ctor(1, [v2767_x_2.clone(), v2767_x_1.clone()], 0).finish();
        let v2768_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v2769_x_2 = ctor(1, [v2768_x_2.clone(), v2768_x_1.clone()], 0).finish();
        let v2769_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2770_x_1 = ctor(2, [v2769_x_3.clone(), v2769_x_2.clone(), v2769_x_1.clone()], 0).finish();
        let v2765_x_1 = c_l_lean_parser_tactic_elimtarget_closed_0();
        let v2765_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2765_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2765_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2770_x_2 = f_l_lean_name_mkstr4(v2765_x_4.clone(), v2765_x_3.clone(), v2765_x_2.clone(), v2765_x_1.clone());
        let v2770_x_3 = c_l_lean_parser_tactic_elimtarget_closed_0();
        ctor(9, [v2770_x_3.clone(), v2770_x_2.clone(), v2770_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_elimtarget_closed_0 "Lean.Parser.Tactic.elimTarget._closed_0" = { s("elimTarget") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.eqRefl", module = "Init.Tactics")] pub c_l_lean_parser_tactic_eqrefl "Lean.Parser.Tactic.eqRefl" = {
        let v2774_x_1 = 0u8;
        let v2774_x_2 = s("eq_refl");
        let v2775_x_1 = ctor(6, [v2774_x_2.clone()], 1).u8(0, v2774_x_1).finish();
        let v2775_x_2 = nat(1024);
        let v2772_x_1 = s("eqRefl");
        let v2772_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2772_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2772_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2775_x_3 = f_l_lean_name_mkstr4(v2772_x_4.clone(), v2772_x_3.clone(), v2772_x_2.clone(), v2772_x_1.clone());
        ctor(3, [v2775_x_3.clone(), v2775_x_2.clone(), v2775_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.exact", module = "Init.Tactics")] pub c_l_lean_parser_tactic_exact "Lean.Parser.Tactic.exact" = {
        let v2780_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v2779_x_1 = 0u8;
        let v2779_x_2 = s("exact ");
        let v2780_x_2 = ctor(6, [v2779_x_2.clone()], 1).u8(0, v2779_x_1).finish();
        let v2780_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2781_x_1 = ctor(2, [v2780_x_3.clone(), v2780_x_2.clone(), v2780_x_1.clone()], 0).finish();
        let v2781_x_2 = nat(1022);
        let v2777_x_1 = s("exact");
        let v2777_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2777_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2777_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2781_x_3 = f_l_lean_name_mkstr4(v2777_x_4.clone(), v2777_x_3.clone(), v2777_x_2.clone(), v2777_x_1.clone());
        ctor(3, [v2781_x_3.clone(), v2781_x_2.clone(), v2781_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.exact?", module = "Init.Tactics")] pub c_l_lean_parser_tactic_exact_x3f "Lean.Parser.Tactic.exact?" = {
        let v2786_x_1 = 0u8;
        let v2786_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let v2786_x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let v2785_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let v2785_x_2 = c_l_lean_parser_tactic_optconfig_closed_6();
        let v2785_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2786_x_4 = ctor(2, [v2785_x_3.clone(), v2785_x_2.clone(), v2785_x_1.clone()], 0).finish();
        let v2787_x_1 = ctor(11, [v2786_x_4.clone(), v2786_x_3.clone(), v2786_x_2.clone()], 1).u8(0, v2786_x_1).finish();
        let v2787_x_2 = c_l_lean_parser_tactic_simpaargsrest_closed_8();
        let v2787_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2788_x_1 = ctor(2, [v2787_x_3.clone(), v2787_x_2.clone(), v2787_x_1.clone()], 0).finish();
        let v2788_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v2789_x_1 = ctor(1, [v2788_x_2.clone(), v2788_x_1.clone()], 0).finish();
        let v2784_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2783_x_1 = 0u8;
        let v2783_x_2 = c_l_lean_parser_tactic_exact_x3f_closed_0();
        let v2784_x_2 = ctor(6, [v2783_x_2.clone()], 1).u8(0, v2783_x_1).finish();
        let v2784_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2789_x_2 = ctor(2, [v2784_x_3.clone(), v2784_x_2.clone(), v2784_x_1.clone()], 0).finish();
        let v2789_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2790_x_1 = ctor(2, [v2789_x_3.clone(), v2789_x_2.clone(), v2789_x_1.clone()], 0).finish();
        let v2790_x_2 = nat(1022);
        let v2782_x_1 = c_l_lean_parser_tactic_exact_x3f_closed_0();
        let v2782_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2782_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2782_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2790_x_3 = f_l_lean_name_mkstr4(v2782_x_4.clone(), v2782_x_3.clone(), v2782_x_2.clone(), v2782_x_1.clone());
        ctor(3, [v2790_x_3.clone(), v2790_x_2.clone(), v2790_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_exact_x3f_closed_0 "Lean.Parser.Tactic.exact?._closed_0" = { s("exact?") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.exposeNames", module = "Init.Tactics")] pub c_l_lean_parser_tactic_exposenames "Lean.Parser.Tactic.exposeNames" = {
        let v2794_x_1 = 0u8;
        let v2794_x_2 = s("expose_names");
        let v2795_x_1 = ctor(6, [v2794_x_2.clone()], 1).u8(0, v2794_x_1).finish();
        let v2795_x_2 = nat(1024);
        let v2792_x_1 = s("exposeNames");
        let v2792_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2792_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2792_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2795_x_3 = f_l_lean_name_mkstr4(v2792_x_4.clone(), v2792_x_3.clone(), v2792_x_2.clone(), v2792_x_1.clone());
        ctor(3, [v2795_x_3.clone(), v2795_x_2.clone(), v2795_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.extractLets", module = "Init.Tactics")] pub c_l_lean_parser_tactic_extractlets "Lean.Parser.Tactic.extractLets" = {
        let v2803_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v2802_x_1 = c_l_lean_parser_tactic_intros_closed_8();
        let v2801_x_1 = c_l_lean_parser_tactic_optconfig();
        let v2800_x_1 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let v2799_x_1 = 0u8;
        let v2799_x_2 = s("extract_lets");
        let v2800_x_2 = ctor(6, [v2799_x_2.clone()], 1).u8(0, v2799_x_1).finish();
        let v2800_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2801_x_2 = ctor(2, [v2800_x_3.clone(), v2800_x_2.clone(), v2800_x_1.clone()], 0).finish();
        let v2801_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2802_x_2 = ctor(2, [v2801_x_3.clone(), v2801_x_2.clone(), v2801_x_1.clone()], 0).finish();
        let v2802_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2803_x_2 = ctor(2, [v2802_x_3.clone(), v2802_x_2.clone(), v2802_x_1.clone()], 0).finish();
        let v2803_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2804_x_1 = ctor(2, [v2803_x_3.clone(), v2803_x_2.clone(), v2803_x_1.clone()], 0).finish();
        let v2804_x_2 = nat(1022);
        let v2797_x_1 = s("extractLets");
        let v2797_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2797_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2797_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2804_x_3 = f_l_lean_name_mkstr4(v2797_x_4.clone(), v2797_x_3.clone(), v2797_x_2.clone(), v2797_x_1.clone());
        ctor(3, [v2804_x_3.clone(), v2804_x_2.clone(), v2804_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.fail", module = "Init.Tactics")] pub c_l_lean_parser_tactic_fail "Lean.Parser.Tactic.fail" = {
        let v2807_x_1 = c_l_lean_parser_tactic_tracemessage_closed_6();
        let v2807_x_2 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let v2807_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2808_x_1 = ctor(2, [v2807_x_3.clone(), v2807_x_2.clone(), v2807_x_1.clone()], 0).finish();
        let v2808_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v2809_x_1 = ctor(1, [v2808_x_2.clone(), v2808_x_1.clone()], 0).finish();
        let v2806_x_1 = 0u8;
        let v2806_x_2 = c_l_lean_parser_tactic_fail_closed_0();
        let v2809_x_2 = ctor(6, [v2806_x_2.clone()], 1).u8(0, v2806_x_1).finish();
        let v2809_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2810_x_1 = ctor(2, [v2809_x_3.clone(), v2809_x_2.clone(), v2809_x_1.clone()], 0).finish();
        let v2810_x_2 = nat(1022);
        let v2805_x_1 = c_l_lean_parser_tactic_fail_closed_0();
        let v2805_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2805_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2805_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2810_x_3 = f_l_lean_name_mkstr4(v2805_x_4.clone(), v2805_x_3.clone(), v2805_x_2.clone(), v2805_x_1.clone());
        ctor(3, [v2810_x_3.clone(), v2810_x_2.clone(), v2810_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_fail_closed_0 "Lean.Parser.Tactic.fail._closed_0" = { s("fail") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.failIfSuccess", module = "Init.Tactics")] pub c_l_lean_parser_tactic_failifsuccess "Lean.Parser.Tactic.failIfSuccess" = {
        let v2815_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v2814_x_1 = 0u8;
        let v2814_x_2 = s("fail_if_success ");
        let v2815_x_2 = ctor(6, [v2814_x_2.clone()], 1).u8(0, v2814_x_1).finish();
        let v2815_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2816_x_1 = ctor(2, [v2815_x_3.clone(), v2815_x_2.clone(), v2815_x_1.clone()], 0).finish();
        let v2816_x_2 = nat(1022);
        let v2812_x_1 = s("failIfSuccess");
        let v2812_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2812_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2812_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2816_x_3 = f_l_lean_name_mkstr4(v2812_x_4.clone(), v2812_x_3.clone(), v2812_x_2.clone(), v2812_x_1.clone());
        ctor(3, [v2816_x_3.clone(), v2816_x_2.clone(), v2816_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.falseOrByContra", module = "Init.Tactics")] pub c_l_lean_parser_tactic_falseorbycontra "Lean.Parser.Tactic.falseOrByContra" = {
        let v2820_x_1 = 0u8;
        let v2820_x_2 = s("false_or_by_contra");
        let v2821_x_1 = ctor(6, [v2820_x_2.clone()], 1).u8(0, v2820_x_1).finish();
        let v2821_x_2 = nat(1024);
        let v2818_x_1 = s("falseOrByContra");
        let v2818_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2818_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2818_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2821_x_3 = f_l_lean_name_mkstr4(v2818_x_4.clone(), v2818_x_3.clone(), v2818_x_2.clone(), v2818_x_1.clone());
        ctor(3, [v2821_x_3.clone(), v2821_x_2.clone(), v2821_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.first", module = "Init.Tactics")] pub c_l_lean_parser_tactic_first "Lean.Parser.Tactic.first" = {
        let v2833_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v2832_x_1 = c_l_lean_parser_tactic_first_closed_19();
        let v2829_x_1 = c_l_lean_parser_tactic_first_closed_16();
        let v2829_x_2 = c_l_lean_parser_tactic_first_closed_13();
        let v2829_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2832_x_2 = ctor(2, [v2829_x_3.clone(), v2829_x_2.clone(), v2829_x_1.clone()], 0).finish();
        let v2832_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2833_x_2 = ctor(2, [v2832_x_3.clone(), v2832_x_2.clone(), v2832_x_1.clone()], 0).finish();
        let v2833_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2834_x_1 = ctor(2, [v2833_x_3.clone(), v2833_x_2.clone(), v2833_x_1.clone()], 0).finish();
        let v2834_x_2 = c_l_lean_parser_tactic_first_closed_7();
        let v2835_x_1 = ctor(1, [v2834_x_2.clone(), v2834_x_1.clone()], 0).finish();
        let v2835_x_2 = c_l_lean_parser_tactic_revert_closed_4();
        let v2836_x_1 = ctor(1, [v2835_x_2.clone(), v2835_x_1.clone()], 0).finish();
        let v2836_x_2 = c_l_lean_parser_tactic_first_closed_5();
        let v2837_x_1 = ctor(1, [v2836_x_2.clone(), v2836_x_1.clone()], 0).finish();
        let v2839_x_1 = 0u8;
        let v2839_x_2 = s("first ");
        let v2837_x_2 = ctor(6, [v2839_x_2.clone()], 1).u8(0, v2839_x_1).finish();
        let v2837_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2838_x_1 = ctor(2, [v2837_x_3.clone(), v2837_x_2.clone(), v2837_x_1.clone()], 0).finish();
        let v2838_x_2 = nat(1022);
        let v2823_x_1 = s("first");
        let v2823_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2823_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2823_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2838_x_3 = f_l_lean_name_mkstr4(v2823_x_4.clone(), v2823_x_3.clone(), v2823_x_2.clone(), v2823_x_1.clone());
        ctor(3, [v2838_x_3.clone(), v2838_x_2.clone(), v2838_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_first_closed_13 "Lean.Parser.Tactic.first._closed_13" = {
        let v2825_x_1 = s("ppLine");
        let v2826_x_1 = f_l_lean_name_mkstr1(v2825_x_1.clone());
        let x_1 = ctor(0, [v2826_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_first_closed_9();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_first_closed_16 "Lean.Parser.Tactic.first._closed_16" = {
        let v2828_x_1 = s("colGe");
        let x_1 = f_l_lean_name_mkstr1(v2828_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_first_closed_19 "Lean.Parser.Tactic.first._closed_19" = { let x_1 = s("| "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_first_closed_5 "Lean.Parser.Tactic.first._closed_5" = { let x_1 = s("withPosition"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_first_closed_7 "Lean.Parser.Tactic.first._closed_7" = { let x_1 = s("group"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_first_closed_9 "Lean.Parser.Tactic.first._closed_9" = { let x_1 = s("ppDedent"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.focus", module = "Init.Tactics")] pub c_l_lean_parser_tactic_focus "Lean.Parser.Tactic.focus" = {
        let v2853_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v2852_x_1 = 0u8;
        let v2852_x_2 = s("focus ");
        let v2853_x_2 = ctor(6, [v2852_x_2.clone()], 1).u8(0, v2852_x_1).finish();
        let v2853_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2854_x_1 = ctor(2, [v2853_x_3.clone(), v2853_x_2.clone(), v2853_x_1.clone()], 0).finish();
        let v2854_x_2 = nat(1022);
        let v2850_x_1 = s("focus");
        let v2850_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2850_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2850_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2854_x_3 = f_l_lean_name_mkstr4(v2850_x_4.clone(), v2850_x_3.clone(), v2850_x_2.clone(), v2850_x_1.clone());
        ctor(3, [v2854_x_3.clone(), v2854_x_2.clone(), v2854_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.funCases", module = "Init.Tactics")] pub c_l_lean_parser_tactic_funcases "Lean.Parser.Tactic.funCases" = {
        let v2873_x_1 = c_l_lean_parser_tactic_induction_closed_12();
        let v2872_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v2871_x_1 = 0u8;
        let v2871_x_2 = s("fun_cases ");
        let v2872_x_2 = ctor(6, [v2871_x_2.clone()], 1).u8(0, v2871_x_1).finish();
        let v2872_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2873_x_2 = ctor(2, [v2872_x_3.clone(), v2872_x_2.clone(), v2872_x_1.clone()], 0).finish();
        let v2873_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2874_x_1 = ctor(2, [v2873_x_3.clone(), v2873_x_2.clone(), v2873_x_1.clone()], 0).finish();
        let v2874_x_2 = nat(1022);
        let v2869_x_1 = s("funCases");
        let v2869_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2869_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2869_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2874_x_3 = f_l_lean_name_mkstr4(v2869_x_4.clone(), v2869_x_3.clone(), v2869_x_2.clone(), v2869_x_1.clone());
        ctor(3, [v2874_x_3.clone(), v2874_x_2.clone(), v2874_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.funInduction", module = "Init.Tactics")] pub c_l_lean_parser_tactic_funinduction "Lean.Parser.Tactic.funInduction" = {
        let v2881_x_1 = c_l_lean_parser_tactic_induction_closed_12();
        let v2880_x_1 = c_l_lean_parser_tactic_induction_closed_10();
        let v2879_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v2878_x_1 = 0u8;
        let v2878_x_2 = s("fun_induction ");
        let v2879_x_2 = ctor(6, [v2878_x_2.clone()], 1).u8(0, v2878_x_1).finish();
        let v2879_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2880_x_2 = ctor(2, [v2879_x_3.clone(), v2879_x_2.clone(), v2879_x_1.clone()], 0).finish();
        let v2880_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2881_x_2 = ctor(2, [v2880_x_3.clone(), v2880_x_2.clone(), v2880_x_1.clone()], 0).finish();
        let v2881_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2882_x_1 = ctor(2, [v2881_x_3.clone(), v2881_x_2.clone(), v2881_x_1.clone()], 0).finish();
        let v2882_x_2 = nat(1022);
        let v2876_x_1 = s("funInduction");
        let v2876_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2876_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2876_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2882_x_3 = f_l_lean_name_mkstr4(v2876_x_4.clone(), v2876_x_3.clone(), v2876_x_2.clone(), v2876_x_1.clone());
        ctor(3, [v2882_x_3.clone(), v2882_x_2.clone(), v2882_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.generalize", module = "Init.Tactics")] pub c_l_lean_parser_tactic_generalize "Lean.Parser.Tactic.generalize" = {
        let v2889_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v2887_x_1 = 0u8;
        let v2887_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let v2887_x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let v2887_x_4 = c_l_lean_parser_tactic_generalizearg();
        let v2888_x_1 = ctor(11, [v2887_x_4.clone(), v2887_x_3.clone(), v2887_x_2.clone()], 1).u8(0, v2887_x_1).finish();
        let v2886_x_1 = 0u8;
        let v2886_x_2 = s("generalize ");
        let v2888_x_2 = ctor(6, [v2886_x_2.clone()], 1).u8(0, v2886_x_1).finish();
        let v2888_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2889_x_2 = ctor(2, [v2888_x_3.clone(), v2888_x_2.clone(), v2888_x_1.clone()], 0).finish();
        let v2889_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2890_x_1 = ctor(2, [v2889_x_3.clone(), v2889_x_2.clone(), v2889_x_1.clone()], 0).finish();
        let v2890_x_2 = nat(1022);
        let v2884_x_1 = s("generalize");
        let v2884_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2884_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2884_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2890_x_3 = f_l_lean_name_mkstr4(v2884_x_4.clone(), v2884_x_3.clone(), v2884_x_2.clone(), v2884_x_1.clone());
        ctor(3, [v2890_x_3.clone(), v2890_x_2.clone(), v2890_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.generalizeArg", module = "Init.Tactics")] pub c_l_lean_parser_tactic_generalizearg "Lean.Parser.Tactic.generalizeArg" = {
        let v2897_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let v2896_x_1 = c_l_lean_parser_tactic_clearvaluehyp_closed_11();
        let v2895_x_1 = c_l_lean_parser_tactic_clearvaluehyp_closed_8();
        let v2892_x_1 = c_l_lean_parser_tactic_clearvaluehyp_closed_6();
        let v2892_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let v2892_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2893_x_1 = ctor(2, [v2892_x_3.clone(), v2892_x_2.clone(), v2892_x_1.clone()], 0).finish();
        let v2893_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_3();
        let v2894_x_1 = ctor(1, [v2893_x_2.clone(), v2893_x_1.clone()], 0).finish();
        let v2894_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v2895_x_2 = ctor(1, [v2894_x_2.clone(), v2894_x_1.clone()], 0).finish();
        let v2895_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2896_x_2 = ctor(2, [v2895_x_3.clone(), v2895_x_2.clone(), v2895_x_1.clone()], 0).finish();
        let v2896_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2897_x_2 = ctor(2, [v2896_x_3.clone(), v2896_x_2.clone(), v2896_x_1.clone()], 0).finish();
        let v2897_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v2898_x_1 = ctor(2, [v2897_x_3.clone(), v2897_x_2.clone(), v2897_x_1.clone()], 0).finish();
        let v2891_x_1 = c_l_lean_parser_tactic_generalizearg_closed_0();
        let v2891_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v2891_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v2891_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v2898_x_2 = f_l_lean_name_mkstr4(v2891_x_4.clone(), v2891_x_3.clone(), v2891_x_2.clone(), v2891_x_1.clone());
        let v2898_x_3 = c_l_lean_parser_tactic_generalizearg_closed_0();
        ctor(9, [v2898_x_3.clone(), v2898_x_2.clone(), v2898_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_generalizearg_closed_0 "Lean.Parser.Tactic.generalizeArg._closed_0" = { s("generalizeArg") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.impossible", module = "Init.Tactics")] pub c_l_lean_parser_tactic_impossible "Lean.Parser.Tactic.impossible" = {
        let v3638_x_1 = c_l_lean_parser_tactic_classical_closed_3();
        let v3636_x_1 = s(" by ");
        let v3637_x_1 = ctor(5, [v3636_x_1.clone()], 0).finish();
        let v3634_x_1 = c_l_lean_parser_tactic_optconfig();
        let v3633_x_1 = 0u8;
        let v3633_x_2 = c_l_lean_parser_tactic_impossible_closed_0();
        let v3634_x_2 = ctor(6, [v3633_x_2.clone()], 1).u8(0, v3633_x_1).finish();
        let v3634_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3637_x_2 = ctor(2, [v3634_x_3.clone(), v3634_x_2.clone(), v3634_x_1.clone()], 0).finish();
        let v3637_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3638_x_2 = ctor(2, [v3637_x_3.clone(), v3637_x_2.clone(), v3637_x_1.clone()], 0).finish();
        let v3638_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3639_x_1 = ctor(2, [v3638_x_3.clone(), v3638_x_2.clone(), v3638_x_1.clone()], 0).finish();
        let v3639_x_2 = nat(1022);
        let v3632_x_1 = c_l_lean_parser_tactic_impossible_closed_0();
        let v3632_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3632_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3632_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3639_x_3 = f_l_lean_name_mkstr4(v3632_x_4.clone(), v3632_x_3.clone(), v3632_x_2.clone(), v3632_x_1.clone());
        ctor(3, [v3639_x_3.clone(), v3639_x_2.clone(), v3639_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_impossible_closed_0 "Lean.Parser.Tactic.impossible._closed_0" = { s("impossible") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.induction", module = "Init.Tactics")] pub c_l_lean_parser_tactic_induction "Lean.Parser.Tactic.induction" = {
        let v3643_x_1 = c_l_lean_parser_tactic_induction_closed_12();
        let v3642_x_1 = c_l_lean_parser_tactic_induction_closed_10();
        let v3648_x_1 = c_l_lean_parser_tactic_simpaargsrest_closed_10();
        let v3647_x_1 = c_l_lean_parser_tactic_induction_closed_4();
        let v3646_x_1 = 0u8;
        let v3646_x_2 = s("induction ");
        let v3647_x_2 = ctor(6, [v3646_x_2.clone()], 1).u8(0, v3646_x_1).finish();
        let v3647_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3648_x_2 = ctor(2, [v3647_x_3.clone(), v3647_x_2.clone(), v3647_x_1.clone()], 0).finish();
        let v3648_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3642_x_2 = ctor(2, [v3648_x_3.clone(), v3648_x_2.clone(), v3648_x_1.clone()], 0).finish();
        let v3642_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3643_x_2 = ctor(2, [v3642_x_3.clone(), v3642_x_2.clone(), v3642_x_1.clone()], 0).finish();
        let v3643_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3644_x_1 = ctor(2, [v3643_x_3.clone(), v3643_x_2.clone(), v3643_x_1.clone()], 0).finish();
        let v3644_x_2 = nat(1022);
        let v3641_x_1 = s("induction");
        let v3641_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3641_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3641_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3644_x_3 = f_l_lean_name_mkstr4(v3641_x_4.clone(), v3641_x_3.clone(), v3641_x_2.clone(), v3641_x_1.clone());
        ctor(3, [v3644_x_3.clone(), v3644_x_2.clone(), v3644_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_induction_closed_10 "Lean.Parser.Tactic.induction._closed_10" = {
        let v3651_x_1 = c_l_lean_parser_tactic_revert_closed_5();
        let v3650_x_1 = s(" generalizing");
        let v3651_x_2 = ctor(5, [v3650_x_1.clone()], 0).finish();
        let v3651_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_1 = ctor(2, [v3651_x_3.clone(), v3651_x_2.clone(), v3651_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_induction_closed_12 "Lean.Parser.Tactic.induction._closed_12" = {
        let x_1 = c_l_lean_parser_tactic_inductionalts();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_induction_closed_4 "Lean.Parser.Tactic.induction._closed_4" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let x_4 = c_l_lean_parser_tactic_elimtarget();
        ctor(11, [x_4.clone(), x_3.clone(), x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.inductionAlt", module = "Init.Tactics")] pub c_l_lean_parser_tactic_inductionalt "Lean.Parser.Tactic.inductionAlt" = {
        let v3657_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v3655_x_1 = s("syntheticHole");
        let v3656_x_1 = f_l_lean_name_mkstr1(v3655_x_1.clone());
        let v3657_x_2 = ctor(0, [v3656_x_1.clone()], 0).finish();
        let v3657_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v3658_x_1 = ctor(2, [v3657_x_3.clone(), v3657_x_2.clone(), v3657_x_1.clone()], 0).finish();
        let v3658_x_2 = c_l_lean_parser_tactic_intros_closed_5();
        let v3658_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v3659_x_1 = ctor(2, [v3658_x_3.clone(), v3658_x_2.clone(), v3658_x_1.clone()], 0).finish();
        let v3659_x_2 = c_l_lean_parser_tactic_as_aux_lemma_closed_4();
        let v3659_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3660_x_1 = ctor(2, [v3659_x_3.clone(), v3659_x_2.clone(), v3659_x_1.clone()], 0).finish();
        let v3660_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v3661_x_1 = ctor(1, [v3660_x_2.clone(), v3660_x_1.clone()], 0).finish();
        let v3654_x_1 = c_l_lean_parser_tactic_inductionaltlhs();
        let v3654_x_2 = c_l_lean_parser_tactic_revert_closed_4();
        let v3661_x_2 = ctor(1, [v3654_x_2.clone(), v3654_x_1.clone()], 0).finish();
        let v3661_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3653_x_1 = ctor(2, [v3661_x_3.clone(), v3661_x_2.clone(), v3661_x_1.clone()], 0).finish();
        let v3652_x_1 = c_l_lean_parser_tactic_inductionalt_closed_0();
        let v3652_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3652_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3652_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3653_x_2 = f_l_lean_name_mkstr4(v3652_x_4.clone(), v3652_x_3.clone(), v3652_x_2.clone(), v3652_x_1.clone());
        let v3653_x_3 = c_l_lean_parser_tactic_inductionalt_closed_0();
        ctor(9, [v3653_x_3.clone(), v3653_x_2.clone(), v3653_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_inductionalt_closed_0 "Lean.Parser.Tactic.inductionAlt._closed_0" = { s("inductionAlt") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.inductionAltLHS", module = "Init.Tactics")] pub c_l_lean_parser_tactic_inductionaltlhs "Lean.Parser.Tactic.inductionAltLHS" = {
        let v3675_x_1 = c_l_lean_parser_tactic_intros_closed_6();
        let v3675_x_2 = c_l_lean_parser_tactic_optconfig_closed_6();
        let v3675_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3663_x_1 = ctor(2, [v3675_x_3.clone(), v3675_x_2.clone(), v3675_x_1.clone()], 0).finish();
        let v3663_x_2 = c_l_lean_parser_tactic_optconfig_closed_3();
        let v3664_x_1 = ctor(1, [v3663_x_2.clone(), v3663_x_1.clone()], 0).finish();
        let v3673_x_1 = c_l_lean_parser_tactic_intros_closed_5();
        let v3671_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let v3669_x_1 = s("@");
        let v3670_x_1 = ctor(5, [v3669_x_1.clone()], 0).finish();
        let v3670_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v3671_x_2 = ctor(1, [v3670_x_2.clone(), v3670_x_1.clone()], 0).finish();
        let v3671_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3672_x_1 = ctor(2, [v3671_x_3.clone(), v3671_x_2.clone(), v3671_x_1.clone()], 0).finish();
        let v3672_x_2 = c_l_lean_parser_tactic_first_closed_7();
        let v3673_x_2 = ctor(1, [v3672_x_2.clone(), v3672_x_1.clone()], 0).finish();
        let v3673_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v3674_x_1 = ctor(2, [v3673_x_3.clone(), v3673_x_2.clone(), v3673_x_1.clone()], 0).finish();
        let v3674_x_2 = c_l_lean_parser_tactic_first_closed_19();
        let v3674_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3664_x_2 = ctor(2, [v3674_x_3.clone(), v3674_x_2.clone(), v3674_x_1.clone()], 0).finish();
        let v3664_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3665_x_1 = ctor(2, [v3664_x_3.clone(), v3664_x_2.clone(), v3664_x_1.clone()], 0).finish();
        let v3665_x_2 = c_l_lean_parser_tactic_first_closed_5();
        let v3666_x_1 = ctor(1, [v3665_x_2.clone(), v3665_x_1.clone()], 0).finish();
        let v3666_x_2 = c_l_lean_parser_tactic_first_closed_13();
        let v3666_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3667_x_1 = ctor(2, [v3666_x_3.clone(), v3666_x_2.clone(), v3666_x_1.clone()], 0).finish();
        let v3662_x_1 = c_l_lean_parser_tactic_inductionaltlhs_closed_0();
        let v3662_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3662_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3662_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3667_x_2 = f_l_lean_name_mkstr4(v3662_x_4.clone(), v3662_x_3.clone(), v3662_x_2.clone(), v3662_x_1.clone());
        let v3667_x_3 = c_l_lean_parser_tactic_inductionaltlhs_closed_0();
        ctor(9, [v3667_x_3.clone(), v3667_x_2.clone(), v3667_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_inductionaltlhs_closed_0 "Lean.Parser.Tactic.inductionAltLHS._closed_0" = { s("inductionAltLHS") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.inductionAlts", module = "Init.Tactics")] pub c_l_lean_parser_tactic_inductionalts "Lean.Parser.Tactic.inductionAlts" = {
        let v3680_x_1 = c_l_lean_parser_tactic_inductionalt();
        let v3680_x_2 = c_l_lean_parser_tactic_first_closed_16();
        let v3680_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3681_x_1 = ctor(2, [v3680_x_3.clone(), v3680_x_2.clone(), v3680_x_1.clone()], 0).finish();
        let v3681_x_2 = c_l_lean_parser_tactic_optconfig_closed_3();
        let v3682_x_1 = ctor(1, [v3681_x_2.clone(), v3681_x_1.clone()], 0).finish();
        let v3682_x_2 = c_l_lean_parser_tactic_first_closed_5();
        let v3683_x_1 = ctor(1, [v3682_x_2.clone(), v3682_x_1.clone()], 0).finish();
        let v3677_x_1 = c_l_lean_parser_tactic_withannotatestate_closed_14();
        let v3677_x_2 = c_l_lean_parser_tactic_intro_closed_7();
        let v3677_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3678_x_1 = ctor(2, [v3677_x_3.clone(), v3677_x_2.clone(), v3677_x_1.clone()], 0).finish();
        let v3678_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v3679_x_1 = ctor(1, [v3678_x_2.clone(), v3678_x_1.clone()], 0).finish();
        let v3679_x_2 = c_l_lean_parser_tactic_injection_closed_6();
        let v3679_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3683_x_2 = ctor(2, [v3679_x_3.clone(), v3679_x_2.clone(), v3679_x_1.clone()], 0).finish();
        let v3683_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3684_x_1 = ctor(2, [v3683_x_3.clone(), v3683_x_2.clone(), v3683_x_1.clone()], 0).finish();
        let v3676_x_1 = c_l_lean_parser_tactic_inductionalts_closed_0();
        let v3676_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3676_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3676_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3684_x_2 = f_l_lean_name_mkstr4(v3676_x_4.clone(), v3676_x_3.clone(), v3676_x_2.clone(), v3676_x_1.clone());
        let v3684_x_3 = c_l_lean_parser_tactic_inductionalts_closed_0();
        ctor(9, [v3684_x_3.clone(), v3684_x_2.clone(), v3684_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_inductionalts_closed_0 "Lean.Parser.Tactic.inductionAlts._closed_0" = { s("inductionAlts") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.injection", module = "Init.Tactics")] pub c_l_lean_parser_tactic_injection "Lean.Parser.Tactic.injection" = {
        let v3693_x_1 = c_l_lean_parser_tactic_intros_closed_7();
        let v3693_x_2 = c_l_lean_parser_tactic_revert_closed_4();
        let v3694_x_1 = ctor(1, [v3693_x_2.clone(), v3693_x_1.clone()], 0).finish();
        let v3694_x_2 = c_l_lean_parser_tactic_injection_closed_6();
        let v3694_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3695_x_1 = ctor(2, [v3694_x_3.clone(), v3694_x_2.clone(), v3694_x_1.clone()], 0).finish();
        let v3695_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v3687_x_1 = ctor(1, [v3695_x_2.clone(), v3695_x_1.clone()], 0).finish();
        let v3691_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v3690_x_1 = 0u8;
        let v3690_x_2 = s("injection ");
        let v3691_x_2 = ctor(6, [v3690_x_2.clone()], 1).u8(0, v3690_x_1).finish();
        let v3691_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3687_x_2 = ctor(2, [v3691_x_3.clone(), v3691_x_2.clone(), v3691_x_1.clone()], 0).finish();
        let v3687_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3688_x_1 = ctor(2, [v3687_x_3.clone(), v3687_x_2.clone(), v3687_x_1.clone()], 0).finish();
        let v3688_x_2 = nat(1022);
        let v3686_x_1 = s("injection");
        let v3686_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3686_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3686_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3688_x_3 = f_l_lean_name_mkstr4(v3686_x_4.clone(), v3686_x_3.clone(), v3686_x_2.clone(), v3686_x_1.clone());
        ctor(3, [v3688_x_3.clone(), v3688_x_2.clone(), v3688_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_injection_closed_6 "Lean.Parser.Tactic.injection._closed_6" = { let x_1 = s(" with"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.injections", module = "Init.Tactics")] pub c_l_lean_parser_tactic_injections "Lean.Parser.Tactic.injections" = {
        let v3698_x_1 = c_l_lean_parser_tactic_intros_closed_8();
        let v3697_x_1 = 0u8;
        let v3697_x_2 = c_l_lean_parser_tactic_injections_closed_0();
        let v3698_x_2 = ctor(6, [v3697_x_2.clone()], 1).u8(0, v3697_x_1).finish();
        let v3698_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3699_x_1 = ctor(2, [v3698_x_3.clone(), v3698_x_2.clone(), v3698_x_1.clone()], 0).finish();
        let v3699_x_2 = nat(1022);
        let v3696_x_1 = c_l_lean_parser_tactic_injections_closed_0();
        let v3696_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3696_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3696_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3699_x_3 = f_l_lean_name_mkstr4(v3696_x_4.clone(), v3696_x_3.clone(), v3696_x_2.clone(), v3696_x_1.clone());
        ctor(3, [v3699_x_3.clone(), v3699_x_2.clone(), v3699_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_injections_closed_0 "Lean.Parser.Tactic.injections._closed_0" = { s("injections") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.intro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_intro "Lean.Parser.Tactic.intro" = {
        let v3701_x_1 = c_l_lean_parser_tactic_intro_closed_9();
        let v3701_x_2 = c_l_lean_parser_tactic_optconfig_closed_3();
        let v3702_x_1 = ctor(1, [v3701_x_2.clone(), v3701_x_1.clone()], 0).finish();
        let v3706_x_1 = c_l_lean_parser_tactic_intro_closed_4();
        let v3706_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_7();
        let v3707_x_1 = ctor(1, [v3706_x_2.clone(), v3706_x_1.clone()], 0).finish();
        let v3704_x_1 = 0u8;
        let v3704_x_2 = c_l_lean_parser_tactic_intro_closed_0();
        let v3707_x_2 = ctor(6, [v3704_x_2.clone()], 1).u8(0, v3704_x_1).finish();
        let v3707_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3702_x_2 = ctor(2, [v3707_x_3.clone(), v3707_x_2.clone(), v3707_x_1.clone()], 0).finish();
        let v3702_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3703_x_1 = ctor(2, [v3702_x_3.clone(), v3702_x_2.clone(), v3702_x_1.clone()], 0).finish();
        let v3703_x_2 = nat(1022);
        let v3700_x_1 = c_l_lean_parser_tactic_intro_closed_0();
        let v3700_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3700_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3700_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3703_x_3 = f_l_lean_name_mkstr4(v3700_x_4.clone(), v3700_x_3.clone(), v3700_x_2.clone(), v3700_x_1.clone());
        ctor(3, [v3703_x_3.clone(), v3703_x_2.clone(), v3703_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_intro_closed_0 "Lean.Parser.Tactic.intro._closed_0" = { s("intro") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_intro_closed_4 "Lean.Parser.Tactic.intro._closed_4" = { let x_1 = s("|"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_intro_closed_7 "Lean.Parser.Tactic.intro._closed_7" = {
        let x_1 = c_l_lean_parser_tactic_optconfig_closed_6();
        let x_2 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_intro_closed_8 "Lean.Parser.Tactic.intro._closed_8" = {
        let x_1 = nat(1024);
        let x_2 = c_l_lean_parser_tactic_valconfigitem_closed_30();
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_intro_closed_9 "Lean.Parser.Tactic.intro._closed_9" = {
        let x_1 = c_l_lean_parser_tactic_intro_closed_8();
        let x_2 = c_l_lean_parser_tactic_intro_closed_7();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.intros", module = "Init.Tactics")] pub c_l_lean_parser_tactic_intros "Lean.Parser.Tactic.intros" = {
        let v3713_x_1 = c_l_lean_parser_tactic_intros_closed_8();
        let v3710_x_1 = 0u8;
        let v3710_x_2 = c_l_lean_parser_tactic_intros_closed_0();
        let v3713_x_2 = ctor(6, [v3710_x_2.clone()], 1).u8(0, v3710_x_1).finish();
        let v3713_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3709_x_1 = ctor(2, [v3713_x_3.clone(), v3713_x_2.clone(), v3713_x_1.clone()], 0).finish();
        let v3709_x_2 = nat(1022);
        let v3708_x_1 = c_l_lean_parser_tactic_intros_closed_0();
        let v3708_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3708_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3708_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3709_x_3 = f_l_lean_name_mkstr4(v3708_x_4.clone(), v3708_x_3.clone(), v3708_x_2.clone(), v3708_x_1.clone());
        ctor(3, [v3709_x_3.clone(), v3709_x_2.clone(), v3709_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_intros_closed_0 "Lean.Parser.Tactic.intros._closed_0" = { s("intros") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_intros_closed_5 "Lean.Parser.Tactic.intros._closed_5" = {
        let v3712_x_1 = s("hole");
        let x_1 = f_l_lean_name_mkstr1(v3712_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_intros_closed_6 "Lean.Parser.Tactic.intros._closed_6" = {
        let x_1 = c_l_lean_parser_tactic_intros_closed_5();
        let x_2 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_intros_closed_7 "Lean.Parser.Tactic.intros._closed_7" = {
        let x_1 = c_l_lean_parser_tactic_intros_closed_6();
        let x_2 = c_l_lean_parser_tactic_intro_closed_7();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_intros_closed_8 "Lean.Parser.Tactic.intros._closed_8" = {
        let x_1 = c_l_lean_parser_tactic_intros_closed_7();
        let x_2 = c_l_lean_parser_tactic_optconfig_closed_3();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.left", module = "Init.Tactics")] pub c_l_lean_parser_tactic_left "Lean.Parser.Tactic.left" = {
        let v3755_x_1 = 0u8;
        let v3755_x_2 = c_l_lean_parser_tactic_left_closed_0();
        let v3756_x_1 = ctor(6, [v3755_x_2.clone()], 1).u8(0, v3755_x_1).finish();
        let v3756_x_2 = nat(1024);
        let v3754_x_1 = c_l_lean_parser_tactic_left_closed_0();
        let v3754_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3754_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3754_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3756_x_3 = f_l_lean_name_mkstr4(v3754_x_4.clone(), v3754_x_3.clone(), v3754_x_2.clone(), v3754_x_1.clone());
        ctor(3, [v3756_x_3.clone(), v3756_x_2.clone(), v3756_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_left_closed_0 "Lean.Parser.Tactic.left._closed_0" = { s("left") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.letrec", module = "Init.Tactics")] pub c_l_lean_parser_tactic_letrec "Lean.Parser.Tactic.letrec" = {
        let v3770_x_1 = s("letRecDecls");
        let v3759_x_1 = f_l_lean_name_mkstr1(v3770_x_1.clone());
        let v3760_x_1 = ctor(0, [v3759_x_1.clone()], 0).finish();
        let v3766_x_1 = 0u8;
        let v3766_x_2 = s("rec ");
        let v3767_x_1 = ctor(6, [v3766_x_2.clone()], 1).u8(0, v3766_x_1).finish();
        let v3764_x_1 = s("let ");
        let v3767_x_2 = ctor(5, [v3764_x_1.clone()], 0).finish();
        let v3767_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3768_x_1 = ctor(2, [v3767_x_3.clone(), v3767_x_2.clone(), v3767_x_1.clone()], 0).finish();
        let v3768_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_3();
        let v3760_x_2 = ctor(1, [v3768_x_2.clone(), v3768_x_1.clone()], 0).finish();
        let v3760_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3761_x_1 = ctor(2, [v3760_x_3.clone(), v3760_x_2.clone(), v3760_x_1.clone()], 0).finish();
        let v3761_x_2 = c_l_lean_parser_tactic_first_closed_5();
        let v3762_x_1 = ctor(1, [v3761_x_2.clone(), v3761_x_1.clone()], 0).finish();
        let v3762_x_2 = nat(1022);
        let v3758_x_1 = s("letrec");
        let v3758_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3758_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3758_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3762_x_3 = f_l_lean_name_mkstr4(v3758_x_4.clone(), v3758_x_3.clone(), v3758_x_2.clone(), v3758_x_1.clone());
        ctor(3, [v3762_x_3.clone(), v3762_x_2.clone(), v3762_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.letToHave", module = "Init.Tactics")] pub c_l_lean_parser_tactic_lettohave "Lean.Parser.Tactic.letToHave" = {
        let v3775_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v3774_x_1 = 0u8;
        let v3774_x_2 = s("let_to_have");
        let v3775_x_2 = ctor(6, [v3774_x_2.clone()], 1).u8(0, v3774_x_1).finish();
        let v3775_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3776_x_1 = ctor(2, [v3775_x_3.clone(), v3775_x_2.clone(), v3775_x_1.clone()], 0).finish();
        let v3776_x_2 = nat(1022);
        let v3772_x_1 = s("letToHave");
        let v3772_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3772_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3772_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3776_x_3 = f_l_lean_name_mkstr4(v3772_x_4.clone(), v3772_x_3.clone(), v3772_x_2.clone(), v3772_x_1.clone());
        ctor(3, [v3776_x_3.clone(), v3776_x_2.clone(), v3776_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.liftLets", module = "Init.Tactics")] pub c_l_lean_parser_tactic_liftlets "Lean.Parser.Tactic.liftLets" = {
        let v3787_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v3786_x_1 = c_l_lean_parser_tactic_optconfig();
        let v3785_x_1 = 0u8;
        let v3785_x_2 = s("lift_lets ");
        let v3786_x_2 = ctor(6, [v3785_x_2.clone()], 1).u8(0, v3785_x_1).finish();
        let v3786_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3787_x_2 = ctor(2, [v3786_x_3.clone(), v3786_x_2.clone(), v3786_x_1.clone()], 0).finish();
        let v3787_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3788_x_1 = ctor(2, [v3787_x_3.clone(), v3787_x_2.clone(), v3787_x_1.clone()], 0).finish();
        let v3788_x_2 = nat(1022);
        let v3783_x_1 = s("liftLets");
        let v3783_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3783_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3783_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3788_x_3 = f_l_lean_name_mkstr4(v3783_x_4.clone(), v3783_x_3.clone(), v3783_x_2.clone(), v3783_x_1.clone());
        ctor(3, [v3788_x_3.clone(), v3788_x_2.clone(), v3788_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.location", module = "Init.Tactics")] pub c_l_lean_parser_tactic_location "Lean.Parser.Tactic.location" = {
        let v3794_x_1 = c_l_lean_parser_tactic_locationhyp();
        let v3794_x_2 = c_l_lean_parser_tactic_locationwildcard();
        let v3794_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v3795_x_1 = ctor(2, [v3794_x_3.clone(), v3794_x_2.clone(), v3794_x_1.clone()], 0).finish();
        let v3793_x_1 = s(" at");
        let v3795_x_2 = ctor(5, [v3793_x_1.clone()], 0).finish();
        let v3795_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3796_x_1 = ctor(2, [v3795_x_3.clone(), v3795_x_2.clone(), v3795_x_1.clone()], 0).finish();
        let v3796_x_2 = c_l_lean_parser_tactic_location_closed_3();
        let v3797_x_1 = ctor(1, [v3796_x_2.clone(), v3796_x_1.clone()], 0).finish();
        let v3797_x_2 = c_l_lean_parser_tactic_first_closed_5();
        let v3790_x_1 = ctor(1, [v3797_x_2.clone(), v3797_x_1.clone()], 0).finish();
        let v3789_x_1 = c_l_lean_parser_tactic_location_closed_0();
        let v3789_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3789_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3789_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3790_x_2 = f_l_lean_name_mkstr4(v3789_x_4.clone(), v3789_x_3.clone(), v3789_x_2.clone(), v3789_x_1.clone());
        let v3790_x_3 = c_l_lean_parser_tactic_location_closed_0();
        ctor(9, [v3790_x_3.clone(), v3790_x_2.clone(), v3790_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_location_closed_0 "Lean.Parser.Tactic.location._closed_0" = { s("location") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_location_closed_3 "Lean.Parser.Tactic.location._closed_3" = { let x_1 = s("ppGroup"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.locationHyp", module = "Init.Tactics")] pub c_l_lean_parser_tactic_locationhyp "Lean.Parser.Tactic.locationHyp" = {
        let v3799_x_1 = c_l_lean_parser_tactic_locationtype();
        let v3799_x_2 = c_l_lean_parser_tactic_intro_closed_8();
        let v3799_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v3800_x_1 = ctor(2, [v3799_x_3.clone(), v3799_x_2.clone(), v3799_x_1.clone()], 0).finish();
        let v3800_x_2 = c_l_lean_parser_tactic_intro_closed_7();
        let v3800_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3801_x_1 = ctor(2, [v3800_x_3.clone(), v3800_x_2.clone(), v3800_x_1.clone()], 0).finish();
        let v3801_x_2 = c_l_lean_parser_tactic_revert_closed_4();
        let v3802_x_1 = ctor(1, [v3801_x_2.clone(), v3801_x_1.clone()], 0).finish();
        let v3798_x_1 = c_l_lean_parser_tactic_locationhyp_closed_0();
        let v3798_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3798_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3798_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3802_x_2 = f_l_lean_name_mkstr4(v3798_x_4.clone(), v3798_x_3.clone(), v3798_x_2.clone(), v3798_x_1.clone());
        let v3802_x_3 = c_l_lean_parser_tactic_locationhyp_closed_0();
        ctor(9, [v3802_x_3.clone(), v3802_x_2.clone(), v3802_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_locationhyp_closed_0 "Lean.Parser.Tactic.locationHyp._closed_0" = { s("locationHyp") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.locationType", module = "Init.Tactics")] pub c_l_lean_parser_tactic_locationtype "Lean.Parser.Tactic.locationType" = {
        let v3805_x_1 = c_l_lean_parser_tactic_locationtype_closed_10();
        let v3806_x_1 = ctor(5, [v3805_x_1.clone()], 0).finish();
        let v3804_x_1 = c_l_lean_parser_tactic_locationtype_closed_10();
        let v3804_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_11();
        let v3806_x_2 = f_l_lean_name_mkstr2(v3804_x_2.clone(), v3804_x_1.clone());
        let v3806_x_3 = c_l_lean_parser_tactic_locationtype_closed_10();
        let v3807_x_1 = ctor(9, [v3806_x_3.clone(), v3806_x_2.clone(), v3806_x_1.clone()], 0).finish();
        let v3813_x_1 = c_l_lean_parser_tactic_locationtype_closed_6();
        let v3811_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_11();
        let v3811_x_2 = c_l_lean_parser_tactic_intro_closed_4();
        let v3811_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3813_x_2 = ctor(2, [v3811_x_3.clone(), v3811_x_2.clone(), v3811_x_1.clone()], 0).finish();
        let v3813_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v3814_x_1 = ctor(2, [v3813_x_3.clone(), v3813_x_2.clone(), v3813_x_1.clone()], 0).finish();
        let v3814_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_3();
        let v3815_x_1 = ctor(1, [v3814_x_2.clone(), v3814_x_1.clone()], 0).finish();
        let v3815_x_2 = c_l_lean_parser_tactic_first_closed_7();
        let v3807_x_2 = ctor(1, [v3815_x_2.clone(), v3815_x_1.clone()], 0).finish();
        let v3807_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v3808_x_1 = ctor(2, [v3807_x_3.clone(), v3807_x_2.clone(), v3807_x_1.clone()], 0).finish();
        let v3808_x_2 = c_l_lean_parser_tactic_locationtype_closed_3();
        let v3809_x_1 = ctor(1, [v3808_x_2.clone(), v3808_x_1.clone()], 0).finish();
        let v3803_x_1 = c_l_lean_parser_tactic_locationtype_closed_0();
        let v3803_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3803_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3803_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3809_x_2 = f_l_lean_name_mkstr4(v3803_x_4.clone(), v3803_x_3.clone(), v3803_x_2.clone(), v3803_x_1.clone());
        let v3809_x_3 = c_l_lean_parser_tactic_locationtype_closed_0();
        ctor(9, [v3809_x_3.clone(), v3809_x_2.clone(), v3809_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_locationtype_closed_0 "Lean.Parser.Tactic.locationType._closed_0" = { s("locationType") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_locationtype_closed_10 "Lean.Parser.Tactic.locationType._closed_10" = { s("⊢") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_locationtype_closed_3 "Lean.Parser.Tactic.locationType._closed_3" = { let x_1 = s("patternIgnore"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_locationtype_closed_6 "Lean.Parser.Tactic.locationType._closed_6" = { let x_1 = s("-"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.locationWildcard", module = "Init.Tactics")] pub c_l_lean_parser_tactic_locationwildcard "Lean.Parser.Tactic.locationWildcard" = {
        let v3818_x_1 = s(" *");
        let v3819_x_1 = ctor(5, [v3818_x_1.clone()], 0).finish();
        let v3816_x_1 = c_l_lean_parser_tactic_locationwildcard_closed_0();
        let v3816_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3816_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3816_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3819_x_2 = f_l_lean_name_mkstr4(v3816_x_4.clone(), v3816_x_3.clone(), v3816_x_2.clone(), v3816_x_1.clone());
        let v3819_x_3 = c_l_lean_parser_tactic_locationwildcard_closed_0();
        ctor(9, [v3819_x_3.clone(), v3819_x_2.clone(), v3819_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_locationwildcard_closed_0 "Lean.Parser.Tactic.locationWildcard._closed_0" = { s("locationWildcard") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.massumptionMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_massumptionmacro "Lean.Parser.Tactic.massumptionMacro" = {
        let v3826_x_1 = 0u8;
        let v3826_x_2 = s("massumption");
        let v3827_x_1 = ctor(6, [v3826_x_2.clone()], 1).u8(0, v3826_x_1).finish();
        let v3827_x_2 = nat(1024);
        let v3824_x_1 = s("massumptionMacro");
        let v3824_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3824_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3824_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3827_x_3 = f_l_lean_name_mkstr4(v3824_x_4.clone(), v3824_x_3.clone(), v3824_x_2.clone(), v3824_x_1.clone());
        ctor(3, [v3827_x_3.clone(), v3827_x_2.clone(), v3827_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mcasesMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mcasesmacro "Lean.Parser.Tactic.mcasesMacro" = {
        let v3841_x_1 = 0u8;
        let v3841_x_2 = s("mcases");
        let v3842_x_1 = ctor(6, [v3841_x_2.clone()], 1).u8(0, v3841_x_1).finish();
        let v3842_x_2 = nat(1024);
        let v3839_x_1 = s("mcasesMacro");
        let v3839_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3839_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3839_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3842_x_3 = f_l_lean_name_mkstr4(v3839_x_4.clone(), v3839_x_3.clone(), v3839_x_2.clone(), v3839_x_1.clone());
        ctor(3, [v3842_x_3.clone(), v3842_x_2.clone(), v3842_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mclearMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mclearmacro "Lean.Parser.Tactic.mclearMacro" = {
        let v3902_x_1 = 0u8;
        let v3902_x_2 = s("mclear");
        let v3903_x_1 = ctor(6, [v3902_x_2.clone()], 1).u8(0, v3902_x_1).finish();
        let v3903_x_2 = nat(1024);
        let v3900_x_1 = s("mclearMacro");
        let v3900_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3900_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3900_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3903_x_3 = f_l_lean_name_mkstr4(v3900_x_4.clone(), v3900_x_3.clone(), v3900_x_2.clone(), v3900_x_1.clone());
        ctor(3, [v3903_x_3.clone(), v3903_x_2.clone(), v3903_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mconstructorMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mconstructormacro "Lean.Parser.Tactic.mconstructorMacro" = {
        let v3910_x_1 = 0u8;
        let v3910_x_2 = s("mconstructor");
        let v3911_x_1 = ctor(6, [v3910_x_2.clone()], 1).u8(0, v3910_x_1).finish();
        let v3911_x_2 = nat(1024);
        let v3908_x_1 = s("mconstructorMacro");
        let v3908_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3908_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3908_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3911_x_3 = f_l_lean_name_mkstr4(v3908_x_4.clone(), v3908_x_3.clone(), v3908_x_2.clone(), v3908_x_1.clone());
        ctor(3, [v3911_x_3.clone(), v3911_x_2.clone(), v3911_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mexactMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mexactmacro "Lean.Parser.Tactic.mexactMacro" = {
        let v3930_x_1 = 0u8;
        let v3930_x_2 = s("mexact");
        let v3931_x_1 = ctor(6, [v3930_x_2.clone()], 1).u8(0, v3930_x_1).finish();
        let v3931_x_2 = nat(1024);
        let v3928_x_1 = s("mexactMacro");
        let v3928_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3928_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3928_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3931_x_3 = f_l_lean_name_mkstr4(v3928_x_4.clone(), v3928_x_3.clone(), v3928_x_2.clone(), v3928_x_1.clone());
        ctor(3, [v3931_x_3.clone(), v3931_x_2.clone(), v3931_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mexfalsoMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mexfalsomacro "Lean.Parser.Tactic.mexfalsoMacro" = {
        let v3938_x_1 = 0u8;
        let v3938_x_2 = s("mexfalso");
        let v3939_x_1 = ctor(6, [v3938_x_2.clone()], 1).u8(0, v3938_x_1).finish();
        let v3939_x_2 = nat(1024);
        let v3936_x_1 = s("mexfalsoMacro");
        let v3936_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3936_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3936_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3939_x_3 = f_l_lean_name_mkstr4(v3936_x_4.clone(), v3936_x_3.clone(), v3936_x_2.clone(), v3936_x_1.clone());
        ctor(3, [v3939_x_3.clone(), v3939_x_2.clone(), v3939_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mexistsMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mexistsmacro "Lean.Parser.Tactic.mexistsMacro" = {
        let v3950_x_1 = 0u8;
        let v3950_x_2 = s("mexists");
        let v3951_x_1 = ctor(6, [v3950_x_2.clone()], 1).u8(0, v3950_x_1).finish();
        let v3951_x_2 = nat(1024);
        let v3948_x_1 = s("mexistsMacro");
        let v3948_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3948_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3948_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3951_x_3 = f_l_lean_name_mkstr4(v3948_x_4.clone(), v3948_x_3.clone(), v3948_x_2.clone(), v3948_x_1.clone());
        ctor(3, [v3951_x_3.clone(), v3951_x_2.clone(), v3951_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mframeMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mframemacro "Lean.Parser.Tactic.mframeMacro" = {
        let v3958_x_1 = 0u8;
        let v3958_x_2 = s("mframe");
        let v3959_x_1 = ctor(6, [v3958_x_2.clone()], 1).u8(0, v3958_x_1).finish();
        let v3959_x_2 = nat(1024);
        let v3956_x_1 = s("mframeMacro");
        let v3956_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3956_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3956_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3959_x_3 = f_l_lean_name_mkstr4(v3956_x_4.clone(), v3956_x_3.clone(), v3956_x_2.clone(), v3956_x_1.clone());
        ctor(3, [v3959_x_3.clone(), v3959_x_2.clone(), v3959_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mhaveMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mhavemacro "Lean.Parser.Tactic.mhaveMacro" = {
        let v3977_x_1 = 0u8;
        let v3977_x_2 = s("mhave");
        let v3978_x_1 = ctor(6, [v3977_x_2.clone()], 1).u8(0, v3977_x_1).finish();
        let v3978_x_2 = nat(1024);
        let v3975_x_1 = s("mhaveMacro");
        let v3975_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3975_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3975_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3978_x_3 = f_l_lean_name_mkstr4(v3975_x_4.clone(), v3975_x_3.clone(), v3975_x_2.clone(), v3975_x_1.clone());
        ctor(3, [v3978_x_3.clone(), v3978_x_2.clone(), v3978_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mintroMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mintromacro "Lean.Parser.Tactic.mintroMacro" = {
        let v3990_x_1 = 0u8;
        let v3990_x_2 = s("mintro");
        let v3991_x_1 = ctor(6, [v3990_x_2.clone()], 1).u8(0, v3990_x_1).finish();
        let v3991_x_2 = nat(1024);
        let v3988_x_1 = s("mintroMacro");
        let v3988_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v3988_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v3988_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v3991_x_3 = f_l_lean_name_mkstr4(v3988_x_4.clone(), v3988_x_3.clone(), v3988_x_2.clone(), v3988_x_1.clone());
        ctor(3, [v3991_x_3.clone(), v3991_x_2.clone(), v3991_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mleaveMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mleavemacro "Lean.Parser.Tactic.mleaveMacro" = {
        let v4014_x_1 = 0u8;
        let v4014_x_2 = s("mleave");
        let v4015_x_1 = ctor(6, [v4014_x_2.clone()], 1).u8(0, v4014_x_1).finish();
        let v4015_x_2 = nat(1024);
        let v4012_x_1 = s("mleaveMacro");
        let v4012_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4012_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4012_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4015_x_3 = f_l_lean_name_mkstr4(v4012_x_4.clone(), v4012_x_3.clone(), v4012_x_2.clone(), v4012_x_1.clone());
        ctor(3, [v4015_x_3.clone(), v4015_x_2.clone(), v4015_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mleftMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mleftmacro "Lean.Parser.Tactic.mleftMacro" = {
        let v4022_x_1 = 0u8;
        let v4022_x_2 = s("mleft");
        let v4023_x_1 = ctor(6, [v4022_x_2.clone()], 1).u8(0, v4022_x_1).finish();
        let v4023_x_2 = nat(1024);
        let v4020_x_1 = s("mleftMacro");
        let v4020_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4020_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4020_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4023_x_3 = f_l_lean_name_mkstr4(v4020_x_4.clone(), v4020_x_3.clone(), v4020_x_2.clone(), v4020_x_1.clone());
        ctor(3, [v4023_x_3.clone(), v4023_x_2.clone(), v4023_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mpureIntroMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mpureintromacro "Lean.Parser.Tactic.mpureIntroMacro" = {
        let v4039_x_1 = 0u8;
        let v4039_x_2 = s("mpure_intro");
        let v4040_x_1 = ctor(6, [v4039_x_2.clone()], 1).u8(0, v4039_x_1).finish();
        let v4040_x_2 = nat(1024);
        let v4037_x_1 = s("mpureIntroMacro");
        let v4037_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4037_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4037_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4040_x_3 = f_l_lean_name_mkstr4(v4037_x_4.clone(), v4037_x_3.clone(), v4037_x_2.clone(), v4037_x_1.clone());
        ctor(3, [v4040_x_3.clone(), v4040_x_2.clone(), v4040_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mpureMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mpuremacro "Lean.Parser.Tactic.mpureMacro" = {
        let v4044_x_1 = 0u8;
        let v4044_x_2 = s("mpure");
        let v4045_x_1 = ctor(6, [v4044_x_2.clone()], 1).u8(0, v4044_x_1).finish();
        let v4045_x_2 = nat(1024);
        let v4042_x_1 = s("mpureMacro");
        let v4042_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4042_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4042_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4045_x_3 = f_l_lean_name_mkstr4(v4042_x_4.clone(), v4042_x_3.clone(), v4042_x_2.clone(), v4042_x_1.clone());
        ctor(3, [v4045_x_3.clone(), v4045_x_2.clone(), v4045_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrefineMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mrefinemacro "Lean.Parser.Tactic.mrefineMacro" = {
        let v4055_x_1 = 0u8;
        let v4055_x_2 = s("mrefine");
        let v4056_x_1 = ctor(6, [v4055_x_2.clone()], 1).u8(0, v4055_x_1).finish();
        let v4056_x_2 = nat(1024);
        let v4053_x_1 = s("mrefineMacro");
        let v4053_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4053_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4053_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4056_x_3 = f_l_lean_name_mkstr4(v4053_x_4.clone(), v4053_x_3.clone(), v4053_x_2.clone(), v4053_x_1.clone());
        ctor(3, [v4056_x_3.clone(), v4056_x_2.clone(), v4056_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrenameIMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mrenameimacro "Lean.Parser.Tactic.mrenameIMacro" = {
        let v4104_x_1 = 0u8;
        let v4104_x_2 = s("mrename_i");
        let v4105_x_1 = ctor(6, [v4104_x_2.clone()], 1).u8(0, v4104_x_1).finish();
        let v4105_x_2 = nat(1024);
        let v4102_x_1 = s("mrenameIMacro");
        let v4102_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4102_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4102_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4105_x_3 = f_l_lean_name_mkstr4(v4102_x_4.clone(), v4102_x_3.clone(), v4102_x_2.clone(), v4102_x_1.clone());
        ctor(3, [v4105_x_3.clone(), v4105_x_2.clone(), v4105_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mreplaceMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mreplacemacro "Lean.Parser.Tactic.mreplaceMacro" = {
        let v4118_x_1 = 0u8;
        let v4118_x_2 = s("mreplace");
        let v4119_x_1 = ctor(6, [v4118_x_2.clone()], 1).u8(0, v4118_x_1).finish();
        let v4119_x_2 = nat(1024);
        let v4116_x_1 = s("mreplaceMacro");
        let v4116_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4116_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4116_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4119_x_3 = f_l_lean_name_mkstr4(v4116_x_4.clone(), v4116_x_3.clone(), v4116_x_2.clone(), v4116_x_1.clone());
        ctor(3, [v4119_x_3.clone(), v4119_x_2.clone(), v4119_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrevertMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mrevertmacro "Lean.Parser.Tactic.mrevertMacro" = {
        let v4131_x_1 = 0u8;
        let v4131_x_2 = s("mrevert");
        let v4132_x_1 = ctor(6, [v4131_x_2.clone()], 1).u8(0, v4131_x_1).finish();
        let v4132_x_2 = nat(1024);
        let v4129_x_1 = s("mrevertMacro");
        let v4129_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4129_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4129_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4132_x_3 = f_l_lean_name_mkstr4(v4129_x_4.clone(), v4129_x_3.clone(), v4129_x_2.clone(), v4129_x_1.clone());
        ctor(3, [v4132_x_3.clone(), v4132_x_2.clone(), v4132_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mrightMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mrightmacro "Lean.Parser.Tactic.mrightMacro" = {
        let v4158_x_1 = 0u8;
        let v4158_x_2 = s("mright");
        let v4159_x_1 = ctor(6, [v4158_x_2.clone()], 1).u8(0, v4158_x_1).finish();
        let v4159_x_2 = nat(1024);
        let v4156_x_1 = s("mrightMacro");
        let v4156_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4156_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4156_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4159_x_3 = f_l_lean_name_mkstr4(v4156_x_4.clone(), v4156_x_3.clone(), v4156_x_2.clone(), v4156_x_1.clone());
        ctor(3, [v4159_x_3.clone(), v4159_x_2.clone(), v4159_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mspecializeMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mspecializemacro "Lean.Parser.Tactic.mspecializeMacro" = {
        let v4177_x_1 = 0u8;
        let v4177_x_2 = s("mspecialize");
        let v4178_x_1 = ctor(6, [v4177_x_2.clone()], 1).u8(0, v4177_x_1).finish();
        let v4178_x_2 = nat(1024);
        let v4175_x_1 = s("mspecializeMacro");
        let v4175_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4175_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4175_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4178_x_3 = f_l_lean_name_mkstr4(v4175_x_4.clone(), v4175_x_3.clone(), v4175_x_2.clone(), v4175_x_1.clone());
        ctor(3, [v4178_x_3.clone(), v4178_x_2.clone(), v4178_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mspecializePureMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mspecializepuremacro "Lean.Parser.Tactic.mspecializePureMacro" = {
        let v4193_x_1 = 0u8;
        let v4193_x_2 = s("mspecialize_pure");
        let v4194_x_1 = ctor(6, [v4193_x_2.clone()], 1).u8(0, v4193_x_1).finish();
        let v4194_x_2 = nat(1024);
        let v4191_x_1 = s("mspecializePureMacro");
        let v4191_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4191_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4191_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4194_x_3 = f_l_lean_name_mkstr4(v4191_x_4.clone(), v4191_x_3.clone(), v4191_x_2.clone(), v4191_x_1.clone());
        ctor(3, [v4194_x_3.clone(), v4194_x_2.clone(), v4194_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mspecMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mspecmacro "Lean.Parser.Tactic.mspecMacro" = {
        let v4198_x_1 = 0u8;
        let v4198_x_2 = s("mspec");
        let v4199_x_1 = ctor(6, [v4198_x_2.clone()], 1).u8(0, v4198_x_1).finish();
        let v4199_x_2 = nat(1024);
        let v4196_x_1 = s("mspecMacro");
        let v4196_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4196_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4196_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4199_x_3 = f_l_lean_name_mkstr4(v4196_x_4.clone(), v4196_x_3.clone(), v4196_x_2.clone(), v4196_x_1.clone());
        ctor(3, [v4199_x_3.clone(), v4199_x_2.clone(), v4199_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mstartMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mstartmacro "Lean.Parser.Tactic.mstartMacro" = {
        let v4219_x_1 = 0u8;
        let v4219_x_2 = s("mstart");
        let v4220_x_1 = ctor(6, [v4219_x_2.clone()], 1).u8(0, v4219_x_1).finish();
        let v4220_x_2 = nat(1024);
        let v4217_x_1 = s("mstartMacro");
        let v4217_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4217_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4217_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4220_x_3 = f_l_lean_name_mkstr4(v4217_x_4.clone(), v4217_x_3.clone(), v4217_x_2.clone(), v4217_x_1.clone());
        ctor(3, [v4220_x_3.clone(), v4220_x_2.clone(), v4220_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mstopMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mstopmacro "Lean.Parser.Tactic.mstopMacro" = {
        let v4227_x_1 = 0u8;
        let v4227_x_2 = s("mstop");
        let v4228_x_1 = ctor(6, [v4227_x_2.clone()], 1).u8(0, v4227_x_1).finish();
        let v4228_x_2 = nat(1024);
        let v4225_x_1 = s("mstopMacro");
        let v4225_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4225_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4225_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4228_x_3 = f_l_lean_name_mkstr4(v4225_x_4.clone(), v4225_x_3.clone(), v4225_x_2.clone(), v4225_x_1.clone());
        ctor(3, [v4228_x_3.clone(), v4228_x_2.clone(), v4228_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.mvcgenMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_mvcgenmacro "Lean.Parser.Tactic.mvcgenMacro" = {
        let v4261_x_1 = 0u8;
        let v4261_x_2 = s("mvcgen");
        let v4262_x_1 = ctor(6, [v4261_x_2.clone()], 1).u8(0, v4261_x_1).finish();
        let v4262_x_2 = nat(1024);
        let v4259_x_1 = s("mvcgenMacro");
        let v4259_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4259_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4259_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4262_x_3 = f_l_lean_name_mkstr4(v4259_x_4.clone(), v4259_x_3.clone(), v4259_x_2.clone(), v4259_x_1.clone());
        ctor(3, [v4262_x_3.clone(), v4262_x_2.clone(), v4262_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.nativeDecide", module = "Init.Tactics")] pub c_l_lean_parser_tactic_nativedecide "Lean.Parser.Tactic.nativeDecide" = {
        let v4267_x_1 = c_l_lean_parser_tactic_optconfig();
        let v4266_x_1 = 0u8;
        let v4266_x_2 = s("native_decide");
        let v4267_x_2 = ctor(6, [v4266_x_2.clone()], 1).u8(0, v4266_x_1).finish();
        let v4267_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4268_x_1 = ctor(2, [v4267_x_3.clone(), v4267_x_2.clone(), v4267_x_1.clone()], 0).finish();
        let v4268_x_2 = nat(1022);
        let v4264_x_1 = s("nativeDecide");
        let v4264_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4264_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4264_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4268_x_3 = f_l_lean_name_mkstr4(v4264_x_4.clone(), v4264_x_3.clone(), v4264_x_2.clone(), v4264_x_1.clone());
        ctor(3, [v4268_x_3.clone(), v4268_x_2.clone(), v4268_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.negConfigItem", module = "Init.Tactics")] pub c_l_lean_parser_tactic_negconfigitem "Lean.Parser.Tactic.negConfigItem" = {
        let v4273_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let v4272_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_11();
        let v4271_x_1 = s(" -");
        let v4272_x_2 = ctor(5, [v4271_x_1.clone()], 0).finish();
        let v4272_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4273_x_2 = ctor(2, [v4272_x_3.clone(), v4272_x_2.clone(), v4272_x_1.clone()], 0).finish();
        let v4273_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4274_x_1 = ctor(2, [v4273_x_3.clone(), v4273_x_2.clone(), v4273_x_1.clone()], 0).finish();
        let v4269_x_1 = c_l_lean_parser_tactic_negconfigitem_closed_0();
        let v4269_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4269_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4269_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4274_x_2 = f_l_lean_name_mkstr4(v4269_x_4.clone(), v4269_x_3.clone(), v4269_x_2.clone(), v4269_x_1.clone());
        let v4274_x_3 = c_l_lean_parser_tactic_negconfigitem_closed_0();
        ctor(9, [v4274_x_3.clone(), v4274_x_2.clone(), v4274_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_negconfigitem_closed_0 "Lean.Parser.Tactic.negConfigItem._closed_0" = { s("negConfigItem") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.normCast0", module = "Init.Tactics")] pub c_l_lean_parser_tactic_normcast0 "Lean.Parser.Tactic.normCast0" = {
        let v4280_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v4279_x_1 = c_l_lean_parser_tactic_optconfig();
        let v4278_x_1 = 0u8;
        let v4278_x_2 = s("norm_cast0");
        let v4279_x_2 = ctor(6, [v4278_x_2.clone()], 1).u8(0, v4278_x_1).finish();
        let v4279_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4280_x_2 = ctor(2, [v4279_x_3.clone(), v4279_x_2.clone(), v4279_x_1.clone()], 0).finish();
        let v4280_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4281_x_1 = ctor(2, [v4280_x_3.clone(), v4280_x_2.clone(), v4280_x_1.clone()], 0).finish();
        let v4281_x_2 = nat(1022);
        let v4276_x_1 = s("normCast0");
        let v4276_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4276_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4276_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4281_x_3 = f_l_lean_name_mkstr4(v4276_x_4.clone(), v4276_x_3.clone(), v4276_x_2.clone(), v4276_x_1.clone());
        ctor(3, [v4281_x_3.clone(), v4281_x_2.clone(), v4281_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.normCastAddElim", module = "Init.Tactics")] pub c_l_lean_parser_tactic_normcastaddelim "Lean.Parser.Tactic.normCastAddElim" = {
        let v4286_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let v4285_x_1 = s("norm_cast_add_elim");
        let v4286_x_2 = ctor(5, [v4285_x_1.clone()], 0).finish();
        let v4286_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4287_x_1 = ctor(2, [v4286_x_3.clone(), v4286_x_2.clone(), v4286_x_1.clone()], 0).finish();
        let v4287_x_2 = nat(1022);
        let v4283_x_1 = s("normCastAddElim");
        let v4283_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4283_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4283_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4287_x_3 = f_l_lean_name_mkstr4(v4283_x_4.clone(), v4283_x_3.clone(), v4283_x_2.clone(), v4283_x_1.clone());
        ctor(3, [v4287_x_3.clone(), v4287_x_2.clone(), v4287_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.omega", module = "Init.Tactics")] pub c_l_lean_parser_tactic_omega "Lean.Parser.Tactic.omega" = {
        let v4290_x_1 = c_l_lean_parser_tactic_optconfig();
        let v4289_x_1 = 0u8;
        let v4289_x_2 = c_l_lean_parser_tactic_omega_closed_0();
        let v4290_x_2 = ctor(6, [v4289_x_2.clone()], 1).u8(0, v4289_x_1).finish();
        let v4290_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4291_x_1 = ctor(2, [v4290_x_3.clone(), v4290_x_2.clone(), v4290_x_1.clone()], 0).finish();
        let v4291_x_2 = nat(1022);
        let v4288_x_1 = c_l_lean_parser_tactic_omega_closed_0();
        let v4288_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4288_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4288_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4291_x_3 = f_l_lean_name_mkstr4(v4288_x_4.clone(), v4288_x_3.clone(), v4288_x_2.clone(), v4288_x_1.clone());
        ctor(3, [v4291_x_3.clone(), v4291_x_2.clone(), v4291_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_omega_closed_0 "Lean.Parser.Tactic.omega._closed_0" = { s("omega") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.optConfig", module = "Init.Tactics")] pub c_l_lean_parser_tactic_optconfig "Lean.Parser.Tactic.optConfig" = {
        let v4296_x_1 = c_l_lean_parser_tactic_configitem();
        let v4296_x_2 = c_l_lean_parser_tactic_optconfig_closed_6();
        let v4296_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4297_x_1 = ctor(2, [v4296_x_3.clone(), v4296_x_2.clone(), v4296_x_1.clone()], 0).finish();
        let v4297_x_2 = c_l_lean_parser_tactic_optconfig_closed_3();
        let v4298_x_1 = ctor(1, [v4297_x_2.clone(), v4297_x_1.clone()], 0).finish();
        let v4292_x_1 = c_l_lean_parser_tactic_optconfig_closed_0();
        let v4292_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4292_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4292_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4298_x_2 = f_l_lean_name_mkstr4(v4292_x_4.clone(), v4292_x_3.clone(), v4292_x_2.clone(), v4292_x_1.clone());
        let v4298_x_3 = c_l_lean_parser_tactic_optconfig_closed_0();
        ctor(9, [v4298_x_3.clone(), v4298_x_2.clone(), v4298_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_optconfig_closed_0 "Lean.Parser.Tactic.optConfig._closed_0" = { s("optConfig") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_optconfig_closed_3 "Lean.Parser.Tactic.optConfig._closed_3" = { let x_1 = s("many"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_optconfig_closed_6 "Lean.Parser.Tactic.optConfig._closed_6" = {
        let v4295_x_1 = s("colGt");
        let x_1 = f_l_lean_name_mkstr1(v4295_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.paren", module = "Init.Tactics")] pub c_l_lean_parser_tactic_paren "Lean.Parser.Tactic.paren" = {
        let v4303_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_35();
        let v4302_x_1 = c_l_lean_parser_tactic_paren_closed_3();
        let v4301_x_1 = 0u8;
        let v4301_x_2 = c_l_lean_parser_tactic_clearvaluehyp_closed_2();
        let v4302_x_2 = ctor(6, [v4301_x_2.clone()], 1).u8(0, v4301_x_1).finish();
        let v4302_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4303_x_2 = ctor(2, [v4302_x_3.clone(), v4302_x_2.clone(), v4302_x_1.clone()], 0).finish();
        let v4303_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4304_x_1 = ctor(2, [v4303_x_3.clone(), v4303_x_2.clone(), v4303_x_1.clone()], 0).finish();
        let v4304_x_2 = nat(1024);
        let v4300_x_1 = s("paren");
        let v4300_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4300_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4300_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4304_x_3 = f_l_lean_name_mkstr4(v4300_x_4.clone(), v4300_x_3.clone(), v4300_x_2.clone(), v4300_x_1.clone());
        ctor(3, [v4304_x_3.clone(), v4304_x_2.clone(), v4304_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_paren_closed_3 "Lean.Parser.Tactic.paren._closed_3" = {
        let x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let x_2 = c_l_lean_parser_tactic_valconfigitem_closed_28();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.posConfigItem", module = "Init.Tactics")] pub c_l_lean_parser_tactic_posconfigitem "Lean.Parser.Tactic.posConfigItem" = {
        let v4309_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let v4306_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_11();
        let v4314_x_1 = s(" +");
        let v4306_x_2 = ctor(5, [v4314_x_1.clone()], 0).finish();
        let v4306_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4309_x_2 = ctor(2, [v4306_x_3.clone(), v4306_x_2.clone(), v4306_x_1.clone()], 0).finish();
        let v4309_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4310_x_1 = ctor(2, [v4309_x_3.clone(), v4309_x_2.clone(), v4309_x_1.clone()], 0).finish();
        let v4311_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_0();
        let v4311_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4311_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4311_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4310_x_2 = f_l_lean_name_mkstr4(v4311_x_4.clone(), v4311_x_3.clone(), v4311_x_2.clone(), v4311_x_1.clone());
        let v4310_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_0();
        ctor(9, [v4310_x_3.clone(), v4310_x_2.clone(), v4310_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_posconfigitem_closed_0 "Lean.Parser.Tactic.posConfigItem._closed_0" = { s("posConfigItem") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_posconfigitem_closed_1 "Lean.Parser.Tactic.posConfigItem._closed_1" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_posconfigitem_closed_11 "Lean.Parser.Tactic.posConfigItem._closed_11" = {
        let v4305_x_1 = s("noWs");
        let x_1 = f_l_lean_name_mkstr1(v4305_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_posconfigitem_closed_15 "Lean.Parser.Tactic.posConfigItem._closed_15" = {
        let v4308_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v4308_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_posconfigitem_closed_2 "Lean.Parser.Tactic.posConfigItem._closed_2" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_posconfigitem_closed_3 "Lean.Parser.Tactic.posConfigItem._closed_3" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_posconfigitem_closed_6 "Lean.Parser.Tactic.posConfigItem._closed_6" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.pushCast", module = "Init.Tactics")] pub c_l_lean_parser_tactic_pushcast "Lean.Parser.Tactic.pushCast" = {
        let v4320_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v4329_x_1 = c_l_lean_parser_tactic_rwruleseq_closed_11();
        let v4327_x_1 = 0u8;
        let v4327_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let v4327_x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let v4327_x_4 = c_l_lean_parser_tactic_simp_closed_11();
        let v4328_x_1 = ctor(10, [v4327_x_4.clone(), v4327_x_3.clone(), v4327_x_2.clone()], 1).u8(0, v4327_x_1).finish();
        let v4328_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_3();
        let v4328_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4329_x_2 = ctor(2, [v4328_x_3.clone(), v4328_x_2.clone(), v4328_x_1.clone()], 0).finish();
        let v4329_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4318_x_1 = ctor(2, [v4329_x_3.clone(), v4329_x_2.clone(), v4329_x_1.clone()], 0).finish();
        let v4318_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v4319_x_1 = ctor(1, [v4318_x_2.clone(), v4318_x_1.clone()], 0).finish();
        let v4326_x_1 = c_l_lean_parser_tactic_simp_closed_8();
        let v4325_x_1 = c_l_lean_parser_tactic_simp_closed_4();
        let v4324_x_1 = c_l_lean_parser_tactic_optconfig();
        let v4323_x_1 = 0u8;
        let v4323_x_2 = s("push_cast");
        let v4324_x_2 = ctor(6, [v4323_x_2.clone()], 1).u8(0, v4323_x_1).finish();
        let v4324_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4325_x_2 = ctor(2, [v4324_x_3.clone(), v4324_x_2.clone(), v4324_x_1.clone()], 0).finish();
        let v4325_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4326_x_2 = ctor(2, [v4325_x_3.clone(), v4325_x_2.clone(), v4325_x_1.clone()], 0).finish();
        let v4326_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4319_x_2 = ctor(2, [v4326_x_3.clone(), v4326_x_2.clone(), v4326_x_1.clone()], 0).finish();
        let v4319_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4320_x_2 = ctor(2, [v4319_x_3.clone(), v4319_x_2.clone(), v4319_x_1.clone()], 0).finish();
        let v4320_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4321_x_1 = ctor(2, [v4320_x_3.clone(), v4320_x_2.clone(), v4320_x_1.clone()], 0).finish();
        let v4321_x_2 = nat(1022);
        let v4317_x_1 = s("pushCast");
        let v4317_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4317_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4317_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4321_x_3 = f_l_lean_name_mkstr4(v4317_x_4.clone(), v4317_x_3.clone(), v4317_x_2.clone(), v4317_x_1.clone());
        ctor(3, [v4321_x_3.clone(), v4321_x_2.clone(), v4321_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.refine", module = "Init.Tactics")] pub c_l_lean_parser_tactic_refine "Lean.Parser.Tactic.refine" = {
        let v4334_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4333_x_1 = 0u8;
        let v4333_x_2 = s("refine ");
        let v4334_x_2 = ctor(6, [v4333_x_2.clone()], 1).u8(0, v4333_x_1).finish();
        let v4334_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4335_x_1 = ctor(2, [v4334_x_3.clone(), v4334_x_2.clone(), v4334_x_1.clone()], 0).finish();
        let v4335_x_2 = nat(1022);
        let v4331_x_1 = s("refine");
        let v4331_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4331_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4331_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4335_x_3 = f_l_lean_name_mkstr4(v4331_x_4.clone(), v4331_x_3.clone(), v4331_x_2.clone(), v4331_x_1.clone());
        ctor(3, [v4335_x_3.clone(), v4335_x_2.clone(), v4335_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.refine'", module = "Init.Tactics")] pub c_l_lean_parser_tactic_refine_x27 "Lean.Parser.Tactic.refine'" = {
        let v4340_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4339_x_1 = 0u8;
        let v4339_x_2 = s("refine' ");
        let v4340_x_2 = ctor(6, [v4339_x_2.clone()], 1).u8(0, v4339_x_1).finish();
        let v4340_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4341_x_1 = ctor(2, [v4340_x_3.clone(), v4340_x_2.clone(), v4340_x_1.clone()], 0).finish();
        let v4341_x_2 = nat(1022);
        let v4337_x_1 = s("refine'");
        let v4337_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4337_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4337_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4341_x_3 = f_l_lean_name_mkstr4(v4337_x_4.clone(), v4337_x_3.clone(), v4337_x_2.clone(), v4337_x_1.clone());
        ctor(3, [v4341_x_3.clone(), v4341_x_2.clone(), v4341_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.rename", module = "Init.Tactics")] pub c_l_lean_parser_tactic_rename "Lean.Parser.Tactic.rename" = {
        let v4348_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let v4347_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_4();
        let v4346_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4345_x_1 = 0u8;
        let v4345_x_2 = s("rename ");
        let v4346_x_2 = ctor(6, [v4345_x_2.clone()], 1).u8(0, v4345_x_1).finish();
        let v4346_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4347_x_2 = ctor(2, [v4346_x_3.clone(), v4346_x_2.clone(), v4346_x_1.clone()], 0).finish();
        let v4347_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4348_x_2 = ctor(2, [v4347_x_3.clone(), v4347_x_2.clone(), v4347_x_1.clone()], 0).finish();
        let v4348_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4349_x_1 = ctor(2, [v4348_x_3.clone(), v4348_x_2.clone(), v4348_x_1.clone()], 0).finish();
        let v4349_x_2 = nat(1022);
        let v4343_x_1 = s("rename");
        let v4343_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4343_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4343_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4349_x_3 = f_l_lean_name_mkstr4(v4343_x_4.clone(), v4343_x_3.clone(), v4343_x_2.clone(), v4343_x_1.clone());
        ctor(3, [v4349_x_3.clone(), v4349_x_2.clone(), v4349_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.renameI", module = "Init.Tactics")] pub c_l_lean_parser_tactic_renamei "Lean.Parser.Tactic.renameI" = {
        let v4354_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v4354_x_2 = c_l_lean_parser_tactic_intro_closed_7();
        let v4354_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4355_x_1 = ctor(2, [v4354_x_3.clone(), v4354_x_2.clone(), v4354_x_1.clone()], 0).finish();
        let v4355_x_2 = c_l_lean_parser_tactic_revert_closed_4();
        let v4356_x_1 = ctor(1, [v4355_x_2.clone(), v4355_x_1.clone()], 0).finish();
        let v4353_x_1 = 0u8;
        let v4353_x_2 = s("rename_i");
        let v4356_x_2 = ctor(6, [v4353_x_2.clone()], 1).u8(0, v4353_x_1).finish();
        let v4356_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4357_x_1 = ctor(2, [v4356_x_3.clone(), v4356_x_2.clone(), v4356_x_1.clone()], 0).finish();
        let v4357_x_2 = nat(1022);
        let v4351_x_1 = s("renameI");
        let v4351_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4351_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4351_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4357_x_3 = f_l_lean_name_mkstr4(v4351_x_4.clone(), v4351_x_3.clone(), v4351_x_2.clone(), v4351_x_1.clone());
        ctor(3, [v4357_x_3.clone(), v4357_x_2.clone(), v4357_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.repeat1'", module = "Init.Tactics")] pub c_l_lean_parser_tactic_repeat1_x27 "Lean.Parser.Tactic.repeat1'" = {
        let v4362_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v4361_x_1 = 0u8;
        let v4361_x_2 = s("repeat1' ");
        let v4362_x_2 = ctor(6, [v4361_x_2.clone()], 1).u8(0, v4361_x_1).finish();
        let v4362_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4363_x_1 = ctor(2, [v4362_x_3.clone(), v4362_x_2.clone(), v4362_x_1.clone()], 0).finish();
        let v4363_x_2 = nat(1022);
        let v4359_x_1 = s("repeat1'");
        let v4359_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4359_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4359_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4363_x_3 = f_l_lean_name_mkstr4(v4359_x_4.clone(), v4359_x_3.clone(), v4359_x_2.clone(), v4359_x_1.clone());
        ctor(3, [v4363_x_3.clone(), v4363_x_2.clone(), v4363_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.repeat'", module = "Init.Tactics")] pub c_l_lean_parser_tactic_repeat_x27 "Lean.Parser.Tactic.repeat'" = {
        let v4368_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v4367_x_1 = 0u8;
        let v4367_x_2 = s("repeat' ");
        let v4368_x_2 = ctor(6, [v4367_x_2.clone()], 1).u8(0, v4367_x_1).finish();
        let v4368_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4369_x_1 = ctor(2, [v4368_x_3.clone(), v4368_x_2.clone(), v4368_x_1.clone()], 0).finish();
        let v4369_x_2 = nat(1022);
        let v4365_x_1 = s("repeat'");
        let v4365_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4365_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4365_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4369_x_3 = f_l_lean_name_mkstr4(v4365_x_4.clone(), v4365_x_3.clone(), v4365_x_2.clone(), v4365_x_1.clone());
        ctor(3, [v4369_x_3.clone(), v4369_x_2.clone(), v4369_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.replace", module = "Init.Tactics")] pub c_l_lean_parser_tactic_replace "Lean.Parser.Tactic.replace" = {
        let v4372_x_1 = c_l_lean_parser_tactic_tactichave_00_closed_10();
        let v4371_x_1 = 0u8;
        let v4371_x_2 = c_l_lean_parser_tactic_replace_closed_0();
        let v4372_x_2 = ctor(6, [v4371_x_2.clone()], 1).u8(0, v4371_x_1).finish();
        let v4372_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4373_x_1 = ctor(2, [v4372_x_3.clone(), v4372_x_2.clone(), v4372_x_1.clone()], 0).finish();
        let v4373_x_2 = nat(1022);
        let v4370_x_1 = c_l_lean_parser_tactic_replace_closed_0();
        let v4370_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4370_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4370_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4373_x_3 = f_l_lean_name_mkstr4(v4370_x_4.clone(), v4370_x_3.clone(), v4370_x_2.clone(), v4370_x_1.clone());
        ctor(3, [v4373_x_3.clone(), v4373_x_2.clone(), v4373_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_replace_closed_0 "Lean.Parser.Tactic.replace._closed_0" = { s("replace") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.revert", module = "Init.Tactics")] pub c_l_lean_parser_tactic_revert "Lean.Parser.Tactic.revert" = {
        let v4377_x_1 = c_l_lean_parser_tactic_revert_closed_5();
        let v4375_x_1 = 0u8;
        let v4375_x_2 = c_l_lean_parser_tactic_revert_closed_0();
        let v4377_x_2 = ctor(6, [v4375_x_2.clone()], 1).u8(0, v4375_x_1).finish();
        let v4377_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4378_x_1 = ctor(2, [v4377_x_3.clone(), v4377_x_2.clone(), v4377_x_1.clone()], 0).finish();
        let v4378_x_2 = nat(1022);
        let v4374_x_1 = c_l_lean_parser_tactic_revert_closed_0();
        let v4374_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4374_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4374_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4378_x_3 = f_l_lean_name_mkstr4(v4374_x_4.clone(), v4374_x_3.clone(), v4374_x_2.clone(), v4374_x_1.clone());
        ctor(3, [v4378_x_3.clone(), v4378_x_2.clone(), v4378_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_revert_closed_0 "Lean.Parser.Tactic.revert._closed_0" = { s("revert") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_revert_closed_4 "Lean.Parser.Tactic.revert._closed_4" = { let x_1 = s("many1"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_revert_closed_5 "Lean.Parser.Tactic.revert._closed_5" = {
        let x_1 = c_l_lean_parser_tactic_intro_closed_9();
        let x_2 = c_l_lean_parser_tactic_revert_closed_4();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.rewrites_forbidden", module = "Init.Tactics")] pub c_l_lean_parser_tactic_rewrites_forbidden "Lean.Parser.Tactic.rewrites_forbidden" = {
        let v4384_x_1 = c_l_lean_parser_tactic_rwruleseq_closed_11();
        let v4382_x_1 = 1u8;
        let v4382_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let v4382_x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let v4380_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let v4380_x_2 = c_l_lean_parser_tactic_locationtype_closed_6();
        let v4380_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4381_x_1 = ctor(2, [v4380_x_3.clone(), v4380_x_2.clone(), v4380_x_1.clone()], 0).finish();
        let v4381_x_2 = c_l_lean_parser_tactic_first_closed_7();
        let v4382_x_4 = ctor(1, [v4381_x_2.clone(), v4381_x_1.clone()], 0).finish();
        let v4383_x_1 = ctor(10, [v4382_x_4.clone(), v4382_x_3.clone(), v4382_x_2.clone()], 1).u8(0, v4382_x_1).finish();
        let v4383_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_3();
        let v4383_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4384_x_2 = ctor(2, [v4383_x_3.clone(), v4383_x_2.clone(), v4383_x_1.clone()], 0).finish();
        let v4384_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4385_x_1 = ctor(2, [v4384_x_3.clone(), v4384_x_2.clone(), v4384_x_1.clone()], 0).finish();
        let v4379_x_1 = c_l_lean_parser_tactic_rewrites_forbidden_closed_0();
        let v4379_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4379_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4379_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4385_x_2 = f_l_lean_name_mkstr4(v4379_x_4.clone(), v4379_x_3.clone(), v4379_x_2.clone(), v4379_x_1.clone());
        let v4385_x_3 = c_l_lean_parser_tactic_rewrites_forbidden_closed_0();
        ctor(9, [v4385_x_3.clone(), v4385_x_2.clone(), v4385_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rewrites_forbidden_closed_0 "Lean.Parser.Tactic.rewrites_forbidden._closed_0" = { s("rewrites_forbidden") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.rewrites?", module = "Init.Tactics")] pub c_l_lean_parser_tactic_rewrites_x3f "Lean.Parser.Tactic.rewrites?" = {
        let v4391_x_1 = c_l_lean_parser_tactic_rewrites_forbidden();
        let v4391_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v4392_x_1 = ctor(1, [v4391_x_2.clone(), v4391_x_1.clone()], 0).finish();
        let v4390_x_1 = c_l_lean_parser_tactic_dsimptraceargsrest_closed_5();
        let v4389_x_1 = 0u8;
        let v4389_x_2 = s("rw?");
        let v4390_x_2 = ctor(6, [v4389_x_2.clone()], 1).u8(0, v4389_x_1).finish();
        let v4390_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4392_x_2 = ctor(2, [v4390_x_3.clone(), v4390_x_2.clone(), v4390_x_1.clone()], 0).finish();
        let v4392_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4393_x_1 = ctor(2, [v4392_x_3.clone(), v4392_x_2.clone(), v4392_x_1.clone()], 0).finish();
        let v4393_x_2 = nat(1022);
        let v4387_x_1 = s("rewrites?");
        let v4387_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4387_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4387_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4393_x_3 = f_l_lean_name_mkstr4(v4387_x_4.clone(), v4387_x_3.clone(), v4387_x_2.clone(), v4387_x_1.clone());
        ctor(3, [v4393_x_3.clone(), v4393_x_2.clone(), v4393_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.rewriteSeq", module = "Init.Tactics")] pub c_l_lean_parser_tactic_rewriteseq "Lean.Parser.Tactic.rewriteSeq" = {
        let v4400_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v4399_x_1 = c_l_lean_parser_tactic_rwruleseq();
        let v4398_x_1 = c_l_lean_parser_tactic_optconfig();
        let v4397_x_1 = 0u8;
        let v4397_x_2 = s("rewrite");
        let v4398_x_2 = ctor(6, [v4397_x_2.clone()], 1).u8(0, v4397_x_1).finish();
        let v4398_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4399_x_2 = ctor(2, [v4398_x_3.clone(), v4398_x_2.clone(), v4398_x_1.clone()], 0).finish();
        let v4399_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4400_x_2 = ctor(2, [v4399_x_3.clone(), v4399_x_2.clone(), v4399_x_1.clone()], 0).finish();
        let v4400_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4401_x_1 = ctor(2, [v4400_x_3.clone(), v4400_x_2.clone(), v4400_x_1.clone()], 0).finish();
        let v4401_x_2 = nat(1022);
        let v4395_x_1 = s("rewriteSeq");
        let v4395_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4395_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4395_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4401_x_3 = f_l_lean_name_mkstr4(v4395_x_4.clone(), v4395_x_3.clone(), v4395_x_2.clone(), v4395_x_1.clone());
        ctor(3, [v4401_x_3.clone(), v4401_x_2.clone(), v4401_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.right", module = "Init.Tactics")] pub c_l_lean_parser_tactic_right "Lean.Parser.Tactic.right" = {
        let v4403_x_1 = 0u8;
        let v4403_x_2 = c_l_lean_parser_tactic_right_closed_0();
        let v4404_x_1 = ctor(6, [v4403_x_2.clone()], 1).u8(0, v4403_x_1).finish();
        let v4404_x_2 = nat(1024);
        let v4402_x_1 = c_l_lean_parser_tactic_right_closed_0();
        let v4402_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4402_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4402_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4404_x_3 = f_l_lean_name_mkstr4(v4402_x_4.clone(), v4402_x_3.clone(), v4402_x_2.clone(), v4402_x_1.clone());
        ctor(3, [v4404_x_3.clone(), v4404_x_2.clone(), v4404_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_right_closed_0 "Lean.Parser.Tactic.right._closed_0" = { s("right") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.rotateLeft", module = "Init.Tactics")] pub c_l_lean_parser_tactic_rotateleft "Lean.Parser.Tactic.rotateLeft" = {
        let v4407_x_1 = c_l_lean_parser_tactic_rotateleft_closed_10();
        let v4410_x_1 = 0u8;
        let v4410_x_2 = s("rotate_left");
        let v4407_x_2 = ctor(6, [v4410_x_2.clone()], 1).u8(0, v4410_x_1).finish();
        let v4407_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4408_x_1 = ctor(2, [v4407_x_3.clone(), v4407_x_2.clone(), v4407_x_1.clone()], 0).finish();
        let v4408_x_2 = nat(1022);
        let v4406_x_1 = s("rotateLeft");
        let v4406_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4406_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4406_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4408_x_3 = f_l_lean_name_mkstr4(v4406_x_4.clone(), v4406_x_3.clone(), v4406_x_2.clone(), v4406_x_1.clone());
        ctor(3, [v4408_x_3.clone(), v4408_x_2.clone(), v4408_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rotateleft_closed_10 "Lean.Parser.Tactic.rotateLeft._closed_10" = {
        let v4414_x_1 = c_l_lean_parser_tactic_rotateleft_closed_8();
        let v4414_x_2 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let v4414_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_1 = ctor(2, [v4414_x_3.clone(), v4414_x_2.clone(), v4414_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rotateleft_closed_5 "Lean.Parser.Tactic.rotateLeft._closed_5" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rotateleft_closed_8 "Lean.Parser.Tactic.rotateLeft._closed_8" = {
        let v4413_x_1 = s("num");
        let x_1 = f_l_lean_name_mkstr1(v4413_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.rotateRight", module = "Init.Tactics")] pub c_l_lean_parser_tactic_rotateright "Lean.Parser.Tactic.rotateRight" = {
        let v4419_x_1 = c_l_lean_parser_tactic_rotateleft_closed_10();
        let v4418_x_1 = 0u8;
        let v4418_x_2 = s("rotate_right");
        let v4419_x_2 = ctor(6, [v4418_x_2.clone()], 1).u8(0, v4418_x_1).finish();
        let v4419_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4420_x_1 = ctor(2, [v4419_x_3.clone(), v4419_x_2.clone(), v4419_x_1.clone()], 0).finish();
        let v4420_x_2 = nat(1022);
        let v4416_x_1 = s("rotateRight");
        let v4416_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4416_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4416_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4420_x_3 = f_l_lean_name_mkstr4(v4416_x_4.clone(), v4416_x_3.clone(), v4416_x_2.clone(), v4416_x_1.clone());
        ctor(3, [v4420_x_3.clone(), v4420_x_2.clone(), v4420_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.runTac", module = "Init.Tactics")] pub c_l_lean_parser_tactic_runtac "Lean.Parser.Tactic.runTac" = {
        let v4426_x_1 = s("doSeq");
        let v4427_x_1 = f_l_lean_name_mkstr1(v4426_x_1.clone());
        let v4428_x_1 = ctor(0, [v4427_x_1.clone()], 0).finish();
        let v4424_x_1 = 0u8;
        let v4424_x_2 = s("run_tac ");
        let v4428_x_2 = ctor(6, [v4424_x_2.clone()], 1).u8(0, v4424_x_1).finish();
        let v4428_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4429_x_1 = ctor(2, [v4428_x_3.clone(), v4428_x_2.clone(), v4428_x_1.clone()], 0).finish();
        let v4429_x_2 = nat(1022);
        let v4422_x_1 = s("runTac");
        let v4422_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4422_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4422_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4429_x_3 = f_l_lean_name_mkstr4(v4422_x_4.clone(), v4422_x_3.clone(), v4422_x_2.clone(), v4422_x_1.clone());
        ctor(3, [v4429_x_3.clone(), v4429_x_2.clone(), v4429_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.rwa", module = "Init.Tactics")] pub c_l_lean_parser_tactic_rwa "Lean.Parser.Tactic.rwa" = {
        let v4434_x_1 = c_l_lean_parser_tactic_rwa_closed_4();
        let v4434_x_2 = nat(1022);
        let v4431_x_1 = s("rwa");
        let v4431_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4431_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4431_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4434_x_3 = f_l_lean_name_mkstr4(v4431_x_4.clone(), v4431_x_3.clone(), v4431_x_2.clone(), v4431_x_1.clone());
        ctor(3, [v4434_x_3.clone(), v4434_x_2.clone(), v4434_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rwa_closed_4 "Lean.Parser.Tactic.rwa._closed_4" = {
        let x_1 = c_l_lean_parser_tactic_rwruleseq();
        let v4433_x_1 = 0u8;
        let v4433_x_2 = s("rwa ");
        let x_2 = ctor(6, [v4433_x_2.clone()], 1).u8(0, v4433_x_1).finish();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.rwaAt", module = "Init.Tactics")] pub c_l_lean_parser_tactic_rwaat "Lean.Parser.Tactic.rwaAt" = {
        let v4440_x_1 = c_l_lean_parser_tactic_intro_closed_8();
        let v4438_x_1 = s(" at ");
        let v4439_x_1 = ctor(5, [v4438_x_1.clone()], 0).finish();
        let v4439_x_2 = c_l_lean_parser_tactic_rwa_closed_4();
        let v4439_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4440_x_2 = ctor(2, [v4439_x_3.clone(), v4439_x_2.clone(), v4439_x_1.clone()], 0).finish();
        let v4440_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4441_x_1 = ctor(2, [v4440_x_3.clone(), v4440_x_2.clone(), v4440_x_1.clone()], 0).finish();
        let v4441_x_2 = nat(1022);
        let v4436_x_1 = s("rwaAt");
        let v4436_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4436_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4436_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4441_x_3 = f_l_lean_name_mkstr4(v4436_x_4.clone(), v4436_x_3.clone(), v4436_x_2.clone(), v4436_x_1.clone());
        ctor(3, [v4441_x_3.clone(), v4441_x_2.clone(), v4441_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.rwaAtLegacyLocation", module = "Init.Tactics")] pub c_l_lean_parser_tactic_rwaatlegacylocation "Lean.Parser.Tactic.rwaAtLegacyLocation" = {
        let v4444_x_1 = c_l_lean_parser_tactic_location();
        let v4444_x_2 = c_l_lean_parser_tactic_rwa_closed_4();
        let v4444_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4445_x_1 = ctor(2, [v4444_x_3.clone(), v4444_x_2.clone(), v4444_x_1.clone()], 0).finish();
        let v4445_x_2 = nat(1022);
        let v4443_x_1 = s("rwaAtLegacyLocation");
        let v4443_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4443_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4443_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4445_x_3 = f_l_lean_name_mkstr4(v4443_x_4.clone(), v4443_x_3.clone(), v4443_x_2.clone(), v4443_x_1.clone());
        ctor(3, [v4445_x_3.clone(), v4445_x_2.clone(), v4445_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.rwRule", module = "Init.Tactics")] pub c_l_lean_parser_tactic_rwrule "Lean.Parser.Tactic.rwRule" = {
        let v4450_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4450_x_2 = c_l_lean_parser_tactic_rwrule_closed_5();
        let v4450_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4451_x_1 = ctor(2, [v4450_x_3.clone(), v4450_x_2.clone(), v4450_x_1.clone()], 0).finish();
        let v4446_x_1 = c_l_lean_parser_tactic_rwrule_closed_0();
        let v4446_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4446_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4446_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4451_x_2 = f_l_lean_name_mkstr4(v4446_x_4.clone(), v4446_x_3.clone(), v4446_x_2.clone(), v4446_x_1.clone());
        let v4451_x_3 = c_l_lean_parser_tactic_rwrule_closed_0();
        ctor(9, [v4451_x_3.clone(), v4451_x_2.clone(), v4451_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rwrule_closed_0 "Lean.Parser.Tactic.rwRule._closed_0" = { s("rwRule") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rwrule_closed_5 "Lean.Parser.Tactic.rwRule._closed_5" = {
        let v4449_x_1 = 0u8;
        let v4449_x_2 = s("<- ");
        let v4449_x_3 = s("← ");
        let x_1 = ctor(12, [v4449_x_3.clone(), v4449_x_2.clone()], 1).u8(0, v4449_x_1).finish();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.rwRuleSeq", module = "Init.Tactics")] pub c_l_lean_parser_tactic_rwruleseq "Lean.Parser.Tactic.rwRuleSeq" = {
        let v4454_x_1 = c_l_lean_parser_tactic_rwruleseq_closed_11();
        let v4458_x_1 = 1u8;
        let v4458_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let v4458_x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let v4458_x_4 = c_l_lean_parser_tactic_rwrule();
        let v4459_x_1 = ctor(10, [v4458_x_4.clone(), v4458_x_3.clone(), v4458_x_2.clone()], 1).u8(0, v4458_x_1).finish();
        let v4459_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_28();
        let v4460_x_1 = ctor(1, [v4459_x_2.clone(), v4459_x_1.clone()], 0).finish();
        let v4460_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_3();
        let v4460_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4454_x_2 = ctor(2, [v4460_x_3.clone(), v4460_x_2.clone(), v4460_x_1.clone()], 0).finish();
        let v4454_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4455_x_1 = ctor(2, [v4454_x_3.clone(), v4454_x_2.clone(), v4454_x_1.clone()], 0).finish();
        let v4452_x_1 = c_l_lean_parser_tactic_rwruleseq_closed_0();
        let v4452_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4452_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4452_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4455_x_2 = f_l_lean_name_mkstr4(v4452_x_4.clone(), v4452_x_3.clone(), v4452_x_2.clone(), v4452_x_1.clone());
        let v4455_x_3 = c_l_lean_parser_tactic_rwruleseq_closed_0();
        ctor(9, [v4455_x_3.clone(), v4455_x_2.clone(), v4455_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rwruleseq_closed_0 "Lean.Parser.Tactic.rwRuleSeq._closed_0" = { s("rwRuleSeq") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rwruleseq_closed_11 "Lean.Parser.Tactic.rwRuleSeq._closed_11" = { let x_1 = s("]"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rwruleseq_closed_3 "Lean.Parser.Tactic.rwRuleSeq._closed_3" = { let x_1 = s(" ["); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rwruleseq_closed_4 "Lean.Parser.Tactic.rwRuleSeq._closed_4" = { s(",") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rwruleseq_closed_6 "Lean.Parser.Tactic.rwRuleSeq._closed_6" = { let x_1 = s(", "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.rwSeq", module = "Init.Tactics")] pub c_l_lean_parser_tactic_rwseq "Lean.Parser.Tactic.rwSeq" = {
        let v4467_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v4466_x_1 = c_l_lean_parser_tactic_rwruleseq();
        let v4465_x_1 = c_l_lean_parser_tactic_optconfig();
        let v4464_x_1 = 0u8;
        let v4464_x_2 = s("rw ");
        let v4465_x_2 = ctor(6, [v4464_x_2.clone()], 1).u8(0, v4464_x_1).finish();
        let v4465_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4466_x_2 = ctor(2, [v4465_x_3.clone(), v4465_x_2.clone(), v4465_x_1.clone()], 0).finish();
        let v4466_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4467_x_2 = ctor(2, [v4466_x_3.clone(), v4466_x_2.clone(), v4466_x_1.clone()], 0).finish();
        let v4467_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4468_x_1 = ctor(2, [v4467_x_3.clone(), v4467_x_2.clone(), v4467_x_1.clone()], 0).finish();
        let v4468_x_2 = nat(1022);
        let v4462_x_1 = s("rwSeq");
        let v4462_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4462_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4462_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4468_x_3 = f_l_lean_name_mkstr4(v4462_x_4.clone(), v4462_x_3.clone(), v4462_x_2.clone(), v4462_x_1.clone());
        ctor(3, [v4468_x_3.clone(), v4468_x_2.clone(), v4468_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.show", module = "Init.Tactics")] pub c_l_lean_parser_tactic_show "Lean.Parser.Tactic.show" = {
        let v4473_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4472_x_1 = 0u8;
        let v4472_x_2 = s("show ");
        let v4473_x_2 = ctor(6, [v4472_x_2.clone()], 1).u8(0, v4472_x_1).finish();
        let v4473_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4474_x_1 = ctor(2, [v4473_x_3.clone(), v4473_x_2.clone(), v4473_x_1.clone()], 0).finish();
        let v4474_x_2 = nat(1022);
        let v4470_x_1 = s("show");
        let v4470_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4470_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4470_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4474_x_3 = f_l_lean_name_mkstr4(v4470_x_4.clone(), v4470_x_3.clone(), v4470_x_2.clone(), v4470_x_1.clone());
        ctor(3, [v4474_x_3.clone(), v4474_x_2.clone(), v4474_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.showTerm", module = "Init.Tactics")] pub c_l_lean_parser_tactic_showterm "Lean.Parser.Tactic.showTerm" = {
        let v4478_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v4477_x_1 = 0u8;
        let v4477_x_2 = c_l_lean_parser_tactic_showterm_closed_2();
        let v4478_x_2 = ctor(6, [v4477_x_2.clone()], 1).u8(0, v4477_x_1).finish();
        let v4478_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4479_x_1 = ctor(2, [v4478_x_3.clone(), v4478_x_2.clone(), v4478_x_1.clone()], 0).finish();
        let v4479_x_2 = nat(1022);
        let v4476_x_1 = s("showTerm");
        let v4476_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4476_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4476_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4479_x_3 = f_l_lean_name_mkstr4(v4476_x_4.clone(), v4476_x_3.clone(), v4476_x_2.clone(), v4476_x_1.clone());
        ctor(3, [v4479_x_3.clone(), v4479_x_2.clone(), v4479_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_showterm_closed_2 "Lean.Parser.Tactic.showTerm._closed_2" = { s("show_term ") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.showTermElab", module = "Init.Tactics")] pub c_l_lean_parser_tactic_showtermelab "Lean.Parser.Tactic.showTermElab" = {
        let v4483_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4482_x_1 = c_l_lean_parser_tactic_showterm_closed_2();
        let v4483_x_2 = ctor(5, [v4482_x_1.clone()], 0).finish();
        let v4483_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4484_x_1 = ctor(2, [v4483_x_3.clone(), v4483_x_2.clone(), v4483_x_1.clone()], 0).finish();
        let v4484_x_2 = nat(1022);
        let v4481_x_1 = s("showTermElab");
        let v4481_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4481_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4481_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4484_x_3 = f_l_lean_name_mkstr4(v4481_x_4.clone(), v4481_x_3.clone(), v4481_x_2.clone(), v4481_x_1.clone());
        ctor(3, [v4484_x_3.clone(), v4484_x_2.clone(), v4484_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simp", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simp "Lean.Parser.Tactic.simp" = {
        let v4492_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v4489_x_1 = c_l_lean_parser_tactic_rwruleseq_closed_11();
        let v4486_x_1 = 1u8;
        let v4486_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let v4486_x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let v4486_x_4 = c_l_lean_parser_tactic_simp_closed_11();
        let v4487_x_1 = ctor(10, [v4486_x_4.clone(), v4486_x_3.clone(), v4486_x_2.clone()], 1).u8(0, v4486_x_1).finish();
        let v4487_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_28();
        let v4488_x_1 = ctor(1, [v4487_x_2.clone(), v4487_x_1.clone()], 0).finish();
        let v4488_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_3();
        let v4488_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4489_x_2 = ctor(2, [v4488_x_3.clone(), v4488_x_2.clone(), v4488_x_1.clone()], 0).finish();
        let v4489_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4490_x_1 = ctor(2, [v4489_x_3.clone(), v4489_x_2.clone(), v4489_x_1.clone()], 0).finish();
        let v4490_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v4491_x_1 = ctor(1, [v4490_x_2.clone(), v4490_x_1.clone()], 0).finish();
        let v4498_x_1 = c_l_lean_parser_tactic_simp_closed_8();
        let v4495_x_1 = c_l_lean_parser_tactic_simp_closed_4();
        let v4494_x_1 = c_l_lean_parser_tactic_optconfig();
        let v4494_x_2 = c_l_lean_parser_tactic_simp_closed_2();
        let v4494_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4495_x_2 = ctor(2, [v4494_x_3.clone(), v4494_x_2.clone(), v4494_x_1.clone()], 0).finish();
        let v4495_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4498_x_2 = ctor(2, [v4495_x_3.clone(), v4495_x_2.clone(), v4495_x_1.clone()], 0).finish();
        let v4498_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4491_x_2 = ctor(2, [v4498_x_3.clone(), v4498_x_2.clone(), v4498_x_1.clone()], 0).finish();
        let v4491_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4492_x_2 = ctor(2, [v4491_x_3.clone(), v4491_x_2.clone(), v4491_x_1.clone()], 0).finish();
        let v4492_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4493_x_1 = ctor(2, [v4492_x_3.clone(), v4492_x_2.clone(), v4492_x_1.clone()], 0).finish();
        let v4493_x_2 = nat(1022);
        let v4485_x_1 = c_l_lean_parser_tactic_simp_closed_0();
        let v4485_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4485_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4485_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4493_x_3 = f_l_lean_name_mkstr4(v4485_x_4.clone(), v4485_x_3.clone(), v4485_x_2.clone(), v4485_x_1.clone());
        ctor(3, [v4493_x_3.clone(), v4493_x_2.clone(), v4493_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simp_closed_0 "Lean.Parser.Tactic.simp._closed_0" = { s("simp") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simp_closed_10 "Lean.Parser.Tactic.simp._closed_10" = {
        let x_1 = c_l_lean_parser_tactic_simplemma();
        let x_2 = c_l_lean_parser_tactic_simperase();
        let x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simp_closed_11 "Lean.Parser.Tactic.simp._closed_11" = {
        let x_1 = c_l_lean_parser_tactic_simp_closed_10();
        let x_2 = c_l_lean_parser_tactic_simpstar();
        let x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simp_closed_2 "Lean.Parser.Tactic.simp._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_simp_closed_0();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simp_closed_4 "Lean.Parser.Tactic.simp._closed_4" = {
        let x_1 = c_l_lean_parser_tactic_discharger();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simp_closed_8 "Lean.Parser.Tactic.simp._closed_8" = {
        let v4497_x_1 = 0u8;
        let v4497_x_2 = s(" only");
        let x_1 = ctor(6, [v4497_x_2.clone()], 1).u8(0, v4497_x_1).finish();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpa", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simpa "Lean.Parser.Tactic.simpa" = {
        let v4504_x_1 = c_l_lean_parser_tactic_simpaargsrest();
        let v4504_x_2 = c_l_lean_parser_tactic_simpa_closed_6();
        let v4504_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4505_x_1 = ctor(2, [v4504_x_3.clone(), v4504_x_2.clone(), v4504_x_1.clone()], 0).finish();
        let v4505_x_2 = nat(1022);
        let v4499_x_1 = c_l_lean_parser_tactic_simpa_closed_0();
        let v4499_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4499_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4499_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4505_x_3 = f_l_lean_name_mkstr4(v4499_x_4.clone(), v4499_x_3.clone(), v4499_x_2.clone(), v4499_x_1.clone());
        ctor(3, [v4505_x_3.clone(), v4505_x_2.clone(), v4505_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simpa_closed_0 "Lean.Parser.Tactic.simpa._closed_0" = { s("simpa") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simpa_closed_6 "Lean.Parser.Tactic.simpa._closed_6" = {
        let x_1 = c_l_lean_parser_tactic_simptrace_closed_6();
        let v4501_x_1 = s("?");
        let v4502_x_1 = ctor(5, [v4501_x_1.clone()], 0).finish();
        let v4502_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v4503_x_1 = ctor(1, [v4502_x_2.clone(), v4502_x_1.clone()], 0).finish();
        let v4500_x_1 = 0u8;
        let v4500_x_2 = c_l_lean_parser_tactic_simpa_closed_0();
        let v4503_x_2 = ctor(6, [v4500_x_2.clone()], 1).u8(0, v4500_x_1).finish();
        let v4503_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_2 = ctor(2, [v4503_x_3.clone(), v4503_x_2.clone(), v4503_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpaArgsRest", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simpaargsrest "Lean.Parser.Tactic.simpaArgsRest" = {
        let v4507_x_1 = c_l_lean_parser_tactic_simpaargsrest_closed_10();
        let v4507_x_2 = c_l_lean_parser_tactic_simpaargsrest_closed_6();
        let v4507_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4508_x_1 = ctor(2, [v4507_x_3.clone(), v4507_x_2.clone(), v4507_x_1.clone()], 0).finish();
        let v4506_x_1 = c_l_lean_parser_tactic_simpaargsrest_closed_0();
        let v4506_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4506_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4506_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4508_x_2 = f_l_lean_name_mkstr4(v4506_x_4.clone(), v4506_x_3.clone(), v4506_x_2.clone(), v4506_x_1.clone());
        let v4508_x_3 = c_l_lean_parser_tactic_simpaargsrest_closed_0();
        ctor(9, [v4508_x_3.clone(), v4508_x_2.clone(), v4508_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simpaargsrest_closed_0 "Lean.Parser.Tactic.simpaArgsRest._closed_0" = { s("simpaArgsRest") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simpaargsrest_closed_10 "Lean.Parser.Tactic.simpaArgsRest._closed_10" = {
        let v4514_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4514_x_2 = c_l_lean_parser_tactic_simpaargsrest_closed_8();
        let v4514_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_1 = ctor(2, [v4514_x_3.clone(), v4514_x_2.clone(), v4514_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simpaargsrest_closed_6 "Lean.Parser.Tactic.simpaArgsRest._closed_6" = {
        let x_1 = c_l_lean_parser_tactic_simptraceargsrest_closed_4();
        let v4510_x_1 = 0u8;
        let v4510_x_2 = s(" only ");
        let v4511_x_1 = ctor(6, [v4510_x_2.clone()], 1).u8(0, v4510_x_1).finish();
        let v4511_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v4512_x_1 = ctor(1, [v4511_x_2.clone(), v4511_x_1.clone()], 0).finish();
        let v4512_x_2 = c_l_lean_parser_tactic_simptraceargsrest_closed_2();
        let v4512_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_2 = ctor(2, [v4512_x_3.clone(), v4512_x_2.clone(), v4512_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simpaargsrest_closed_8 "Lean.Parser.Tactic.simpaArgsRest._closed_8" = { let x_1 = s(" using "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpAll", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simpall "Lean.Parser.Tactic.simpAll" = {
        let v4518_x_1 = c_l_lean_parser_tactic_simpall_closed_11();
        let v4524_x_1 = c_l_lean_parser_tactic_simp_closed_8();
        let v4523_x_1 = c_l_lean_parser_tactic_simp_closed_4();
        let v4522_x_1 = c_l_lean_parser_tactic_optconfig();
        let v4521_x_1 = 0u8;
        let v4521_x_2 = s("simp_all");
        let v4522_x_2 = ctor(6, [v4521_x_2.clone()], 1).u8(0, v4521_x_1).finish();
        let v4522_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4523_x_2 = ctor(2, [v4522_x_3.clone(), v4522_x_2.clone(), v4522_x_1.clone()], 0).finish();
        let v4523_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4524_x_2 = ctor(2, [v4523_x_3.clone(), v4523_x_2.clone(), v4523_x_1.clone()], 0).finish();
        let v4524_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4518_x_2 = ctor(2, [v4524_x_3.clone(), v4524_x_2.clone(), v4524_x_1.clone()], 0).finish();
        let v4518_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4519_x_1 = ctor(2, [v4518_x_3.clone(), v4518_x_2.clone(), v4518_x_1.clone()], 0).finish();
        let v4519_x_2 = nat(1022);
        let v4516_x_1 = s("simpAll");
        let v4516_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4516_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4516_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4519_x_3 = f_l_lean_name_mkstr4(v4516_x_4.clone(), v4516_x_3.clone(), v4516_x_2.clone(), v4516_x_1.clone());
        ctor(3, [v4519_x_3.clone(), v4519_x_2.clone(), v4519_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simpall_closed_11 "Lean.Parser.Tactic.simpAll._closed_11" = {
        let v4517_x_1 = c_l_lean_parser_tactic_rwruleseq_closed_11();
        let v4525_x_1 = 1u8;
        let v4525_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let v4525_x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let v4525_x_4 = c_l_lean_parser_tactic_simp_closed_10();
        let v4526_x_1 = ctor(10, [v4525_x_4.clone(), v4525_x_3.clone(), v4525_x_2.clone()], 1).u8(0, v4525_x_1).finish();
        let v4526_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_28();
        let v4527_x_1 = ctor(1, [v4526_x_2.clone(), v4526_x_1.clone()], 0).finish();
        let v4527_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_3();
        let v4527_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4517_x_2 = ctor(2, [v4527_x_3.clone(), v4527_x_2.clone(), v4527_x_1.clone()], 0).finish();
        let v4517_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_1 = ctor(2, [v4517_x_3.clone(), v4517_x_2.clone(), v4517_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpAllTrace", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simpalltrace "Lean.Parser.Tactic.simpAllTrace" = {
        let v4533_x_1 = c_l_lean_parser_tactic_simpalltraceargsrest();
        let v4532_x_1 = c_l_lean_parser_tactic_simptrace_closed_6();
        let v4531_x_1 = 0u8;
        let v4531_x_2 = s("simp_all?");
        let v4532_x_2 = ctor(6, [v4531_x_2.clone()], 1).u8(0, v4531_x_1).finish();
        let v4532_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4533_x_2 = ctor(2, [v4532_x_3.clone(), v4532_x_2.clone(), v4532_x_1.clone()], 0).finish();
        let v4533_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4534_x_1 = ctor(2, [v4533_x_3.clone(), v4533_x_2.clone(), v4533_x_1.clone()], 0).finish();
        let v4534_x_2 = nat(1022);
        let v4529_x_1 = s("simpAllTrace");
        let v4529_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4529_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4529_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4534_x_3 = f_l_lean_name_mkstr4(v4529_x_4.clone(), v4529_x_3.clone(), v4529_x_2.clone(), v4529_x_1.clone());
        ctor(3, [v4534_x_3.clone(), v4534_x_2.clone(), v4534_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpAllTraceArgsRest", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simpalltraceargsrest "Lean.Parser.Tactic.simpAllTraceArgsRest" = {
        let v4536_x_1 = c_l_lean_parser_tactic_simpalltraceargsrest_closed_2();
        let v4536_x_2 = c_l_lean_parser_tactic_simptraceargsrest_closed_3();
        let v4536_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4537_x_1 = ctor(2, [v4536_x_3.clone(), v4536_x_2.clone(), v4536_x_1.clone()], 0).finish();
        let v4535_x_1 = c_l_lean_parser_tactic_simpalltraceargsrest_closed_0();
        let v4535_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4535_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4535_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4537_x_2 = f_l_lean_name_mkstr4(v4535_x_4.clone(), v4535_x_3.clone(), v4535_x_2.clone(), v4535_x_1.clone());
        let v4537_x_3 = c_l_lean_parser_tactic_simpalltraceargsrest_closed_0();
        ctor(9, [v4537_x_3.clone(), v4537_x_2.clone(), v4537_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simpalltraceargsrest_closed_0 "Lean.Parser.Tactic.simpAllTraceArgsRest._closed_0" = { s("simpAllTraceArgsRest") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simpalltraceargsrest_closed_2 "Lean.Parser.Tactic.simpAllTraceArgsRest._closed_2" = {
        let x_1 = c_l_lean_parser_tactic_dsimpargs();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpArg", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simparg "Lean.Parser.Tactic.simpArg" = { c_l_lean_parser_tactic_simp_closed_11() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpArgs", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simpargs "Lean.Parser.Tactic.simpArgs" = {
        let v4541_x_1 = c_l_lean_parser_tactic_rwruleseq_closed_11();
        let v4539_x_1 = 1u8;
        let v4539_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let v4539_x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let v4539_x_4 = c_l_lean_parser_tactic_simparg();
        let v4540_x_1 = ctor(10, [v4539_x_4.clone(), v4539_x_3.clone(), v4539_x_2.clone()], 1).u8(0, v4539_x_1).finish();
        let v4540_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_3();
        let v4540_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4541_x_2 = ctor(2, [v4540_x_3.clone(), v4540_x_2.clone(), v4540_x_1.clone()], 0).finish();
        let v4541_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4542_x_1 = ctor(2, [v4541_x_3.clone(), v4541_x_2.clone(), v4541_x_1.clone()], 0).finish();
        let v4538_x_1 = c_l_lean_parser_tactic_simpargs_closed_0();
        let v4538_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4538_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4538_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4542_x_2 = f_l_lean_name_mkstr4(v4538_x_4.clone(), v4538_x_3.clone(), v4538_x_2.clone(), v4538_x_1.clone());
        let v4542_x_3 = c_l_lean_parser_tactic_simpargs_closed_0();
        ctor(9, [v4542_x_3.clone(), v4542_x_2.clone(), v4542_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simpargs_closed_0 "Lean.Parser.Tactic.simpArgs._closed_0" = { s("simpArgs") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpaUsingBang", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simpausingbang "Lean.Parser.Tactic.simpaUsingBang" = {
        let v4545_x_1 = c_l_lean_parser_tactic_simpausingbangargsrest();
        let v4545_x_2 = c_l_lean_parser_tactic_simpa_closed_6();
        let v4545_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4546_x_1 = ctor(2, [v4545_x_3.clone(), v4545_x_2.clone(), v4545_x_1.clone()], 0).finish();
        let v4546_x_2 = nat(1022);
        let v4544_x_1 = s("simpaUsingBang");
        let v4544_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4544_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4544_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4546_x_3 = f_l_lean_name_mkstr4(v4544_x_4.clone(), v4544_x_3.clone(), v4544_x_2.clone(), v4544_x_1.clone());
        ctor(3, [v4546_x_3.clone(), v4546_x_2.clone(), v4546_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpaUsingBangArgsRest", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simpausingbangargsrest "Lean.Parser.Tactic.simpaUsingBangArgsRest" = {
        let v4551_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4549_x_1 = s(" using! ");
        let v4550_x_1 = ctor(5, [v4549_x_1.clone()], 0).finish();
        let v4550_x_2 = c_l_lean_parser_tactic_simpaargsrest_closed_6();
        let v4550_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4551_x_2 = ctor(2, [v4550_x_3.clone(), v4550_x_2.clone(), v4550_x_1.clone()], 0).finish();
        let v4551_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4552_x_1 = ctor(2, [v4551_x_3.clone(), v4551_x_2.clone(), v4551_x_1.clone()], 0).finish();
        let v4547_x_1 = c_l_lean_parser_tactic_simpausingbangargsrest_closed_0();
        let v4547_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4547_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4547_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4552_x_2 = f_l_lean_name_mkstr4(v4547_x_4.clone(), v4547_x_3.clone(), v4547_x_2.clone(), v4547_x_1.clone());
        let v4552_x_3 = c_l_lean_parser_tactic_simpausingbangargsrest_closed_0();
        ctor(9, [v4552_x_3.clone(), v4552_x_2.clone(), v4552_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simpausingbangargsrest_closed_0 "Lean.Parser.Tactic.simpaUsingBangArgsRest._closed_0" = { s("simpaUsingBangArgsRest") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpErase", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simperase "Lean.Parser.Tactic.simpErase" = {
        let v4554_x_1 = c_l_lean_parser_tactic_simperase_closed_2();
        let v4553_x_1 = c_l_lean_parser_tactic_simperase_closed_0();
        let v4553_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4553_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4553_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4554_x_2 = f_l_lean_name_mkstr4(v4553_x_4.clone(), v4553_x_3.clone(), v4553_x_2.clone(), v4553_x_1.clone());
        let v4554_x_3 = c_l_lean_parser_tactic_simperase_closed_0();
        ctor(9, [v4554_x_3.clone(), v4554_x_2.clone(), v4554_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simperase_closed_0 "Lean.Parser.Tactic.simpErase._closed_0" = { s("simpErase") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simperase_closed_2 "Lean.Parser.Tactic.simpErase._closed_2" = {
        let x_1 = c_l_lean_parser_tactic_intro_closed_8();
        let x_2 = c_l_lean_parser_tactic_locationtype_closed_6();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpLemma", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simplemma "Lean.Parser.Tactic.simpLemma" = {
        let v4558_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4557_x_1 = c_l_lean_parser_tactic_rwrule_closed_5();
        let v4557_x_2 = c_l_lean_parser_tactic_simplemma_closed_3();
        let v4557_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4558_x_2 = ctor(2, [v4557_x_3.clone(), v4557_x_2.clone(), v4557_x_1.clone()], 0).finish();
        let v4558_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4559_x_1 = ctor(2, [v4558_x_3.clone(), v4558_x_2.clone(), v4558_x_1.clone()], 0).finish();
        let v4559_x_2 = c_l_lean_parser_tactic_location_closed_3();
        let v4560_x_1 = ctor(1, [v4559_x_2.clone(), v4559_x_1.clone()], 0).finish();
        let v4555_x_1 = c_l_lean_parser_tactic_simplemma_closed_0();
        let v4555_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4555_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4555_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4560_x_2 = f_l_lean_name_mkstr4(v4555_x_4.clone(), v4555_x_3.clone(), v4555_x_2.clone(), v4555_x_1.clone());
        let v4560_x_3 = c_l_lean_parser_tactic_simplemma_closed_0();
        ctor(9, [v4560_x_3.clone(), v4560_x_2.clone(), v4560_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simplemma_closed_0 "Lean.Parser.Tactic.simpLemma._closed_0" = { s("simpLemma") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simplemma_closed_3 "Lean.Parser.Tactic.simpLemma._closed_3" = {
        let v4556_x_1 = c_l_lean_parser_tactic_simppost();
        let v4556_x_2 = c_l_lean_parser_tactic_simppre();
        let v4556_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let x_1 = ctor(2, [v4556_x_3.clone(), v4556_x_2.clone(), v4556_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpPost", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simppost "Lean.Parser.Tactic.simpPost" = {
        let v4563_x_1 = s("↑");
        let v4564_x_1 = ctor(5, [v4563_x_1.clone()], 0).finish();
        let v4561_x_1 = c_l_lean_parser_tactic_simppost_closed_0();
        let v4561_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4561_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4561_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4564_x_2 = f_l_lean_name_mkstr4(v4561_x_4.clone(), v4561_x_3.clone(), v4561_x_2.clone(), v4561_x_1.clone());
        let v4564_x_3 = c_l_lean_parser_tactic_simppost_closed_0();
        ctor(9, [v4564_x_3.clone(), v4564_x_2.clone(), v4564_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simppost_closed_0 "Lean.Parser.Tactic.simpPost._closed_0" = { s("simpPost") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpPre", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simppre "Lean.Parser.Tactic.simpPre" = {
        let v4567_x_1 = s("↓");
        let v4568_x_1 = ctor(5, [v4567_x_1.clone()], 0).finish();
        let v4565_x_1 = c_l_lean_parser_tactic_simppre_closed_0();
        let v4565_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4565_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4565_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4568_x_2 = f_l_lean_name_mkstr4(v4565_x_4.clone(), v4565_x_3.clone(), v4565_x_2.clone(), v4565_x_1.clone());
        let v4568_x_3 = c_l_lean_parser_tactic_simppre_closed_0();
        ctor(9, [v4568_x_3.clone(), v4568_x_2.clone(), v4568_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simppre_closed_0 "Lean.Parser.Tactic.simpPre._closed_0" = { s("simpPre") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpStar", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simpstar "Lean.Parser.Tactic.simpStar" = {
        let v4570_x_1 = c_l_lean_parser_tactic_clearvaluestar_closed_3();
        let v4569_x_1 = c_l_lean_parser_tactic_simpstar_closed_0();
        let v4569_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4569_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4569_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4570_x_2 = f_l_lean_name_mkstr4(v4569_x_4.clone(), v4569_x_3.clone(), v4569_x_2.clone(), v4569_x_1.clone());
        let v4570_x_3 = c_l_lean_parser_tactic_simpstar_closed_0();
        ctor(9, [v4570_x_3.clone(), v4570_x_2.clone(), v4570_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simpstar_closed_0 "Lean.Parser.Tactic.simpStar._closed_0" = { s("simpStar") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpTrace", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simptrace "Lean.Parser.Tactic.simpTrace" = {
        let v4578_x_1 = c_l_lean_parser_tactic_simptraceargsrest();
        let v4577_x_1 = c_l_lean_parser_tactic_simptrace_closed_6();
        let v4574_x_1 = 0u8;
        let v4574_x_2 = s("simp?");
        let v4577_x_2 = ctor(6, [v4574_x_2.clone()], 1).u8(0, v4574_x_1).finish();
        let v4577_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4578_x_2 = ctor(2, [v4577_x_3.clone(), v4577_x_2.clone(), v4577_x_1.clone()], 0).finish();
        let v4578_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4579_x_1 = ctor(2, [v4578_x_3.clone(), v4578_x_2.clone(), v4578_x_1.clone()], 0).finish();
        let v4579_x_2 = nat(1022);
        let v4572_x_1 = s("simpTrace");
        let v4572_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4572_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4572_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4579_x_3 = f_l_lean_name_mkstr4(v4572_x_4.clone(), v4572_x_3.clone(), v4572_x_2.clone(), v4572_x_1.clone());
        ctor(3, [v4579_x_3.clone(), v4579_x_2.clone(), v4579_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simptrace_closed_6 "Lean.Parser.Tactic.simpTrace._closed_6" = {
        let v4576_x_1 = s("!");
        let x_1 = ctor(5, [v4576_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.simpTraceArgsRest", module = "Init.Tactics")] pub c_l_lean_parser_tactic_simptraceargsrest "Lean.Parser.Tactic.simpTraceArgsRest" = {
        let v4582_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v4581_x_1 = c_l_lean_parser_tactic_simptraceargsrest_closed_4();
        let v4581_x_2 = c_l_lean_parser_tactic_simptraceargsrest_closed_3();
        let v4581_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4582_x_2 = ctor(2, [v4581_x_3.clone(), v4581_x_2.clone(), v4581_x_1.clone()], 0).finish();
        let v4582_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4583_x_1 = ctor(2, [v4582_x_3.clone(), v4582_x_2.clone(), v4582_x_1.clone()], 0).finish();
        let v4580_x_1 = c_l_lean_parser_tactic_simptraceargsrest_closed_0();
        let v4580_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4580_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4580_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4583_x_2 = f_l_lean_name_mkstr4(v4580_x_4.clone(), v4580_x_3.clone(), v4580_x_2.clone(), v4580_x_1.clone());
        let v4583_x_3 = c_l_lean_parser_tactic_simptraceargsrest_closed_0();
        ctor(9, [v4583_x_3.clone(), v4583_x_2.clone(), v4583_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simptraceargsrest_closed_0 "Lean.Parser.Tactic.simpTraceArgsRest._closed_0" = { s("simpTraceArgsRest") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simptraceargsrest_closed_2 "Lean.Parser.Tactic.simpTraceArgsRest._closed_2" = {
        let x_1 = c_l_lean_parser_tactic_simp_closed_4();
        let x_2 = c_l_lean_parser_tactic_optconfig();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simptraceargsrest_closed_3 "Lean.Parser.Tactic.simpTraceArgsRest._closed_3" = {
        let x_1 = c_l_lean_parser_tactic_simp_closed_8();
        let x_2 = c_l_lean_parser_tactic_simptraceargsrest_closed_2();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_simptraceargsrest_closed_4 "Lean.Parser.Tactic.simpTraceArgsRest._closed_4" = {
        let x_1 = c_l_lean_parser_tactic_simpargs();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.skip", module = "Init.Tactics")] pub c_l_lean_parser_tactic_skip "Lean.Parser.Tactic.skip" = {
        let v4585_x_1 = 0u8;
        let v4585_x_2 = c_l_lean_parser_tactic_skip_closed_0();
        let v4586_x_1 = ctor(6, [v4585_x_2.clone()], 1).u8(0, v4585_x_1).finish();
        let v4586_x_2 = nat(1024);
        let v4584_x_1 = c_l_lean_parser_tactic_skip_closed_0();
        let v4584_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4584_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4584_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4586_x_3 = f_l_lean_name_mkstr4(v4584_x_4.clone(), v4584_x_3.clone(), v4584_x_2.clone(), v4584_x_1.clone());
        ctor(3, [v4586_x_3.clone(), v4586_x_2.clone(), v4586_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_skip_closed_0 "Lean.Parser.Tactic.skip._closed_0" = { s("skip") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.sleep", module = "Init.Tactics")] pub c_l_lean_parser_tactic_sleep "Lean.Parser.Tactic.sleep" = {
        let v4591_x_1 = c_l_lean_parser_tactic_rotateleft_closed_8();
        let v4590_x_1 = 0u8;
        let v4590_x_2 = s("sleep ");
        let v4591_x_2 = ctor(6, [v4590_x_2.clone()], 1).u8(0, v4590_x_1).finish();
        let v4591_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4592_x_1 = ctor(2, [v4591_x_3.clone(), v4591_x_2.clone(), v4591_x_1.clone()], 0).finish();
        let v4592_x_2 = nat(1022);
        let v4588_x_1 = s("sleep");
        let v4588_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4588_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4588_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4592_x_3 = f_l_lean_name_mkstr4(v4588_x_4.clone(), v4588_x_3.clone(), v4588_x_2.clone(), v4588_x_1.clone());
        ctor(3, [v4592_x_3.clone(), v4592_x_2.clone(), v4592_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.solveByElim", module = "Init.Tactics")] pub c_l_lean_parser_tactic_solvebyelim "Lean.Parser.Tactic.solveByElim" = {
        let v4604_x_1 = c_l_lean_parser_tactic_solvebyelim_closed_10();
        let v4612_x_1 = c_l_lean_parser_tactic_solvebyelim_closed_8();
        let v4611_x_1 = c_l_lean_parser_tactic_simp_closed_8();
        let v4610_x_1 = c_l_lean_parser_tactic_optconfig();
        let v4608_x_1 = c_l_lean_parser_tactic_clearvaluestar_closed_3();
        let v4608_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v4609_x_1 = ctor(1, [v4608_x_2.clone(), v4608_x_1.clone()], 0).finish();
        let v4607_x_1 = 0u8;
        let v4607_x_2 = s("solve_by_elim");
        let v4609_x_2 = ctor(6, [v4607_x_2.clone()], 1).u8(0, v4607_x_1).finish();
        let v4609_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4610_x_2 = ctor(2, [v4609_x_3.clone(), v4609_x_2.clone(), v4609_x_1.clone()], 0).finish();
        let v4610_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4611_x_2 = ctor(2, [v4610_x_3.clone(), v4610_x_2.clone(), v4610_x_1.clone()], 0).finish();
        let v4611_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4612_x_2 = ctor(2, [v4611_x_3.clone(), v4611_x_2.clone(), v4611_x_1.clone()], 0).finish();
        let v4612_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4604_x_2 = ctor(2, [v4612_x_3.clone(), v4612_x_2.clone(), v4612_x_1.clone()], 0).finish();
        let v4604_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4605_x_1 = ctor(2, [v4604_x_3.clone(), v4604_x_2.clone(), v4604_x_1.clone()], 0).finish();
        let v4605_x_2 = nat(1022);
        let v4603_x_1 = s("solveByElim");
        let v4603_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4603_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4603_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4605_x_3 = f_l_lean_name_mkstr4(v4603_x_4.clone(), v4603_x_3.clone(), v4603_x_2.clone(), v4603_x_1.clone());
        ctor(3, [v4605_x_3.clone(), v4605_x_2.clone(), v4605_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.SolveByElim.arg", module = "Init.Tactics")] pub c_l_lean_parser_tactic_solvebyelim_arg "Lean.Parser.Tactic.SolveByElim.arg" = {
        let v4594_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4594_x_2 = c_l_lean_parser_tactic_solvebyelim_erase();
        let v4594_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v4595_x_1 = ctor(2, [v4594_x_3.clone(), v4594_x_2.clone(), v4594_x_1.clone()], 0).finish();
        let v4595_x_2 = c_l_lean_parser_tactic_solvebyelim_star();
        let v4595_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        let v4596_x_1 = ctor(2, [v4595_x_3.clone(), v4595_x_2.clone(), v4595_x_1.clone()], 0).finish();
        let v4593_x_1 = c_l_lean_parser_tactic_solvebyelim_arg_closed_0();
        let v4593_x_2 = c_l_lean_parser_tactic_solvebyelim_erase_closed_1();
        let v4593_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4593_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4593_x_5 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4596_x_2 = f_l_lean_name_mkstr5(v4593_x_5.clone(), v4593_x_4.clone(), v4593_x_3.clone(), v4593_x_2.clone(), v4593_x_1.clone());
        let v4596_x_3 = c_l_lean_parser_tactic_solvebyelim_arg_closed_0();
        ctor(9, [v4596_x_3.clone(), v4596_x_2.clone(), v4596_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_solvebyelim_arg_closed_0 "Lean.Parser.Tactic.SolveByElim.arg._closed_0" = { s("arg") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.SolveByElim.args", module = "Init.Tactics")] pub c_l_lean_parser_tactic_solvebyelim_args "Lean.Parser.Tactic.SolveByElim.args" = {
        let v4600_x_1 = c_l_lean_parser_tactic_rwruleseq_closed_11();
        let v4598_x_1 = 0u8;
        let v4598_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let v4598_x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let v4598_x_4 = c_l_lean_parser_tactic_solvebyelim_arg();
        let v4599_x_1 = ctor(10, [v4598_x_4.clone(), v4598_x_3.clone(), v4598_x_2.clone()], 1).u8(0, v4598_x_1).finish();
        let v4599_x_2 = c_l_lean_parser_tactic_rwruleseq_closed_3();
        let v4599_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4600_x_2 = ctor(2, [v4599_x_3.clone(), v4599_x_2.clone(), v4599_x_1.clone()], 0).finish();
        let v4600_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4601_x_1 = ctor(2, [v4600_x_3.clone(), v4600_x_2.clone(), v4600_x_1.clone()], 0).finish();
        let v4597_x_1 = c_l_lean_parser_tactic_solvebyelim_args_closed_0();
        let v4597_x_2 = c_l_lean_parser_tactic_solvebyelim_erase_closed_1();
        let v4597_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4597_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4597_x_5 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4601_x_2 = f_l_lean_name_mkstr5(v4597_x_5.clone(), v4597_x_4.clone(), v4597_x_3.clone(), v4597_x_2.clone(), v4597_x_1.clone());
        let v4601_x_3 = c_l_lean_parser_tactic_solvebyelim_args_closed_0();
        ctor(9, [v4601_x_3.clone(), v4601_x_2.clone(), v4601_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_solvebyelim_args_closed_0 "Lean.Parser.Tactic.SolveByElim.args._closed_0" = { s("args") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_solvebyelim_closed_10 "Lean.Parser.Tactic.solveByElim._closed_10" = {
        let x_1 = c_l_lean_parser_tactic_solvebyelim_using();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_solvebyelim_closed_8 "Lean.Parser.Tactic.solveByElim._closed_8" = {
        let x_1 = c_l_lean_parser_tactic_solvebyelim_args();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.SolveByElim.erase", module = "Init.Tactics")] pub c_l_lean_parser_tactic_solvebyelim_erase "Lean.Parser.Tactic.SolveByElim.erase" = {
        let v4614_x_1 = c_l_lean_parser_tactic_simperase_closed_2();
        let v4613_x_1 = c_l_lean_parser_tactic_solvebyelim_erase_closed_0();
        let v4613_x_2 = c_l_lean_parser_tactic_solvebyelim_erase_closed_1();
        let v4613_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4613_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4613_x_5 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4614_x_2 = f_l_lean_name_mkstr5(v4613_x_5.clone(), v4613_x_4.clone(), v4613_x_3.clone(), v4613_x_2.clone(), v4613_x_1.clone());
        let v4614_x_3 = c_l_lean_parser_tactic_solvebyelim_erase_closed_0();
        ctor(9, [v4614_x_3.clone(), v4614_x_2.clone(), v4614_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_solvebyelim_erase_closed_0 "Lean.Parser.Tactic.SolveByElim.erase._closed_0" = { s("erase") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_solvebyelim_erase_closed_1 "Lean.Parser.Tactic.SolveByElim.erase._closed_1" = { s("SolveByElim") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.SolveByElim.star", module = "Init.Tactics")] pub c_l_lean_parser_tactic_solvebyelim_star "Lean.Parser.Tactic.SolveByElim.star" = {
        let v4616_x_1 = c_l_lean_parser_tactic_clearvaluestar_closed_3();
        let v4615_x_1 = c_l_lean_parser_tactic_solvebyelim_star_closed_0();
        let v4615_x_2 = c_l_lean_parser_tactic_solvebyelim_erase_closed_1();
        let v4615_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4615_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4615_x_5 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4616_x_2 = f_l_lean_name_mkstr5(v4615_x_5.clone(), v4615_x_4.clone(), v4615_x_3.clone(), v4615_x_2.clone(), v4615_x_1.clone());
        let v4616_x_3 = c_l_lean_parser_tactic_solvebyelim_star_closed_0();
        ctor(9, [v4616_x_3.clone(), v4616_x_2.clone(), v4616_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_solvebyelim_star_closed_0 "Lean.Parser.Tactic.SolveByElim.star._closed_0" = { s("star") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.SolveByElim.using_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_solvebyelim_using "Lean.Parser.Tactic.SolveByElim.using_" = {
        let v4618_x_1 = c_l_lean_parser_tactic_solvebyelim_using_00_closed_2();
        let v4618_x_2 = c_l_lean_parser_tactic_simpaargsrest_closed_8();
        let v4618_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4619_x_1 = ctor(2, [v4618_x_3.clone(), v4618_x_2.clone(), v4618_x_1.clone()], 0).finish();
        let v4617_x_1 = c_l_lean_parser_tactic_solvebyelim_using_00_closed_0();
        let v4617_x_2 = c_l_lean_parser_tactic_solvebyelim_erase_closed_1();
        let v4617_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4617_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4617_x_5 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4619_x_2 = f_l_lean_name_mkstr5(v4617_x_5.clone(), v4617_x_4.clone(), v4617_x_3.clone(), v4617_x_2.clone(), v4617_x_1.clone());
        let v4619_x_3 = c_l_lean_parser_tactic_solvebyelim_using_00_closed_0();
        ctor(9, [v4619_x_3.clone(), v4619_x_2.clone(), v4619_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_solvebyelim_using_00_closed_0 "Lean.Parser.Tactic.SolveByElim.using_._closed_0" = { s("using_") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_solvebyelim_using_00_closed_2 "Lean.Parser.Tactic.SolveByElim.using_._closed_2" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_parser_tactic_rwruleseq_closed_6();
        let x_3 = c_l_lean_parser_tactic_rwruleseq_closed_4();
        let x_4 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        ctor(10, [x_4.clone(), x_3.clone(), x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.specialize", module = "Init.Tactics")] pub c_l_lean_parser_tactic_specialize "Lean.Parser.Tactic.specialize" = {
        let v4624_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4623_x_1 = 0u8;
        let v4623_x_2 = s("specialize ");
        let v4624_x_2 = ctor(6, [v4623_x_2.clone()], 1).u8(0, v4623_x_1).finish();
        let v4624_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4625_x_1 = ctor(2, [v4624_x_3.clone(), v4624_x_2.clone(), v4624_x_1.clone()], 0).finish();
        let v4625_x_2 = nat(1022);
        let v4621_x_1 = s("specialize");
        let v4621_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4621_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4621_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4625_x_3 = f_l_lean_name_mkstr4(v4621_x_4.clone(), v4621_x_3.clone(), v4621_x_2.clone(), v4621_x_1.clone());
        ctor(3, [v4625_x_3.clone(), v4625_x_2.clone(), v4625_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.split", module = "Init.Tactics")] pub c_l_lean_parser_tactic_split "Lean.Parser.Tactic.split" = {
        let v4631_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v4628_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4628_x_2 = c_l_lean_parser_tactic_intro_closed_7();
        let v4628_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4629_x_1 = ctor(2, [v4628_x_3.clone(), v4628_x_2.clone(), v4628_x_1.clone()], 0).finish();
        let v4629_x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let v4630_x_1 = ctor(1, [v4629_x_2.clone(), v4629_x_1.clone()], 0).finish();
        let v4627_x_1 = 0u8;
        let v4627_x_2 = c_l_lean_parser_tactic_split_closed_0();
        let v4630_x_2 = ctor(6, [v4627_x_2.clone()], 1).u8(0, v4627_x_1).finish();
        let v4630_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4631_x_2 = ctor(2, [v4630_x_3.clone(), v4630_x_2.clone(), v4630_x_1.clone()], 0).finish();
        let v4631_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4632_x_1 = ctor(2, [v4631_x_3.clone(), v4631_x_2.clone(), v4631_x_1.clone()], 0).finish();
        let v4632_x_2 = nat(1022);
        let v4626_x_1 = c_l_lean_parser_tactic_split_closed_0();
        let v4626_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4626_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4626_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4632_x_3 = f_l_lean_name_mkstr4(v4626_x_4.clone(), v4626_x_3.clone(), v4626_x_2.clone(), v4626_x_1.clone());
        ctor(3, [v4632_x_3.clone(), v4632_x_2.clone(), v4632_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_split_closed_0 "Lean.Parser.Tactic.split._closed_0" = { s("split") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.subst", module = "Init.Tactics")] pub c_l_lean_parser_tactic_subst "Lean.Parser.Tactic.subst" = {
        let v4635_x_1 = c_l_lean_parser_tactic_revert_closed_5();
        let v4634_x_1 = 0u8;
        let v4634_x_2 = c_l_lean_parser_tactic_subst_closed_0();
        let v4635_x_2 = ctor(6, [v4634_x_2.clone()], 1).u8(0, v4634_x_1).finish();
        let v4635_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4636_x_1 = ctor(2, [v4635_x_3.clone(), v4635_x_2.clone(), v4635_x_1.clone()], 0).finish();
        let v4636_x_2 = nat(1022);
        let v4633_x_1 = c_l_lean_parser_tactic_subst_closed_0();
        let v4633_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4633_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4633_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4636_x_3 = f_l_lean_name_mkstr4(v4633_x_4.clone(), v4633_x_3.clone(), v4633_x_2.clone(), v4633_x_1.clone());
        ctor(3, [v4636_x_3.clone(), v4636_x_2.clone(), v4636_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_subst_closed_0 "Lean.Parser.Tactic.subst._closed_0" = { s("subst") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.substEqs", module = "Init.Tactics")] pub c_l_lean_parser_tactic_substeqs "Lean.Parser.Tactic.substEqs" = {
        let v4640_x_1 = 0u8;
        let v4640_x_2 = s("subst_eqs");
        let v4641_x_1 = ctor(6, [v4640_x_2.clone()], 1).u8(0, v4640_x_1).finish();
        let v4641_x_2 = nat(1024);
        let v4638_x_1 = s("substEqs");
        let v4638_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4638_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4638_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4641_x_3 = f_l_lean_name_mkstr4(v4638_x_4.clone(), v4638_x_3.clone(), v4638_x_2.clone(), v4638_x_1.clone());
        ctor(3, [v4641_x_3.clone(), v4641_x_2.clone(), v4641_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.substVars", module = "Init.Tactics")] pub c_l_lean_parser_tactic_substvars "Lean.Parser.Tactic.substVars" = {
        let v4645_x_1 = 0u8;
        let v4645_x_2 = s("subst_vars");
        let v4646_x_1 = ctor(6, [v4645_x_2.clone()], 1).u8(0, v4645_x_1).finish();
        let v4646_x_2 = nat(1024);
        let v4643_x_1 = s("substVars");
        let v4643_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4643_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4643_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4646_x_3 = f_l_lean_name_mkstr4(v4643_x_4.clone(), v4643_x_3.clone(), v4643_x_2.clone(), v4643_x_1.clone());
        ctor(3, [v4646_x_3.clone(), v4646_x_2.clone(), v4646_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.suggestions", module = "Init.Tactics")] pub c_l_lean_parser_tactic_suggestions "Lean.Parser.Tactic.suggestions" = {
        let v4648_x_1 = 0u8;
        let v4648_x_2 = c_l_lean_parser_tactic_suggestions_closed_0();
        let v4649_x_1 = ctor(6, [v4648_x_2.clone()], 1).u8(0, v4648_x_1).finish();
        let v4649_x_2 = nat(1024);
        let v4647_x_1 = c_l_lean_parser_tactic_suggestions_closed_0();
        let v4647_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4647_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4647_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4649_x_3 = f_l_lean_name_mkstr4(v4647_x_4.clone(), v4647_x_3.clone(), v4647_x_2.clone(), v4647_x_1.clone());
        ctor(3, [v4649_x_3.clone(), v4649_x_2.clone(), v4649_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_suggestions_closed_0 "Lean.Parser.Tactic.suggestions._closed_0" = { s("suggestions") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.symm", module = "Init.Tactics")] pub c_l_lean_parser_tactic_symm "Lean.Parser.Tactic.symm" = {
        let v4660_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v4659_x_1 = 0u8;
        let v4659_x_2 = c_l_lean_parser_tactic_symm_closed_0();
        let v4660_x_2 = ctor(6, [v4659_x_2.clone()], 1).u8(0, v4659_x_1).finish();
        let v4660_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4661_x_1 = ctor(2, [v4660_x_3.clone(), v4660_x_2.clone(), v4660_x_1.clone()], 0).finish();
        let v4661_x_2 = nat(1022);
        let v4658_x_1 = c_l_lean_parser_tactic_symm_closed_0();
        let v4658_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4658_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4658_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4661_x_3 = f_l_lean_name_mkstr4(v4658_x_4.clone(), v4658_x_3.clone(), v4658_x_2.clone(), v4658_x_1.clone());
        ctor(3, [v4661_x_3.clone(), v4661_x_2.clone(), v4661_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_symm_closed_0 "Lean.Parser.Tactic.symm._closed_0" = { s("symm") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.symmSaturate", module = "Init.Tactics")] pub c_l_lean_parser_tactic_symmsaturate "Lean.Parser.Tactic.symmSaturate" = {
        let v4665_x_1 = 0u8;
        let v4665_x_2 = s("symm_saturate");
        let v4666_x_1 = ctor(6, [v4665_x_2.clone()], 1).u8(0, v4665_x_1).finish();
        let v4666_x_2 = nat(1024);
        let v4663_x_1 = s("symmSaturate");
        let v4663_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4663_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4663_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4666_x_3 = f_l_lean_name_mkstr4(v4663_x_4.clone(), v4663_x_3.clone(), v4663_x_2.clone(), v4663_x_1.clone());
        ctor(3, [v4666_x_3.clone(), v4666_x_2.clone(), v4666_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacDepIfThenElse", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacdepifthenelse "Lean.Parser.Tactic.tacDepIfThenElse" = {
        let v4670_x_1 = c_l_lean_parser_tactic_tacifthenelse_closed_26();
        let v4669_x_1 = c_l_lean_parser_tactic_tacifthenelse_closed_21();
        let v4679_x_1 = c_l_lean_parser_tactic_tacifthenelse_closed_18();
        let v4678_x_1 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let v4676_x_1 = c_l_lean_parser_tactic_tacifthenelse_closed_12();
        let v4675_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4674_x_1 = c_l_lean_parser_tactic_clearvaluehyp_closed_6();
        let v4673_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v4673_x_2 = c_l_lean_parser_tactic_tacifthenelse_closed_9();
        let v4673_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4674_x_2 = ctor(2, [v4673_x_3.clone(), v4673_x_2.clone(), v4673_x_1.clone()], 0).finish();
        let v4674_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4675_x_2 = ctor(2, [v4674_x_3.clone(), v4674_x_2.clone(), v4674_x_1.clone()], 0).finish();
        let v4675_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4676_x_2 = ctor(2, [v4675_x_3.clone(), v4675_x_2.clone(), v4675_x_1.clone()], 0).finish();
        let v4676_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4677_x_1 = ctor(2, [v4676_x_3.clone(), v4676_x_2.clone(), v4676_x_1.clone()], 0).finish();
        let v4677_x_2 = c_l_lean_parser_tactic_tacifthenelse_closed_7();
        let v4678_x_2 = ctor(1, [v4677_x_2.clone(), v4677_x_1.clone()], 0).finish();
        let v4678_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4679_x_2 = ctor(2, [v4678_x_3.clone(), v4678_x_2.clone(), v4678_x_1.clone()], 0).finish();
        let v4679_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4680_x_1 = ctor(2, [v4679_x_3.clone(), v4679_x_2.clone(), v4679_x_1.clone()], 0).finish();
        let v4680_x_2 = c_l_lean_parser_tactic_tacifthenelse_closed_5();
        let v4669_x_2 = ctor(1, [v4680_x_2.clone(), v4680_x_1.clone()], 0).finish();
        let v4669_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4670_x_2 = ctor(2, [v4669_x_3.clone(), v4669_x_2.clone(), v4669_x_1.clone()], 0).finish();
        let v4670_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4671_x_1 = ctor(2, [v4670_x_3.clone(), v4670_x_2.clone(), v4670_x_1.clone()], 0).finish();
        let v4671_x_2 = c_l_lean_parser_tactic_tacifthenelse_closed_3();
        let v4672_x_1 = ctor(1, [v4671_x_2.clone(), v4671_x_1.clone()], 0).finish();
        let v4672_x_2 = nat(1022);
        let v4668_x_1 = s("tacDepIfThenElse");
        let v4668_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4668_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4668_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4672_x_3 = f_l_lean_name_mkstr4(v4668_x_4.clone(), v4668_x_3.clone(), v4668_x_2.clone(), v4668_x_1.clone());
        ctor(3, [v4672_x_3.clone(), v4672_x_2.clone(), v4672_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacIfThenElse", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacifthenelse "Lean.Parser.Tactic.tacIfThenElse" = {
        let v4697_x_1 = c_l_lean_parser_tactic_tacifthenelse_closed_26();
        let v4693_x_1 = c_l_lean_parser_tactic_tacifthenelse_closed_21();
        let v4690_x_1 = c_l_lean_parser_tactic_tacifthenelse_closed_18();
        let v4687_x_1 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let v4685_x_1 = c_l_lean_parser_tactic_tacifthenelse_closed_12();
        let v4683_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4683_x_2 = c_l_lean_parser_tactic_tacifthenelse_closed_9();
        let v4683_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4685_x_2 = ctor(2, [v4683_x_3.clone(), v4683_x_2.clone(), v4683_x_1.clone()], 0).finish();
        let v4685_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4686_x_1 = ctor(2, [v4685_x_3.clone(), v4685_x_2.clone(), v4685_x_1.clone()], 0).finish();
        let v4686_x_2 = c_l_lean_parser_tactic_tacifthenelse_closed_7();
        let v4687_x_2 = ctor(1, [v4686_x_2.clone(), v4686_x_1.clone()], 0).finish();
        let v4687_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4690_x_2 = ctor(2, [v4687_x_3.clone(), v4687_x_2.clone(), v4687_x_1.clone()], 0).finish();
        let v4690_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4692_x_1 = ctor(2, [v4690_x_3.clone(), v4690_x_2.clone(), v4690_x_1.clone()], 0).finish();
        let v4692_x_2 = c_l_lean_parser_tactic_tacifthenelse_closed_5();
        let v4693_x_2 = ctor(1, [v4692_x_2.clone(), v4692_x_1.clone()], 0).finish();
        let v4693_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4697_x_2 = ctor(2, [v4693_x_3.clone(), v4693_x_2.clone(), v4693_x_1.clone()], 0).finish();
        let v4697_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4698_x_1 = ctor(2, [v4697_x_3.clone(), v4697_x_2.clone(), v4697_x_1.clone()], 0).finish();
        let v4698_x_2 = c_l_lean_parser_tactic_tacifthenelse_closed_3();
        let v4699_x_1 = ctor(1, [v4698_x_2.clone(), v4698_x_1.clone()], 0).finish();
        let v4699_x_2 = nat(1022);
        let v4682_x_1 = s("tacIfThenElse");
        let v4682_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4682_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4682_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4699_x_3 = f_l_lean_name_mkstr4(v4682_x_4.clone(), v4682_x_3.clone(), v4682_x_2.clone(), v4682_x_1.clone());
        ctor(3, [v4699_x_3.clone(), v4699_x_2.clone(), v4699_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tacifthenelse_closed_12 "Lean.Parser.Tactic.tacIfThenElse._closed_12" = { let x_1 = s(" then"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tacifthenelse_closed_18 "Lean.Parser.Tactic.tacIfThenElse._closed_18" = {
        let v4689_x_1 = s("matchRhsTacticSeq");
        let x_1 = f_l_lean_name_mkstr1(v4689_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tacifthenelse_closed_21 "Lean.Parser.Tactic.tacIfThenElse._closed_21" = {
        let x_1 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let x_2 = c_l_lean_parser_tactic_first_closed_9();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tacifthenelse_closed_26 "Lean.Parser.Tactic.tacIfThenElse._closed_26" = {
        let v4696_x_1 = c_l_lean_parser_tactic_tacifthenelse_closed_18();
        let v4695_x_1 = s("else ");
        let v4696_x_2 = ctor(5, [v4695_x_1.clone()], 0).finish();
        let v4696_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_1 = ctor(2, [v4696_x_3.clone(), v4696_x_2.clone(), v4696_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_tactic_tacifthenelse_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tacifthenelse_closed_3 "Lean.Parser.Tactic.tacIfThenElse._closed_3" = { let x_1 = s("ppRealGroup"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tacifthenelse_closed_5 "Lean.Parser.Tactic.tacIfThenElse._closed_5" = { let x_1 = s("ppRealFill"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tacifthenelse_closed_7 "Lean.Parser.Tactic.tacIfThenElse._closed_7" = { let x_1 = s("ppIndent"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tacifthenelse_closed_9 "Lean.Parser.Tactic.tacIfThenElse._closed_9" = { let x_1 = s("if "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticAc_nf_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticac_nf "Lean.Parser.Tactic.tacticAc_nf_" = {
        let v4707_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v4706_x_1 = 0u8;
        let v4706_x_2 = s("ac_nf");
        let v4707_x_2 = ctor(6, [v4706_x_2.clone()], 1).u8(0, v4706_x_1).finish();
        let v4707_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4708_x_1 = ctor(2, [v4707_x_3.clone(), v4707_x_2.clone(), v4707_x_1.clone()], 0).finish();
        let v4708_x_2 = nat(1022);
        let v4704_x_1 = s("tacticAc_nf_");
        let v4704_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4704_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4704_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4708_x_3 = f_l_lean_name_mkstr4(v4704_x_4.clone(), v4704_x_3.clone(), v4704_x_2.clone(), v4704_x_1.clone());
        ctor(3, [v4708_x_3.clone(), v4708_x_2.clone(), v4708_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticAdmit", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticadmit "Lean.Parser.Tactic.tacticAdmit" = {
        let v4712_x_1 = 0u8;
        let v4712_x_2 = s("admit");
        let v4713_x_1 = ctor(6, [v4712_x_2.clone()], 1).u8(0, v4712_x_1).finish();
        let v4713_x_2 = nat(1024);
        let v4710_x_1 = s("tacticAdmit");
        let v4710_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4710_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4710_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4713_x_3 = f_l_lean_name_mkstr4(v4710_x_4.clone(), v4710_x_3.clone(), v4710_x_2.clone(), v4710_x_1.clone());
        ctor(3, [v4713_x_3.clone(), v4713_x_2.clone(), v4713_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticAnd_intros", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticand_intros "Lean.Parser.Tactic.tacticAnd_intros" = {
        let v4717_x_1 = 0u8;
        let v4717_x_2 = s("and_intros");
        let v4718_x_1 = ctor(6, [v4717_x_2.clone()], 1).u8(0, v4717_x_1).finish();
        let v4718_x_2 = nat(1024);
        let v4715_x_1 = s("tacticAnd_intros");
        let v4715_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4715_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4715_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4718_x_3 = f_l_lean_name_mkstr4(v4715_x_4.clone(), v4715_x_3.clone(), v4715_x_2.clone(), v4715_x_1.clone());
        ctor(3, [v4718_x_3.clone(), v4718_x_2.clone(), v4718_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticAssumption_mod_cast_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticassumption_mod_cast "Lean.Parser.Tactic.tacticAssumption_mod_cast_" = {
        let v4729_x_1 = c_l_lean_parser_tactic_optconfig();
        let v4728_x_1 = 0u8;
        let v4728_x_2 = s("assumption_mod_cast");
        let v4729_x_2 = ctor(6, [v4728_x_2.clone()], 1).u8(0, v4728_x_1).finish();
        let v4729_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4730_x_1 = ctor(2, [v4729_x_3.clone(), v4729_x_2.clone(), v4729_x_1.clone()], 0).finish();
        let v4730_x_2 = nat(1022);
        let v4726_x_1 = s("tacticAssumption_mod_cast_");
        let v4726_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4726_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4726_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4730_x_3 = f_l_lean_name_mkstr4(v4726_x_4.clone(), v4726_x_3.clone(), v4726_x_2.clone(), v4726_x_1.clone());
        ctor(3, [v4730_x_3.clone(), v4730_x_2.clone(), v4730_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticBv_omega", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticbv_omega "Lean.Parser.Tactic.tacticBv_omega" = {
        let v4734_x_1 = 0u8;
        let v4734_x_2 = s("bv_omega");
        let v4735_x_1 = ctor(6, [v4734_x_2.clone()], 1).u8(0, v4734_x_1).finish();
        let v4735_x_2 = nat(1024);
        let v4732_x_1 = s("tacticBv_omega");
        let v4732_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4732_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4732_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4735_x_3 = f_l_lean_name_mkstr4(v4732_x_4.clone(), v4732_x_3.clone(), v4732_x_2.clone(), v4732_x_1.clone());
        ctor(3, [v4735_x_3.clone(), v4735_x_2.clone(), v4735_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticDsimp?!_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticdsimp_x3f_x21 "Lean.Parser.Tactic.tacticDsimp?!_" = {
        let v4740_x_1 = c_l_lean_parser_tactic_dsimptraceargsrest();
        let v4739_x_1 = 0u8;
        let v4739_x_2 = s("dsimp?!");
        let v4740_x_2 = ctor(6, [v4739_x_2.clone()], 1).u8(0, v4739_x_1).finish();
        let v4740_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4741_x_1 = ctor(2, [v4740_x_3.clone(), v4740_x_2.clone(), v4740_x_1.clone()], 0).finish();
        let v4741_x_2 = nat(1022);
        let v4737_x_1 = s("tacticDsimp?!_");
        let v4737_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4737_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4737_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4741_x_3 = f_l_lean_name_mkstr4(v4737_x_4.clone(), v4737_x_3.clone(), v4737_x_2.clone(), v4737_x_1.clone());
        ctor(3, [v4741_x_3.clone(), v4741_x_2.clone(), v4741_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticExfalso", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticexfalso "Lean.Parser.Tactic.tacticExfalso" = {
        let v4753_x_1 = 0u8;
        let v4753_x_2 = s("exfalso");
        let v4754_x_1 = ctor(6, [v4753_x_2.clone()], 1).u8(0, v4753_x_1).finish();
        let v4754_x_2 = nat(1024);
        let v4751_x_1 = s("tacticExfalso");
        let v4751_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4751_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4751_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4754_x_3 = f_l_lean_name_mkstr4(v4751_x_4.clone(), v4751_x_3.clone(), v4751_x_2.clone(), v4751_x_1.clone());
        ctor(3, [v4754_x_3.clone(), v4754_x_2.clone(), v4754_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tactichave_00_closed_10 "Lean.Parser.Tactic.tacticHave__._closed_10" = {
        let v4759_x_1 = s("letDecl");
        let x_1 = f_l_lean_name_mkstr1(v4759_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticHave'", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tactichave_x27 "Lean.Parser.Tactic.tacticHave'" = {
        let v4765_x_1 = c_l_lean_parser_tactic_tactichave_00_closed_10();
        let v4756_x_1 = s("letConfig");
        let v4757_x_1 = f_l_lean_name_mkstr1(v4756_x_1.clone());
        let v4764_x_1 = ctor(0, [v4757_x_1.clone()], 0).finish();
        let v4763_x_1 = 0u8;
        let v4763_x_2 = s("have'");
        let v4764_x_2 = ctor(6, [v4763_x_2.clone()], 1).u8(0, v4763_x_1).finish();
        let v4764_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4765_x_2 = ctor(2, [v4764_x_3.clone(), v4764_x_2.clone(), v4764_x_1.clone()], 0).finish();
        let v4765_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4766_x_1 = ctor(2, [v4765_x_3.clone(), v4765_x_2.clone(), v4765_x_1.clone()], 0).finish();
        let v4766_x_2 = nat(1022);
        let v4761_x_1 = s("tacticHave'");
        let v4761_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4761_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4761_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4766_x_3 = f_l_lean_name_mkstr4(v4761_x_4.clone(), v4761_x_3.clone(), v4761_x_2.clone(), v4761_x_1.clone());
        ctor(3, [v4766_x_3.clone(), v4766_x_2.clone(), v4766_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticInfer_instance", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticinfer_instance "Lean.Parser.Tactic.tacticInfer_instance" = {
        let v4770_x_1 = 0u8;
        let v4770_x_2 = s("infer_instance");
        let v4771_x_1 = ctor(6, [v4770_x_2.clone()], 1).u8(0, v4770_x_1).finish();
        let v4771_x_2 = nat(1024);
        let v4768_x_1 = s("tacticInfer_instance");
        let v4768_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4768_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4768_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4771_x_3 = f_l_lean_name_mkstr4(v4768_x_4.clone(), v4768_x_3.clone(), v4768_x_2.clone(), v4768_x_1.clone());
        ctor(3, [v4771_x_3.clone(), v4771_x_2.clone(), v4771_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticNext_=>_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticnext_x3d_x3e "Lean.Parser.Tactic.«tacticNext_=>_»" = {
        let v4792_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v4791_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_4();
        let v4789_x_1 = G_L_LEAN_BINDERIDENT.get().clone();
        let v4789_x_2 = c_l_lean_parser_tactic_optconfig_closed_3();
        let v4790_x_1 = ctor(1, [v4789_x_2.clone(), v4789_x_1.clone()], 0).finish();
        let v4788_x_1 = 0u8;
        let v4788_x_2 = s("next ");
        let v4790_x_2 = ctor(6, [v4788_x_2.clone()], 1).u8(0, v4788_x_1).finish();
        let v4790_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4791_x_2 = ctor(2, [v4790_x_3.clone(), v4790_x_2.clone(), v4790_x_1.clone()], 0).finish();
        let v4791_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4792_x_2 = ctor(2, [v4791_x_3.clone(), v4791_x_2.clone(), v4791_x_1.clone()], 0).finish();
        let v4792_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4793_x_1 = ctor(2, [v4792_x_3.clone(), v4792_x_2.clone(), v4792_x_1.clone()], 0).finish();
        let v4793_x_2 = nat(1022);
        let v4786_x_1 = s("tacticNext_=>_");
        let v4786_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4786_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4786_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4793_x_3 = f_l_lean_name_mkstr4(v4786_x_4.clone(), v4786_x_3.clone(), v4786_x_2.clone(), v4786_x_1.clone());
        ctor(3, [v4793_x_3.clone(), v4793_x_2.clone(), v4793_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticNofun", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticnofun "Lean.Parser.Tactic.tacticNofun" = {
        let v4797_x_1 = 0u8;
        let v4797_x_2 = s("nofun");
        let v4798_x_1 = ctor(6, [v4797_x_2.clone()], 1).u8(0, v4797_x_1).finish();
        let v4798_x_2 = nat(1024);
        let v4795_x_1 = s("tacticNofun");
        let v4795_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4795_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4795_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4798_x_3 = f_l_lean_name_mkstr4(v4795_x_4.clone(), v4795_x_3.clone(), v4795_x_2.clone(), v4795_x_1.clone());
        ctor(3, [v4798_x_3.clone(), v4798_x_2.clone(), v4798_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tacticnorm_cast_00_closed_2 "Lean.Parser.Tactic.tacticNorm_cast__._closed_2" = { s("norm_cast") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticRefine_lift_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticrefine_lift "Lean.Parser.Tactic.tacticRefine_lift_" = {
        let v4804_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4803_x_1 = 0u8;
        let v4803_x_2 = s("refine_lift ");
        let v4804_x_2 = ctor(6, [v4803_x_2.clone()], 1).u8(0, v4803_x_1).finish();
        let v4804_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4805_x_1 = ctor(2, [v4804_x_3.clone(), v4804_x_2.clone(), v4804_x_1.clone()], 0).finish();
        let v4805_x_2 = nat(1022);
        let v4801_x_1 = s("tacticRefine_lift_");
        let v4801_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4801_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4801_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4805_x_3 = f_l_lean_name_mkstr4(v4801_x_4.clone(), v4801_x_3.clone(), v4801_x_2.clone(), v4801_x_1.clone());
        ctor(3, [v4805_x_3.clone(), v4805_x_2.clone(), v4805_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticRefine_lift'_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticrefine_lift_x27 "Lean.Parser.Tactic.tacticRefine_lift'_" = {
        let v4810_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let v4809_x_1 = 0u8;
        let v4809_x_2 = s("refine_lift' ");
        let v4810_x_2 = ctor(6, [v4809_x_2.clone()], 1).u8(0, v4809_x_1).finish();
        let v4810_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4811_x_1 = ctor(2, [v4810_x_3.clone(), v4810_x_2.clone(), v4810_x_1.clone()], 0).finish();
        let v4811_x_2 = nat(1022);
        let v4807_x_1 = s("tacticRefine_lift'_");
        let v4807_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4807_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4807_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4811_x_3 = f_l_lean_name_mkstr4(v4807_x_4.clone(), v4807_x_3.clone(), v4807_x_2.clone(), v4807_x_1.clone());
        ctor(3, [v4811_x_3.clone(), v4811_x_2.clone(), v4811_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticRepeat_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticrepeat "Lean.Parser.Tactic.tacticRepeat_" = {
        let v4816_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v4815_x_1 = 0u8;
        let v4815_x_2 = s("repeat ");
        let v4816_x_2 = ctor(6, [v4815_x_2.clone()], 1).u8(0, v4815_x_1).finish();
        let v4816_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4817_x_1 = ctor(2, [v4816_x_3.clone(), v4816_x_2.clone(), v4816_x_1.clone()], 0).finish();
        let v4817_x_2 = nat(1022);
        let v4813_x_1 = s("tacticRepeat_");
        let v4813_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4813_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4813_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4817_x_3 = f_l_lean_name_mkstr4(v4813_x_4.clone(), v4813_x_3.clone(), v4813_x_2.clone(), v4813_x_1.clone());
        ctor(3, [v4817_x_3.clone(), v4817_x_2.clone(), v4817_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticRfl", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticrfl "Lean.Parser.Tactic.tacticRfl" = {
        let v4821_x_1 = 0u8;
        let v4821_x_2 = s("rfl");
        let v4822_x_1 = ctor(6, [v4821_x_2.clone()], 1).u8(0, v4821_x_1).finish();
        let v4822_x_2 = nat(1024);
        let v4819_x_1 = s("tacticRfl");
        let v4819_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4819_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4819_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4822_x_3 = f_l_lean_name_mkstr4(v4819_x_4.clone(), v4819_x_3.clone(), v4819_x_2.clone(), v4819_x_1.clone());
        ctor(3, [v4822_x_3.clone(), v4822_x_2.clone(), v4822_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticRfl'", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticrfl_x27 "Lean.Parser.Tactic.tacticRfl'" = {
        let v4826_x_1 = 0u8;
        let v4826_x_2 = s("rfl'");
        let v4827_x_1 = ctor(6, [v4826_x_2.clone()], 1).u8(0, v4826_x_1).finish();
        let v4827_x_2 = nat(1024);
        let v4824_x_1 = s("tacticRfl'");
        let v4824_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4824_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4824_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4827_x_3 = f_l_lean_name_mkstr4(v4824_x_4.clone(), v4824_x_3.clone(), v4824_x_2.clone(), v4824_x_1.clone());
        ctor(3, [v4827_x_3.clone(), v4827_x_2.clone(), v4827_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticSimp_all?!_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticsimp_all_x3f_x21 "Lean.Parser.Tactic.tacticSimp_all?!_" = {
        let v4841_x_1 = c_l_lean_parser_tactic_simpalltraceargsrest();
        let v4840_x_1 = 0u8;
        let v4840_x_2 = s("simp_all?!");
        let v4841_x_2 = ctor(6, [v4840_x_2.clone()], 1).u8(0, v4840_x_1).finish();
        let v4841_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4842_x_1 = ctor(2, [v4841_x_3.clone(), v4841_x_2.clone(), v4841_x_1.clone()], 0).finish();
        let v4842_x_2 = nat(1022);
        let v4838_x_1 = s("tacticSimp_all?!_");
        let v4838_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4838_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4838_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4842_x_3 = f_l_lean_name_mkstr4(v4838_x_4.clone(), v4838_x_3.clone(), v4838_x_2.clone(), v4838_x_1.clone());
        ctor(3, [v4842_x_3.clone(), v4842_x_2.clone(), v4842_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticSimp?!_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticsimp_x3f_x21 "Lean.Parser.Tactic.tacticSimp?!_" = {
        let v4847_x_1 = c_l_lean_parser_tactic_simptraceargsrest();
        let v4846_x_1 = 0u8;
        let v4846_x_2 = s("simp?!");
        let v4847_x_2 = ctor(6, [v4846_x_2.clone()], 1).u8(0, v4846_x_1).finish();
        let v4847_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4848_x_1 = ctor(2, [v4847_x_3.clone(), v4847_x_2.clone(), v4847_x_1.clone()], 0).finish();
        let v4848_x_2 = nat(1022);
        let v4844_x_1 = s("tacticSimp?!_");
        let v4844_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4844_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4844_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4848_x_3 = f_l_lean_name_mkstr4(v4844_x_4.clone(), v4844_x_3.clone(), v4844_x_2.clone(), v4844_x_1.clone());
        ctor(3, [v4848_x_3.clone(), v4848_x_2.clone(), v4848_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticSimpa!_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticsimpa_x21 "Lean.Parser.Tactic.tacticSimpa!_" = {
        let v4853_x_1 = c_l_lean_parser_tactic_simpaargsrest();
        let v4852_x_1 = 0u8;
        let v4852_x_2 = s("simpa!");
        let v4853_x_2 = ctor(6, [v4852_x_2.clone()], 1).u8(0, v4852_x_1).finish();
        let v4853_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4854_x_1 = ctor(2, [v4853_x_3.clone(), v4853_x_2.clone(), v4853_x_1.clone()], 0).finish();
        let v4854_x_2 = nat(1022);
        let v4850_x_1 = s("tacticSimpa!_");
        let v4850_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4850_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4850_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4854_x_3 = f_l_lean_name_mkstr4(v4850_x_4.clone(), v4850_x_3.clone(), v4850_x_2.clone(), v4850_x_1.clone());
        ctor(3, [v4854_x_3.clone(), v4854_x_2.clone(), v4854_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticSimpa?_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticsimpa_x3f "Lean.Parser.Tactic.tacticSimpa?_" = {
        let v4859_x_1 = c_l_lean_parser_tactic_simpaargsrest();
        let v4858_x_1 = 0u8;
        let v4858_x_2 = s("simpa?");
        let v4859_x_2 = ctor(6, [v4858_x_2.clone()], 1).u8(0, v4858_x_1).finish();
        let v4859_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4860_x_1 = ctor(2, [v4859_x_3.clone(), v4859_x_2.clone(), v4859_x_1.clone()], 0).finish();
        let v4860_x_2 = nat(1022);
        let v4856_x_1 = s("tacticSimpa?_");
        let v4856_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4856_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4856_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4860_x_3 = f_l_lean_name_mkstr4(v4856_x_4.clone(), v4856_x_3.clone(), v4856_x_2.clone(), v4856_x_1.clone());
        ctor(3, [v4860_x_3.clone(), v4860_x_2.clone(), v4860_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticSimpa?!_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticsimpa_x3f_x21 "Lean.Parser.Tactic.tacticSimpa?!_" = {
        let v4865_x_1 = c_l_lean_parser_tactic_simpaargsrest();
        let v4864_x_1 = 0u8;
        let v4864_x_2 = s("simpa?!");
        let v4865_x_2 = ctor(6, [v4864_x_2.clone()], 1).u8(0, v4864_x_1).finish();
        let v4865_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4866_x_1 = ctor(2, [v4865_x_3.clone(), v4865_x_2.clone(), v4865_x_1.clone()], 0).finish();
        let v4866_x_2 = nat(1022);
        let v4862_x_1 = s("tacticSimpa?!_");
        let v4862_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4862_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4862_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4866_x_3 = f_l_lean_name_mkstr4(v4862_x_4.clone(), v4862_x_3.clone(), v4862_x_2.clone(), v4862_x_1.clone());
        ctor(3, [v4866_x_3.clone(), v4866_x_2.clone(), v4866_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticSorry", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticsorry "Lean.Parser.Tactic.tacticSorry" = {
        let v4870_x_1 = 0u8;
        let v4870_x_2 = s("sorry");
        let v4871_x_1 = ctor(6, [v4870_x_2.clone()], 1).u8(0, v4870_x_1).finish();
        let v4871_x_2 = nat(1024);
        let v4868_x_1 = s("tacticSorry");
        let v4868_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4868_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4868_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4871_x_3 = f_l_lean_name_mkstr4(v4868_x_4.clone(), v4868_x_3.clone(), v4868_x_2.clone(), v4868_x_1.clone());
        ctor(3, [v4871_x_3.clone(), v4871_x_2.clone(), v4871_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticStop_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticstop "Lean.Parser.Tactic.tacticStop_" = {
        let v4876_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v4876_x_2 = c_l_lean_parser_tactic_first_closed_7();
        let v4877_x_1 = ctor(1, [v4876_x_2.clone(), v4876_x_1.clone()], 0).finish();
        let v4875_x_1 = 0u8;
        let v4875_x_2 = s("stop");
        let v4877_x_2 = ctor(6, [v4875_x_2.clone()], 1).u8(0, v4875_x_1).finish();
        let v4877_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4878_x_1 = ctor(2, [v4877_x_3.clone(), v4877_x_2.clone(), v4877_x_1.clone()], 0).finish();
        let v4878_x_2 = nat(1022);
        let v4873_x_1 = s("tacticStop_");
        let v4873_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4873_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4873_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4878_x_3 = f_l_lean_name_mkstr4(v4873_x_4.clone(), v4873_x_3.clone(), v4873_x_2.clone(), v4873_x_1.clone());
        ctor(3, [v4878_x_3.clone(), v4878_x_2.clone(), v4878_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticSuffices_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticsuffices "Lean.Parser.Tactic.tacticSuffices_" = {
        let v4884_x_1 = s("sufficesDecl");
        let v4885_x_1 = f_l_lean_name_mkstr1(v4884_x_1.clone());
        let v4886_x_1 = ctor(0, [v4885_x_1.clone()], 0).finish();
        let v4882_x_1 = 0u8;
        let v4882_x_2 = s("suffices ");
        let v4886_x_2 = ctor(6, [v4882_x_2.clone()], 1).u8(0, v4882_x_1).finish();
        let v4886_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4887_x_1 = ctor(2, [v4886_x_3.clone(), v4886_x_2.clone(), v4886_x_1.clone()], 0).finish();
        let v4887_x_2 = nat(1022);
        let v4880_x_1 = s("tacticSuffices_");
        let v4880_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4880_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4880_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4887_x_3 = f_l_lean_name_mkstr4(v4880_x_4.clone(), v4880_x_3.clone(), v4880_x_2.clone(), v4880_x_1.clone());
        ctor(3, [v4887_x_3.clone(), v4887_x_2.clone(), v4887_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticTrivial", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tactictrivial "Lean.Parser.Tactic.tacticTrivial" = {
        let v4891_x_1 = 0u8;
        let v4891_x_2 = s("trivial");
        let v4892_x_1 = ctor(6, [v4891_x_2.clone()], 1).u8(0, v4891_x_1).finish();
        let v4892_x_2 = nat(1024);
        let v4889_x_1 = s("tacticTrivial");
        let v4889_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4889_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4889_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4892_x_3 = f_l_lean_name_mkstr4(v4889_x_4.clone(), v4889_x_3.clone(), v4889_x_2.clone(), v4889_x_1.clone());
        ctor(3, [v4892_x_3.clone(), v4892_x_2.clone(), v4892_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticTry_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tactictry "Lean.Parser.Tactic.tacticTry_" = {
        let v4897_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v4896_x_1 = 0u8;
        let v4896_x_2 = s("try ");
        let v4897_x_2 = ctor(6, [v4896_x_2.clone()], 1).u8(0, v4896_x_1).finish();
        let v4897_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4898_x_1 = ctor(2, [v4897_x_3.clone(), v4897_x_2.clone(), v4897_x_1.clone()], 0).finish();
        let v4898_x_2 = nat(1022);
        let v4894_x_1 = s("tacticTry_");
        let v4894_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4894_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4894_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4898_x_3 = f_l_lean_name_mkstr4(v4894_x_4.clone(), v4894_x_3.clone(), v4894_x_2.clone(), v4894_x_1.clone());
        ctor(3, [v4898_x_3.clone(), v4898_x_2.clone(), v4898_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticUnhygienic_", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tacticunhygienic "Lean.Parser.Tactic.tacticUnhygienic_" = {
        let v4903_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v4902_x_1 = 0u8;
        let v4902_x_2 = s("unhygienic ");
        let v4903_x_2 = ctor(6, [v4902_x_2.clone()], 1).u8(0, v4902_x_1).finish();
        let v4903_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4904_x_1 = ctor(2, [v4903_x_3.clone(), v4903_x_2.clone(), v4903_x_1.clone()], 0).finish();
        let v4904_x_2 = nat(1022);
        let v4900_x_1 = s("tacticUnhygienic_");
        let v4900_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4900_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4900_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4904_x_3 = f_l_lean_name_mkstr4(v4900_x_4.clone(), v4900_x_3.clone(), v4900_x_2.clone(), v4900_x_1.clone());
        ctor(3, [v4904_x_3.clone(), v4904_x_2.clone(), v4904_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.traceMessage", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tracemessage "Lean.Parser.Tactic.traceMessage" = {
        let v4911_x_1 = c_l_lean_parser_tactic_tracemessage_closed_6();
        let v4908_x_1 = 0u8;
        let v4908_x_2 = s("trace ");
        let v4911_x_2 = ctor(6, [v4908_x_2.clone()], 1).u8(0, v4908_x_1).finish();
        let v4911_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4912_x_1 = ctor(2, [v4911_x_3.clone(), v4911_x_2.clone(), v4911_x_1.clone()], 0).finish();
        let v4912_x_2 = nat(1022);
        let v4906_x_1 = s("traceMessage");
        let v4906_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4906_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4906_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4912_x_3 = f_l_lean_name_mkstr4(v4906_x_4.clone(), v4906_x_3.clone(), v4906_x_2.clone(), v4906_x_1.clone());
        ctor(3, [v4912_x_3.clone(), v4912_x_2.clone(), v4912_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tracemessage_closed_6 "Lean.Parser.Tactic.traceMessage._closed_6" = {
        let v4910_x_1 = s("str");
        let x_1 = f_l_lean_name_mkstr1(v4910_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.traceState", module = "Init.Tactics")] pub c_l_lean_parser_tactic_tracestate "Lean.Parser.Tactic.traceState" = {
        let v4916_x_1 = 0u8;
        let v4916_x_2 = s("trace_state");
        let v4917_x_1 = ctor(6, [v4916_x_2.clone()], 1).u8(0, v4916_x_1).finish();
        let v4917_x_2 = nat(1024);
        let v4914_x_1 = s("traceState");
        let v4914_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4914_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4914_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4917_x_3 = f_l_lean_name_mkstr4(v4914_x_4.clone(), v4914_x_3.clone(), v4914_x_2.clone(), v4914_x_1.clone());
        ctor(3, [v4917_x_3.clone(), v4917_x_2.clone(), v4917_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.unfold", module = "Init.Tactics")] pub c_l_lean_parser_tactic_unfold "Lean.Parser.Tactic.unfold" = {
        let v4948_x_1 = c_l_lean_parser_tactic_change_closed_5();
        let v4947_x_1 = c_l_lean_parser_tactic_delta_closed_4();
        let v4946_x_1 = 0u8;
        let v4946_x_2 = c_l_lean_parser_tactic_unfold_closed_0();
        let v4947_x_2 = ctor(6, [v4946_x_2.clone()], 1).u8(0, v4946_x_1).finish();
        let v4947_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4948_x_2 = ctor(2, [v4947_x_3.clone(), v4947_x_2.clone(), v4947_x_1.clone()], 0).finish();
        let v4948_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4949_x_1 = ctor(2, [v4948_x_3.clone(), v4948_x_2.clone(), v4948_x_1.clone()], 0).finish();
        let v4949_x_2 = nat(1022);
        let v4945_x_1 = c_l_lean_parser_tactic_unfold_closed_0();
        let v4945_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4945_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4945_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4949_x_3 = f_l_lean_name_mkstr4(v4945_x_4.clone(), v4945_x_3.clone(), v4945_x_2.clone(), v4945_x_1.clone());
        ctor(3, [v4949_x_3.clone(), v4949_x_2.clone(), v4949_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_unfold_closed_0 "Lean.Parser.Tactic.unfold._closed_0" = { s("unfold") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.valConfigItem", module = "Init.Tactics")] pub c_l_lean_parser_tactic_valconfigitem "Lean.Parser.Tactic.valConfigItem" = {
        let v4968_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_35();
        let v4966_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_32();
        let v4962_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_24();
        let v4960_x_1 = c_l_lean_parser_tactic_posconfigitem_closed_15();
        let v4958_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_19();
        let v4958_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_7();
        let v4959_x_1 = ctor(1, [v4958_x_2.clone(), v4958_x_1.clone()], 0).finish();
        let v4959_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_5();
        let v4959_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4960_x_2 = ctor(2, [v4959_x_3.clone(), v4959_x_2.clone(), v4959_x_1.clone()], 0).finish();
        let v4960_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4962_x_2 = ctor(2, [v4960_x_3.clone(), v4960_x_2.clone(), v4960_x_1.clone()], 0).finish();
        let v4962_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4963_x_1 = ctor(2, [v4962_x_3.clone(), v4962_x_2.clone(), v4962_x_1.clone()], 0).finish();
        let v4963_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_3();
        let v4966_x_2 = ctor(1, [v4963_x_2.clone(), v4963_x_1.clone()], 0).finish();
        let v4966_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4968_x_2 = ctor(2, [v4966_x_3.clone(), v4966_x_2.clone(), v4966_x_1.clone()], 0).finish();
        let v4968_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v4969_x_1 = ctor(2, [v4968_x_3.clone(), v4968_x_2.clone(), v4968_x_1.clone()], 0).finish();
        let v4950_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_0();
        let v4950_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v4950_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v4950_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v4969_x_2 = f_l_lean_name_mkstr4(v4950_x_4.clone(), v4950_x_3.clone(), v4950_x_2.clone(), v4950_x_1.clone());
        let v4969_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_0();
        ctor(9, [v4969_x_3.clone(), v4969_x_2.clone(), v4969_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_0 "Lean.Parser.Tactic.valConfigItem._closed_0" = { s("valConfigItem") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_10 "Lean.Parser.Tactic.valConfigItem._closed_10" = { s("discharger") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_11 "Lean.Parser.Tactic.valConfigItem._closed_11" = { s("token") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_15 "Lean.Parser.Tactic.valConfigItem._closed_15" = { s("disch") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_19 "Lean.Parser.Tactic.valConfigItem._closed_19" = {
        let v4955_x_1 = 0u8;
        let v4955_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_15();
        let v4956_x_1 = ctor(6, [v4955_x_2.clone()], 1).u8(0, v4955_x_1).finish();
        let v4954_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_15();
        let v4954_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_11();
        let v4956_x_2 = f_l_lean_name_mkstr2(v4954_x_2.clone(), v4954_x_1.clone());
        let v4956_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_15();
        let x_1 = ctor(9, [v4956_x_3.clone(), v4956_x_2.clone(), v4956_x_1.clone()], 0).finish();
        let v4952_x_1 = 0u8;
        let v4952_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_10();
        let v4953_x_1 = ctor(6, [v4952_x_2.clone()], 1).u8(0, v4952_x_1).finish();
        let v4951_x_1 = c_l_lean_parser_tactic_valconfigitem_closed_10();
        let v4951_x_2 = c_l_lean_parser_tactic_valconfigitem_closed_11();
        let v4953_x_2 = f_l_lean_name_mkstr2(v4951_x_2.clone(), v4951_x_1.clone());
        let v4953_x_3 = c_l_lean_parser_tactic_valconfigitem_closed_10();
        let x_2 = ctor(9, [v4953_x_3.clone(), v4953_x_2.clone(), v4953_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_parser_tactic_valconfigitem_closed_9();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_24 "Lean.Parser.Tactic.valConfigItem._closed_24" = { let x_1 = s(" := "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_28 "Lean.Parser.Tactic.valConfigItem._closed_28" = { let x_1 = s("withoutPosition"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_3 "Lean.Parser.Tactic.valConfigItem._closed_3" = { let x_1 = s("atomic"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_30 "Lean.Parser.Tactic.valConfigItem._closed_30" = { let x_1 = s("term"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_31 "Lean.Parser.Tactic.valConfigItem._closed_31" = {
        let x_1 = nat(0);
        let x_2 = c_l_lean_parser_tactic_valconfigitem_closed_30();
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_32 "Lean.Parser.Tactic.valConfigItem._closed_32" = {
        let x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let x_2 = c_l_lean_parser_tactic_valconfigitem_closed_28();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_35 "Lean.Parser.Tactic.valConfigItem._closed_35" = { let x_1 = s(")"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_5 "Lean.Parser.Tactic.valConfigItem._closed_5" = { let x_1 = s(" ("); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_7 "Lean.Parser.Tactic.valConfigItem._closed_7" = { let x_1 = s("notFollowedBy"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_9 "Lean.Parser.Tactic.valConfigItem._closed_9" = { let x_1 = s("orelse"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.vcgenMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_vcgenmacro "Lean.Parser.Tactic.vcgenMacro" = {
        let v5082_x_1 = 0u8;
        let v5082_x_2 = s("vcgen");
        let v5083_x_1 = ctor(6, [v5082_x_2.clone()], 1).u8(0, v5082_x_1).finish();
        let v5083_x_2 = nat(1024);
        let v5080_x_1 = s("vcgenMacro");
        let v5080_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v5080_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v5080_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v5083_x_3 = f_l_lean_name_mkstr4(v5080_x_4.clone(), v5080_x_3.clone(), v5080_x_2.clone(), v5080_x_1.clone());
        ctor(3, [v5083_x_3.clone(), v5083_x_2.clone(), v5083_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.withAnnotateState", module = "Init.Tactics")] pub c_l_lean_parser_tactic_withannotatestate "Lean.Parser.Tactic.withAnnotateState" = {
        let v5089_x_1 = c_l_lean_parser_tactic_withannotatestate_closed_14();
        let v5086_x_1 = c_l_lean_parser_tactic_withannotatestate_closed_10();
        let v5095_x_1 = nat(0);
        let v5094_x_1 = s("rawStx");
        let v5095_x_2 = f_l_lean_name_mkstr1(v5094_x_1.clone());
        let v5096_x_1 = ctor(7, [v5095_x_2.clone(), v5095_x_1.clone()], 0).finish();
        let v5092_x_1 = 0u8;
        let v5092_x_2 = s("with_annotate_state ");
        let v5096_x_2 = ctor(6, [v5092_x_2.clone()], 1).u8(0, v5092_x_1).finish();
        let v5096_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v5086_x_2 = ctor(2, [v5096_x_3.clone(), v5096_x_2.clone(), v5096_x_1.clone()], 0).finish();
        let v5086_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v5089_x_2 = ctor(2, [v5086_x_3.clone(), v5086_x_2.clone(), v5086_x_1.clone()], 0).finish();
        let v5089_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v5090_x_1 = ctor(2, [v5089_x_3.clone(), v5089_x_2.clone(), v5089_x_1.clone()], 0).finish();
        let v5090_x_2 = nat(1022);
        let v5085_x_1 = s("withAnnotateState");
        let v5085_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v5085_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v5085_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v5090_x_3 = f_l_lean_name_mkstr4(v5085_x_4.clone(), v5085_x_3.clone(), v5085_x_2.clone(), v5085_x_1.clone());
        ctor(3, [v5090_x_3.clone(), v5090_x_2.clone(), v5090_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_withannotatestate_closed_10 "Lean.Parser.Tactic.withAnnotateState._closed_10" = {
        let v5098_x_1 = s("ppSpace");
        let x_1 = f_l_lean_name_mkstr1(v5098_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_withannotatestate_closed_14 "Lean.Parser.Tactic.withAnnotateState._closed_14" = {
        let x_1 = nat(0);
        let v5088_x_1 = s("tactic");
        let x_2 = f_l_lean_name_mkstr1(v5088_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.withImplicit", module = "Init.Tactics")] pub c_l_lean_parser_tactic_withimplicit "Lean.Parser.Tactic.withImplicit" = {
        let v5103_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v5102_x_1 = 0u8;
        let v5102_x_2 = s("with_implicit ");
        let v5103_x_2 = ctor(6, [v5102_x_2.clone()], 1).u8(0, v5102_x_1).finish();
        let v5103_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v5104_x_1 = ctor(2, [v5103_x_3.clone(), v5103_x_2.clone(), v5103_x_1.clone()], 0).finish();
        let v5104_x_2 = nat(1022);
        let v5100_x_1 = s("withImplicit");
        let v5100_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v5100_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v5100_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v5104_x_3 = f_l_lean_name_mkstr4(v5100_x_4.clone(), v5100_x_3.clone(), v5100_x_2.clone(), v5100_x_1.clone());
        ctor(3, [v5104_x_3.clone(), v5104_x_2.clone(), v5104_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.withReducible", module = "Init.Tactics")] pub c_l_lean_parser_tactic_withreducible "Lean.Parser.Tactic.withReducible" = {
        let v5109_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v5108_x_1 = 0u8;
        let v5108_x_2 = s("with_reducible ");
        let v5109_x_2 = ctor(6, [v5108_x_2.clone()], 1).u8(0, v5108_x_1).finish();
        let v5109_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v5110_x_1 = ctor(2, [v5109_x_3.clone(), v5109_x_2.clone(), v5109_x_1.clone()], 0).finish();
        let v5110_x_2 = nat(1022);
        let v5106_x_1 = s("withReducible");
        let v5106_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v5106_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v5106_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v5110_x_3 = f_l_lean_name_mkstr4(v5106_x_4.clone(), v5106_x_3.clone(), v5106_x_2.clone(), v5106_x_1.clone());
        ctor(3, [v5110_x_3.clone(), v5110_x_2.clone(), v5110_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.withReducibleAndInstances", module = "Init.Tactics")] pub c_l_lean_parser_tactic_withreducibleandinstances "Lean.Parser.Tactic.withReducibleAndInstances" = {
        let v5115_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v5114_x_1 = 0u8;
        let v5114_x_2 = s("with_reducible_and_instances ");
        let v5115_x_2 = ctor(6, [v5114_x_2.clone()], 1).u8(0, v5114_x_1).finish();
        let v5115_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v5116_x_1 = ctor(2, [v5115_x_3.clone(), v5115_x_2.clone(), v5115_x_1.clone()], 0).finish();
        let v5116_x_2 = nat(1022);
        let v5112_x_1 = s("withReducibleAndInstances");
        let v5112_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v5112_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v5112_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v5116_x_3 = f_l_lean_name_mkstr4(v5112_x_4.clone(), v5112_x_3.clone(), v5112_x_2.clone(), v5112_x_1.clone());
        ctor(3, [v5116_x_3.clone(), v5116_x_2.clone(), v5116_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.withUnfoldingAll", module = "Init.Tactics")] pub c_l_lean_parser_tactic_withunfoldingall "Lean.Parser.Tactic.withUnfoldingAll" = {
        let v5121_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v5120_x_1 = 0u8;
        let v5120_x_2 = s("with_unfolding_all ");
        let v5121_x_2 = ctor(6, [v5120_x_2.clone()], 1).u8(0, v5120_x_1).finish();
        let v5121_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v5122_x_1 = ctor(2, [v5121_x_3.clone(), v5121_x_2.clone(), v5121_x_1.clone()], 0).finish();
        let v5122_x_2 = nat(1022);
        let v5118_x_1 = s("withUnfoldingAll");
        let v5118_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v5118_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v5118_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v5122_x_3 = f_l_lean_name_mkstr4(v5118_x_4.clone(), v5118_x_3.clone(), v5118_x_2.clone(), v5118_x_1.clone());
        ctor(3, [v5122_x_3.clone(), v5122_x_2.clone(), v5122_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.withUnfoldingNone", module = "Init.Tactics")] pub c_l_lean_parser_tactic_withunfoldingnone "Lean.Parser.Tactic.withUnfoldingNone" = {
        let v5127_x_1 = c_l_lean_parser_tactic_as_aux_lemma_closed_8();
        let v5126_x_1 = 0u8;
        let v5126_x_2 = s("with_unfolding_none ");
        let v5127_x_2 = ctor(6, [v5126_x_2.clone()], 1).u8(0, v5126_x_1).finish();
        let v5127_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let v5128_x_1 = ctor(2, [v5127_x_3.clone(), v5127_x_2.clone(), v5127_x_1.clone()], 0).finish();
        let v5128_x_2 = nat(1022);
        let v5124_x_1 = s("withUnfoldingNone");
        let v5124_x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let v5124_x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let v5124_x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let v5128_x_3 = f_l_lean_name_mkstr4(v5124_x_4.clone(), v5124_x_3.clone(), v5124_x_2.clone(), v5124_x_1.clone());
        ctor(3, [v5128_x_3.clone(), v5128_x_2.clone(), v5128_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("tacticGet_elem_tactic", module = "Init.Tactics")] pub c_l_tacticget_elem_tactic "tacticGet_elem_tactic" = {
        let v8079_x_1 = 0u8;
        let v8079_x_2 = s("get_elem_tactic");
        let v8080_x_1 = ctor(6, [v8079_x_2.clone()], 1).u8(0, v8079_x_1).finish();
        let v8080_x_2 = nat(1024);
        let v8077_x_1 = s("tacticGet_elem_tactic");
        let v8080_x_3 = f_l_lean_name_mkstr1(v8077_x_1.clone());
        ctor(3, [v8080_x_3.clone(), v8080_x_2.clone(), v8080_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("tacticGet_elem_tactic_extensible", module = "Init.Tactics")] pub c_l_tacticget_elem_tactic_extensible "tacticGet_elem_tactic_extensible" = {
        let v8084_x_1 = 0u8;
        let v8084_x_2 = s("get_elem_tactic_extensible");
        let v8085_x_1 = ctor(6, [v8084_x_2.clone()], 1).u8(0, v8084_x_1).finish();
        let v8085_x_2 = nat(1024);
        let v8082_x_1 = s("tacticGet_elem_tactic_extensible");
        let v8085_x_3 = f_l_lean_name_mkstr1(v8082_x_1.clone());
        ctor(3, [v8085_x_3.clone(), v8085_x_2.clone(), v8085_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("tacticGet_elem_tactic_trivial", module = "Init.Tactics")] pub c_l_tacticget_elem_tactic_trivial "tacticGet_elem_tactic_trivial" = {
        let v8089_x_1 = 0u8;
        let v8089_x_2 = s("get_elem_tactic_trivial");
        let v8090_x_1 = ctor(6, [v8089_x_2.clone()], 1).u8(0, v8089_x_1).finish();
        let v8090_x_2 = nat(1024);
        let v8087_x_1 = s("tacticGet_elem_tactic_trivial");
        let v8090_x_3 = f_l_lean_name_mkstr1(v8087_x_1.clone());
        ctor(3, [v8090_x_3.clone(), v8090_x_2.clone(), v8090_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_first_closed_6 "Lean.Parser.Tactic.first._closed_6" = {
        let x_1 = s("group");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_posconfigitem_closed_5 "Lean.Parser.Tactic.posConfigItem._closed_5" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_rotateleft_closed_4 "Lean.Parser.Tactic.rotateLeft._closed_4" = {
        let x_1 = s("optional");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tripleNotationMacro", module = "Init.Tactics")] pub c_l_lean_parser_tactic_triplenotationmacro "Lean.Parser.Tactic.tripleNotationMacro" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_22();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_0 "Lean.Parser.Tactic.tripleNotationMacro._closed_0" = {
        let x_1 = s("tripleNotationMacro");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_1 "Lean.Parser.Tactic.tripleNotationMacro._closed_1" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_0();
        let x_2 = c_l_lean_parser_tactic_posconfigitem_closed_3();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_2();
        let x_4 = c_l_lean_parser_tactic_posconfigitem_closed_1();
        let x_5 = f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_10 "Lean.Parser.Tactic.tripleNotationMacro._closed_10" = {
        let x_1 = s(" ⦃ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_11 "Lean.Parser.Tactic.tripleNotationMacro._closed_11" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_10();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_12 "Lean.Parser.Tactic.tripleNotationMacro._closed_12" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_11();
        let x_2 = c_l_lean_parser_tactic_triplenotationmacro_closed_9();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_13 "Lean.Parser.Tactic.tripleNotationMacro._closed_13" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_4();
        let x_2 = c_l_lean_parser_tactic_triplenotationmacro_closed_12();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_14 "Lean.Parser.Tactic.tripleNotationMacro._closed_14" = {
        let x_1 = s("; ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_15 "Lean.Parser.Tactic.tripleNotationMacro._closed_15" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_14();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_16 "Lean.Parser.Tactic.tripleNotationMacro._closed_16" = {
        let x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let x_2 = c_l_lean_parser_tactic_triplenotationmacro_closed_15();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_17 "Lean.Parser.Tactic.tripleNotationMacro._closed_17" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_16();
        let x_2 = c_l_lean_parser_tactic_rotateleft_closed_5();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_18 "Lean.Parser.Tactic.tripleNotationMacro._closed_18" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_17();
        let x_2 = c_l_lean_parser_tactic_triplenotationmacro_closed_13();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_19 "Lean.Parser.Tactic.tripleNotationMacro._closed_19" = {
        let x_1 = s(" ⦄");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_2 "Lean.Parser.Tactic.tripleNotationMacro._closed_2" = {
        let x_1 = s("⦃ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_20 "Lean.Parser.Tactic.tripleNotationMacro._closed_20" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_19();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_21 "Lean.Parser.Tactic.tripleNotationMacro._closed_21" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_20();
        let x_2 = c_l_lean_parser_tactic_triplenotationmacro_closed_18();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_22 "Lean.Parser.Tactic.tripleNotationMacro._closed_22" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_21();
        let x_2 = boxed(60);
        let x_3 = c_l_lean_parser_tactic_triplenotationmacro_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_3 "Lean.Parser.Tactic.tripleNotationMacro._closed_3" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_4 "Lean.Parser.Tactic.tripleNotationMacro._closed_4" = {
        let x_1 = c_l_lean_parser_tactic_valconfigitem_closed_31();
        let x_2 = c_l_lean_parser_tactic_first_closed_7();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_5 "Lean.Parser.Tactic.tripleNotationMacro._closed_5" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_4();
        let x_2 = c_l_lean_parser_tactic_triplenotationmacro_closed_3();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_6 "Lean.Parser.Tactic.tripleNotationMacro._closed_6" = {
        let x_1 = s(" ⦄ ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_7 "Lean.Parser.Tactic.tripleNotationMacro._closed_7" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_8 "Lean.Parser.Tactic.tripleNotationMacro._closed_8" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_7();
        let x_2 = c_l_lean_parser_tactic_triplenotationmacro_closed_5();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_triplenotationmacro_closed_9 "Lean.Parser.Tactic.tripleNotationMacro._closed_9" = {
        let x_1 = c_l_lean_parser_tactic_triplenotationmacro_closed_4();
        let x_2 = c_l_lean_parser_tactic_triplenotationmacro_closed_8();
        let x_3 = c_l_lean_parser_tactic_posconfigitem_closed_6();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_valconfigitem_closed_29 "Lean.Parser.Tactic.valConfigItem._closed_29" = {
        let x_1 = s("term");
        x_1
    } }
}
