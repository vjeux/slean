//! Init/Notation.lean (Lean 4, Apache 2.0) (spec 002 FR28): the compiled lambdas Init.Notation's
//! generated constants close over.

use lean_obj::Obj;

/// `instance : CoeOut (TSyntax k) Syntax := ⟨TSyntax.raw⟩` (`_redArg._lam_0`): a `TSyntax` is its
/// `raw` syntax.
#[lean_obj::lean_export("Lean.instCoeOutTSyntaxSyntax._redArg._lam_0", boxed)]
pub fn inst_coe_out_tsyntax_syntax_lam(s: &Obj) -> Obj {
    s.clone()
}

/// `instance : Coe SyntaxNodeKind SyntaxNodeKinds := ⟨fun k => [k]⟩` (`_lam_0`).
#[lean_obj::lean_export("Lean.instCoeSyntaxNodeKindSyntaxNodeKinds._lam_0")]
pub fn inst_coe_syntax_node_kind_syntax_node_kinds_lam(k: Obj) -> Obj {
    let nil = Obj::boxed(0);
    Obj::new_ctor(1, [k, nil], 0).finish()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lean_instcoeouttsyntaxsyntax_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instCoeOutTSyntaxSyntax___redArg___lam__0___boxed" / 1;
        pap fn p_l_lean_instcoesyntaxnodekindsyntaxnodekinds_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instCoeSyntaxNodeKindSyntaxNodeKinds___lam__0" / 1;
    }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_notation_macrorules_stx_x2a_1_closed_2 "«_aux_Init_Notation___macroRules_stx_*_1»._closed_2" = { let x_1 = s("many"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4 "«_aux_Init_Notation___macroRules_stx_<|>__1»._closed_4" = {
        let x_1 = s("orelse");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_notation_macrorules_stx_x3f_1_closed_2 "_aux_Init_Notation___macroRules_stx_?_1._closed_2" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("boolIfThenElse", module = "Init.Notation")] pub c_l_boolifthenelse "boolIfThenElse" = {
        let v110_x_1 = c_l_termdepifthenelse_closed_30();
        let v109_x_1 = c_l_termdepifthenelse_closed_25();
        let v119_x_1 = c_l_termdepifthenelse_closed_14();
        let v118_x_1 = c_l_lean_parser_tactic_casearg_closed_5();
        let v116_x_1 = c_l_termdepifthenelse_closed_17();
        let v115_x_1 = c_l_termdepifthenelse_closed_14();
        let v114_x_1 = s("bif ");
        let v115_x_2 = ctor(5, [v114_x_1.clone()], 0).finish();
        let v115_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v116_x_2 = ctor(2, [v115_x_3.clone(), v115_x_2.clone(), v115_x_1.clone()], 0).finish();
        let v116_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v117_x_1 = ctor(2, [v116_x_3.clone(), v116_x_2.clone(), v116_x_1.clone()], 0).finish();
        let v117_x_2 = c_l_termdepifthenelse_closed_7();
        let v118_x_2 = ctor(1, [v117_x_2.clone(), v117_x_1.clone()], 0).finish();
        let v118_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v119_x_2 = ctor(2, [v118_x_3.clone(), v118_x_2.clone(), v118_x_1.clone()], 0).finish();
        let v119_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v120_x_1 = ctor(2, [v119_x_3.clone(), v119_x_2.clone(), v119_x_1.clone()], 0).finish();
        let v120_x_2 = c_l_termdepifthenelse_closed_5();
        let v109_x_2 = ctor(1, [v120_x_2.clone(), v120_x_1.clone()], 0).finish();
        let v109_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v110_x_2 = ctor(2, [v109_x_3.clone(), v109_x_2.clone(), v109_x_1.clone()], 0).finish();
        let v110_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v111_x_1 = ctor(2, [v110_x_3.clone(), v110_x_2.clone(), v110_x_1.clone()], 0).finish();
        let v111_x_2 = c_l_termdepifthenelse_closed_3();
        let v112_x_1 = ctor(1, [v111_x_2.clone(), v111_x_1.clone()], 0).finish();
        let v112_x_2 = nat(1022);
        let v108_x_1 = s("boolIfThenElse");
        let v112_x_3 = f_l_lean_name_mkstr1(v108_x_1.clone());
        ctor(3, [v112_x_3.clone(), v112_x_2.clone(), v112_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Attr.coe", module = "Init.Notation")] pub c_l_lean_attr_coe "Lean.Attr.coe" = {
        let v786_x_1 = 0u8;
        let v786_x_2 = c_l_lean_attr_coe_closed_1();
        let v787_x_1 = ctor(6, [v786_x_2.clone()], 1).u8(0, v786_x_1).finish();
        let v787_x_2 = nat(1024);
        let v785_x_1 = c_l_lean_attr_coe_closed_1();
        let v785_x_2 = s("Attr");
        let v785_x_3 = c_l_lean_parser_syntax_addprec_closed_0();
        let v787_x_3 = f_l_lean_name_mkstr3(v785_x_3.clone(), v785_x_2.clone(), v785_x_1.clone());
        ctor(3, [v787_x_3.clone(), v787_x_2.clone(), v787_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_attr_coe_closed_1 "Lean.Attr.coe._closed_1" = { s("coe") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.binderIdent", module = "Init.Notation")] pub c_l_lean_binderident "Lean.binderIdent" = {
        let v795_x_1 = s("hole");
        let v796_x_1 = f_l_lean_name_mkstr1(v795_x_1.clone());
        let v797_x_1 = ctor(0, [v796_x_1.clone()], 0).finish();
        let v797_x_2 = c_l_lean_binderident_closed_2();
        let v797_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v798_x_1 = ctor(2, [v797_x_3.clone(), v797_x_2.clone(), v797_x_1.clone()], 0).finish();
        let v794_x_1 = c_l_lean_binderident_closed_0();
        let v794_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v798_x_2 = f_l_lean_name_mkstr2(v794_x_2.clone(), v794_x_1.clone());
        let v798_x_3 = c_l_lean_binderident_closed_0();
        ctor(9, [v798_x_3.clone(), v798_x_2.clone(), v798_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_binderident_closed_0 "Lean.binderIdent._closed_0" = { s("binderIdent") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_binderident_closed_2 "Lean.binderIdent._closed_2" = { let v103_x_1 = s("ident"); let x_1 = f_l_lean_name_mkstr1(v103_x_1.clone()); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.builtin_command_code_action", module = "Init.Notation")] pub c_l_lean_builtin_command_code_action "Lean.builtin_command_code_action" = {
        let v818_x_1 = c_l_lean_univ_out_params_closed_3();
        let v817_x_1 = 0u8;
        let v817_x_2 = c_l_lean_builtin_command_code_action_closed_0();
        let v818_x_2 = ctor(6, [v817_x_2.clone()], 1).u8(0, v817_x_1).finish();
        let v818_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v819_x_1 = ctor(2, [v818_x_3.clone(), v818_x_2.clone(), v818_x_1.clone()], 0).finish();
        let v819_x_2 = nat(1022);
        let v816_x_1 = c_l_lean_builtin_command_code_action_closed_0();
        let v816_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v819_x_3 = f_l_lean_name_mkstr2(v816_x_2.clone(), v816_x_1.clone());
        ctor(3, [v819_x_3.clone(), v819_x_2.clone(), v819_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_builtin_command_code_action_closed_0 "Lean.builtin_command_code_action._closed_0" = { s("builtin_command_code_action") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.byElab", module = "Init.Notation")] pub c_l_lean_byelab "Lean.byElab" = {
        let v826_x_1 = c_l_lean_byelab_closed_6();
        let v823_x_1 = s("by_elab ");
        let v826_x_2 = ctor(5, [v823_x_1.clone()], 0).finish();
        let v826_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v827_x_1 = ctor(2, [v826_x_3.clone(), v826_x_2.clone(), v826_x_1.clone()], 0).finish();
        let v827_x_2 = nat(1022);
        let v821_x_1 = s("byElab");
        let v821_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v827_x_3 = f_l_lean_name_mkstr2(v821_x_2.clone(), v821_x_1.clone());
        ctor(3, [v827_x_3.clone(), v827_x_2.clone(), v827_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_byelab_closed_6 "Lean.byElab._closed_6" = { let v825_x_1 = s("doSeq"); let x_1 = f_l_lean_name_mkstr1(v825_x_1.clone()); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.command_code_action", module = "Init.Notation")] pub c_l_lean_command_code_action "Lean.command_code_action" = {
        let v877_x_1 = c_l_lean_univ_out_params_closed_3();
        let v876_x_1 = 0u8;
        let v876_x_2 = c_l_lean_command_code_action_closed_0();
        let v877_x_2 = ctor(6, [v876_x_2.clone()], 1).u8(0, v876_x_1).finish();
        let v877_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v878_x_1 = ctor(2, [v877_x_3.clone(), v877_x_2.clone(), v877_x_1.clone()], 0).finish();
        let v878_x_2 = nat(1022);
        let v875_x_1 = c_l_lean_command_code_action_closed_0();
        let v875_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v878_x_3 = f_l_lean_name_mkstr2(v875_x_2.clone(), v875_x_1.clone());
        ctor(3, [v878_x_3.clone(), v878_x_2.clone(), v878_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_command_code_action_closed_0 "Lean.command_code_action._closed_0" = { s("command_code_action") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.deprecated", module = "Init.Notation")] pub c_l_lean_deprecated "Lean.deprecated" = {
        let v905_x_1 = c_l_lean_deprecated_closed_18();
        let v897_x_1 = c_l_lean_deprecatedtypechanged();
        let v897_x_2 = c_l_aux_init_notation_macrorules_stx_x3f_1_closed_2();
        let v898_x_1 = ctor(1, [v897_x_2.clone(), v897_x_1.clone()], 0).finish();
        let v910_x_1 = c_l_lean_deprecated_closed_8();
        let v908_x_1 = c_l_lean_deprecated_closed_4();
        let v906_x_1 = 0u8;
        let v906_x_2 = c_l_lean_deprecated_closed_0();
        let v908_x_2 = ctor(6, [v906_x_2.clone()], 1).u8(0, v906_x_1).finish();
        let v908_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v910_x_2 = ctor(2, [v908_x_3.clone(), v908_x_2.clone(), v908_x_1.clone()], 0).finish();
        let v910_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v898_x_2 = ctor(2, [v910_x_3.clone(), v910_x_2.clone(), v910_x_1.clone()], 0).finish();
        let v898_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v905_x_2 = ctor(2, [v898_x_3.clone(), v898_x_2.clone(), v898_x_1.clone()], 0).finish();
        let v905_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v907_x_1 = ctor(2, [v905_x_3.clone(), v905_x_2.clone(), v905_x_1.clone()], 0).finish();
        let v907_x_2 = nat(1022);
        let v896_x_1 = c_l_lean_deprecated_closed_0();
        let v896_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v907_x_3 = f_l_lean_name_mkstr2(v896_x_2.clone(), v896_x_1.clone());
        ctor(3, [v907_x_3.clone(), v907_x_2.clone(), v907_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.deprecated_arg", module = "Init.Notation")] pub c_l_lean_deprecated_arg "Lean.deprecated_arg" = {
        let v894_x_1 = c_l_lean_deprecated_closed_18();
        let v893_x_1 = c_l_lean_deprecated_closed_8();
        let v892_x_1 = c_l_lean_deprecated_closed_4();
        let v891_x_1 = c_l_lean_binderident_closed_2();
        let v890_x_1 = c_l_lean_parser_tactic_casearg_closed_5();
        let v889_x_1 = 0u8;
        let v889_x_2 = c_l_lean_deprecated_arg_closed_0();
        let v890_x_2 = ctor(6, [v889_x_2.clone()], 1).u8(0, v889_x_1).finish();
        let v890_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v891_x_2 = ctor(2, [v890_x_3.clone(), v890_x_2.clone(), v890_x_1.clone()], 0).finish();
        let v891_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v892_x_2 = ctor(2, [v891_x_3.clone(), v891_x_2.clone(), v891_x_1.clone()], 0).finish();
        let v892_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v893_x_2 = ctor(2, [v892_x_3.clone(), v892_x_2.clone(), v892_x_1.clone()], 0).finish();
        let v893_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v894_x_2 = ctor(2, [v893_x_3.clone(), v893_x_2.clone(), v893_x_1.clone()], 0).finish();
        let v894_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v895_x_1 = ctor(2, [v894_x_3.clone(), v894_x_2.clone(), v894_x_1.clone()], 0).finish();
        let v895_x_2 = nat(1022);
        let v888_x_1 = c_l_lean_deprecated_arg_closed_0();
        let v888_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v895_x_3 = f_l_lean_name_mkstr2(v888_x_2.clone(), v888_x_1.clone());
        ctor(3, [v895_x_3.clone(), v895_x_2.clone(), v895_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecated_arg_closed_0 "Lean.deprecated_arg._closed_0" = { s("deprecated_arg") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecated_closed_0 "Lean.deprecated._closed_0" = { s("deprecated") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecated_closed_18 "Lean.deprecated._closed_18" = {
        let v904_x_1 = c_l_prec_x28_x29_closed_7();
        let v903_x_1 = c_l_lean_deprecated_closed_6();
        let v902_x_1 = c_l_termiflet_closed_7();
        let v900_x_1 = 0u8;
        let v900_x_2 = s("since");
        let v901_x_1 = ctor(6, [v900_x_2.clone()], 1).u8(0, v900_x_1).finish();
        let v901_x_2 = c_l_lean_deprecatedtypechanged_closed_15();
        let v901_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v902_x_2 = ctor(2, [v901_x_3.clone(), v901_x_2.clone(), v901_x_1.clone()], 0).finish();
        let v902_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v903_x_2 = ctor(2, [v902_x_3.clone(), v902_x_2.clone(), v902_x_1.clone()], 0).finish();
        let v903_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v904_x_2 = ctor(2, [v903_x_3.clone(), v903_x_2.clone(), v903_x_1.clone()], 0).finish();
        let v904_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let x_1 = ctor(2, [v904_x_3.clone(), v904_x_2.clone(), v904_x_1.clone()], 0).finish();
        let x_2 = c_l_aux_init_notation_macrorules_stx_x3f_1_closed_2();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecated_closed_3 "Lean.deprecated._closed_3" = {
        let x_1 = c_l_lean_binderident_closed_2();
        let x_2 = c_l_lean_parser_tactic_casearg_closed_5();
        let x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecated_closed_4 "Lean.deprecated._closed_4" = {
        let x_1 = c_l_lean_deprecated_closed_3();
        let x_2 = c_l_aux_init_notation_macrorules_stx_x3f_1_closed_2();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecated_closed_6 "Lean.deprecated._closed_6" = { let v96_x_1 = s("str"); let x_1 = f_l_lean_name_mkstr1(v96_x_1.clone()); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecated_closed_8 "Lean.deprecated._closed_8" = {
        let v909_x_1 = c_l_lean_deprecated_closed_6();
        let v909_x_2 = c_l_lean_parser_tactic_casearg_closed_5();
        let v909_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let x_1 = ctor(2, [v909_x_3.clone(), v909_x_2.clone(), v909_x_1.clone()], 0).finish();
        let x_2 = c_l_aux_init_notation_macrorules_stx_x3f_1_closed_2();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.deprecatedTypeChanged", module = "Init.Notation")] pub c_l_lean_deprecatedtypechanged "Lean.deprecatedTypeChanged" = {
        let v921_x_1 = c_l_prec_x28_x29_closed_7();
        let v920_x_1 = c_l_lean_deprecatedtypechanged_closed_20();
        let v917_x_1 = c_l_termiflet_closed_7();
        let v916_x_1 = c_l_lean_deprecatedtypechanged_closed_11();
        let v916_x_2 = c_l_lean_deprecatedtypechanged_closed_15();
        let v916_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v917_x_2 = ctor(2, [v916_x_3.clone(), v916_x_2.clone(), v916_x_1.clone()], 0).finish();
        let v917_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v918_x_1 = ctor(2, [v917_x_3.clone(), v917_x_2.clone(), v917_x_1.clone()], 0).finish();
        let v918_x_2 = c_l_term_x24_00_closed_3();
        let v920_x_2 = ctor(1, [v918_x_2.clone(), v918_x_1.clone()], 0).finish();
        let v920_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v921_x_2 = ctor(2, [v920_x_3.clone(), v920_x_2.clone(), v920_x_1.clone()], 0).finish();
        let v921_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v922_x_1 = ctor(2, [v921_x_3.clone(), v921_x_2.clone(), v921_x_1.clone()], 0).finish();
        let v922_x_2 = c_l_lean_deprecatedtypechanged_closed_3();
        let v923_x_1 = ctor(1, [v922_x_2.clone(), v922_x_1.clone()], 0).finish();
        let v913_x_1 = c_l_lean_deprecatedtypechanged_closed_11();
        let v928_x_1 = s("noWs");
        let v929_x_1 = f_l_lean_name_mkstr1(v928_x_1.clone());
        let v930_x_1 = ctor(0, [v929_x_1.clone()], 0).finish();
        let v926_x_1 = s(" +");
        let v930_x_2 = ctor(5, [v926_x_1.clone()], 0).finish();
        let v930_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v913_x_2 = ctor(2, [v930_x_3.clone(), v930_x_2.clone(), v930_x_1.clone()], 0).finish();
        let v913_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v914_x_1 = ctor(2, [v913_x_3.clone(), v913_x_2.clone(), v913_x_1.clone()], 0).finish();
        let v914_x_2 = c_l_lean_deprecatedtypechanged_closed_3();
        let v923_x_2 = ctor(1, [v914_x_2.clone(), v914_x_1.clone()], 0).finish();
        let v923_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v924_x_1 = ctor(2, [v923_x_3.clone(), v923_x_2.clone(), v923_x_1.clone()], 0).finish();
        let v911_x_1 = c_l_lean_deprecatedtypechanged_closed_0();
        let v911_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v924_x_2 = f_l_lean_name_mkstr2(v911_x_2.clone(), v911_x_1.clone());
        let v924_x_3 = c_l_lean_deprecatedtypechanged_closed_0();
        ctor(9, [v924_x_3.clone(), v924_x_2.clone(), v924_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecatedtypechanged_closed_0 "Lean.deprecatedTypeChanged._closed_0" = { s("deprecatedTypeChanged") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecatedtypechanged_closed_11 "Lean.deprecatedTypeChanged._closed_11" = { let x_1 = 0u8; let x_2 = s("typeChanged"); ctor(6, [x_2.clone()], 1).u8(0, x_1).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecatedtypechanged_closed_15 "Lean.deprecatedTypeChanged._closed_15" = { let x_1 = s(" ("); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecatedtypechanged_closed_19 "Lean.deprecatedTypeChanged._closed_19" = { s("true") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecatedtypechanged_closed_20 "Lean.deprecatedTypeChanged._closed_20" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_deprecatedtypechanged_closed_19();
        ctor(6, [x_2.clone()], 1).u8(0, x_1).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_deprecatedtypechanged_closed_3 "Lean.deprecatedTypeChanged._closed_3" = { let x_1 = s("group"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsCmd", module = "Init.Notation")] pub c_l_lean_guardmsgscmd "Lean.guardMsgsCmd" = {
        let v1151_x_1 = c_l_lean_guardmsgscmd_closed_21();
        let v1147_x_1 = c_l_lean_guardmsgscmd_closed_17();
        let v1144_x_1 = c_l_lean_guardmsgscmd_closed_13();
        let v1159_x_1 = c_l_lean_guardmsgsspec();
        let v1159_x_2 = c_l_lean_parser_tactic_casearg_closed_5();
        let v1159_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1141_x_1 = ctor(2, [v1159_x_3.clone(), v1159_x_2.clone(), v1159_x_1.clone()], 0).finish();
        let v1141_x_2 = c_l_aux_init_notation_macrorules_stx_x3f_1_closed_2();
        let v1142_x_1 = ctor(1, [v1141_x_2.clone(), v1141_x_1.clone()], 0).finish();
        let v1157_x_1 = s("#guard_msgs");
        let v1158_x_1 = ctor(5, [v1157_x_1.clone()], 0).finish();
        let v1153_x_1 = s("plainDocComment");
        let v1154_x_1 = f_l_lean_name_mkstr1(v1153_x_1.clone());
        let v1155_x_1 = ctor(0, [v1154_x_1.clone()], 0).finish();
        let v1155_x_2 = c_l_aux_init_notation_macrorules_stx_x3f_1_closed_2();
        let v1158_x_2 = ctor(1, [v1155_x_2.clone(), v1155_x_1.clone()], 0).finish();
        let v1158_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1142_x_2 = ctor(2, [v1158_x_3.clone(), v1158_x_2.clone(), v1158_x_1.clone()], 0).finish();
        let v1142_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1144_x_2 = ctor(2, [v1142_x_3.clone(), v1142_x_2.clone(), v1142_x_1.clone()], 0).finish();
        let v1144_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1147_x_2 = ctor(2, [v1144_x_3.clone(), v1144_x_2.clone(), v1144_x_1.clone()], 0).finish();
        let v1147_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1151_x_2 = ctor(2, [v1147_x_3.clone(), v1147_x_2.clone(), v1147_x_1.clone()], 0).finish();
        let v1151_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1152_x_1 = ctor(2, [v1151_x_3.clone(), v1151_x_2.clone(), v1151_x_1.clone()], 0).finish();
        let v1152_x_2 = nat(1022);
        let v1140_x_1 = s("guardMsgsCmd");
        let v1140_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1152_x_3 = f_l_lean_name_mkstr2(v1140_x_2.clone(), v1140_x_1.clone());
        ctor(3, [v1152_x_3.clone(), v1152_x_2.clone(), v1152_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgscmd_closed_13 "Lean.guardMsgsCmd._closed_13" = { let x_1 = s(" in"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgscmd_closed_17 "Lean.guardMsgsCmd._closed_17" = {
        let v1146_x_1 = s("ppLine");
        let x_1 = f_l_lean_name_mkstr1(v1146_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgscmd_closed_21 "Lean.guardMsgsCmd._closed_21" = {
        let x_1 = nat(0);
        let v1150_x_1 = s("command");
        let x_2 = f_l_lean_name_mkstr1(v1150_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsFilter", module = "Init.Notation")] pub c_l_lean_guardmsgsfilter "Lean.guardMsgsFilter" = {
        let v1162_x_1 = c_l_lean_guardmsgsfilterseverity();
        let v1161_x_1 = c_l_lean_guardmsgsfilteraction();
        let v1161_x_2 = c_l_aux_init_notation_macrorules_stx_x3f_1_closed_2();
        let v1162_x_2 = ctor(1, [v1161_x_2.clone(), v1161_x_1.clone()], 0).finish();
        let v1162_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1163_x_1 = ctor(2, [v1162_x_3.clone(), v1162_x_2.clone(), v1162_x_1.clone()], 0).finish();
        let v1160_x_1 = c_l_lean_guardmsgsfilter_closed_0();
        let v1160_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1163_x_2 = f_l_lean_name_mkstr2(v1160_x_2.clone(), v1160_x_1.clone());
        let v1163_x_3 = c_l_lean_guardmsgsfilter_closed_0();
        ctor(9, [v1163_x_3.clone(), v1163_x_2.clone(), v1163_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsfilter_closed_0 "Lean.guardMsgsFilter._closed_0" = { s("guardMsgsFilter") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsFilterAction", module = "Init.Notation")] pub c_l_lean_guardmsgsfilteraction "Lean.guardMsgsFilterAction" = {
        let v1167_x_1 = 0u8;
        let v1167_x_2 = c_l_lean_guardmsgsfilteraction_closed_11();
        let v1168_x_1 = ctor(6, [v1167_x_2.clone()], 1).u8(0, v1167_x_1).finish();
        let v1166_x_1 = c_l_lean_guardmsgsfilteraction_closed_11();
        let v1166_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1168_x_2 = f_l_lean_name_mkstr2(v1166_x_2.clone(), v1166_x_1.clone());
        let v1168_x_3 = c_l_lean_guardmsgsfilteraction_closed_11();
        let v1169_x_1 = ctor(9, [v1168_x_3.clone(), v1168_x_2.clone(), v1168_x_1.clone()], 0).finish();
        let v1176_x_1 = 0u8;
        let v1176_x_2 = c_l_lean_guardmsgsfilteraction_closed_7();
        let v1165_x_1 = ctor(6, [v1176_x_2.clone()], 1).u8(0, v1176_x_1).finish();
        let v1175_x_1 = c_l_lean_guardmsgsfilteraction_closed_7();
        let v1175_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1165_x_2 = f_l_lean_name_mkstr2(v1175_x_2.clone(), v1175_x_1.clone());
        let v1165_x_3 = c_l_lean_guardmsgsfilteraction_closed_7();
        let v1169_x_2 = ctor(9, [v1165_x_3.clone(), v1165_x_2.clone(), v1165_x_1.clone()], 0).finish();
        let v1169_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1170_x_1 = ctor(2, [v1169_x_3.clone(), v1169_x_2.clone(), v1169_x_1.clone()], 0).finish();
        let v1173_x_1 = 0u8;
        let v1173_x_2 = c_l_lean_guardmsgsfilteraction_closed_2();
        let v1174_x_1 = ctor(6, [v1173_x_2.clone()], 1).u8(0, v1173_x_1).finish();
        let v1172_x_1 = c_l_lean_guardmsgsfilteraction_closed_2();
        let v1172_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1174_x_2 = f_l_lean_name_mkstr2(v1172_x_2.clone(), v1172_x_1.clone());
        let v1174_x_3 = c_l_lean_guardmsgsfilteraction_closed_2();
        let v1170_x_2 = ctor(9, [v1174_x_3.clone(), v1174_x_2.clone(), v1174_x_1.clone()], 0).finish();
        let v1170_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1171_x_1 = ctor(2, [v1170_x_3.clone(), v1170_x_2.clone(), v1170_x_1.clone()], 0).finish();
        let v1164_x_1 = c_l_lean_guardmsgsfilteraction_closed_0();
        let v1164_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1171_x_2 = f_l_lean_name_mkstr2(v1164_x_2.clone(), v1164_x_1.clone());
        let v1171_x_3 = c_l_lean_guardmsgsfilteraction_closed_0();
        ctor(9, [v1171_x_3.clone(), v1171_x_2.clone(), v1171_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsfilteraction_closed_0 "Lean.guardMsgsFilterAction._closed_0" = { s("guardMsgsFilterAction") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsfilteraction_closed_11 "Lean.guardMsgsFilterAction._closed_11" = { s("pass") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsfilteraction_closed_2 "Lean.guardMsgsFilterAction._closed_2" = { s("check") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsfilteraction_closed_3 "Lean.guardMsgsFilterAction._closed_3" = { s("token") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsfilteraction_closed_7 "Lean.guardMsgsFilterAction._closed_7" = { s("drop") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsFilterSeverity", module = "Init.Notation")] pub c_l_lean_guardmsgsfilterseverity "Lean.guardMsgsFilterSeverity" = {
        let v1185_x_1 = 0u8;
        let v1185_x_2 = c_l_lean_guardmsgsfilterseverity_closed_18();
        let v1186_x_1 = ctor(6, [v1185_x_2.clone()], 1).u8(0, v1185_x_1).finish();
        let v1184_x_1 = c_l_lean_guardmsgsfilterseverity_closed_18();
        let v1184_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1186_x_2 = f_l_lean_name_mkstr2(v1184_x_2.clone(), v1184_x_1.clone());
        let v1186_x_3 = c_l_lean_guardmsgsfilterseverity_closed_18();
        let v1187_x_1 = ctor(9, [v1186_x_3.clone(), v1186_x_2.clone(), v1186_x_1.clone()], 0).finish();
        let v1182_x_1 = 0u8;
        let v1182_x_2 = c_l_lean_guardmsgsfilterseverity_closed_14();
        let v1183_x_1 = ctor(6, [v1182_x_2.clone()], 1).u8(0, v1182_x_1).finish();
        let v1181_x_1 = c_l_lean_guardmsgsfilterseverity_closed_14();
        let v1181_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1183_x_2 = f_l_lean_name_mkstr2(v1181_x_2.clone(), v1181_x_1.clone());
        let v1183_x_3 = c_l_lean_guardmsgsfilterseverity_closed_14();
        let v1187_x_2 = ctor(9, [v1183_x_3.clone(), v1183_x_2.clone(), v1183_x_1.clone()], 0).finish();
        let v1187_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1188_x_1 = ctor(2, [v1187_x_3.clone(), v1187_x_2.clone(), v1187_x_1.clone()], 0).finish();
        let v1179_x_1 = 0u8;
        let v1179_x_2 = c_l_lean_guardmsgsfilterseverity_closed_10();
        let v1180_x_1 = ctor(6, [v1179_x_2.clone()], 1).u8(0, v1179_x_1).finish();
        let v1178_x_1 = c_l_lean_guardmsgsfilterseverity_closed_10();
        let v1178_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1180_x_2 = f_l_lean_name_mkstr2(v1178_x_2.clone(), v1178_x_1.clone());
        let v1180_x_3 = c_l_lean_guardmsgsfilterseverity_closed_10();
        let v1188_x_2 = ctor(9, [v1180_x_3.clone(), v1180_x_2.clone(), v1180_x_1.clone()], 0).finish();
        let v1188_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1189_x_1 = ctor(2, [v1188_x_3.clone(), v1188_x_2.clone(), v1188_x_1.clone()], 0).finish();
        let v1196_x_1 = 0u8;
        let v1196_x_2 = c_l_lean_guardmsgsfilterseverity_closed_6();
        let v1197_x_1 = ctor(6, [v1196_x_2.clone()], 1).u8(0, v1196_x_1).finish();
        let v1195_x_1 = c_l_lean_guardmsgsfilterseverity_closed_6();
        let v1195_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1197_x_2 = f_l_lean_name_mkstr2(v1195_x_2.clone(), v1195_x_1.clone());
        let v1197_x_3 = c_l_lean_guardmsgsfilterseverity_closed_6();
        let v1189_x_2 = ctor(9, [v1197_x_3.clone(), v1197_x_2.clone(), v1197_x_1.clone()], 0).finish();
        let v1189_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1190_x_1 = ctor(2, [v1189_x_3.clone(), v1189_x_2.clone(), v1189_x_1.clone()], 0).finish();
        let v1193_x_1 = 0u8;
        let v1193_x_2 = c_l_lean_guardmsgsfilterseverity_closed_2();
        let v1194_x_1 = ctor(6, [v1193_x_2.clone()], 1).u8(0, v1193_x_1).finish();
        let v1192_x_1 = c_l_lean_guardmsgsfilterseverity_closed_2();
        let v1192_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1194_x_2 = f_l_lean_name_mkstr2(v1192_x_2.clone(), v1192_x_1.clone());
        let v1194_x_3 = c_l_lean_guardmsgsfilterseverity_closed_2();
        let v1190_x_2 = ctor(9, [v1194_x_3.clone(), v1194_x_2.clone(), v1194_x_1.clone()], 0).finish();
        let v1190_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1191_x_1 = ctor(2, [v1190_x_3.clone(), v1190_x_2.clone(), v1190_x_1.clone()], 0).finish();
        let v1177_x_1 = c_l_lean_guardmsgsfilterseverity_closed_0();
        let v1177_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1191_x_2 = f_l_lean_name_mkstr2(v1177_x_2.clone(), v1177_x_1.clone());
        let v1191_x_3 = c_l_lean_guardmsgsfilterseverity_closed_0();
        ctor(9, [v1191_x_3.clone(), v1191_x_2.clone(), v1191_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsfilterseverity_closed_0 "Lean.guardMsgsFilterSeverity._closed_0" = { s("guardMsgsFilterSeverity") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsfilterseverity_closed_10 "Lean.guardMsgsFilterSeverity._closed_10" = { s("warning") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsfilterseverity_closed_14 "Lean.guardMsgsFilterSeverity._closed_14" = { s("error") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsfilterseverity_closed_18 "Lean.guardMsgsFilterSeverity._closed_18" = { s("all") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsfilterseverity_closed_2 "Lean.guardMsgsFilterSeverity._closed_2" = { s("trace") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsfilterseverity_closed_6 "Lean.guardMsgsFilterSeverity._closed_6" = { s("info") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsOrdering", module = "Init.Notation")] pub c_l_lean_guardmsgsordering "Lean.guardMsgsOrdering" = {
        let v1202_x_1 = c_l_lean_guardmsgsorderingarg();
        let v1201_x_1 = c_l_termiflet_closed_7();
        let v1200_x_1 = 0u8;
        let v1200_x_2 = s("ordering");
        let v1201_x_2 = ctor(6, [v1200_x_2.clone()], 1).u8(0, v1200_x_1).finish();
        let v1201_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1202_x_2 = ctor(2, [v1201_x_3.clone(), v1201_x_2.clone(), v1201_x_1.clone()], 0).finish();
        let v1202_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1203_x_1 = ctor(2, [v1202_x_3.clone(), v1202_x_2.clone(), v1202_x_1.clone()], 0).finish();
        let v1198_x_1 = c_l_lean_guardmsgsordering_closed_0();
        let v1198_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1203_x_2 = f_l_lean_name_mkstr2(v1198_x_2.clone(), v1198_x_1.clone());
        let v1203_x_3 = c_l_lean_guardmsgsordering_closed_0();
        ctor(9, [v1203_x_3.clone(), v1203_x_2.clone(), v1203_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsordering_closed_0 "Lean.guardMsgsOrdering._closed_0" = { s("guardMsgsOrdering") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsOrderingArg", module = "Init.Notation")] pub c_l_lean_guardmsgsorderingarg "Lean.guardMsgsOrderingArg" = {
        let v1206_x_1 = 0u8;
        let v1206_x_2 = c_l_lean_guardmsgsorderingarg_closed_2();
        let v1207_x_1 = ctor(6, [v1206_x_2.clone()], 1).u8(0, v1206_x_1).finish();
        let v1205_x_1 = c_l_lean_guardmsgsorderingarg_closed_2();
        let v1205_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1207_x_2 = f_l_lean_name_mkstr2(v1205_x_2.clone(), v1205_x_1.clone());
        let v1207_x_3 = c_l_lean_guardmsgsorderingarg_closed_2();
        let v1208_x_1 = ctor(9, [v1207_x_3.clone(), v1207_x_2.clone(), v1207_x_1.clone()], 0).finish();
        let v1208_x_2 = c_l_lean_guardmsgswhitespacearg_closed_5();
        let v1208_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1209_x_1 = ctor(2, [v1208_x_3.clone(), v1208_x_2.clone(), v1208_x_1.clone()], 0).finish();
        let v1204_x_1 = c_l_lean_guardmsgsorderingarg_closed_0();
        let v1204_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1209_x_2 = f_l_lean_name_mkstr2(v1204_x_2.clone(), v1204_x_1.clone());
        let v1209_x_3 = c_l_lean_guardmsgsorderingarg_closed_0();
        ctor(9, [v1209_x_3.clone(), v1209_x_2.clone(), v1209_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsorderingarg_closed_0 "Lean.guardMsgsOrderingArg._closed_0" = { s("guardMsgsOrderingArg") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsorderingarg_closed_2 "Lean.guardMsgsOrderingArg._closed_2" = { s("sorted") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsPositions", module = "Init.Notation")] pub c_l_lean_guardmsgspositions "Lean.guardMsgsPositions" = {
        let v1214_x_1 = c_l_lean_guardmsgspositionsarg();
        let v1213_x_1 = c_l_termiflet_closed_7();
        let v1212_x_1 = 0u8;
        let v1212_x_2 = s("positions");
        let v1213_x_2 = ctor(6, [v1212_x_2.clone()], 1).u8(0, v1212_x_1).finish();
        let v1213_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1214_x_2 = ctor(2, [v1213_x_3.clone(), v1213_x_2.clone(), v1213_x_1.clone()], 0).finish();
        let v1214_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1215_x_1 = ctor(2, [v1214_x_3.clone(), v1214_x_2.clone(), v1214_x_1.clone()], 0).finish();
        let v1210_x_1 = c_l_lean_guardmsgspositions_closed_0();
        let v1210_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1215_x_2 = f_l_lean_name_mkstr2(v1210_x_2.clone(), v1210_x_1.clone());
        let v1215_x_3 = c_l_lean_guardmsgspositions_closed_0();
        ctor(9, [v1215_x_3.clone(), v1215_x_2.clone(), v1215_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgspositions_closed_0 "Lean.guardMsgsPositions._closed_0" = { s("guardMsgsPositions") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsPositionsArg", module = "Init.Notation")] pub c_l_lean_guardmsgspositionsarg "Lean.guardMsgsPositionsArg" = {
        let v1222_x_1 = c_l_lean_guardmsgspositionsarg_closed_8();
        let v1216_x_1 = c_l_lean_guardmsgspositionsarg_closed_0();
        let v1216_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1222_x_2 = f_l_lean_name_mkstr2(v1216_x_2.clone(), v1216_x_1.clone());
        let v1222_x_3 = c_l_lean_guardmsgspositionsarg_closed_0();
        ctor(9, [v1222_x_3.clone(), v1222_x_2.clone(), v1222_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgspositionsarg_closed_0 "Lean.guardMsgsPositionsArg._closed_0" = { s("guardMsgsPositionsArg") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgspositionsarg_closed_4 "Lean.guardMsgsPositionsArg._closed_4" = { s("false") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgspositionsarg_closed_8 "Lean.guardMsgsPositionsArg._closed_8" = {
        let v1220_x_1 = 0u8;
        let v1220_x_2 = c_l_lean_guardmsgspositionsarg_closed_4();
        let v1221_x_1 = ctor(6, [v1220_x_2.clone()], 1).u8(0, v1220_x_1).finish();
        let v1219_x_1 = c_l_lean_guardmsgspositionsarg_closed_4();
        let v1219_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1221_x_2 = f_l_lean_name_mkstr2(v1219_x_2.clone(), v1219_x_1.clone());
        let v1221_x_3 = c_l_lean_guardmsgspositionsarg_closed_4();
        let x_1 = ctor(9, [v1221_x_3.clone(), v1221_x_2.clone(), v1221_x_1.clone()], 0).finish();
        let v1218_x_1 = c_l_lean_deprecatedtypechanged_closed_20();
        let v1217_x_1 = c_l_lean_deprecatedtypechanged_closed_19();
        let v1217_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1218_x_2 = f_l_lean_name_mkstr2(v1217_x_2.clone(), v1217_x_1.clone());
        let v1218_x_3 = c_l_lean_deprecatedtypechanged_closed_19();
        let x_2 = ctor(9, [v1218_x_3.clone(), v1218_x_2.clone(), v1218_x_1.clone()], 0).finish();
        let x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsSpec", module = "Init.Notation")] pub c_l_lean_guardmsgsspec "Lean.guardMsgsSpec" = {
        let v1229_x_1 = c_l_prec_x28_x29_closed_7();
        let v1227_x_1 = 0u8;
        let v1226_x_1 = s(", ");
        let v1227_x_2 = ctor(5, [v1226_x_1.clone()], 0).finish();
        let v1227_x_3 = s(",");
        let v1227_x_4 = c_l_lean_guardmsgsspecelt();
        let v1228_x_1 = ctor(10, [v1227_x_4.clone(), v1227_x_3.clone(), v1227_x_2.clone()], 1).u8(0, v1227_x_1).finish();
        let v1224_x_1 = s("(");
        let v1228_x_2 = ctor(5, [v1224_x_1.clone()], 0).finish();
        let v1228_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1229_x_2 = ctor(2, [v1228_x_3.clone(), v1228_x_2.clone(), v1228_x_1.clone()], 0).finish();
        let v1229_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1230_x_1 = ctor(2, [v1229_x_3.clone(), v1229_x_2.clone(), v1229_x_1.clone()], 0).finish();
        let v1223_x_1 = c_l_lean_guardmsgsspec_closed_0();
        let v1223_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1230_x_2 = f_l_lean_name_mkstr2(v1223_x_2.clone(), v1223_x_1.clone());
        let v1230_x_3 = c_l_lean_guardmsgsspec_closed_0();
        ctor(9, [v1230_x_3.clone(), v1230_x_2.clone(), v1230_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsspec_closed_0 "Lean.guardMsgsSpec._closed_0" = { s("guardMsgsSpec") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsSpecElt", module = "Init.Notation")] pub c_l_lean_guardmsgsspecelt "Lean.guardMsgsSpecElt" = {
        let v1232_x_1 = c_l_lean_guardmsgssubstring();
        let v1232_x_2 = c_l_lean_guardmsgspositions();
        let v1232_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1233_x_1 = ctor(2, [v1232_x_3.clone(), v1232_x_2.clone(), v1232_x_1.clone()], 0).finish();
        let v1233_x_2 = c_l_lean_guardmsgsordering();
        let v1233_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1234_x_1 = ctor(2, [v1233_x_3.clone(), v1233_x_2.clone(), v1233_x_1.clone()], 0).finish();
        let v1234_x_2 = c_l_lean_guardmsgswhitespace();
        let v1234_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1235_x_1 = ctor(2, [v1234_x_3.clone(), v1234_x_2.clone(), v1234_x_1.clone()], 0).finish();
        let v1235_x_2 = c_l_lean_guardmsgsfilter();
        let v1235_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1236_x_1 = ctor(2, [v1235_x_3.clone(), v1235_x_2.clone(), v1235_x_1.clone()], 0).finish();
        let v1231_x_1 = c_l_lean_guardmsgsspecelt_closed_0();
        let v1231_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1236_x_2 = f_l_lean_name_mkstr2(v1231_x_2.clone(), v1231_x_1.clone());
        let v1236_x_3 = c_l_lean_guardmsgsspecelt_closed_0();
        ctor(9, [v1236_x_3.clone(), v1236_x_2.clone(), v1236_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgsspecelt_closed_0 "Lean.guardMsgsSpecElt._closed_0" = { s("guardMsgsSpecElt") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsSubstring", module = "Init.Notation")] pub c_l_lean_guardmsgssubstring "Lean.guardMsgsSubstring" = {
        let v1241_x_1 = c_l_lean_guardmsgspositionsarg_closed_8();
        let v1240_x_1 = c_l_termiflet_closed_7();
        let v1239_x_1 = 0u8;
        let v1239_x_2 = s("substring");
        let v1240_x_2 = ctor(6, [v1239_x_2.clone()], 1).u8(0, v1239_x_1).finish();
        let v1240_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1241_x_2 = ctor(2, [v1240_x_3.clone(), v1240_x_2.clone(), v1240_x_1.clone()], 0).finish();
        let v1241_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1242_x_1 = ctor(2, [v1241_x_3.clone(), v1241_x_2.clone(), v1241_x_1.clone()], 0).finish();
        let v1237_x_1 = c_l_lean_guardmsgssubstring_closed_0();
        let v1237_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1242_x_2 = f_l_lean_name_mkstr2(v1237_x_2.clone(), v1237_x_1.clone());
        let v1242_x_3 = c_l_lean_guardmsgssubstring_closed_0();
        ctor(9, [v1242_x_3.clone(), v1242_x_2.clone(), v1242_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgssubstring_closed_0 "Lean.guardMsgsSubstring._closed_0" = { s("guardMsgsSubstring") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsWhitespace", module = "Init.Notation")] pub c_l_lean_guardmsgswhitespace "Lean.guardMsgsWhitespace" = {
        let v1247_x_1 = c_l_lean_guardmsgswhitespacearg();
        let v1246_x_1 = c_l_termiflet_closed_7();
        let v1245_x_1 = 0u8;
        let v1245_x_2 = s("whitespace");
        let v1246_x_2 = ctor(6, [v1245_x_2.clone()], 1).u8(0, v1245_x_1).finish();
        let v1246_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1247_x_2 = ctor(2, [v1246_x_3.clone(), v1246_x_2.clone(), v1246_x_1.clone()], 0).finish();
        let v1247_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1248_x_1 = ctor(2, [v1247_x_3.clone(), v1247_x_2.clone(), v1247_x_1.clone()], 0).finish();
        let v1243_x_1 = c_l_lean_guardmsgswhitespace_closed_0();
        let v1243_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1248_x_2 = f_l_lean_name_mkstr2(v1243_x_2.clone(), v1243_x_1.clone());
        let v1248_x_3 = c_l_lean_guardmsgswhitespace_closed_0();
        ctor(9, [v1248_x_3.clone(), v1248_x_2.clone(), v1248_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgswhitespace_closed_0 "Lean.guardMsgsWhitespace._closed_0" = { s("guardMsgsWhitespace") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardMsgsWhitespaceArg", module = "Init.Notation")] pub c_l_lean_guardmsgswhitespacearg "Lean.guardMsgsWhitespaceArg" = {
        let v1251_x_1 = 0u8;
        let v1251_x_2 = c_l_lean_guardmsgswhitespacearg_closed_10();
        let v1252_x_1 = ctor(6, [v1251_x_2.clone()], 1).u8(0, v1251_x_1).finish();
        let v1250_x_1 = c_l_lean_guardmsgswhitespacearg_closed_10();
        let v1250_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1252_x_2 = f_l_lean_name_mkstr2(v1250_x_2.clone(), v1250_x_1.clone());
        let v1252_x_3 = c_l_lean_guardmsgswhitespacearg_closed_10();
        let v1253_x_1 = ctor(9, [v1252_x_3.clone(), v1252_x_2.clone(), v1252_x_1.clone()], 0).finish();
        let v1259_x_1 = 0u8;
        let v1259_x_2 = c_l_lean_guardmsgswhitespacearg_closed_6();
        let v1260_x_1 = ctor(6, [v1259_x_2.clone()], 1).u8(0, v1259_x_1).finish();
        let v1258_x_1 = c_l_lean_guardmsgswhitespacearg_closed_6();
        let v1258_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let v1260_x_2 = f_l_lean_name_mkstr2(v1258_x_2.clone(), v1258_x_1.clone());
        let v1260_x_3 = c_l_lean_guardmsgswhitespacearg_closed_6();
        let v1253_x_2 = ctor(9, [v1260_x_3.clone(), v1260_x_2.clone(), v1260_x_1.clone()], 0).finish();
        let v1253_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1254_x_1 = ctor(2, [v1253_x_3.clone(), v1253_x_2.clone(), v1253_x_1.clone()], 0).finish();
        let v1254_x_2 = c_l_lean_guardmsgswhitespacearg_closed_5();
        let v1254_x_3 = c_l_aux_init_notation_macrorules_stx_x3c_x7c_x3e_1_closed_4();
        let v1255_x_1 = ctor(2, [v1254_x_3.clone(), v1254_x_2.clone(), v1254_x_1.clone()], 0).finish();
        let v1249_x_1 = c_l_lean_guardmsgswhitespacearg_closed_0();
        let v1249_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1255_x_2 = f_l_lean_name_mkstr2(v1249_x_2.clone(), v1249_x_1.clone());
        let v1255_x_3 = c_l_lean_guardmsgswhitespacearg_closed_0();
        ctor(9, [v1255_x_3.clone(), v1255_x_2.clone(), v1255_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgswhitespacearg_closed_0 "Lean.guardMsgsWhitespaceArg._closed_0" = { s("guardMsgsWhitespaceArg") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgswhitespacearg_closed_10 "Lean.guardMsgsWhitespaceArg._closed_10" = { s("lax") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgswhitespacearg_closed_2 "Lean.guardMsgsWhitespaceArg._closed_2" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgswhitespacearg_closed_5 "Lean.guardMsgsWhitespaceArg._closed_5" = {
        let v1257_x_1 = 0u8;
        let v1257_x_2 = c_l_lean_guardmsgswhitespacearg_closed_2();
        let x_1 = ctor(6, [v1257_x_2.clone()], 1).u8(0, v1257_x_1).finish();
        let v1256_x_1 = c_l_lean_guardmsgswhitespacearg_closed_2();
        let v1256_x_2 = c_l_lean_guardmsgsfilteraction_closed_3();
        let x_2 = f_l_lean_name_mkstr2(v1256_x_2.clone(), v1256_x_1.clone());
        let x_3 = c_l_lean_guardmsgswhitespacearg_closed_2();
        ctor(9, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_guardmsgswhitespacearg_closed_6 "Lean.guardMsgsWhitespaceArg._closed_6" = { s("normalized") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.guardPanicCmd", module = "Init.Notation")] pub c_l_lean_guardpaniccmd "Lean.guardPanicCmd" = {
        let v1267_x_1 = c_l_lean_guardmsgscmd_closed_21();
        let v1266_x_1 = c_l_lean_guardmsgscmd_closed_17();
        let v1265_x_1 = c_l_lean_guardmsgscmd_closed_13();
        let v1264_x_1 = s("#guard_panic");
        let v1265_x_2 = ctor(5, [v1264_x_1.clone()], 0).finish();
        let v1265_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1266_x_2 = ctor(2, [v1265_x_3.clone(), v1265_x_2.clone(), v1265_x_1.clone()], 0).finish();
        let v1266_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1267_x_2 = ctor(2, [v1266_x_3.clone(), v1266_x_2.clone(), v1266_x_1.clone()], 0).finish();
        let v1267_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1268_x_1 = ctor(2, [v1267_x_3.clone(), v1267_x_2.clone(), v1267_x_1.clone()], 0).finish();
        let v1268_x_2 = nat(1022);
        let v1262_x_1 = s("guardPanicCmd");
        let v1262_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1268_x_3 = f_l_lean_name_mkstr2(v1262_x_2.clone(), v1262_x_1.clone());
        ctor(3, [v1268_x_3.clone(), v1268_x_2.clone(), v1268_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.includeStr", module = "Init.Notation")] pub c_l_lean_includestr "Lean.includeStr" = {
        let v1273_x_1 = c_l_termdepifthenelse_closed_14();
        let v1272_x_1 = s("include_str ");
        let v1273_x_2 = ctor(5, [v1272_x_1.clone()], 0).finish();
        let v1273_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1274_x_1 = ctor(2, [v1273_x_3.clone(), v1273_x_2.clone(), v1273_x_1.clone()], 0).finish();
        let v1274_x_2 = nat(1022);
        let v1270_x_1 = s("includeStr");
        let v1270_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1274_x_3 = f_l_lean_name_mkstr2(v1270_x_2.clone(), v1270_x_1.clone());
        ctor(3, [v1274_x_3.clone(), v1274_x_2.clone(), v1274_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.infoTreesCmd", module = "Init.Notation")] pub c_l_lean_infotreescmd "Lean.infoTreesCmd" = {
        let v1281_x_1 = c_l_lean_guardmsgscmd_closed_21();
        let v1280_x_1 = c_l_lean_guardmsgscmd_closed_17();
        let v1279_x_1 = c_l_lean_guardmsgscmd_closed_13();
        let v1278_x_1 = s("#info_trees");
        let v1279_x_2 = ctor(5, [v1278_x_1.clone()], 0).finish();
        let v1279_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1280_x_2 = ctor(2, [v1279_x_3.clone(), v1279_x_2.clone(), v1279_x_1.clone()], 0).finish();
        let v1280_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1281_x_2 = ctor(2, [v1280_x_3.clone(), v1280_x_2.clone(), v1280_x_1.clone()], 0).finish();
        let v1281_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1282_x_1 = ctor(2, [v1281_x_3.clone(), v1281_x_2.clone(), v1281_x_1.clone()], 0).finish();
        let v1282_x_2 = nat(1022);
        let v1276_x_1 = s("infoTreesCmd");
        let v1276_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1282_x_3 = f_l_lean_name_mkstr2(v1276_x_2.clone(), v1276_x_1.clone());
        ctor(3, [v1282_x_3.clone(), v1282_x_2.clone(), v1282_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeSyntaxNodeKindSyntaxNodeKinds", module = "Init.Notation")] pub c_l_lean_instcoesyntaxnodekindsyntaxnodekinds "Lean.instCoeSyntaxNodeKindSyntaxNodeKinds" = { obj(p_l_lean_instcoesyntaxnodekindsyntaxnodekinds_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeSyntaxTSyntaxConsSyntaxNodeKindMkStr1Nil", module = "Init.Notation")] pub c_l_lean_instcoesyntaxtsyntaxconssyntaxnodekindmkstr1nil "Lean.instCoeSyntaxTSyntaxConsSyntaxNodeKindMkStr1Nil" = {
        obj(p_l_lean_instcoeouttsyntaxsyntax_redarg_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.modCast", module = "Init.Notation")] pub c_l_lean_modcast "Lean.modCast" = {
        let v1316_x_1 = c_l_termdepifthenelse_closed_14();
        let v1315_x_1 = s("mod_cast ");
        let v1316_x_2 = ctor(5, [v1315_x_1.clone()], 0).finish();
        let v1316_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1317_x_1 = ctor(2, [v1316_x_3.clone(), v1316_x_2.clone(), v1316_x_1.clone()], 0).finish();
        let v1317_x_2 = nat(1022);
        let v1313_x_1 = s("modCast");
        let v1313_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1317_x_3 = f_l_lean_name_mkstr2(v1313_x_2.clone(), v1313_x_1.clone());
        ctor(3, [v1317_x_3.clone(), v1317_x_2.clone(), v1317_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.attr", module = "Init.Notation")] pub c_l_lean_parser_category_attr "Lean.Parser.Category.attr" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.command", module = "Init.Notation")] pub c_l_lean_parser_category_command "Lean.Parser.Category.command" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.doElem", module = "Init.Notation")] pub c_l_lean_parser_category_doelem "Lean.Parser.Category.doElem" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.level", module = "Init.Notation")] pub c_l_lean_parser_category_level "Lean.Parser.Category.level" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.prec", module = "Init.Notation")] pub c_l_lean_parser_category_prec "Lean.Parser.Category.prec" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.prio", module = "Init.Notation")] pub c_l_lean_parser_category_prio "Lean.Parser.Category.prio" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.rawStx", module = "Init.Notation")] pub c_l_lean_parser_category_rawstx "Lean.Parser.Category.rawStx" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.structInstFieldDecl", module = "Init.Notation")] pub c_l_lean_parser_category_structinstfielddecl "Lean.Parser.Category.structInstFieldDecl" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.stx", module = "Init.Notation")] pub c_l_lean_parser_category_stx "Lean.Parser.Category.stx" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.tactic", module = "Init.Notation")] pub c_l_lean_parser_category_tactic "Lean.Parser.Category.tactic" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Category.term", module = "Init.Notation")] pub c_l_lean_parser_category_term "Lean.Parser.Category.term" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.checkSimp", module = "Init.Notation")] pub c_l_lean_parser_checksimp "Lean.Parser.checkSimp" = {
        let v1666_x_1 = c_l_termdepifthenelse_closed_14();
        let v1665_x_1 = c_l_lean_parser_checktactic_closed_6();
        let v1665_x_2 = c_l_lean_parser_checksimp_closed_4();
        let v1665_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1666_x_2 = ctor(2, [v1665_x_3.clone(), v1665_x_2.clone(), v1665_x_1.clone()], 0).finish();
        let v1666_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1667_x_1 = ctor(2, [v1666_x_3.clone(), v1666_x_2.clone(), v1666_x_1.clone()], 0).finish();
        let v1667_x_2 = nat(1022);
        let v1662_x_1 = s("checkSimp");
        let v1662_x_2 = c_l_lean_parser_syntax_addprec_closed_1();
        let v1662_x_3 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1667_x_3 = f_l_lean_name_mkstr3(v1662_x_3.clone(), v1662_x_2.clone(), v1662_x_1.clone());
        ctor(3, [v1667_x_3.clone(), v1667_x_2.clone(), v1667_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_checksimp_closed_4 "Lean.Parser.checkSimp._closed_4" = {
        let x_1 = c_l_termdepifthenelse_closed_14();
        let v1664_x_1 = s("#check_simp ");
        let x_2 = ctor(5, [v1664_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.checkSimpFailure", module = "Init.Notation")] pub c_l_lean_parser_checksimpfailure "Lean.Parser.checkSimpFailure" = {
        let v1671_x_1 = s("!~>");
        let v1672_x_1 = ctor(5, [v1671_x_1.clone()], 0).finish();
        let v1672_x_2 = c_l_lean_parser_checksimp_closed_4();
        let v1672_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1673_x_1 = ctor(2, [v1672_x_3.clone(), v1672_x_2.clone(), v1672_x_1.clone()], 0).finish();
        let v1673_x_2 = nat(1024);
        let v1669_x_1 = s("checkSimpFailure");
        let v1669_x_2 = c_l_lean_parser_syntax_addprec_closed_1();
        let v1669_x_3 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1673_x_3 = f_l_lean_name_mkstr3(v1669_x_3.clone(), v1669_x_2.clone(), v1669_x_1.clone());
        ctor(3, [v1673_x_3.clone(), v1673_x_2.clone(), v1673_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.checkTactic", module = "Init.Notation")] pub c_l_lean_parser_checktactic "Lean.Parser.checkTactic" = {
        let v1679_x_1 = c_l_lean_parser_checktactic_closed_14();
        let v1676_x_1 = c_l_lean_parser_checktactic_closed_10();
        let v1686_x_1 = c_l_termdepifthenelse_closed_14();
        let v1685_x_1 = c_l_lean_parser_checktactic_closed_6();
        let v1683_x_1 = c_l_termdepifthenelse_closed_14();
        let v1682_x_1 = s("#check_tactic ");
        let v1683_x_2 = ctor(5, [v1682_x_1.clone()], 0).finish();
        let v1683_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1685_x_2 = ctor(2, [v1683_x_3.clone(), v1683_x_2.clone(), v1683_x_1.clone()], 0).finish();
        let v1685_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1686_x_2 = ctor(2, [v1685_x_3.clone(), v1685_x_2.clone(), v1685_x_1.clone()], 0).finish();
        let v1686_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1676_x_2 = ctor(2, [v1686_x_3.clone(), v1686_x_2.clone(), v1686_x_1.clone()], 0).finish();
        let v1676_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1679_x_2 = ctor(2, [v1676_x_3.clone(), v1676_x_2.clone(), v1676_x_1.clone()], 0).finish();
        let v1679_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1680_x_1 = ctor(2, [v1679_x_3.clone(), v1679_x_2.clone(), v1679_x_1.clone()], 0).finish();
        let v1680_x_2 = nat(1022);
        let v1675_x_1 = s("checkTactic");
        let v1675_x_2 = c_l_lean_parser_syntax_addprec_closed_1();
        let v1675_x_3 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1680_x_3 = f_l_lean_name_mkstr3(v1675_x_3.clone(), v1675_x_2.clone(), v1675_x_1.clone());
        ctor(3, [v1680_x_3.clone(), v1680_x_2.clone(), v1680_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_checktactic_closed_10 "Lean.Parser.checkTactic._closed_10" = { let x_1 = s("by"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_checktactic_closed_14 "Lean.Parser.checkTactic._closed_14" = {
        let x_1 = nat(0);
        let v1678_x_1 = s("tactic");
        let x_2 = f_l_lean_name_mkstr1(v1678_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_checktactic_closed_6 "Lean.Parser.checkTactic._closed_6" = { let x_1 = s("~>"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.checkTacticFailure", module = "Init.Notation")] pub c_l_lean_parser_checktacticfailure "Lean.Parser.checkTacticFailure" = {
        let v1694_x_1 = c_l_lean_parser_checktactic_closed_14();
        let v1693_x_1 = c_l_lean_parser_checktactic_closed_10();
        let v1692_x_1 = c_l_termdepifthenelse_closed_14();
        let v1691_x_1 = s("#check_tactic_failure ");
        let v1692_x_2 = ctor(5, [v1691_x_1.clone()], 0).finish();
        let v1692_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1693_x_2 = ctor(2, [v1692_x_3.clone(), v1692_x_2.clone(), v1692_x_1.clone()], 0).finish();
        let v1693_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1694_x_2 = ctor(2, [v1693_x_3.clone(), v1693_x_2.clone(), v1693_x_1.clone()], 0).finish();
        let v1694_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1695_x_1 = ctor(2, [v1694_x_3.clone(), v1694_x_2.clone(), v1694_x_1.clone()], 0).finish();
        let v1695_x_2 = nat(1022);
        let v1689_x_1 = s("checkTacticFailure");
        let v1689_x_2 = c_l_lean_parser_syntax_addprec_closed_1();
        let v1689_x_3 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1695_x_3 = f_l_lean_name_mkstr3(v1689_x_3.clone(), v1689_x_2.clone(), v1689_x_1.clone());
        ctor(3, [v1695_x_3.clone(), v1695_x_2.clone(), v1695_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.discrTreeKeyCmd", module = "Init.Notation")] pub c_l_lean_parser_discrtreekeycmd "Lean.Parser.discrTreeKeyCmd" = {
        let v1899_x_1 = c_l_termdepifthenelse_closed_14();
        let v1898_x_1 = s("#discr_tree_key ");
        let v1899_x_2 = ctor(5, [v1898_x_1.clone()], 0).finish();
        let v1899_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1900_x_1 = ctor(2, [v1899_x_3.clone(), v1899_x_2.clone(), v1899_x_1.clone()], 0).finish();
        let v1900_x_2 = nat(1022);
        let v1896_x_1 = s("discrTreeKeyCmd");
        let v1896_x_2 = c_l_lean_parser_syntax_addprec_closed_1();
        let v1896_x_3 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1900_x_3 = f_l_lean_name_mkstr3(v1896_x_3.clone(), v1896_x_2.clone(), v1896_x_1.clone());
        ctor(3, [v1900_x_3.clone(), v1900_x_2.clone(), v1900_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.discrTreeSimpKeyCmd", module = "Init.Notation")] pub c_l_lean_parser_discrtreesimpkeycmd "Lean.Parser.discrTreeSimpKeyCmd" = {
        let v1905_x_1 = c_l_termdepifthenelse_closed_14();
        let v1904_x_1 = s("#discr_tree_simp_key");
        let v1905_x_2 = ctor(5, [v1904_x_1.clone()], 0).finish();
        let v1905_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1906_x_1 = ctor(2, [v1905_x_3.clone(), v1905_x_2.clone(), v1905_x_1.clone()], 0).finish();
        let v1906_x_2 = nat(1022);
        let v1902_x_1 = s("discrTreeSimpKeyCmd");
        let v1902_x_2 = c_l_lean_parser_syntax_addprec_closed_1();
        let v1902_x_3 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1906_x_3 = f_l_lean_name_mkstr3(v1902_x_3.clone(), v1902_x_2.clone(), v1902_x_1.clone());
        ctor(3, [v1906_x_3.clone(), v1906_x_2.clone(), v1906_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Syntax.addPrec", module = "Init.Notation")] pub c_l_lean_parser_syntax_addprec "Lean.Parser.Syntax.addPrec" = {
        let v1937_x_1 = c_l_lean_parser_syntax_addprec_closed_11();
        let v1937_x_2 = c_l_lean_parser_syntax_addprec_closed_8();
        let v1937_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1938_x_1 = ctor(2, [v1937_x_3.clone(), v1937_x_2.clone(), v1937_x_1.clone()], 0).finish();
        let v1938_x_2 = nat(0);
        let v1938_x_3 = nat(65);
        let v1940_x_1 = s("addPrec");
        let v1940_x_2 = c_l_lean_parser_syntax_addprec_closed_2();
        let v1940_x_3 = c_l_lean_parser_syntax_addprec_closed_1();
        let v1940_x_4 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1938_x_4 = f_l_lean_name_mkstr4(v1940_x_4.clone(), v1940_x_3.clone(), v1940_x_2.clone(), v1940_x_1.clone());
        ctor(4, [v1938_x_4.clone(), v1938_x_3.clone(), v1938_x_2.clone(), v1938_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_syntax_addprec_closed_0 "Lean.Parser.Syntax.addPrec._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_syntax_addprec_closed_1 "Lean.Parser.Syntax.addPrec._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_syntax_addprec_closed_11 "Lean.Parser.Syntax.addPrec._closed_11" = {
        let x_1 = nat(66);
        let v1936_x_1 = s("prec");
        let x_2 = f_l_lean_name_mkstr1(v1936_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_syntax_addprec_closed_2 "Lean.Parser.Syntax.addPrec._closed_2" = { s("Syntax") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_syntax_addprec_closed_6 "Lean.Parser.Syntax.addPrec._closed_6" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_syntax_addprec_closed_8 "Lean.Parser.Syntax.addPrec._closed_8" = { let x_1 = s(" + "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Syntax.addPrio", module = "Init.Notation")] pub c_l_lean_parser_syntax_addprio "Lean.Parser.Syntax.addPrio" = {
        let v1948_x_1 = c_l_lean_parser_syntax_addprio_closed_4();
        let v1948_x_2 = c_l_lean_parser_syntax_addprec_closed_8();
        let v1948_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1949_x_1 = ctor(2, [v1948_x_3.clone(), v1948_x_2.clone(), v1948_x_1.clone()], 0).finish();
        let v1949_x_2 = nat(0);
        let v1949_x_3 = nat(65);
        let v1945_x_1 = s("addPrio");
        let v1945_x_2 = c_l_lean_parser_syntax_addprec_closed_2();
        let v1945_x_3 = c_l_lean_parser_syntax_addprec_closed_1();
        let v1945_x_4 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1949_x_4 = f_l_lean_name_mkstr4(v1945_x_4.clone(), v1945_x_3.clone(), v1945_x_2.clone(), v1945_x_1.clone());
        ctor(4, [v1949_x_4.clone(), v1949_x_3.clone(), v1949_x_2.clone(), v1949_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_syntax_addprio_closed_4 "Lean.Parser.Syntax.addPrio._closed_4" = {
        let x_1 = nat(66);
        let v1947_x_1 = s("prio");
        let x_2 = f_l_lean_name_mkstr1(v1947_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Syntax.subPrec", module = "Init.Notation")] pub c_l_lean_parser_syntax_subprec "Lean.Parser.Syntax.subPrec" = {
        let v1958_x_1 = c_l_lean_parser_syntax_addprec_closed_11();
        let v1958_x_2 = c_l_lean_parser_syntax_subprec_closed_3();
        let v1958_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1959_x_1 = ctor(2, [v1958_x_3.clone(), v1958_x_2.clone(), v1958_x_1.clone()], 0).finish();
        let v1959_x_2 = nat(0);
        let v1959_x_3 = nat(65);
        let v1956_x_1 = s("subPrec");
        let v1956_x_2 = c_l_lean_parser_syntax_addprec_closed_2();
        let v1956_x_3 = c_l_lean_parser_syntax_addprec_closed_1();
        let v1956_x_4 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1959_x_4 = f_l_lean_name_mkstr4(v1956_x_4.clone(), v1956_x_3.clone(), v1956_x_2.clone(), v1956_x_1.clone());
        ctor(4, [v1959_x_4.clone(), v1959_x_3.clone(), v1959_x_2.clone(), v1959_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_syntax_subprec_closed_3 "Lean.Parser.Syntax.subPrec._closed_3" = { let x_1 = s(" - "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Syntax.subPrio", module = "Init.Notation")] pub c_l_lean_parser_syntax_subprio "Lean.Parser.Syntax.subPrio" = {
        let v1962_x_1 = c_l_lean_parser_syntax_addprio_closed_4();
        let v1962_x_2 = c_l_lean_parser_syntax_subprec_closed_3();
        let v1962_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v1963_x_1 = ctor(2, [v1962_x_3.clone(), v1962_x_2.clone(), v1962_x_1.clone()], 0).finish();
        let v1963_x_2 = nat(0);
        let v1963_x_3 = nat(65);
        let v1961_x_1 = s("subPrio");
        let v1961_x_2 = c_l_lean_parser_syntax_addprec_closed_2();
        let v1961_x_3 = c_l_lean_parser_syntax_addprec_closed_1();
        let v1961_x_4 = c_l_lean_parser_syntax_addprec_closed_0();
        let v1963_x_4 = f_l_lean_name_mkstr4(v1961_x_4.clone(), v1961_x_3.clone(), v1961_x_2.clone(), v1961_x_1.clone());
        ctor(4, [v1963_x_4.clone(), v1963_x_3.clone(), v1963_x_2.clone(), v1963_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.caseArg", module = "Init.Notation")] pub c_l_lean_parser_tactic_casearg "Lean.Parser.Tactic.caseArg" = {
        let v2148_x_1 = c_l_lean_binderident();
        let v2148_x_2 = c_l_lean_parser_tactic_casearg_closed_5();
        let v2148_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v2149_x_1 = ctor(2, [v2148_x_3.clone(), v2148_x_2.clone(), v2148_x_1.clone()], 0).finish();
        let v2149_x_2 = c_l_aux_init_notation_macrorules_stx_x2a_1_closed_2();
        let v2150_x_1 = ctor(1, [v2149_x_2.clone(), v2149_x_1.clone()], 0).finish();
        let v2150_x_2 = c_l_lean_binderident();
        let v2150_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v2151_x_1 = ctor(2, [v2150_x_3.clone(), v2150_x_2.clone(), v2150_x_1.clone()], 0).finish();
        let v2145_x_1 = c_l_lean_parser_tactic_casearg_closed_0();
        let v2145_x_2 = s("Tactic");
        let v2145_x_3 = c_l_lean_parser_syntax_addprec_closed_1();
        let v2145_x_4 = c_l_lean_parser_syntax_addprec_closed_0();
        let v2151_x_2 = f_l_lean_name_mkstr4(v2145_x_4.clone(), v2145_x_3.clone(), v2145_x_2.clone(), v2145_x_1.clone());
        let v2151_x_3 = c_l_lean_parser_tactic_casearg_closed_0();
        ctor(9, [v2151_x_3.clone(), v2151_x_2.clone(), v2151_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_casearg_closed_0 "Lean.Parser.Tactic.caseArg._closed_0" = { s("caseArg") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_casearg_closed_5 "Lean.Parser.Tactic.caseArg._closed_5" = {
        let v2147_x_1 = s("ppSpace");
        let x_1 = f_l_lean_name_mkstr1(v2147_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.timeCmd", module = "Init.Notation")] pub c_l_lean_parser_timecmd "Lean.Parser.timeCmd" = {
        let v5133_x_1 = c_l_lean_guardmsgscmd_closed_21();
        let v5132_x_1 = s("#time ");
        let v5133_x_2 = ctor(5, [v5132_x_1.clone()], 0).finish();
        let v5133_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5134_x_1 = ctor(2, [v5133_x_3.clone(), v5133_x_2.clone(), v5133_x_1.clone()], 0).finish();
        let v5134_x_2 = nat(1022);
        let v5130_x_1 = s("timeCmd");
        let v5130_x_2 = c_l_lean_parser_syntax_addprec_closed_1();
        let v5130_x_3 = c_l_lean_parser_syntax_addprec_closed_0();
        let v5134_x_3 = f_l_lean_name_mkstr3(v5130_x_3.clone(), v5130_x_2.clone(), v5130_x_1.clone());
        ctor(3, [v5134_x_3.clone(), v5134_x_2.clone(), v5134_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.rawStx.quot", module = "Init.Notation")] pub c_l_lean_rawstx_quot "Lean.rawStx.quot" = {
        let v5151_x_1 = c_l_prec_x28_x29_closed_7();
        let v5151_x_2 = c_l_lean_rawstx_quot_closed_7();
        let v5151_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5152_x_1 = ctor(2, [v5151_x_3.clone(), v5151_x_2.clone(), v5151_x_1.clone()], 0).finish();
        let v5149_x_1 = s("`(rawStx| ");
        let v5152_x_2 = ctor(5, [v5149_x_1.clone()], 0).finish();
        let v5152_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5145_x_1 = ctor(2, [v5152_x_3.clone(), v5152_x_2.clone(), v5152_x_1.clone()], 0).finish();
        let v5145_x_2 = nat(1024);
        let v5147_x_1 = c_l_lean_rawstx_quot_closed_0();
        let v5147_x_2 = c_l_lean_rawstx_quot_closed_2();
        let v5145_x_3 = f_l_lean_name_mkstr2(v5147_x_2.clone(), v5147_x_1.clone());
        let v5146_x_1 = ctor(3, [v5145_x_3.clone(), v5145_x_2.clone(), v5145_x_1.clone()], 0).finish();
        let v5146_x_2 = nat(1024);
        let v5144_x_1 = c_l_lean_rawstx_quot_closed_0();
        let v5144_x_2 = s("Term");
        let v5144_x_3 = c_l_lean_parser_syntax_addprec_closed_1();
        let v5144_x_4 = c_l_lean_parser_syntax_addprec_closed_0();
        let v5146_x_3 = f_l_lean_name_mkstr4(v5144_x_4.clone(), v5144_x_3.clone(), v5144_x_2.clone(), v5144_x_1.clone());
        ctor(3, [v5146_x_3.clone(), v5146_x_2.clone(), v5146_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_rawstx_quot_closed_0 "Lean.rawStx.quot._closed_0" = { s("quot") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_rawstx_quot_closed_2 "Lean.rawStx.quot._closed_2" = { s("rawStx") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_rawstx_quot_closed_7 "Lean.rawStx.quot._closed_7" = {
        let x_1 = nat(0);
        let v5150_x_1 = c_l_lean_rawstx_quot_closed_2();
        let x_2 = f_l_lean_name_mkstr1(v5150_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.reduceCmd", module = "Init.Notation")] pub c_l_lean_reducecmd "Lean.reduceCmd" = {
        let v5158_x_1 = c_l_termdepifthenelse_closed_14();
        let v5157_x_1 = c_l_lean_reduceconfig();
        let v5156_x_1 = s("#reduce");
        let v5157_x_2 = ctor(5, [v5156_x_1.clone()], 0).finish();
        let v5157_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5158_x_2 = ctor(2, [v5157_x_3.clone(), v5157_x_2.clone(), v5157_x_1.clone()], 0).finish();
        let v5158_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5159_x_1 = ctor(2, [v5158_x_3.clone(), v5158_x_2.clone(), v5158_x_1.clone()], 0).finish();
        let v5159_x_2 = nat(1022);
        let v5154_x_1 = s("reduceCmd");
        let v5154_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v5159_x_3 = f_l_lean_name_mkstr2(v5154_x_2.clone(), v5154_x_1.clone());
        ctor(3, [v5159_x_3.clone(), v5159_x_2.clone(), v5159_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.reduceConfig", module = "Init.Notation")] pub c_l_lean_reduceconfig "Lean.reduceConfig" = {
        let v5161_x_1 = c_l_prec_x28_x29_closed_7();
        let v5172_x_1 = c_l_termdepifthenelse_closed_14();
        let v5169_x_1 = c_l_termiflet_closed_7();
        let v5168_x_1 = c_l_lean_binderident_closed_2();
        let v5168_x_2 = c_l_lean_deprecatedtypechanged_closed_15();
        let v5168_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5169_x_2 = ctor(2, [v5168_x_3.clone(), v5168_x_2.clone(), v5168_x_1.clone()], 0).finish();
        let v5169_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5170_x_1 = ctor(2, [v5169_x_3.clone(), v5169_x_2.clone(), v5169_x_1.clone()], 0).finish();
        let v5170_x_2 = c_l_term_x24_00_closed_3();
        let v5171_x_1 = ctor(1, [v5170_x_2.clone(), v5170_x_1.clone()], 0).finish();
        let v5166_x_1 = s("colGt");
        let v5167_x_1 = f_l_lean_name_mkstr1(v5166_x_1.clone());
        let v5171_x_2 = ctor(0, [v5167_x_1.clone()], 0).finish();
        let v5171_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5172_x_2 = ctor(2, [v5171_x_3.clone(), v5171_x_2.clone(), v5171_x_1.clone()], 0).finish();
        let v5172_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5161_x_2 = ctor(2, [v5172_x_3.clone(), v5172_x_2.clone(), v5172_x_1.clone()], 0).finish();
        let v5161_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5162_x_1 = ctor(2, [v5161_x_3.clone(), v5161_x_2.clone(), v5161_x_1.clone()], 0).finish();
        let v5162_x_2 = c_l_lean_deprecatedtypechanged_closed_3();
        let v5163_x_1 = ctor(1, [v5162_x_2.clone(), v5162_x_1.clone()], 0).finish();
        let v5163_x_2 = c_l_aux_init_notation_macrorules_stx_x2a_1_closed_2();
        let v5164_x_1 = ctor(1, [v5163_x_2.clone(), v5163_x_1.clone()], 0).finish();
        let v5160_x_1 = c_l_lean_reduceconfig_closed_0();
        let v5160_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v5164_x_2 = f_l_lean_name_mkstr2(v5160_x_2.clone(), v5160_x_1.clone());
        let v5164_x_3 = c_l_lean_reduceconfig_closed_0();
        ctor(9, [v5164_x_3.clone(), v5164_x_2.clone(), v5164_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_reduceconfig_closed_0 "Lean.reduceConfig._closed_0" = { s("reduceConfig") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.runCmd", module = "Init.Notation")] pub c_l_lean_runcmd "Lean.runCmd" = {
        let v5177_x_1 = c_l_lean_byelab_closed_6();
        let v5176_x_1 = s("run_cmd ");
        let v5177_x_2 = ctor(5, [v5176_x_1.clone()], 0).finish();
        let v5177_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5178_x_1 = ctor(2, [v5177_x_3.clone(), v5177_x_2.clone(), v5177_x_1.clone()], 0).finish();
        let v5178_x_2 = nat(1022);
        let v5174_x_1 = s("runCmd");
        let v5174_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v5178_x_3 = f_l_lean_name_mkstr2(v5174_x_2.clone(), v5174_x_1.clone());
        ctor(3, [v5178_x_3.clone(), v5178_x_2.clone(), v5178_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.runElab", module = "Init.Notation")] pub c_l_lean_runelab "Lean.runElab" = {
        let v5183_x_1 = c_l_lean_byelab_closed_6();
        let v5182_x_1 = s("run_elab ");
        let v5183_x_2 = ctor(5, [v5182_x_1.clone()], 0).finish();
        let v5183_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5184_x_1 = ctor(2, [v5183_x_3.clone(), v5183_x_2.clone(), v5183_x_1.clone()], 0).finish();
        let v5184_x_2 = nat(1022);
        let v5180_x_1 = s("runElab");
        let v5180_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v5184_x_3 = f_l_lean_name_mkstr2(v5180_x_2.clone(), v5180_x_1.clone());
        ctor(3, [v5184_x_3.clone(), v5184_x_2.clone(), v5184_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.runMeta", module = "Init.Notation")] pub c_l_lean_runmeta "Lean.runMeta" = {
        let v5189_x_1 = c_l_lean_byelab_closed_6();
        let v5188_x_1 = s("run_meta ");
        let v5189_x_2 = ctor(5, [v5188_x_1.clone()], 0).finish();
        let v5189_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5190_x_1 = ctor(2, [v5189_x_3.clone(), v5189_x_2.clone(), v5189_x_1.clone()], 0).finish();
        let v5190_x_2 = nat(1022);
        let v5186_x_1 = s("runMeta");
        let v5186_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v5190_x_3 = f_l_lean_name_mkstr2(v5186_x_2.clone(), v5186_x_1.clone());
        ctor(3, [v5190_x_3.clone(), v5190_x_2.clone(), v5190_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.setLibrarySuggestionsCmd", module = "Init.Notation")] pub c_l_lean_setlibrarysuggestionscmd "Lean.setLibrarySuggestionsCmd" = {
        let v5195_x_1 = c_l_termdepifthenelse_closed_14();
        let v5194_x_1 = s("set_library_suggestions");
        let v5195_x_2 = ctor(5, [v5194_x_1.clone()], 0).finish();
        let v5195_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5196_x_1 = ctor(2, [v5195_x_3.clone(), v5195_x_2.clone(), v5195_x_1.clone()], 0).finish();
        let v5196_x_2 = nat(1022);
        let v5192_x_1 = s("setLibrarySuggestionsCmd");
        let v5192_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v5196_x_3 = f_l_lean_name_mkstr2(v5192_x_2.clone(), v5192_x_1.clone());
        ctor(3, [v5196_x_3.clone(), v5196_x_2.clone(), v5196_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.suggest_for", module = "Init.Notation")] pub c_l_lean_suggest_for "Lean.suggest_for" = {
        let v5218_x_1 = c_l_lean_deprecated_closed_3();
        let v94_x_1 = s("many1");
        let v5218_x_2 = f_l_lean_name_mkstr1(v94_x_1.clone());
        let v5219_x_1 = ctor(1, [v5218_x_2.clone(), v5218_x_1.clone()], 0).finish();
        let v5217_x_1 = 0u8;
        let v5217_x_2 = c_l_lean_suggest_for_closed_0();
        let v5219_x_2 = ctor(6, [v5217_x_2.clone()], 1).u8(0, v5217_x_1).finish();
        let v5219_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5220_x_1 = ctor(2, [v5219_x_3.clone(), v5219_x_2.clone(), v5219_x_1.clone()], 0).finish();
        let v5220_x_2 = nat(1022);
        let v5216_x_1 = c_l_lean_suggest_for_closed_0();
        let v5216_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v5220_x_3 = f_l_lean_name_mkstr2(v5216_x_2.clone(), v5216_x_1.clone());
        ctor(3, [v5220_x_3.clone(), v5220_x_2.clone(), v5220_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_suggest_for_closed_0 "Lean.suggest_for._closed_0" = { s("suggest_for") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.univ_out_params", module = "Init.Notation")] pub c_l_lean_univ_out_params "Lean.univ_out_params" = {
        let v5264_x_1 = c_l_lean_univ_out_params_closed_3();
        let v5263_x_1 = 0u8;
        let v5263_x_2 = c_l_lean_univ_out_params_closed_0();
        let v5264_x_2 = ctor(6, [v5263_x_2.clone()], 1).u8(0, v5263_x_1).finish();
        let v5264_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5265_x_1 = ctor(2, [v5264_x_3.clone(), v5264_x_2.clone(), v5264_x_1.clone()], 0).finish();
        let v5265_x_2 = nat(1022);
        let v5262_x_1 = c_l_lean_univ_out_params_closed_0();
        let v5262_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v5265_x_3 = f_l_lean_name_mkstr2(v5262_x_2.clone(), v5262_x_1.clone());
        ctor(3, [v5265_x_3.clone(), v5265_x_2.clone(), v5265_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_univ_out_params_closed_0 "Lean.univ_out_params._closed_0" = { s("univ_out_params") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_univ_out_params_closed_3 "Lean.univ_out_params._closed_3" = {
        let x_1 = c_l_lean_deprecated_closed_3();
        let x_2 = c_l_aux_init_notation_macrorules_stx_x2a_1_closed_2();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.withAnnotateTerm", module = "Init.Notation")] pub c_l_lean_withannotateterm "Lean.withAnnotateTerm" = {
        let v5285_x_1 = c_l_termdepifthenelse_closed_14();
        let v5284_x_1 = c_l_lean_parser_tactic_casearg_closed_5();
        let v5283_x_1 = c_l_lean_rawstx_quot_closed_7();
        let v5282_x_1 = s("with_annotate_term ");
        let v5283_x_2 = ctor(5, [v5282_x_1.clone()], 0).finish();
        let v5283_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5284_x_2 = ctor(2, [v5283_x_3.clone(), v5283_x_2.clone(), v5283_x_1.clone()], 0).finish();
        let v5284_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5285_x_2 = ctor(2, [v5284_x_3.clone(), v5284_x_2.clone(), v5284_x_1.clone()], 0).finish();
        let v5285_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5286_x_1 = ctor(2, [v5285_x_3.clone(), v5285_x_2.clone(), v5285_x_1.clone()], 0).finish();
        let v5286_x_2 = nat(1022);
        let v5280_x_1 = s("withAnnotateTerm");
        let v5280_x_2 = c_l_lean_parser_syntax_addprec_closed_0();
        let v5286_x_3 = f_l_lean_name_mkstr2(v5280_x_2.clone(), v5280_x_1.clone());
        ctor(3, [v5286_x_3.clone(), v5286_x_2.clone(), v5286_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_prec_x28_x29_closed_7 "«prec(_)»._closed_7" = { let x_1 = s(")"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("precArg", module = "Init.Notation")] pub c_l_precarg "precArg" = {
        let v5378_x_1 = 0u8;
        let v5378_x_2 = s("arg");
        let v5379_x_1 = ctor(6, [v5378_x_2.clone()], 1).u8(0, v5378_x_1).finish();
        let v5379_x_2 = nat(1024);
        let v5376_x_1 = s("precArg");
        let v5379_x_3 = f_l_lean_name_mkstr1(v5376_x_1.clone());
        ctor(3, [v5379_x_3.clone(), v5379_x_2.clone(), v5379_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("precLead", module = "Init.Notation")] pub c_l_preclead "precLead" = {
        let v5383_x_1 = 0u8;
        let v5383_x_2 = s("lead");
        let v5384_x_1 = ctor(6, [v5383_x_2.clone()], 1).u8(0, v5383_x_1).finish();
        let v5384_x_2 = nat(1024);
        let v5381_x_1 = s("precLead");
        let v5384_x_3 = f_l_lean_name_mkstr1(v5381_x_1.clone());
        ctor(3, [v5384_x_3.clone(), v5384_x_2.clone(), v5384_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("precMax", module = "Init.Notation")] pub c_l_precmax "precMax" = {
        let v5388_x_1 = 0u8;
        let v5388_x_2 = s("max");
        let v5389_x_1 = ctor(6, [v5388_x_2.clone()], 1).u8(0, v5388_x_1).finish();
        let v5389_x_2 = nat(1024);
        let v5386_x_1 = s("precMax");
        let v5389_x_3 = f_l_lean_name_mkstr1(v5386_x_1.clone());
        ctor(3, [v5389_x_3.clone(), v5389_x_2.clone(), v5389_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("precMin", module = "Init.Notation")] pub c_l_precmin "precMin" = {
        let v5398_x_1 = 0u8;
        let v5398_x_2 = s("min");
        let v5399_x_1 = ctor(6, [v5398_x_2.clone()], 1).u8(0, v5398_x_1).finish();
        let v5399_x_2 = nat(1024);
        let v5396_x_1 = s("precMin");
        let v5399_x_3 = f_l_lean_name_mkstr1(v5396_x_1.clone());
        ctor(3, [v5399_x_3.clone(), v5399_x_2.clone(), v5399_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("precMin1", module = "Init.Notation")] pub c_l_precmin1 "precMin1" = {
        let v5393_x_1 = 0u8;
        let v5393_x_2 = s("min1");
        let v5394_x_1 = ctor(6, [v5393_x_2.clone()], 1).u8(0, v5393_x_1).finish();
        let v5394_x_2 = nat(1024);
        let v5391_x_1 = s("precMin1");
        let v5394_x_3 = f_l_lean_name_mkstr1(v5391_x_1.clone());
        ctor(3, [v5394_x_3.clone(), v5394_x_2.clone(), v5394_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("prioDefault", module = "Init.Notation")] pub c_l_priodefault "prioDefault" = {
        let v5403_x_1 = 0u8;
        let v5403_x_2 = s("default");
        let v5404_x_1 = ctor(6, [v5403_x_2.clone()], 1).u8(0, v5403_x_1).finish();
        let v5404_x_2 = nat(1024);
        let v5401_x_1 = s("prioDefault");
        let v5404_x_3 = f_l_lean_name_mkstr1(v5401_x_1.clone());
        ctor(3, [v5404_x_3.clone(), v5404_x_2.clone(), v5404_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("prioHigh", module = "Init.Notation")] pub c_l_priohigh "prioHigh" = {
        let v5408_x_1 = 0u8;
        let v5408_x_2 = s("high");
        let v5409_x_1 = ctor(6, [v5408_x_2.clone()], 1).u8(0, v5408_x_1).finish();
        let v5409_x_2 = nat(1024);
        let v5406_x_1 = s("prioHigh");
        let v5409_x_3 = f_l_lean_name_mkstr1(v5406_x_1.clone());
        ctor(3, [v5409_x_3.clone(), v5409_x_2.clone(), v5409_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("prioLow", module = "Init.Notation")] pub c_l_priolow "prioLow" = {
        let v5413_x_1 = 0u8;
        let v5413_x_2 = s("low");
        let v5414_x_1 = ctor(6, [v5413_x_2.clone()], 1).u8(0, v5413_x_1).finish();
        let v5414_x_2 = nat(1024);
        let v5411_x_1 = s("prioLow");
        let v5414_x_3 = f_l_lean_name_mkstr1(v5411_x_1.clone());
        ctor(3, [v5414_x_3.clone(), v5414_x_2.clone(), v5414_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("prioMid", module = "Init.Notation")] pub c_l_priomid "prioMid" = {
        let v5418_x_1 = 0u8;
        let v5418_x_2 = s("mid");
        let v5419_x_1 = ctor(6, [v5418_x_2.clone()], 1).u8(0, v5418_x_1).finish();
        let v5419_x_2 = nat(1024);
        let v5416_x_1 = s("prioMid");
        let v5419_x_3 = f_l_lean_name_mkstr1(v5416_x_1.clone());
        ctor(3, [v5419_x_3.clone(), v5419_x_2.clone(), v5419_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("rawNatLit", module = "Init.Notation")] pub c_l_rawnatlit "rawNatLit" = {
        let v91_x_1 = s("num");
        let v5555_x_1 = f_l_lean_name_mkstr1(v91_x_1.clone());
        let v5556_x_1 = ctor(0, [v5555_x_1.clone()], 0).finish();
        let v5554_x_1 = s("nat_lit ");
        let v5556_x_2 = ctor(5, [v5554_x_1.clone()], 0).finish();
        let v5556_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v5557_x_1 = ctor(2, [v5556_x_3.clone(), v5556_x_2.clone(), v5556_x_1.clone()], 0).finish();
        let v5557_x_2 = nat(1022);
        let v5552_x_1 = s("rawNatLit");
        let v5557_x_3 = f_l_lean_name_mkstr1(v5552_x_1.clone());
        ctor(3, [v5557_x_3.clone(), v5557_x_2.clone(), v5557_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("stx!_", module = "Init.Notation")] pub c_l_stx_x21 "stx!_" = {
        let v8042_x_1 = nat(1024);
        let v8046_x_1 = s("stx");
        let v8042_x_2 = f_l_lean_name_mkstr1(v8046_x_1.clone());
        let v8043_x_1 = ctor(7, [v8042_x_2.clone(), v8042_x_1.clone()], 0).finish();
        let v8041_x_1 = 0u8;
        let v8041_x_2 = c_l_stx_x21_00_closed_2();
        let v8043_x_2 = ctor(6, [v8041_x_2.clone()], 1).u8(0, v8041_x_1).finish();
        let v8043_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8044_x_1 = ctor(2, [v8043_x_3.clone(), v8043_x_2.clone(), v8043_x_1.clone()], 0).finish();
        let v8044_x_2 = nat(1023);
        let v8040_x_1 = s("stx!_");
        let v8044_x_3 = f_l_lean_name_mkstr1(v8040_x_1.clone());
        ctor(3, [v8044_x_3.clone(), v8044_x_2.clone(), v8044_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_stx_x21_00_closed_2 "stx!_._closed_2" = { s("!") } }
    lean_obj::lean_const! { pub(crate) c_l_term_u2218_00_closed_5 "«term_∘_»._closed_5" = { let x_1 = s("term"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("term!_", module = "Init.Notation")] pub c_l_term_x21 "term!_" = {
        let v8128_x_1 = c_l_term_xac_00_closed_4();
        let v8127_x_1 = c_l_stx_x21_00_closed_2();
        let v8128_x_2 = ctor(5, [v8127_x_1.clone()], 0).finish();
        let v8128_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8129_x_1 = ctor(2, [v8128_x_3.clone(), v8128_x_2.clone(), v8128_x_1.clone()], 0).finish();
        let v8129_x_2 = nat(1024);
        let v8126_x_1 = s("term!_");
        let v8129_x_3 = f_l_lean_name_mkstr1(v8126_x_1.clone());
        ctor(3, [v8129_x_3.clone(), v8129_x_2.clone(), v8129_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_term_x24_00_closed_3 "«term_$__»._closed_3" = { let x_1 = s("atomic"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("term-_", module = "Init.Notation")] pub c_l_term_x2d "«term-_»" = {
        let v8135_x_1 = nat(75);
        let v8135_x_2 = c_l_term_u2218_00_closed_5();
        let v8136_x_1 = ctor(7, [v8135_x_2.clone(), v8135_x_1.clone()], 0).finish();
        let v8134_x_1 = s("-");
        let v8136_x_2 = ctor(5, [v8134_x_1.clone()], 0).finish();
        let v8136_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8137_x_1 = ctor(2, [v8136_x_3.clone(), v8136_x_2.clone(), v8136_x_1.clone()], 0).finish();
        let v8137_x_2 = nat(75);
        let v8132_x_1 = s("term-_");
        let v8137_x_3 = f_l_lean_name_mkstr1(v8132_x_1.clone());
        ctor(3, [v8137_x_3.clone(), v8137_x_2.clone(), v8137_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("term~~~_", module = "Init.Notation")] pub c_l_term_x7e_x7e_x7e "«term~~~_»" = {
        let v8154_x_1 = nat(100);
        let v8154_x_2 = c_l_term_u2218_00_closed_5();
        let v8155_x_1 = ctor(7, [v8154_x_2.clone(), v8154_x_1.clone()], 0).finish();
        let v8153_x_1 = s("~~~");
        let v8155_x_2 = ctor(5, [v8153_x_1.clone()], 0).finish();
        let v8155_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8156_x_1 = ctor(2, [v8155_x_3.clone(), v8155_x_2.clone(), v8155_x_1.clone()], 0).finish();
        let v8156_x_2 = nat(100);
        let v8151_x_1 = s("term~~~_");
        let v8156_x_3 = f_l_lean_name_mkstr1(v8151_x_1.clone());
        ctor(3, [v8156_x_3.clone(), v8156_x_2.clone(), v8156_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("term¬_", module = "Init.Notation")] pub c_l_term_xac "«term¬_»" = {
        let v8161_x_1 = c_l_term_xac_00_closed_4();
        let v8160_x_1 = s("¬");
        let v8161_x_2 = ctor(5, [v8160_x_1.clone()], 0).finish();
        let v8161_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8162_x_1 = ctor(2, [v8161_x_3.clone(), v8161_x_2.clone(), v8161_x_1.clone()], 0).finish();
        let v8162_x_2 = nat(1024);
        let v8158_x_1 = s("term¬_");
        let v8162_x_3 = f_l_lean_name_mkstr1(v8158_x_1.clone());
        ctor(3, [v8162_x_3.clone(), v8162_x_2.clone(), v8162_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_term_xac_00_closed_4 "«term¬_»._closed_4" = { let x_1 = nat(40); let x_2 = c_l_term_u2218_00_closed_5(); ctor(7, [x_2.clone(), x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("termDepIfThenElse", module = "Init.Notation")] pub c_l_termdepifthenelse "termDepIfThenElse" = {
        let v8197_x_1 = c_l_termdepifthenelse_closed_30();
        let v8193_x_1 = c_l_termdepifthenelse_closed_25();
        let v8189_x_1 = c_l_termdepifthenelse_closed_14();
        let v8188_x_1 = c_l_lean_parser_tactic_casearg_closed_5();
        let v8185_x_1 = c_l_termdepifthenelse_closed_17();
        let v8183_x_1 = c_l_termdepifthenelse_closed_14();
        let v8181_x_1 = s(" : ");
        let v8182_x_1 = ctor(5, [v8181_x_1.clone()], 0).finish();
        let v8179_x_1 = c_l_lean_binderident();
        let v8179_x_2 = c_l_termdepifthenelse_closed_9();
        let v8179_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8182_x_2 = ctor(2, [v8179_x_3.clone(), v8179_x_2.clone(), v8179_x_1.clone()], 0).finish();
        let v8182_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8183_x_2 = ctor(2, [v8182_x_3.clone(), v8182_x_2.clone(), v8182_x_1.clone()], 0).finish();
        let v8183_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8185_x_2 = ctor(2, [v8183_x_3.clone(), v8183_x_2.clone(), v8183_x_1.clone()], 0).finish();
        let v8185_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8186_x_1 = ctor(2, [v8185_x_3.clone(), v8185_x_2.clone(), v8185_x_1.clone()], 0).finish();
        let v8186_x_2 = c_l_termdepifthenelse_closed_7();
        let v8188_x_2 = ctor(1, [v8186_x_2.clone(), v8186_x_1.clone()], 0).finish();
        let v8188_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8189_x_2 = ctor(2, [v8188_x_3.clone(), v8188_x_2.clone(), v8188_x_1.clone()], 0).finish();
        let v8189_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8190_x_1 = ctor(2, [v8189_x_3.clone(), v8189_x_2.clone(), v8189_x_1.clone()], 0).finish();
        let v8190_x_2 = c_l_termdepifthenelse_closed_5();
        let v8193_x_2 = ctor(1, [v8190_x_2.clone(), v8190_x_1.clone()], 0).finish();
        let v8193_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8197_x_2 = ctor(2, [v8193_x_3.clone(), v8193_x_2.clone(), v8193_x_1.clone()], 0).finish();
        let v8197_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8198_x_1 = ctor(2, [v8197_x_3.clone(), v8197_x_2.clone(), v8197_x_1.clone()], 0).finish();
        let v8198_x_2 = c_l_termdepifthenelse_closed_3();
        let v8199_x_1 = ctor(1, [v8198_x_2.clone(), v8198_x_1.clone()], 0).finish();
        let v8199_x_2 = nat(1022);
        let v8178_x_1 = s("termDepIfThenElse");
        let v8199_x_3 = f_l_lean_name_mkstr1(v8178_x_1.clone());
        ctor(3, [v8199_x_3.clone(), v8199_x_2.clone(), v8199_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_termdepifthenelse_closed_14 "termDepIfThenElse._closed_14" = { let x_1 = nat(0); let x_2 = c_l_term_u2218_00_closed_5(); ctor(7, [x_2.clone(), x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_termdepifthenelse_closed_17 "termDepIfThenElse._closed_17" = { let x_1 = s(" then"); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_termdepifthenelse_closed_25 "termDepIfThenElse._closed_25" = {
        let x_1 = c_l_lean_parser_tactic_casearg_closed_5();
        let v8192_x_1 = s("ppDedent");
        let x_2 = f_l_lean_name_mkstr1(v8192_x_1.clone());
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_termdepifthenelse_closed_3 "termDepIfThenElse._closed_3" = { let x_1 = s("ppRealGroup"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_termdepifthenelse_closed_30 "termDepIfThenElse._closed_30" = {
        let v8196_x_1 = c_l_termdepifthenelse_closed_14();
        let v8195_x_1 = s("else ");
        let v8196_x_2 = ctor(5, [v8195_x_1.clone()], 0).finish();
        let v8196_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let x_1 = ctor(2, [v8196_x_3.clone(), v8196_x_2.clone(), v8196_x_1.clone()], 0).finish();
        let x_2 = c_l_termdepifthenelse_closed_5();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_termdepifthenelse_closed_5 "termDepIfThenElse._closed_5" = { let x_1 = s("ppRealFill"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_termdepifthenelse_closed_7 "termDepIfThenElse._closed_7" = { let x_1 = s("ppIndent"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_termdepifthenelse_closed_9 "termDepIfThenElse._closed_9" = { let x_1 = s("if "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("termIfLet", module = "Init.Notation")] pub c_l_termiflet "termIfLet" = {
        let v8219_x_1 = c_l_termdepifthenelse_closed_30();
        let v8218_x_1 = c_l_termdepifthenelse_closed_25();
        let v8216_x_1 = c_l_termdepifthenelse_closed_14();
        let v8215_x_1 = c_l_lean_parser_tactic_casearg_closed_5();
        let v8213_x_1 = c_l_termdepifthenelse_closed_17();
        let v8228_x_1 = c_l_termdepifthenelse_closed_14();
        let v8227_x_1 = c_l_termiflet_closed_7();
        let v8225_x_1 = c_l_termdepifthenelse_closed_14();
        let v8223_x_1 = s("let ");
        let v8224_x_1 = ctor(5, [v8223_x_1.clone()], 0).finish();
        let v8224_x_2 = c_l_termdepifthenelse_closed_9();
        let v8224_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8225_x_2 = ctor(2, [v8224_x_3.clone(), v8224_x_2.clone(), v8224_x_1.clone()], 0).finish();
        let v8225_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8227_x_2 = ctor(2, [v8225_x_3.clone(), v8225_x_2.clone(), v8225_x_1.clone()], 0).finish();
        let v8227_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8228_x_2 = ctor(2, [v8227_x_3.clone(), v8227_x_2.clone(), v8227_x_1.clone()], 0).finish();
        let v8228_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8213_x_2 = ctor(2, [v8228_x_3.clone(), v8228_x_2.clone(), v8228_x_1.clone()], 0).finish();
        let v8213_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8214_x_1 = ctor(2, [v8213_x_3.clone(), v8213_x_2.clone(), v8213_x_1.clone()], 0).finish();
        let v8214_x_2 = c_l_termdepifthenelse_closed_7();
        let v8215_x_2 = ctor(1, [v8214_x_2.clone(), v8214_x_1.clone()], 0).finish();
        let v8215_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8216_x_2 = ctor(2, [v8215_x_3.clone(), v8215_x_2.clone(), v8215_x_1.clone()], 0).finish();
        let v8216_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8217_x_1 = ctor(2, [v8216_x_3.clone(), v8216_x_2.clone(), v8216_x_1.clone()], 0).finish();
        let v8217_x_2 = c_l_termdepifthenelse_closed_5();
        let v8218_x_2 = ctor(1, [v8217_x_2.clone(), v8217_x_1.clone()], 0).finish();
        let v8218_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8219_x_2 = ctor(2, [v8218_x_3.clone(), v8218_x_2.clone(), v8218_x_1.clone()], 0).finish();
        let v8219_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8220_x_1 = ctor(2, [v8219_x_3.clone(), v8219_x_2.clone(), v8219_x_1.clone()], 0).finish();
        let v8220_x_2 = c_l_termdepifthenelse_closed_3();
        let v8221_x_1 = ctor(1, [v8220_x_2.clone(), v8220_x_1.clone()], 0).finish();
        let v8221_x_2 = nat(1022);
        let v8212_x_1 = s("termIfLet");
        let v8221_x_3 = f_l_lean_name_mkstr1(v8212_x_1.clone());
        ctor(3, [v8221_x_3.clone(), v8221_x_2.clone(), v8221_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_termiflet_closed_7 "termIfLet._closed_7" = { let x_1 = s(" := "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("termIfThenElse", module = "Init.Notation")] pub c_l_termifthenelse "termIfThenElse" = {
        let v8240_x_1 = c_l_termdepifthenelse_closed_30();
        let v8239_x_1 = c_l_termdepifthenelse_closed_25();
        let v8237_x_1 = c_l_termdepifthenelse_closed_14();
        let v8236_x_1 = c_l_lean_parser_tactic_casearg_closed_5();
        let v8234_x_1 = c_l_termdepifthenelse_closed_17();
        let v8233_x_1 = c_l_termdepifthenelse_closed_14();
        let v8233_x_2 = c_l_termdepifthenelse_closed_9();
        let v8233_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8234_x_2 = ctor(2, [v8233_x_3.clone(), v8233_x_2.clone(), v8233_x_1.clone()], 0).finish();
        let v8234_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8235_x_1 = ctor(2, [v8234_x_3.clone(), v8234_x_2.clone(), v8234_x_1.clone()], 0).finish();
        let v8235_x_2 = c_l_termdepifthenelse_closed_7();
        let v8236_x_2 = ctor(1, [v8235_x_2.clone(), v8235_x_1.clone()], 0).finish();
        let v8236_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8237_x_2 = ctor(2, [v8236_x_3.clone(), v8236_x_2.clone(), v8236_x_1.clone()], 0).finish();
        let v8237_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8238_x_1 = ctor(2, [v8237_x_3.clone(), v8237_x_2.clone(), v8237_x_1.clone()], 0).finish();
        let v8238_x_2 = c_l_termdepifthenelse_closed_5();
        let v8239_x_2 = ctor(1, [v8238_x_2.clone(), v8238_x_1.clone()], 0).finish();
        let v8239_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8240_x_2 = ctor(2, [v8239_x_3.clone(), v8239_x_2.clone(), v8239_x_1.clone()], 0).finish();
        let v8240_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8231_x_1 = ctor(2, [v8240_x_3.clone(), v8240_x_2.clone(), v8240_x_1.clone()], 0).finish();
        let v8231_x_2 = c_l_termdepifthenelse_closed_3();
        let v8232_x_1 = ctor(1, [v8231_x_2.clone(), v8231_x_1.clone()], 0).finish();
        let v8232_x_2 = nat(1022);
        let v8230_x_1 = s("termIfThenElse");
        let v8232_x_3 = f_l_lean_name_mkstr1(v8230_x_1.clone());
        ctor(3, [v8232_x_3.clone(), v8232_x_2.clone(), v8232_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("termMax_prec", module = "Init.Notation")] pub c_l_termmax_prec "termMax_prec" = {
        let v8244_x_1 = s("max_prec");
        let v8245_x_1 = ctor(5, [v8244_x_1.clone()], 0).finish();
        let v8245_x_2 = nat(1024);
        let v8242_x_1 = s("termMax_prec");
        let v8245_x_3 = f_l_lean_name_mkstr1(v8242_x_1.clone());
        ctor(3, [v8245_x_3.clone(), v8245_x_2.clone(), v8245_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("termWithout_expected_type_", module = "Init.Notation")] pub c_l_termwithout_expected_type "termWithout_expected_type_" = {
        let v8250_x_1 = c_l_termdepifthenelse_closed_14();
        let v8249_x_1 = s("without_expected_type ");
        let v8250_x_2 = ctor(5, [v8249_x_1.clone()], 0).finish();
        let v8250_x_3 = c_l_lean_parser_syntax_addprec_closed_6();
        let v8251_x_1 = ctor(2, [v8250_x_3.clone(), v8250_x_2.clone(), v8250_x_1.clone()], 0).finish();
        let v8251_x_2 = nat(1022);
        let v8247_x_1 = s("termWithout_expected_type_");
        let v8251_x_3 = f_l_lean_name_mkstr1(v8247_x_1.clone());
        ctor(3, [v8251_x_3.clone(), v8251_x_2.clone(), v8251_x_1.clone()], 0).finish()
    } }
}
