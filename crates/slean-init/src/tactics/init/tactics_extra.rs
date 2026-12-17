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
        pub static G_L_LEAN_PARSER_TACTIC_LOCATION: lean_obj::Obj = "l_Lean_Parser_Tactic_location";
        pub static G_L_LEAN_PARSER_TACTIC_OPTCONFIG: lean_obj::Obj = "l_Lean_Parser_Tactic_optConfig";
        pub static G_L_LEAN_PARSER_TACTIC_RWRULESEQ: lean_obj::Obj = "l_Lean_Parser_Tactic_rwRuleSeq";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticApply_mod_cast_", module = "Init.TacticsExtra")] pub c_l_lean_parser_tactic_tacticapply_mod_cast "Lean.Parser.Tactic.tacticApply_mod_cast_" = {
        let v4723_x_1 = c_l_lean_parser_tactic_tacticexact_mod_cast_00_closed_6();
        let v4722_x_1 = 0u8;
        let v4722_x_2 = s("apply_mod_cast ");
        let v4723_x_2 = ctor(6, [v4722_x_2.clone()], 1).u8(0, v4722_x_1).finish();
        let v4723_x_3 = c_l_lean_parser_tactic_tacticiterate_00_closed_3();
        let v4724_x_1 = ctor(2, [v4723_x_3.clone(), v4723_x_2.clone(), v4723_x_1.clone()], 0).finish();
        let v4724_x_2 = nat(1022);
        let v4720_x_1 = s("tacticApply_mod_cast_");
        let v4720_x_2 = c_l_private_init_tacticsextra_0_lean_parser_tactic_expandifthenelse_lam_0_closed_7();
        let v4720_x_3 = c_l_private_init_tacticsextra_0_lean_parser_tactic_expandifthenelse_lam_0_closed_1();
        let v4720_x_4 = c_l_private_init_tacticsextra_0_lean_parser_tactic_expandifthenelse_lam_0_closed_0();
        let v4724_x_3 = f_l_lean_name_mkstr4(v4720_x_4.clone(), v4720_x_3.clone(), v4720_x_2.clone(), v4720_x_1.clone());
        ctor(3, [v4724_x_3.clone(), v4724_x_2.clone(), v4724_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticExact_mod_cast_", module = "Init.TacticsExtra")] pub c_l_lean_parser_tactic_tacticexact_mod_cast "Lean.Parser.Tactic.tacticExact_mod_cast_" = {
        let v4748_x_1 = c_l_lean_parser_tactic_tacticexact_mod_cast_00_closed_6();
        let v4745_x_1 = 0u8;
        let v4745_x_2 = s("exact_mod_cast ");
        let v4748_x_2 = ctor(6, [v4745_x_2.clone()], 1).u8(0, v4745_x_1).finish();
        let v4748_x_3 = c_l_lean_parser_tactic_tacticiterate_00_closed_3();
        let v4749_x_1 = ctor(2, [v4748_x_3.clone(), v4748_x_2.clone(), v4748_x_1.clone()], 0).finish();
        let v4749_x_2 = nat(1022);
        let v4743_x_1 = s("tacticExact_mod_cast_");
        let v4743_x_2 = c_l_private_init_tacticsextra_0_lean_parser_tactic_expandifthenelse_lam_0_closed_7();
        let v4743_x_3 = c_l_private_init_tacticsextra_0_lean_parser_tactic_expandifthenelse_lam_0_closed_1();
        let v4743_x_4 = c_l_private_init_tacticsextra_0_lean_parser_tactic_expandifthenelse_lam_0_closed_0();
        let v4749_x_3 = f_l_lean_name_mkstr4(v4743_x_4.clone(), v4743_x_3.clone(), v4743_x_2.clone(), v4743_x_1.clone());
        ctor(3, [v4749_x_3.clone(), v4749_x_2.clone(), v4749_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tacticexact_mod_cast_00_closed_6 "Lean.Parser.Tactic.tacticExact_mod_cast_._closed_6" = {
        let x_1 = nat(0);
        let v4747_x_1 = s("term");
        let x_2 = f_l_lean_name_mkstr1(v4747_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_tactic_tacticiterate_00_closed_3 "Lean.Parser.Tactic.tacticIterate____._closed_3" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.tacticRw_mod_cast___", module = "Init.TacticsExtra")] pub c_l_lean_parser_tactic_tacticrw_mod_cast "Lean.Parser.Tactic.tacticRw_mod_cast___" = {
        let v4834_x_1 = G_L_LEAN_PARSER_TACTIC_LOCATION.get().clone();
        let v4774_x_1 = s("optional");
        let v4834_x_2 = f_l_lean_name_mkstr1(v4774_x_1.clone());
        let v4835_x_1 = ctor(1, [v4834_x_2.clone(), v4834_x_1.clone()], 0).finish();
        let v4833_x_1 = G_L_LEAN_PARSER_TACTIC_RWRULESEQ.get().clone();
        let v4832_x_1 = G_L_LEAN_PARSER_TACTIC_OPTCONFIG.get().clone();
        let v4831_x_1 = 0u8;
        let v4831_x_2 = s("rw_mod_cast");
        let v4832_x_2 = ctor(6, [v4831_x_2.clone()], 1).u8(0, v4831_x_1).finish();
        let v4832_x_3 = c_l_lean_parser_tactic_tacticiterate_00_closed_3();
        let v4833_x_2 = ctor(2, [v4832_x_3.clone(), v4832_x_2.clone(), v4832_x_1.clone()], 0).finish();
        let v4833_x_3 = c_l_lean_parser_tactic_tacticiterate_00_closed_3();
        let v4835_x_2 = ctor(2, [v4833_x_3.clone(), v4833_x_2.clone(), v4833_x_1.clone()], 0).finish();
        let v4835_x_3 = c_l_lean_parser_tactic_tacticiterate_00_closed_3();
        let v4836_x_1 = ctor(2, [v4835_x_3.clone(), v4835_x_2.clone(), v4835_x_1.clone()], 0).finish();
        let v4836_x_2 = nat(1022);
        let v4829_x_1 = s("tacticRw_mod_cast___");
        let v4829_x_2 = c_l_private_init_tacticsextra_0_lean_parser_tactic_expandifthenelse_lam_0_closed_7();
        let v4829_x_3 = c_l_private_init_tacticsextra_0_lean_parser_tactic_expandifthenelse_lam_0_closed_1();
        let v4829_x_4 = c_l_private_init_tacticsextra_0_lean_parser_tactic_expandifthenelse_lam_0_closed_0();
        let v4836_x_3 = f_l_lean_name_mkstr4(v4829_x_4.clone(), v4829_x_3.clone(), v4829_x_2.clone(), v4829_x_1.clone());
        ctor(3, [v4836_x_3.clone(), v4836_x_2.clone(), v4836_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_tacticsextra_0_lean_parser_tactic_expandifthenelse_lam_0_closed_0 "_private.Init.TacticsExtra.0.Lean.Parser.Tactic.expandIfThenElse._lam_0._closed_0" = {
        s("Lean")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_tacticsextra_0_lean_parser_tactic_expandifthenelse_lam_0_closed_1 "_private.Init.TacticsExtra.0.Lean.Parser.Tactic.expandIfThenElse._lam_0._closed_1" = {
        s("Parser")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_tacticsextra_0_lean_parser_tactic_expandifthenelse_lam_0_closed_7 "_private.Init.TacticsExtra.0.Lean.Parser.Tactic.expandIfThenElse._lam_0._closed_7" = {
        s("Tactic")
    } }
}
