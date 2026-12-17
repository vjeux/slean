//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        pap fn p_l_lean_elab_configeval_instevaltermapplynewgoals_evalterm_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_ConfigEval_instEvalTermApplyNewGoals_evalTerm___boxed" / 8;
        pap fn p_l_lean_elab_configeval_instevaltermetastructmode_evalterm_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_ConfigEval_instEvalTermEtaStructMode_evalTerm___boxed" / 8;
        pap fn p_l_lean_elab_configeval_instevaltermoccurrences_evalterm_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_ConfigEval_instEvalTermOccurrences_evalTerm___boxed" / 8;
        pap fn p_l_lean_elab_configeval_instevaltermtransparencymode_evalterm_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_ConfigEval_instEvalTermTransparencyMode_evalTerm___boxed" / 8;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.ConfigEval.instEvalTermApplyNewGoals", module = "Lean.Elab.ConfigEval.MetaInstances")] pub c_l_lean_elab_configeval_instevaltermapplynewgoals "Lean.Elab.ConfigEval.instEvalTermApplyNewGoals" = {
        let v296_x_1 = boxed(0);
        let v299_x_1 = s("ApplyNewGoals");
        let v299_x_2 = c_l_lean_elab_configeval_instevaltermapplynewgoals_evalterm_closed_1();
        let v299_x_3 = c_l_lean_elab_configeval_instevaltermapplynewgoals_evalterm_closed_0();
        let v296_x_2 = f_l_lean_name_mkstr3(v299_x_3.clone(), v299_x_2.clone(), v299_x_1.clone());
        let v297_x_1 = f_l_lean_expr_const_override(v296_x_2.clone(), v296_x_1.clone());
        let v297_x_2 = obj(p_l_lean_elab_configeval_instevaltermapplynewgoals_evalterm_boxed_0());
        ctor(0, [v297_x_2.clone(), v297_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_configeval_instevaltermapplynewgoals_evalterm_closed_0 "Lean.Elab.ConfigEval.instEvalTermApplyNewGoals.evalTerm._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_configeval_instevaltermapplynewgoals_evalterm_closed_1 "Lean.Elab.ConfigEval.instEvalTermApplyNewGoals.evalTerm._closed_1" = { s("Meta") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.ConfigEval.instEvalTermEtaStructMode", module = "Lean.Elab.ConfigEval.MetaInstances")] pub c_l_lean_elab_configeval_instevaltermetastructmode "Lean.Elab.ConfigEval.instEvalTermEtaStructMode" = {
        let v301_x_1 = boxed(0);
        let v304_x_1 = s("EtaStructMode");
        let v304_x_2 = c_l_lean_elab_configeval_instevaltermapplynewgoals_evalterm_closed_1();
        let v304_x_3 = c_l_lean_elab_configeval_instevaltermapplynewgoals_evalterm_closed_0();
        let v301_x_2 = f_l_lean_name_mkstr3(v304_x_3.clone(), v304_x_2.clone(), v304_x_1.clone());
        let v302_x_1 = f_l_lean_expr_const_override(v301_x_2.clone(), v301_x_1.clone());
        let v302_x_2 = obj(p_l_lean_elab_configeval_instevaltermetastructmode_evalterm_boxed_0());
        ctor(0, [v302_x_2.clone(), v302_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.ConfigEval.instEvalTermOccurrences", module = "Lean.Elab.ConfigEval.MetaInstances")] pub c_l_lean_elab_configeval_instevaltermoccurrences "Lean.Elab.ConfigEval.instEvalTermOccurrences" = {
        let v306_x_1 = boxed(0);
        let v309_x_1 = s("Occurrences");
        let v309_x_2 = c_l_lean_elab_configeval_instevaltermapplynewgoals_evalterm_closed_1();
        let v309_x_3 = c_l_lean_elab_configeval_instevaltermapplynewgoals_evalterm_closed_0();
        let v306_x_2 = f_l_lean_name_mkstr3(v309_x_3.clone(), v309_x_2.clone(), v309_x_1.clone());
        let v307_x_1 = f_l_lean_expr_const_override(v306_x_2.clone(), v306_x_1.clone());
        let v307_x_2 = obj(p_l_lean_elab_configeval_instevaltermoccurrences_evalterm_boxed_0());
        ctor(0, [v307_x_2.clone(), v307_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.ConfigEval.instEvalTermTransparencyMode", module = "Lean.Elab.ConfigEval.MetaInstances")] pub c_l_lean_elab_configeval_instevaltermtransparencymode "Lean.Elab.ConfigEval.instEvalTermTransparencyMode" = {
        let v311_x_1 = boxed(0);
        let v314_x_1 = s("TransparencyMode");
        let v314_x_2 = c_l_lean_elab_configeval_instevaltermapplynewgoals_evalterm_closed_1();
        let v314_x_3 = c_l_lean_elab_configeval_instevaltermapplynewgoals_evalterm_closed_0();
        let v311_x_2 = f_l_lean_name_mkstr3(v314_x_3.clone(), v314_x_2.clone(), v314_x_1.clone());
        let v312_x_1 = f_l_lean_expr_const_override(v311_x_2.clone(), v311_x_1.clone());
        let v312_x_2 = obj(p_l_lean_elab_configeval_instevaltermtransparencymode_evalterm_boxed_0());
        ctor(0, [v312_x_2.clone(), v312_x_1.clone()], 0).finish()
    } }
}
