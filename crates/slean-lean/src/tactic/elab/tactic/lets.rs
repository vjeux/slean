//! `Lean.Elab.Tactic.Lets` (`Lean/Elab/Tactic/Lets.lean`): the `lift_lets` and `let_to_have` tactics.
//! `extract_lets` adds each given name's local variable info and lints the unused ones.

use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::lift_meta_tactic1;
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::elab::tactic::location::{expand_opt_location, with_location};
use crate::tactic::meta::tactic::lets::{mvar_let_to_have, mvar_let_to_have_local_decl};
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::LeanStatic;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static KIND_LET_TO_HAVE: LeanStatic<Name> = LeanStatic::new();
static KIND_LIFT_LETS: LeanStatic<Name> = LeanStatic::new();
static KIND_EXTRACT_LETS: LeanStatic<Name> = LeanStatic::new();

lean_obj::global! {
    /// `linter.tactic.unusedName`.
    pub static LINTER_TACTIC_UNUSED_NAME: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Tactic_linter_tactic_unusedName";
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_EXTRACT_LETS.set(
        ["Lean", "Parser", "Tactic", "extractLets"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
    KIND_LIFT_LETS.set(
        ["Lean", "Parser", "Tactic", "liftLets"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
    KIND_LET_TO_HAVE.set(
        ["Lean", "Parser", "Tactic", "letToHave"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `evalLetToHave`: `let_to_have` or `let_to_have at loc`.
pub fn eval_let_to_have(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_LET_TO_HAVE.get(), 2) {
        return throw_unsupported_syntax();
    }
    let loc = expand_opt_location(&syntax::arg(stx, 1));
    with_location(
        t,
        &loc,
        |t, h| {
            lift_meta_tactic1(t, |m, g| {
                mvar_let_to_have_local_decl(m, g, h, true).map(Some)
            })
        },
        |t| lift_meta_tactic1(t, |m, g| mvar_let_to_have(m, g, true).map(Some)),
        |t, _| {
            throw_error(
                meta(t),
                calls::string_to_message_data("`let_to_have` tactic failed"),
            )
        },
    )
}

/// `{ : ExtractLetsConfig }`: the structure's defaults.
pub fn default_extract_lets_config() -> lean_types::init::meta_types::ExtractLetsConfig {
    use lean_types::init::meta_types::ExtractLetsConfigApi as _;
    lean_types::init::meta_types::ExtractLetsConfig::mk(
        false, true, false, true, true, false, true, true, false, false, false,
    )
}

/// `extractLetsAddVarInfo ids fvars`: each name's info as its local variable; a name with no
/// variable is linted unused (`linter.tactic.unusedName`).
pub fn extract_lets_add_var_info(
    t: &mut TacticM<'_>,
    ids: &[Syntax],
    fvars: &[lean_types::lean::expr::FVarId],
) -> TacticResult<()> {
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        for (i, id) in ids.iter().enumerate() {
            match fvars.get(i) {
                Some(f) => calls::add_local_var_info(
                    t.inner_mut(),
                    id.clone(),
                    lean_types::lean::expr::Expr::fvar(f.clone()),
                )?,
                None => crate::tactic::elab::tactic::basic::log_lint_if(
                    t,
                    LINTER_TACTIC_UNUSED_NAME.get(),
                    id,
                    crate::m!("unused name"),
                )?,
            }
        }
        Ok(())
    })
}

/// `evalExtractLets`: `extract_lets cfg ids* (at loc)?`.
pub fn eval_extract_lets(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_types::lean::expr::FVarId;
    use lean_types::{List, Prod};
    if !syntax::is_node_of(stx, KIND_EXTRACT_LETS.get(), 4) {
        return throw_unsupported_syntax();
    }
    let config = crate::tactic::elab::tactic::config_elabs::elab_extract_lets_config(
        t,
        syntax::arg(stx, 1),
        default_extract_lets_config(),
        true,
    )?;
    let ids: Vec<Syntax> = syntax::args(&syntax::arg(stx, 2)).iter().cloned().collect();
    let given: List<Name> = List::from_vec(
        ids.iter()
            .map(crate::tactic::elab::tactic::basic::get_name_of_ident_prime)
            .collect(),
    );
    let loc = expand_opt_location(&syntax::arg(stx, 3));
    let fvars_of =
        |r: Prod<Prod<lean_obj::LArray<FVarId>, List<Name>>, lean_types::lean::expr::MVarId>| {
            let fvars: Vec<FVarId> = r.fst().fst().iter().cloned().collect();
            (fvars, List::cons(r.snd().clone(), List::nil()))
        };
    let (c1, c2, g1, g2, i1, i2) = (
        config.clone(),
        config,
        given.clone(),
        given,
        ids.clone(),
        ids,
    );
    with_location(
        t,
        &loc,
        move |t, h| {
            let (c, g) = (c1.clone(), g1.clone());
            let fvars =
                crate::tactic::elab::tactic::basic::lift_meta_tactic_aux(t, |m, mvar_id| {
                    crate::tactic::meta::tactic::lets::mvar_extract_lets_local_decl(
                        m, mvar_id, h, g, c,
                    )
                    .map(fvars_of)
                })?;
            extract_lets_add_var_info(t, &i1, &fvars)
        },
        move |t| {
            let (c, g) = (c2.clone(), g2.clone());
            let fvars =
                crate::tactic::elab::tactic::basic::lift_meta_tactic_aux(t, |m, mvar_id| {
                    crate::tactic::meta::tactic::lets::mvar_extract_lets(m, mvar_id, g, c)
                        .map(fvars_of)
                })?;
            extract_lets_add_var_info(t, &i2, &fvars)
        },
        |t, _| {
            throw_error(
                meta(t),
                calls::string_to_message_data("`extract_lets` tactic failed"),
            )
        },
    )
}

/// `evalLiftLets`: `lift_lets cfg` or `lift_lets cfg at loc`.
pub fn eval_lift_lets(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_LIFT_LETS.get(), 3) {
        return throw_unsupported_syntax();
    }
    let config = crate::tactic::elab::tactic::config_elabs::elab_lift_lets_config(
        t,
        syntax::arg(stx, 1),
        crate::tactic::elab::tactic::conv::lets::default_lift_lets_config(),
        true,
    )?;
    let loc = expand_opt_location(&syntax::arg(stx, 2));
    let (c1, c2) = (config.clone(), config);
    with_location(
        t,
        &loc,
        move |t, h| {
            let c = c1.clone();
            lift_meta_tactic1(t, |m, g| {
                crate::tactic::meta::tactic::lets::mvar_lift_lets_local_decl(m, g, h, c).map(Some)
            })
        },
        move |t| {
            let c = c2.clone();
            lift_meta_tactic1(t, |m, g| {
                crate::tactic::meta::tactic::lets::mvar_lift_lets(m, g, c).map(Some)
            })
        },
        |t, _| {
            throw_error(
                meta(t),
                calls::string_to_message_data("`lift_lets` tactic failed"),
            )
        },
    )
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.extractLets",
        decl = "Lean.Elab.Tactic.evalExtractLets",
        lean_src = "Lean/Elab/Tactic/Lets.lean:44"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalExtractLets", boxed)]
    pub fn eval_extract_lets(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_extract_lets(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.extractLetsAddVarInfo", boxed)]
    pub fn extract_lets_add_var_info(
        t: &mut TacticM<'_>,
        ids: lean_obj::LArray<Syntax>,
        fvars: lean_obj::LArray<lean_types::lean::expr::FVarId>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let ids: Vec<Syntax> = ids.iter().cloned().collect();
        let fvars: Vec<lean_types::lean::expr::FVarId> = fvars.iter().cloned().collect();
        super::extract_lets_add_var_info(t, &ids, &fvars)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.letToHave",
        decl = "Lean.Elab.Tactic.evalLetToHave",
        lean_src = "Lean/Elab/Tactic/Lets.lean:81"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalLetToHave", boxed)]
    pub fn eval_let_to_have(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_let_to_have(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.liftLets",
        decl = "Lean.Elab.Tactic.evalLiftLets",
        lean_src = "Lean/Elab/Tactic/Lets.lean:68"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalLiftLets", boxed)]
    pub fn eval_lift_lets(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_lift_lets(t, &stx)
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        pap fn p_l_private_lean_elab_tactic_lets_0_lean_elab_tactic_instevalexprextractletsconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprExtractLetsConfig_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_elab_tactic_lets_0_lean_elab_tactic_instevalexprliftletsconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Lets_0__Lean_Elab_Tactic_instEvalExprLiftLetsConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_lets_0_lean_elab_tactic_initfn_closed_6_00_x40_lean_elab_tactic_lets_363591437_hygctx_hyg_4 "_private.Lean.Elab.Tactic.Lets.0.Lean.Elab.Tactic.initFn._closed_6._@.Lean.Elab.Tactic.Lets.363591437._hygCtx._hyg.4" = {
        s("Lean")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Lets.0.Lean.Elab.Tactic.instEvalExprExtractLetsConfig", module = "Lean.Elab.Tactic.Lets")] pub c_l_private_lean_elab_tactic_lets_0_lean_elab_tactic_instevalexprextractletsconfig "_private.Lean.Elab.Tactic.Lets.0.Lean.Elab.Tactic.instEvalExprExtractLetsConfig" = {
        let v2029_x_1 = boxed(0);
        let v2033_x_1 = s("ExtractLetsConfig");
        let v2033_x_2 = c_l_private_lean_elab_tactic_lets_0_lean_elab_tactic_instevalexprextractletsconfig_evalexpr_closed_1();
        let v2033_x_3 = c_l_private_lean_elab_tactic_lets_0_lean_elab_tactic_initfn_closed_6_00_x40_lean_elab_tactic_lets_363591437_hygctx_hyg_4();
        let v2029_x_2 = f_l_lean_name_mkstr3(v2033_x_3.clone(), v2033_x_2.clone(), v2033_x_1.clone());
        let v2030_x_1 = f_l_lean_expr_const_override(v2029_x_2.clone(), v2029_x_1.clone());
        let v2031_x_1 = ctor(1, [v2030_x_1.clone()], 0).finish();
        let v2031_x_2 = obj(p_l_private_lean_elab_tactic_lets_0_lean_elab_tactic_instevalexprextractletsconfig_evalexpr_boxed_0());
        ctor(0, [v2031_x_2.clone(), v2031_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_lets_0_lean_elab_tactic_instevalexprextractletsconfig_evalexpr_closed_1 "_private.Lean.Elab.Tactic.Lets.0.Lean.Elab.Tactic.instEvalExprExtractLetsConfig.evalExpr._closed_1" = {
        s("Meta")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Lets.0.Lean.Elab.Tactic.instEvalExprLiftLetsConfig", module = "Lean.Elab.Tactic.Lets")] pub c_l_private_lean_elab_tactic_lets_0_lean_elab_tactic_instevalexprliftletsconfig "_private.Lean.Elab.Tactic.Lets.0.Lean.Elab.Tactic.instEvalExprLiftLetsConfig" = {
        let v2035_x_1 = boxed(0);
        let v2039_x_1 = s("LiftLetsConfig");
        let v2039_x_2 = c_l_private_lean_elab_tactic_lets_0_lean_elab_tactic_instevalexprextractletsconfig_evalexpr_closed_1();
        let v2039_x_3 = c_l_private_lean_elab_tactic_lets_0_lean_elab_tactic_initfn_closed_6_00_x40_lean_elab_tactic_lets_363591437_hygctx_hyg_4();
        let v2035_x_2 = f_l_lean_name_mkstr3(v2039_x_3.clone(), v2039_x_2.clone(), v2039_x_1.clone());
        let v2036_x_1 = f_l_lean_expr_const_override(v2035_x_2.clone(), v2035_x_1.clone());
        let v2037_x_1 = ctor(1, [v2036_x_1.clone()], 0).finish();
        let v2037_x_2 = obj(p_l_private_lean_elab_tactic_lets_0_lean_elab_tactic_instevalexprliftletsconfig_evalexpr_boxed_0());
        ctor(0, [v2037_x_2.clone(), v2037_x_1.clone()], 0).finish()
    } }
}
