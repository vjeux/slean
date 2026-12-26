//! `Lean.Elab.Tactic.Conv.Lets` (`Lean/Elab/Tactic/Conv/Lets.lean`): `lift_lets` and
//! `let_to_have` in `conv` mode.
//!
//! Not ported yet (the compiled original runs): `extract_lets`, which lints unused names.

use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, with_main_context};
use crate::tactic::elab::tactic::conv::basic::{change_lhs, get_lhs};
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::meta::tactic::util::throw_tactic_ex;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::LeanStatic;
use lean_types::init::meta_types::{
    ExtractLetsConfig, ExtractLetsConfigApi, LiftLetsConfig, LiftLetsConfigApi,
};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static KIND_LIFT_LETS: LeanStatic<Name> = LeanStatic::new();
static KIND_EXTRACT_LETS: LeanStatic<Name> = LeanStatic::new();
static NAME_EXTRACT_LETS: LeanStatic<Name> = LeanStatic::new();
static KIND_LET_TO_HAVE: LeanStatic<Name> = LeanStatic::new();
static NAME_LIFT_LETS: LeanStatic<Name> = LeanStatic::new();
static NAME_LET_TO_HAVE: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_LIFT_LETS.set(dotted(&["Lean", "Parser", "Tactic", "Conv", "liftLets"]));
    KIND_EXTRACT_LETS.set(dotted(&["Lean", "Parser", "Tactic", "Conv", "extractLets"]));
    NAME_EXTRACT_LETS.set(names::simple("extract_lets"));
    KIND_LET_TO_HAVE.set(dotted(&["Lean", "Parser", "Tactic", "Conv", "letToHave"]));
    NAME_LIFT_LETS.set(names::simple("lift_lets"));
    NAME_LET_TO_HAVE.set(names::simple("let_to_have"));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `{ : LiftLetsConfig }`: `ExtractLetsConfig`'s defaults with `lift` and
/// `preserveBinderNames` set.
pub fn default_lift_lets_config() -> LiftLetsConfig {
    LiftLetsConfig::mk(ExtractLetsConfig::mk(
        false, true, false, true, true, false, true, true, false, true, true,
    ))
}

fn made_no_progress(t: &mut TacticM<'_>, tactic: &Name) -> TacticResult<()> {
    let g = get_main_goal(t)?;
    let msg = calls::string_to_message_data("made no progress");
    throw_tactic_ex(meta(t), tactic, &g, Some(&msg))
}

/// `Conv.evalExtractLets`: `extract_lets cfg ids*` on the left-hand side: its lets become local
/// definitions of a new conv goal, whose right-hand side is reassembled into the old one.
pub fn eval_extract_lets(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_types::List;
    use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId};
    // `(conv| extract_lets $cfg:optConfig $ids*)`
    let (true, Some(cfg)) = (
        syntax::is_of_kind(stx, KIND_EXTRACT_LETS.get()),
        syntax::match_opt_config(&syntax::arg(stx, 1)),
    ) else {
        return throw_unsupported_syntax();
    };
    let config = crate::tactic::elab::tactic::config_elabs::elab_extract_lets_config(
        t,
        cfg,
        crate::tactic::elab::tactic::lets::default_extract_lets_config(),
        true,
    )?;
    let ids: Vec<Syntax> = syntax::args(&syntax::arg(stx, 2)).iter().cloned().collect();
    let given: List<Name> = List::from_vec(
        ids.iter()
            .map(crate::tactic::elab::tactic::basic::get_name_of_ident_prime)
            .collect(),
    );
    let (lhs, rhs) = crate::tactic::elab::tactic::conv::basic::get_lhs_rhs(t)?;
    let fvars = crate::tactic::elab::tactic::basic::lift_meta_tactic_aux(t, |m, mvar_id| {
        crate::tactic::meta::tactic::util::check_not_assigned(
            m,
            &mvar_id,
            NAME_EXTRACT_LETS.get(),
        )?;
        let cfg = crate::tactic::meta::tactic::lets::Config::of(&config);
        crate::tactic::meta::tactic::lets::extract_lets_imp_with(
            m,
            std::slice::from_ref(&lhs),
            given,
            cfg,
            |m, fvar_ids: Vec<FVarId>, es: Vec<Expr>, _| {
                let lhs2 = es[0].clone();
                if fvar_ids.is_empty() && calls::expr_eqv(&lhs, &lhs2) {
                    let msg = calls::string_to_message_data("made no progress");
                    return throw_tactic_ex(m, NAME_EXTRACT_LETS.get(), &mvar_id, Some(&msg));
                }
                let tag = crate::tactic::meta::tactic::util::get_tag(m, &mvar_id)?;
                let (rhs2, g) =
                    crate::tactic::elab::tactic::conv::basic::mk_conv_goal_for(m, &lhs2, tag)?;
                let fvars: Vec<Expr> = fvar_ids.iter().map(|f| Expr::fvar(f.clone())).collect();
                let assign = |m: &mut MetaM<'_>,
                              mvar: &lean_types::lean::expr::MVarId,
                              e: Expr|
                 -> crate::meta::imports::MetaResult<()> {
                    let e = calls::mk_let_fvars(m, &fvars, e, false, true, BinderInfo::Implicit)?;
                    crate::meta::basic::MetaOps::with_mvar_context(m, mvar, |m| {
                        let ok = crate::meta::basic::MetaOps::is_def_eq(
                            m,
                            Expr::mvar(mvar.clone()),
                            e.clone(),
                        )?;
                        if !ok {
                            let msg = calls::string_to_message_data(
                                "(internal error) non-defeq in assignment",
                            );
                            return throw_tactic_ex(
                                m,
                                NAME_EXTRACT_LETS.get(),
                                &mvar_id,
                                Some(&msg),
                            );
                        }
                        calls::assign(m, mvar, e);
                        Ok(())
                    })
                };
                let ExprView::Mvar { mvar_id: rhs2_id } = rhs2.view() else {
                    unreachable!("mkConvGoalFor returns a metavariable for the right-hand side")
                };
                let rhs2_id = rhs2_id.clone();
                assign(m, &rhs2_id, rhs.clone())?;
                assign(m, &mvar_id, g.clone())?;
                let ExprView::Mvar { mvar_id: g_id } = g.view() else {
                    unreachable!("mkConvGoalFor returns a metavariable goal")
                };
                Ok((fvar_ids, List::cons(g_id.clone(), List::nil())))
            },
        )
    })?;
    crate::tactic::elab::tactic::lets::extract_lets_add_var_info(t, &ids, &fvars)
}

/// `evalLiftLets`: `lift_lets cfg` on the left-hand side.
pub fn eval_lift_lets(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `(conv| lift_lets $cfg:optConfig)`
    let (true, Some(cfg)) = (
        syntax::is_of_kind(stx, KIND_LIFT_LETS.get()),
        syntax::match_opt_config(&syntax::arg(stx, 1)),
    ) else {
        return throw_unsupported_syntax();
    };
    let config = crate::tactic::elab::tactic::config_elabs::elab_lift_lets_config(
        t,
        cfg,
        default_lift_lets_config(),
        true,
    )?;
    with_main_context(t, |t| {
        let lhs = get_lhs(t)?;
        let lhs2 = crate::tactic::meta::tactic::lets::lift_lets(meta(t), lhs.clone(), config)?;
        if calls::expr_eqv(&lhs, &lhs2) {
            return made_no_progress(t, NAME_LIFT_LETS.get());
        }
        change_lhs(t, lhs2)
    })
}

/// `evalLetToHave`: `let_to_have` on the left-hand side.
pub fn eval_let_to_have(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_LET_TO_HAVE.get(), 1) {
        return throw_unsupported_syntax();
    }
    with_main_context(t, |t| {
        let lhs = get_lhs(t)?;
        let lhs2 = crate::meta::let_to_have::let_to_have(meta(t), lhs.clone())?;
        if calls::expr_eqv(&lhs, &lhs2) {
            return made_no_progress(t, NAME_LET_TO_HAVE.get());
        }
        change_lhs(t, lhs2)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.extractLets",
        decl = "Lean.Elab.Tactic.Conv.evalExtractLets",
        lean_src = "Lean/Elab/Tactic/Conv/Lets.lean:26"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalExtractLets", boxed)]
    pub fn eval_extract_lets(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_extract_lets(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.liftLets",
        decl = "Lean.Elab.Tactic.Conv.evalLiftLets",
        lean_src = "Lean/Elab/Tactic/Conv/Lets.lean:55"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalLiftLets", boxed)]
    pub fn eval_lift_lets(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_lift_lets(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.letToHave",
        decl = "Lean.Elab.Tactic.Conv.evalLetToHave",
        lean_src = "Lean/Elab/Tactic/Conv/Lets.lean:70"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalLetToHave", boxed)]
    pub fn eval_let_to_have(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_let_to_have(t, &stx)
    }
}
