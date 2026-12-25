//! `Lean.Elab.Tactic.LibrarySearch` (`Lean/Elab/Tactic/LibrarySearch.lean`): `exact?` and
//! `apply?`.
//! The `exact?%` term elaborator searches for its expected type and suggests the term.
//!
//! Not ported (the compiled original runs): the `declare_config_elab` elaborator.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::get_main_goal;
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::tactics::{LibrarySearchConfig, LibrarySearchConfigApi};
use lean_types::lean::elab::term::term_elab_m::TacticSavedState;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId, MVarId};
use lean_types::lean::metavar_context::MetavarContext;
use lean_types::monad::{MetaFamily, MetaM, TacticM};
use lean_types::prelude::*;

static KIND_EXACT_Q: LeanStatic<Name> = LeanStatic::new();
static KIND_APPLY_Q: LeanStatic<Name> = LeanStatic::new();
static NAME_APPLY_Q: LeanStatic<Name> = LeanStatic::new();
static K_EXACT_Q_TERM: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_EXACT_Q.set(dotted(&["Lean", "Parser", "Tactic", "exact?"]));
    KIND_APPLY_Q.set(dotted(&["Lean", "Parser", "Tactic", "apply?"]));
    NAME_APPLY_Q.set(names::simple("apply?"));
    K_EXACT_Q_TERM.set(dotted(&["Lean", "Parser", "Syntax", "exact?"]));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `(e.instantiateMVars).headBeta` for the goal's value.
fn mvar_value(m: &mut MetaM<'_>, mvar: &MVarId) -> Expr {
    crate::data::vocab::expr2::head_beta(m.instantiate_mvars(Expr::mvar(mvar.clone())))
}

fn with_mctx<T>(
    m: &mut MetaM<'_>,
    mctx: &MetavarContext,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    let saved = m.mctx();
    m.set_mctx(mctx.clone());
    let r = x(m);
    m.set_mctx(saved);
    r
}

/// `logError msg` for a message without expressions (so `CoreM`'s message context renders it as
/// the tactic's would).
fn log_error_text(t: &mut TacticM<'_>, msg: &str) -> TacticResult<()> {
    let core_m = meta(t).inner_mut();
    let r = crate::core::rt::core_m::CoreOps::ref_(core_m);
    crate::core::rt::log::log_error_at(core_m, &r, calls::string_to_message_data(msg))
}

fn add_exact_suggestion(
    t: &mut TacticM<'_>,
    r#ref: &Syntax,
    e: Expr,
    initial_state: &TacticSavedState,
    add_subgoals_msg: bool,
    tactic_error_as_info: bool,
) -> TacticResult<()> {
    crate::tactic_meta::meta::tactic::try_this::exports::add_exact_suggestion(
        t,
        r#ref.clone(),
        e,
        lean_types::Option::none(),
        add_subgoals_msg,
        lean_types::Option::none(),
        lean_types::Option::some(initial_state.clone()),
        tactic_error_as_info,
    )
    .map(drop)
}

/// `exact? ref config required requireClose`.
pub fn exact_q(
    t: &mut TacticM<'_>,
    r#ref: &Syntax,
    config: &LibrarySearchConfig,
    required: Option<Vec<Syntax>>,
    require_close: bool,
) -> TacticResult<()> {
    let mvar = get_main_goal(t)?;
    let initial_state = t.save_state()?;
    let g0 = get_main_goal(t)?;
    let (_, goal) = crate::tactic::meta::tactic::intro::intros(meta(t), &g0)?;
    let goal2 = goal.clone();
    let config = config.clone();
    let r#ref = r#ref.clone();
    t.with_mvar_context_tactic(&goal2, move |t| {
        let mut req_fvars: Vec<FVarId> = Vec::new();
        for s in required.clone().unwrap_or_default() {
            req_fvars.push(crate::tactic::elab::tactic::elab_term::get_fvar_id(t, &s)?);
        }
        let required: Vec<Expr> = req_fvars.into_iter().map(Expr::fvar).collect();
        let (grind, try_q) = (config.grind(), config.try_q());
        let required = List::from_vec(required);
        let tactic = Closure::monadic_over::<MetaFamily, _>(
            required.clone(),
            1,
            move |m, required, mut args| {
                let goals = List::<MVarId>::from_obj(args.pop().expect("one argument"));
                crate::tactic::meta::tactic::library_search::solve_by_elim(
                    m,
                    required,
                    false,
                    goals,
                    Nat::from_u64(6),
                    grind,
                    try_q,
                )
                .map(|l| l.into_obj())
                .map_err(|e: Exception| e.into_obj())
            },
        );
        let allow_failure =
            Closure::monadic_over::<MetaFamily, _>(required, 1, |m, required, mut args| {
                let g = MVarId::from_obj(args.pop().expect("one argument"));
                let r: MetaResult<Expr> =
                    m.with_mvar_context(&g, |m| Ok(m.instantiate_mvars(Expr::mvar(g.clone()))));
                r.map(|gv| {
                    let all = required
                        .iter()
                        .all(|e| crate::data::util::find_expr::occurs(e.clone(), &gv));
                    Obj::boxed(all as usize)
                })
                .map_err(|e| e.into_obj())
            });
        let res = crate::tactic::meta::tactic::library_search::library_search(
            meta(t),
            &goal,
            &tactic.into_obj(),
            &allow_failure.into_obj(),
            &Nat::from_u64(10),
            config.star(),
            config.all(),
        )?;
        let Some(suggestions) = res else {
            let e = mvar_value(meta(t), &mvar);
            return add_exact_suggestion(t, &r#ref, e, &initial_state, false, false);
        };
        let (complete, incomplete): (Vec<_>, Vec<_>) = suggestions
            .iter()
            .cloned()
            .partition(|(gs, _)| gs.iter().next().is_none());
        if require_close && !config.all() {
            let hint = if suggestions.is_empty() {
                ""
            } else {
                " Try `apply?` to see partial suggestions."
            };
            let msg = m!(
                "`exact?` could not close the goal.",
                calls::string_to_message_data(hint)
            );
            return throw_error(meta(t), msg);
        }
        if require_close && config.all() && complete.is_empty() {
            let hint = if incomplete.is_empty() {
                ""
            } else {
                " Try `apply?` to see partial suggestions."
            };
            let msg = m!(
                "`exact?` could not close the goal.",
                calls::string_to_message_data(hint)
            );
            return throw_error(meta(t), msg);
        }
        crate::data::util::heartbeats::report_out_of_heartbeats(
            meta(t).inner_mut(),
            NAME_APPLY_Q.get().clone(),
            &r#ref,
            &Nat::from_u64(10),
        )?;
        let mut complete_exprs = Vec::new();
        for (_, mctx) in &complete {
            complete_exprs.push(with_mctx(meta(t), mctx, |m| Ok(mvar_value(m, &mvar)))?);
        }
        if !complete_exprs.is_empty() {
            crate::tactic_meta::meta::tactic::try_this::exports::add_exact_suggestions(
                t,
                r#ref.clone(),
                LArray::from_vec(complete_exprs),
                lean_types::Option::none(),
                false,
                lean_types::Option::none(),
                lean_types::Option::some(initial_state.clone()),
                false,
            )?;
        }
        if !require_close {
            for (_, mctx) in &incomplete {
                let saved = meta(t).mctx();
                meta(t).set_mctx(mctx.clone());
                let e = mvar_value(meta(t), &mvar);
                let r = add_exact_suggestion(t, &r#ref, e, &initial_state, true, true);
                meta(t).set_mctx(saved);
                r?;
            }
            if suggestions.is_empty() {
                log_error_text(t, "apply? didn't find any relevant lemmas")?;
            }
        }
        crate::tactic::elab::tactic::basic::admit_goal(meta(t), &goal, false)
    })
}

/// The identifiers or terms of `using …` (`stx[2]`: optional, a separated list).
fn required_of(stx: &Syntax) -> Option<Vec<Syntax>> {
    // `(" using " term,+)?`: the optional node holds the atom and the list directly.
    let opt = syntax::arg(stx, 2);
    if syntax::args(&opt).is_empty() {
        return None;
    }
    Some(
        syntax::args(&syntax::arg(&opt, 1))
            .iter()
            .step_by(2)
            .cloned()
            .collect(),
    )
}

/// `{} : LibrarySearchConfig`.
fn default_config() -> LibrarySearchConfig {
    LibrarySearchConfig::mk(false, false, true, false)
}

fn eval(t: &mut TacticM<'_>, stx: &Syntax, kind: &Name, require_close: bool) -> TacticResult<()> {
    if !syntax::is_node_of(stx, kind, 3) {
        return throw_unsupported_syntax();
    }
    let config = crate::tactic::elab::tactic::config_elabs::elab_library_search_config(
        t,
        syntax::arg(stx, 1),
        default_config(),
        true,
    )?;
    let r = crate::core::rt::core_m::CoreOps::ref_(meta(t).inner());
    exact_q(t, &r, &config, required_of(stx), require_close)
}

/// `evalExact`: `exact? (config)? (using …)?`.
pub fn eval_exact(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    eval(t, stx, KIND_EXACT_Q.get(), true)
}

/// `evalApply`: `apply? (config)? (using …)?`.
pub fn eval_apply(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    eval(t, stx, KIND_APPLY_Q.get(), false)
}

/// `elabExact?Term`: `exact?%`: a fresh goal for the expected type (after `intros`) solved by
/// `librarySearch` with its defaults, the solution suggested; a labeled sorry when it fails.
pub fn elab_exact_q_term(
    t: &mut lean_types::monad::TermM<'_>,
    stx: &Syntax,
    expected: lean_types::Option<Expr>,
) -> MetaResult<Expr> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::Value as _;
    use lean_types::lean::metavar_context::MetavarKind;
    if !syntax::is_of_kind(stx, K_EXACT_Q_TERM.get()) {
        return throw_unsupported_syntax();
    }
    // `withExpectedType expectedType? fun expectedType => …`
    crate::elab::term::term_elab_m::try_postpone_if_none_or_mvar(t, expected.clone())?;
    let Some(expected_type) = expected.get().cloned() else {
        let msg = calls::string_to_message_data("expected type must be known");
        return throw_error(t.inner_mut(), msg);
    };
    let m: &mut MetaM<'_> = t.inner_mut();
    let goal = calls::mk_fresh_expr_mvar(
        m,
        expected_type.clone(),
        MetavarKind::Natural,
        names::anonymous(),
    )?;
    let lean_types::lean::expr::ExprView::Mvar { mvar_id: goal_id } = goal.view() else {
        unreachable!("mkFreshExprMVar returns a metavariable")
    };
    let goal_id = goal_id.clone();
    let (_, introd) = crate::tactic::meta::tactic::intro::intros(m, &goal_id)?;
    let introd2 = introd.clone();
    let stx = stx.clone();
    m.with_mvar_context(&introd2, move |m| {
        // `librarySearch introdGoal`'s defaults: `solveByElim [] (maxDepth := 6) (exfalso := false)`
        // and every failure allowed.
        let tactic = Closure::monadic_over::<MetaFamily, _>((), 1, |m, (), mut args| {
            let goals = List::<MVarId>::from_obj(args.pop().expect("one argument"));
            crate::tactic::meta::tactic::library_search::solve_by_elim(
                m,
                List::nil(),
                false,
                goals,
                Nat::from_u64(6),
                false,
                false,
            )
            .map(|l| l.into_obj())
            .map_err(|e: Exception| e.into_obj())
        });
        let allow_failure =
            Closure::monadic_over::<MetaFamily, _>((), 1, |_, (), _| Ok(Obj::boxed(1)));
        let res = crate::tactic::meta::tactic::library_search::library_search(
            m,
            &introd,
            &tactic.into_obj(),
            &allow_failure.into_obj(),
            &Nat::from_u64(10),
            true,
            false,
        )?;
        match res {
            Some(suggestions) => {
                let msg = if suggestions.is_empty() {
                    "`exact?%` didn't find any relevant lemmas"
                } else {
                    "`exact?%` could not close the goal. Try `by apply?` to see partial suggestions."
                };
                crate::core::rt::log::log_error(m, calls::string_to_message_data(msg))?;
                calls::mk_labeled_sorry(m, expected_type, true, true)
            }
            None => {
                let shown = calls::head_beta(m.instantiate_mvars(goal.clone()));
                crate::tactic_meta::meta::tactic::try_this::exports::add_term_suggestion(
                    m,
                    stx,
                    shown,
                    lean_types::Option::none(),
                    lean_obj::LString::new("Try this:"),
                    lean_types::Option::none(),
                )?;
                Ok(m.instantiate_mvars(goal))
            }
        }
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_term_elab(
        "Lean.Parser.Syntax.exact?",
        decl = "Lean.Elab.LibrarySearch.elabExact?Term",
        lean_src = "Lean/Elab/Tactic/LibrarySearch.lean:64",
        range = "64:0-76:29",
        selection = "64:4-64:18"
    )]
    #[lean_obj::lean_export("Lean.Elab.LibrarySearch.elabExact?Term", boxed)]
    pub fn elab_exact_q_term(
        t: &mut lean_types::monad::TermM<'_>,
        stx: Syntax,
        expected: lean_types::Option<Expr>,
    ) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::elab_exact_q_term(t, &stx, expected)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.exact?",
        decl = "Lean.Elab.LibrarySearch.evalExact",
        lean_src = "Lean/Elab/Tactic/LibrarySearch.lean:51",
        range = "51:0-54:33",
        selection = "51:4-51:13"
    )]
    #[lean_obj::lean_export("Lean.Elab.LibrarySearch.evalExact", boxed)]
    pub fn eval_exact(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_exact(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.apply?",
        decl = "Lean.Elab.LibrarySearch.evalApply",
        lean_src = "Lean/Elab/Tactic/LibrarySearch.lean:58",
        range = "58:0-61:34",
        selection = "58:4-58:13"
    )]
    #[lean_obj::lean_export("Lean.Elab.LibrarySearch.evalApply", boxed)]
    pub fn eval_apply(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_apply(t, &stx)
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_private_lean_elab_tactic_librarysearch_0_lean_elab_librarysearch_instevalexprlibrarysearchconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_LibrarySearch_0__Lean_Elab_LibrarySearch_instEvalExprLibrarySearchConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.LibrarySearch.0.Lean.Elab.LibrarySearch.instEvalExprLibrarySearchConfig", module = "Lean.Elab.Tactic.LibrarySearch")] pub c_l_private_lean_elab_tactic_librarysearch_0_lean_elab_librarysearch_instevalexprlibrarysearchconfig "_private.Lean.Elab.Tactic.LibrarySearch.0.Lean.Elab.LibrarySearch.instEvalExprLibrarySearchConfig" = {
        let v2041_x_1 = boxed(0);
        let v2048_x_1 = s("LibrarySearchConfig");
        let v2048_x_2 = s("Tactic");
        let v2048_x_3 = s("Parser");
        let v2048_x_4 = s("Lean");
        let v2041_x_2 = f_l_lean_name_mkstr4(v2048_x_4.clone(), v2048_x_3.clone(), v2048_x_2.clone(), v2048_x_1.clone());
        let v2042_x_1 = f_l_lean_expr_const_override(v2041_x_2.clone(), v2041_x_1.clone());
        let v2043_x_1 = ctor(1, [v2042_x_1.clone()], 0).finish();
        let v2043_x_2 = obj(p_l_private_lean_elab_tactic_librarysearch_0_lean_elab_librarysearch_instevalexprlibrarysearchconfig_evalexpr_boxed_0());
        ctor(0, [v2043_x_2.clone(), v2043_x_1.clone()], 0).finish()
    } }
}
