//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Have.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): term elaboration in the main goal's context and the silent
//! `have h : p` tactic (proved by `grind`, then introduced).
//!
//! Stays Lean's: `evalHave`, which builds `have $decl; False` with a syntax quotation.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::m;
use crate::name;
use crate::tactic::syntax::{arg, get_id, num_args};
use crate::tactic_meta::grind_elab::basic::{
    get_goals, lift_action_core, lift_grind_m, set_goals, throw_no_goals_to_be_solved,
    with_main_context,
};
use crate::tactic_meta::grind_elab::runtime::{
    Res, meta, term, throw_error, with_ref, with_term_ctx, without_tactic_incrementality,
};
use lean_obj::Nat;
use lean_obj::closure::Closure;
use lean_types::List;
use lean_types::containers::ListView;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::basic::ContextApi as TacticContextApi;
use lean_types::lean::elab::tactic::grind::basic::ContextApi;
use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::types::GoalApi;
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;

name! {
    THIS = "this",
}

/// `elabTerm stx expectedType? mayPostpone`: `stx` elaborated in the main goal's context (errors
/// become `sorry` only with recovery), its synthetic metavariables synthesized.
pub fn elab_term(
    t: &mut GrindTacticM<'_>,
    stx: &Syntax,
    expected_type: lean_types::Option<Expr>,
    may_postpone: bool,
) -> Res<Expr> {
    with_ref(t, stx, |t| {
        without_tactic_incrementality(t, true, |t| {
            with_main_context(t, |t| {
                if t.ctx().to_context().recover() {
                    elab_term_go(t, stx, expected_type, may_postpone)
                } else {
                    let tc = t.inner().ctx().clone().with_err_to_sorry(false);
                    with_term_ctx(t, &tc, |t| {
                        elab_term_go(t, stx, expected_type, may_postpone)
                    })
                }
            })
        })
    })
}

/// `elabTerm.go`.
pub fn elab_term_go(
    t: &mut GrindTacticM<'_>,
    stx: &Syntax,
    expected_type: lean_types::Option<Expr>,
    may_postpone: bool,
) -> Res<Expr> {
    let e =
        crate::elab::term::term_elab_m::elab_term(term(t), stx.clone(), expected_type, true, true)?;
    // `PostponeBehavior.ofBool`: `.yes` (0) or `.no` (1).
    let postpone = if may_postpone { 0 } else { 1 };
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
        term(t),
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(postpone),
        false,
    )?;
    Ok(crate::meta::basic::MetaOps::instantiate_mvars(meta(t), e))
}

/// `Action.intros 0`.
fn intros0() -> Closure {
    crate::tactic_meta::grind_elab::builtin_tactic::action(|g, goal, kna, kp| {
        crate::grind::action::entry_intros(g, Nat::small(0), goal, kna, kp)
    })
}

/// `evalHaveSilent`: `have h : p` proved by `grind` on a new goal, then asserted and introduced.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.haveSilent",
    decl = "_private.Lean.Elab.Tactic.Grind.Have.0.Lean.Elab.Tactic.Grind.evalHaveSilent",
    lean_src = "Lean/Elab/Tactic/Grind/Have.lean:45"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Have.0.Lean.Elab.Tactic.Grind.evalHaveSilent",
    boxed
)]
pub fn eval_have_silent(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    let stx = &stx;
    with_main_context(t, |t| {
        // `have $[$id?:ident]? : $prop:term`
        if num_args(stx) != 4 {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        }
        let id_opt = arg(stx, 1);
        let prop_stx = arg(stx, 3);
        let id = if num_args(&id_opt) == 0 {
            THIS.get().clone()
        } else {
            get_id(&arg(&id_opt, 0))
        };
        let id = if slean_init::core_data::init::prelude::name_has_macro_scopes(&id) {
            id
        } else {
            crate::grind::mark_accessible::mark_grind_name(id)
        };
        let prop = elab_term(t, &prop_stx, lean_types::Option::none(), false)?;
        let mvar = crate::meta::imports::mk_fresh_expr_mvar(
            meta(t),
            Some(prop.clone()),
            MetavarKind::Natural,
            Name::anonymous(),
        )?;
        let mvar_id = match mvar.view() {
            ExprView::Mvar { mvar_id } => mvar_id.clone(),
            _ => unreachable!("mkFreshExprMVar makes a metavariable"),
        };
        let gs = get_goals(t)?;
        let (goal, goals) = match gs.view() {
            ListView::Nil => return throw_no_goals_to_be_solved(t),
            ListView::Cons { head, tail } => (head.clone(), tail.clone()),
        };
        let goal_new = goal.clone().with_mvar_id(mvar_id);
        set_goals(t, List::cons(goal_new.clone(), List::nil()))?;
        let failed = lift_grind_m(t, move |g| crate::grind::finish::solve(g, goal_new))?;
        if let Some(goal) = failed.get().cloned() {
            let params = t.ctx().params().clone();
            let result = lift_grind_m(t, move |g| {
                crate::grind::main_run::mk_result(g, &params, lean_types::Option::some(goal))
            })?;
            let msg = crate::grind::main_result::entry_result_to_message_data(meta(t), result)?;
            return throw_error(t, m!("`finish` failed\n", msg));
        }
        let v = crate::meta::basic::MetaOps::instantiate_mvars(meta(t), mvar);
        let mvar_id = crate::tactic::meta::tactic::assert::exports::assert(
            meta(t),
            goal.mvar_id().clone(),
            id,
            prop,
            v,
        )?;
        let goal = goal.with_mvar_id(mvar_id);
        set_goals(t, List::cons(goal, goals))?;
        lift_action_core(t, &intros0()).map(drop)
    })
}

/// The export of `elabTerm` (the syntax owned).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Have.0.Lean.Elab.Tactic.Grind.elabTerm",
    boxed
)]
pub fn entry_elab_term(
    t: &mut GrindTacticM<'_>,
    stx: Syntax,
    expected_type: lean_types::Option<Expr>,
    may_postpone: bool,
) -> Res<Expr> {
    elab_term(t, &stx, expected_type, may_postpone)
}

/// The export of `elabTerm.go` (the syntax owned).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Have.0.Lean.Elab.Tactic.Grind.elabTerm.go",
    boxed
)]
pub fn entry_elab_term_go(
    t: &mut GrindTacticM<'_>,
    stx: Syntax,
    expected_type: lean_types::Option<Expr>,
    may_postpone: bool,
) -> Res<Expr> {
    elab_term_go(t, &stx, expected_type, may_postpone)
}

name! {
    K_GRIND_HAVE = "Lean.Parser.Tactic.Grind.have",
    K_LET_DECL = "Lean.Parser.Term.letDecl",
    K_TERM_HAVE = "Lean.Parser.Term.have",
    K_LET_CONFIG = "Lean.Parser.Term.letConfig",
    K_NULL = "null",
    FALSE = "False",
}

/// `evalHave`: `have decl` elaborated as the term `have decl; False`, its declaration asserted
/// into the main goal and introduced.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.have",
    decl = "_private.Lean.Elab.Tactic.Grind.Have.0.Lean.Elab.Tactic.Grind.evalHave",
    lean_src = "Lean/Elab/Tactic/Grind/Have.lean:31"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Have.0.Lean.Elab.Tactic.Grind.evalHave",
    boxed
)]
pub fn eval_have(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    with_main_context(t, move |t| {
        // `(grind| have $decl:letDecl)`
        let decl = arg(&stx, 1);
        if !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&stx, K_GRIND_HAVE.get())
            || !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&decl, K_LET_DECL.get())
        {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        }
        // `(have $decl:letDecl; False)`
        let q = crate::tactic_meta::grind_elab::quote::Quote::new(
            crate::tactic_meta::grind_elab::runtime::core_ctx(t),
        );
        let false_id = q.ident(
            "False",
            FALSE.get(),
            vec![
                crate::tactic_meta::grind_elab::quote::decl(FALSE.get()),
                crate::tactic_meta::grind_elab::quote::namespace(FALSE.get()),
            ],
        );
        let stx2 = q.node(
            K_TERM_HAVE.get(),
            vec![
                q.atom("have"),
                q.node(K_LET_CONFIG.get(), vec![q.node(K_NULL.get(), vec![])]),
                decl,
                q.atom(";"),
                false_id,
            ],
        );
        let e = elab_term(t, &stx2, lean_types::Option::none(), false)?;
        let ExprView::LetE {
            decl_name,
            r#type,
            value,
            ..
        } = e.view()
        else {
            return throw_error(
                t,
                m!(
                    "elaborated term is not a `have` declaration",
                    crate::core::rt::message::indent_expr(&e)
                ),
            );
        };
        let (n, ty, v) = (decl_name.clone(), r#type.clone(), value.clone());
        if crate::core::rt::views::ExprExt::has_mvar(&ty) {
            return throw_error(
                t,
                m!(
                    "type has metavariables",
                    crate::core::rt::message::indent_expr(&ty)
                ),
            );
        }
        if crate::core::rt::views::ExprExt::has_mvar(&v) {
            return throw_error(
                t,
                m!(
                    "value has metavariables",
                    crate::core::rt::message::indent_expr(&v)
                ),
            );
        }
        let goal = crate::tactic_meta::grind_elab::basic::get_main_goal(t)?;
        let mvar_id = crate::tactic::meta::tactic::assert::exports::assert(
            meta(t),
            goal.mvar_id().clone(),
            n,
            ty,
            v,
        )?;
        let goal = goal.with_mvar_id(mvar_id);
        crate::tactic_meta::grind_elab::basic::replace_main_goal(t, List::cons(goal, List::nil()))?;
        let intros = crate::tactic_meta::grind_elab::builtin_tactic::action(|g, goal, kna, kp| {
            crate::grind::action::entry_intros(g, Nat::small(0), goal, kna, kp)
        });
        crate::tactic_meta::grind_elab::basic::lift_action(t, &intros)
    })
}
