//! `Lean.Elab.Tactic.ElabTerm` (`Lean/Elab/Tactic/ElabTerm.lean`): elaborating terms inside
//! tactics (`runTermElab`, `elabTerm`, `elabTermEnsuringType`, `elabTermWithHoles`), closing goals
//! with them (`closeMainGoalUsing`, `refineCore`), and the tactics built on them: `exact`,
//! `refine`, `refine'`, `specialize`, `apply`, `with_reducible` and friends.
//!
//! Not ported yet (the compiled originals run): `evalConstructor` (it logs a warning, and
//! logging at `TacticM` is not ported), `elabConstructorConfig`, `evalRename`, `elabAsFVar`.

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{
    eval_tactic, get_main_goal, get_main_tag, get_main_target, pop_main_goal, push_goal,
    replace_main_goal, tag_untagged_goals, throw_abort_tactic, with_main_context,
};
use crate::tactic::meta::tactic::util::{throw_error, throw_tactic_ex};
use crate::tactic::names;
use crate::tactic::runtime::{TacticCtxOps, TacticOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::{LArray, LeanStatic, Nat};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::kv_map::{KVMap, KVMapApi};
use lean_types::lean::elab::term::term_elab_m::{
    Context as TermContext, ContextApi as TermContextApi,
};
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::message::MessageData;
use lean_types::lean::metavar_context::{MetavarDeclApi, MetavarKind};
use lean_types::monad::{MetaM, TacticM, TermM};
use lean_types::prelude::*;

static KIND_EXACT: LeanStatic<Name> = LeanStatic::new();
static KIND_RENAME: LeanStatic<Name> = LeanStatic::new();
static KIND_REFINE: LeanStatic<Name> = LeanStatic::new();
static KIND_REFINE_PRIME: LeanStatic<Name> = LeanStatic::new();
static KIND_SPECIALIZE: LeanStatic<Name> = LeanStatic::new();
static KIND_APPLY: LeanStatic<Name> = LeanStatic::new();
static NAME_EXACT: LeanStatic<Name> = LeanStatic::new();
static NAME_REFINE: LeanStatic<Name> = LeanStatic::new();
static NAME_REFINE_PRIME: LeanStatic<Name> = LeanStatic::new();
static NAME_SPECIALIZE: LeanStatic<Name> = LeanStatic::new();
static OPT_TRACE_ELAB_REUSE: LeanStatic<Name> = LeanStatic::new();
static MSG_SPECIALIZE: LeanStatic<MessageData> = LeanStatic::new();
static NAME_H: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_EXACT.set(dotted(&["Lean", "Parser", "Tactic", "exact"]));
    KIND_RENAME.set(dotted(&["Lean", "Parser", "Tactic", "rename"]));
    KIND_REFINE.set(dotted(&["Lean", "Parser", "Tactic", "refine"]));
    KIND_REFINE_PRIME.set(dotted(&["Lean", "Parser", "Tactic", "refine'"]));
    KIND_SPECIALIZE.set(dotted(&["Lean", "Parser", "Tactic", "specialize"]));
    KIND_APPLY.set(dotted(&["Lean", "Parser", "Tactic", "apply"]));
    NAME_EXACT.set(names::simple("exact"));
    NAME_REFINE.set(names::simple("refine"));
    NAME_REFINE_PRIME.set(names::simple("refine'"));
    NAME_SPECIALIZE.set(names::simple("specialize"));
    NAME_H.set(names::simple("h"));
    OPT_TRACE_ELAB_REUSE.set(dotted(&["trace", "Elab", "reuse"]));
    MSG_SPECIALIZE.set(calls::string_to_message_data(
        // v4.33-v4.35's wording (spec 036).

            "`specialize` requires a term of the form `h x_1 .. x_n` where `h` appears in the local context"
        ,
    ));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `throwUnsupportedSyntax`.
pub fn throw_unsupported_syntax<T>() -> TacticResult<T> {
    Err(Exception::internal(
        crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID
            .get()
            .clone(),
        KVMap::mk(List::nil()),
    ))
}

/// `Term.withoutTacticIncrementality cond act` at `TacticM`: `tacSnap?` dropped when `cond`
/// (with `trace.Elab.reuse`'s debug line when an old snapshot is dropped).
pub fn without_tactic_incrementality<R>(
    t: &mut TacticM<'_>,
    cond: bool,
    act: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    let term_ctx: TermContext = t.inner().ctx().clone();
    let snap = term_ctx.tac_snap_q().clone();
    let Some(s) = snap.get().cloned() else {
        // `none.filter p = none`: the same context.
        return act(t);
    };
    if cond {
        use lean_types::lean::language::basic::{SnapshotBundleApi, SyntaxGuardedApi};
        if let Some(old) = s.old_q().get() {
            use lean_types::lean::core_m::{ColdApi, ContextApi as CoreContextApi};
            let opts = t.inner().inner().inner().ctx().to_cold().options().clone();
            if calls::options_get_bool(&opts, OPT_TRACE_ELAB_REUSE.get(), false) {
                let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                    old.stx().clone(),
                    lean_types::Option::none(),
                    false,
                );
                let s = slean_init::core_data::init::data::format::basic::pretty(
                    f,
                    &Nat::small(120),
                    Nat::small(0),
                    Nat::small(0),
                );
                eprintln!("reuse stopped: guard failed at {}", s.as_str());
            }
        }
        let ctx = term_ctx.with_tac_snap_q(lean_types::Option::none());
        t.with_term_ctx_tactic(&ctx, act)
    } else {
        act(t)
    }
}

/// `runTermElab k mayPostpone`: `k`, then `Term.synthesizeSyntheticMVars` (postponing only if
/// `mayPostpone`), without error-to-sorry when recovery is off and without incrementality.
pub fn run_term_elab<R>(
    t: &mut TacticM<'_>,
    k: impl FnOnce(&mut TermM<'_>) -> TacticResult<R>,
    may_postpone: bool,
) -> TacticResult<R> {
    without_tactic_incrementality(t, true, |t| {
        let go = |t: &mut TacticM<'_>| -> TacticResult<R> {
            let r = k(t.inner_mut())?;
            // `PostponeBehavior.ofBool`: `.yes` (0) or `.no` (1).
            let postpone = if may_postpone { 0 } else { 1 };
            crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
                t.inner_mut(),
                lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(postpone),
                false,
            )?;
            Ok(r)
        };
        if t.recover() {
            go(t)
        } else {
            let ctx = t.inner().ctx().clone().with_err_to_sorry(false);
            t.with_term_ctx_tactic(&ctx, go)
        }
    })
}

/// `elabTerm stx expectedType? mayPostpone`: the elaborated term, metavariables instantiated.
pub fn elab_term(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    expected: Option<Expr>,
    may_postpone: bool,
) -> TacticResult<Expr> {
    t.with_ref_tactic(stx, |t| {
        let stx = stx.clone();
        let e = run_term_elab(
            t,
            |term| {
                let expected = match expected {
                    Some(e) => lean_types::Option::some(e),
                    None => lean_types::Option::none(),
                };
                crate::elab::term::term_elab_m::elab_term(term, stx, expected, true, true)
            },
            may_postpone,
        )?;
        Ok(meta(t).instantiate_mvars(e))
    })
}

/// `elabTermEnsuringType stx expectedType? mayPostpone`: `elabTerm`, then a type mismatch error
/// unless its type unifies with the expected type (synthetic opaque metavariables assignable).
pub fn elab_term_ensuring_type(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    expected: Option<Expr>,
    may_postpone: bool,
) -> TacticResult<Expr> {
    let e = elab_term(t, stx, expected.clone(), may_postpone)?;
    let Some(expected) = expected else {
        return Ok(e);
    };
    let m = meta(t);
    let e_type = m.infer_type(e.clone())?;
    if !calls::with_assignable_synthetic_opaque_is_def_eq(m, e_type.clone(), expected.clone())? {
        return ::lean_obj::retype_result(
            crate::elab::term::term_elab_m::throw_type_mismatch_error(
                m,
                &lean_types::Option::none(),
                expected,
                e_type,
                e,
                lean_types::Option::none(),
                &lean_types::Option::none(),
            ),
        );
    }
    Ok(e)
}

/// `logUnassignedAndAbort mvarIds`.
pub fn log_unassigned_and_abort(t: &mut TacticM<'_>, mvar_ids: &[MVarId]) -> TacticResult<()> {
    if calls::log_unassigned_using_error_infos(t.inner_mut(), &LArray::from_vec(mvar_ids.to_vec()))?
    {
        return throw_abort_tactic();
    }
    Ok(())
}

/// `filterOldMVars mvarIds mvarCounterSaved`: the metavariables created after the counter.
pub fn filter_old_mvars(m: &mut MetaM<'_>, mvar_ids: &[MVarId], saved: &Nat) -> Vec<MVarId> {
    mvar_ids
        .iter()
        .filter(|g| {
            let d = calls::mctx_get_decl(m, g);
            d.index() >= saved
        })
        .cloned()
        .collect()
}

/// `closeMainGoalUsing tacName x checkNewUnassigned`: closes the main goal with `x target tag`,
/// run in its context without it in the goal list; the goal goes back on failure.
pub fn close_main_goal_using(
    t: &mut TacticM<'_>,
    tac_name: &Name,
    x: impl FnOnce(&mut TacticM<'_>, Expr, Name) -> TacticResult<Expr>,
    check_new_unassigned: bool,
) -> TacticResult<()> {
    let saved = calls::mvar_counter(meta(t));
    let mvar_id = pop_main_goal(t)?;
    // `Tactic.tryCatch`: no backtracking, the goal pushed back before rethrowing.
    let r = lean_obj::except::try_catch(
        t,
        |t| {
            t.with_mvar_context_tactic(&mvar_id, |t| {
                let ty = meta(t).get_mvar_decl(&mvar_id)?.r#type().clone();
                let tag = crate::tactic::meta::tactic::util::get_tag(meta(t), &mvar_id)?;
                let val = x(t, ty, tag)?;
                if check_new_unassigned {
                    let mvars = calls::get_mvars(meta(t), val.clone())?;
                    let mvars: Vec<MVarId> = mvars.iter().cloned().collect();
                    let fresh = filter_old_mvars(meta(t), &mvars, &saved);
                    log_unassigned_and_abort(t, &fresh)?;
                }
                if !calls::checked_assign(meta(t), &mvar_id, val.clone())? {
                    let msg = m!(
                        "attempting to close the goal using",
                        indent_expr(&val),
                        // v4.33/v4.34's wording (spec 036).
                        "\nthis is often due to an occurs-check failure"
                    );
                    return throw_tactic_ex(meta(t), tac_name, &mvar_id, Some(&msg));
                }
                Ok(())
            })
        },
        |t, ex| {
            push_goal(t, mvar_id.clone());
            Err(ex)
        },
    );
    r
}

/// `evalExact`: `exact e`.
pub fn eval_exact(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_EXACT.get(), 2) {
        return throw_unsupported_syntax();
    }
    let e = syntax::arg(stx, 1);
    close_main_goal_using(
        t,
        NAME_EXACT.get(),
        |t, ty, _| elab_term_ensuring_type(t, &e, Some(ty), false),
        true,
    )
}

/// `sortMVarIdArrayByIndex mvarIds`: by creation index, then `Name.quickLt` on the ids.
pub fn sort_mvar_ids_by_index(m: &mut MetaM<'_>, mvar_ids: Vec<MVarId>) -> Vec<MVarId> {
    let keyed: Vec<(Nat, MVarId)> = mvar_ids
        .into_iter()
        .map(|g| (calls::mctx_get_decl(m, &g).index().clone(), g))
        .collect();
    let lt = |a: &(Nat, MVarId), b: &(Nat, MVarId)| -> bool {
        if a.0 != b.0 {
            a.0 < b.0
        } else {
            use lean_types::lean::expr::MVarIdApi;
            crate::data::data::name::quick_lt(a.1.name(), b.1.name())
        }
    };
    calls::qsort(keyed, lt)
        .into_iter()
        .map(|(_, g)| g)
        .collect()
}

/// `collectFreshMVars k`: `k`'s result and the metavariables it created, by creation order.
pub fn collect_fresh_mvars(
    t: &mut TacticM<'_>,
    k: impl FnOnce(&mut TacticM<'_>) -> TacticResult<Expr>,
) -> TacticResult<(Expr, Vec<MVarId>)> {
    let saved = calls::mvar_counter(meta(t));
    let val = k(t)?;
    let new_ids = calls::get_mvars_no_delayed(meta(t), val.clone())?;
    let new_ids = filter_old_mvars(meta(t), &new_ids, &saved);
    let new_ids = sort_mvar_ids_by_index(meta(t), new_ids);
    Ok((val, new_ids))
}

/// `withCollectingNewGoalsFrom k parentTag tagSuffix allowNaturalHoles`.
pub fn with_collecting_new_goals_from(
    t: &mut TacticM<'_>,
    k: impl FnOnce(&mut TacticM<'_>) -> TacticResult<Expr>,
    parent_tag: &Name,
    tag_suffix: &Name,
    allow_natural_holes: bool,
) -> TacticResult<(Expr, List<MVarId>)> {
    let go = |t: &mut TacticM<'_>| -> TacticResult<(Expr, List<MVarId>)> {
        let (val, new_ids) = collect_fresh_mvars(t, k)?;
        let mut kept = Vec::new();
        for g in new_ids {
            if !crate::elab::term::term_elab_m::is_let_rec_aux_mvar(t.inner_mut(), g.clone())? {
                kept.push(g);
            }
        }
        if !allow_natural_holes {
            let mut natural = Vec::new();
            for g in &kept {
                if meta(t).get_mvar_decl(g)?.kind() == MetavarKind::Natural {
                    natural.push(g.clone());
                }
            }
            log_unassigned_and_abort(t, &natural)?;
        }
        let list = List::from_vec(kept);
        tag_untagged_goals(t, parent_tag, tag_suffix, &list);
        Ok((val, list))
    };
    if allow_natural_holes {
        let ctx = t.inner().ctx().clone();
        let holes = ctx.holes_as_synthetic_opaque() || allow_natural_holes;
        let ctx = ctx.with_holes_as_synthetic_opaque(holes);
        t.with_term_ctx_tactic(&ctx, |t| {
            calls::with_assignable_synthetic_opaque_tactic(t, go)
        })
    } else {
        go(t)
    }
}

/// `elabTermWithHoles stx expectedType? tagSuffix allowNaturalHoles parentTag?`.
pub fn elab_term_with_holes(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    expected: Option<Expr>,
    tag_suffix: &Name,
    allow_natural_holes: bool,
    parent_tag: Option<Name>,
) -> TacticResult<(Expr, List<MVarId>)> {
    let parent_tag = match parent_tag {
        Some(n) => n,
        None => get_main_tag(t)?,
    };
    with_collecting_new_goals_from(
        t,
        |t| elab_term_ensuring_type(t, stx, expected, false),
        &parent_tag,
        tag_suffix,
        allow_natural_holes,
    )
}

/// Whether the metavariable `id` occurs in `e`.
fn occurs_mvar(e: &Expr, id: &MVarId) -> bool {
    if !e.has_expr_mvar() {
        return false;
    }
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id == id,
        ExprView::App { r#fn, arg } => occurs_mvar(r#fn, id) || occurs_mvar(arg, id),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => occurs_mvar(binder_type, id) || occurs_mvar(body, id),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => occurs_mvar(r#type, id) || occurs_mvar(value, id) || occurs_mvar(body, id),
        ExprView::Mdata { expr, .. } => occurs_mvar(expr, id),
        ExprView::Proj { r#struct, .. } => occurs_mvar(r#struct, id),
        _ => false,
    }
}

/// `refineCore stx tagSuffix allowNaturalHoles`.
pub fn refine_core(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    tag_suffix: &Name,
    allow_natural_holes: bool,
) -> TacticResult<()> {
    with_main_context(t, |t| {
        let target = get_main_target(t)?;
        let (val, new_ids) =
            elab_term_with_holes(t, stx, Some(target), tag_suffix, allow_natural_holes, None)?;
        let mvar_id = get_main_goal(t)?;
        let val = meta(t).instantiate_mvars(val);
        if calls::expr_eqv(&val, &Expr::mvar(mvar_id.clone())) {
            return replace_main_goal(t, &List::cons(mvar_id, new_ids));
        }
        if occurs_mvar(&val, &mvar_id) {
            let msg = m!(
                "`refine` tactic failed, value",
                indent_expr(&val),
                "\ndepends on the main goal metavariable `",
                Expr::mvar(mvar_id.clone()),
                "`"
            );
            return throw_error(meta(t), msg);
        }
        calls::assign(meta(t), &mvar_id, val);
        replace_main_goal(t, &new_ids)
    })
}

/// `evalRefine`: `refine e`.
pub fn eval_refine(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_REFINE.get(), 2) {
        return throw_unsupported_syntax();
    }
    refine_core(t, &syntax::arg(stx, 1), NAME_REFINE.get(), false)
}

/// `evalRefine'`: `refine' e`.
pub fn eval_refine_prime(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_REFINE_PRIME.get(), 2) {
        return throw_unsupported_syntax();
    }
    refine_core(t, &syntax::arg(stx, 1), NAME_REFINE_PRIME.get(), true)
}

/// `evalSpecialize`: `specialize h a₁ ... aₙ`.
pub fn eval_specialize(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `MSG_SPECIALIZE` is v4.36's wording or v4.35's (`if_else_ge_4_36!` where it is set).
    with_main_context(t, |t| {
        if !syntax::is_node_of(stx, KIND_SPECIALIZE.get(), 2) {
            return throw_unsupported_syntax();
        }
        let e = syntax::arg(stx, 1);
        let (e, new_ids) = elab_term_with_holes(t, &e, None, NAME_SPECIALIZE.get(), true, None)?;
        let head = crate::tactic::expr_util::app_fn_args(&lambda_body(&e)).0;
        let ExprView::Fvar { fvar_id } = head.view() else {
            return throw_error(meta(t), MSG_SPECIALIZE.get().clone());
        };
        let fvar_id = fvar_id.clone();
        let mvar_id = get_main_goal(t)?;
        let ty = meta(t).infer_type(e.clone())?;
        let ty = calls::head_beta(ty);
        let result = crate::tactic::meta::tactic::replace::replace(
            meta(t),
            &mvar_id,
            &fvar_id,
            e,
            Some(ty),
            None,
        )?;
        let mut goals: Vec<MVarId> = new_ids.iter().cloned().collect();
        goals.push(result.mvar_id.clone());
        replace_main_goal(t, &List::from_vec(goals))
    })
}

/// `e.getLambdaBody`.
fn lambda_body(e: &Expr) -> Expr {
    match e.view() {
        ExprView::Lam { body, .. } => lambda_body(body),
        _ => e.clone(),
    }
}

/// `elabTermForApply stx mayPostpone`: an identifier resolves without inserting implicit
/// arguments (`@f`).
pub fn elab_term_for_apply(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    may_postpone: bool,
) -> TacticResult<Expr> {
    if syntax::is_ident(stx) {
        let r = crate::elab::term::term_elab_m::resolve_id_q(
            t.inner_mut(),
            stx.clone(),
            lean_obj::LString::new("term"),
            true,
        )?;
        if let Some(e) = r.get() {
            return Ok(e.clone());
        }
    }
    elab_term(t, stx, None, may_postpone)
}

/// `getFVarId id`.
pub fn get_fvar_id(t: &mut TacticM<'_>, id: &Syntax) -> TacticResult<FVarId> {
    t.with_ref_tactic(id, |t| {
        with_main_context(t, |t| {
            let e = t.without_recover(|t| elab_term_for_apply(t, id, false))?;
            match e.view() {
                ExprView::Fvar { fvar_id } => Ok(fvar_id.clone()),
                _ => {
                    let msg = m!(
                        "Unexpected term `",
                        e.clone(),
                        "`; expected single reference to variable"
                    );
                    throw_error(meta(t), msg)
                }
            }
        })
    })
}

/// `getFVarIds ids`.
pub fn get_fvar_ids(t: &mut TacticM<'_>, ids: &[Syntax]) -> TacticResult<Vec<FVarId>> {
    with_main_context(t, |t| ids.iter().map(|id| get_fvar_id(t, id)).collect())
}

/// `evalApplyLikeTactic tac e`.
pub fn eval_apply_like_tactic(
    t: &mut TacticM<'_>,
    tac: impl FnOnce(&mut MetaM<'_>, MVarId, Expr) -> TacticResult<List<MVarId>>,
    e: &Syntax,
) -> TacticResult<()> {
    with_main_context(t, |t| {
        let val = elab_term_for_apply(t, e, true)?;
        let mut val = meta(t).instantiate_mvars(val);
        if matches!(val.view(), ExprView::Mvar { .. }) {
            crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(
                t.inner_mut(),
                false,
            )?;
            val = meta(t).instantiate_mvars(val);
        }
        let g = get_main_goal(t)?;
        let new_ids = tac(meta(t), g, val)?;
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(
            t.inner_mut(),
            false,
        )?;
        replace_main_goal(t, &new_ids)
    })
}

/// `evalApply`: `apply e` (the term shown as `` `e` `` in failures).
pub fn eval_apply(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_APPLY.get(), 2) {
        return throw_unsupported_syntax();
    }
    let e = syntax::arg(stx, 1);
    eval_apply_like_tactic(
        t,
        |m, g, e| {
            let term = m!("`", e.clone(), "`");
            crate::tactic::meta::tactic::apply::apply(
                m,
                &g,
                e,
                &crate::tactic::meta::tactic::apply::default_config(),
                Some(term),
            )
        },
        &e,
    )
}

/// `evalWithReducible`: `with_reducible tac`.
pub fn eval_with_reducible(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let tac = syntax::arg(stx, 1);
    t.with_transparency_tactic(TransparencyMode::Reducible, |t| eval_tactic(t, tac))
}

/// `evalWithReducibleAndInstances`: `with_reducible_and_instances tac`.
pub fn eval_with_reducible_and_instances(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let tac = syntax::arg(stx, 1);
    t.with_transparency_tactic(TransparencyMode::Instances, |t| eval_tactic(t, tac))
}

/// `evalWithImplicit`: `with_implicit tac`.
pub fn eval_with_implicit(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let tac = syntax::arg(stx, 1);
    t.with_transparency_tactic(TransparencyMode::Implicit, |t| eval_tactic(t, tac))
}

/// `evalWithUnfoldingAll`: `with_unfolding_all tac`.
pub fn eval_with_unfolding_all(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let tac = syntax::arg(stx, 1);
    t.with_transparency_tactic(TransparencyMode::All, |t| eval_tactic(t, tac))
}

/// `evalWithUnfoldingNone`: `with_unfolding_none tac`.
pub fn eval_with_unfolding_none(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let tac = syntax::arg(stx, 1);
    t.with_transparency_tactic(TransparencyMode::None, |t| eval_tactic(t, tac))
}

/// `elabAsFVar stx userName?`: the free variable `stx` elaborates to, else a new hypothesis
/// with its value (named `userName?`, or a hygienic `h`).
pub fn elab_as_fvar(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    user_name: Option<Name>,
) -> TacticResult<FVarId> {
    with_main_context(t, |t| {
        let e = elab_term(t, stx, None, false)?;
        if let ExprView::Fvar { fvar_id } = e.view() {
            return Ok(fvar_id.clone());
        }
        let ty = meta(t).infer_type(e.clone())?;
        let (user_name, preserve) = match user_name {
            None => (NAME_H.get().clone(), false),
            Some(n) => (n, true),
        };
        let g = get_main_goal(t)?;
        let g = crate::tactic::meta::tactic::assert::assert(meta(t), &g, user_name, ty, e)?;
        let (fvar_id, g) = crate::tactic::meta::tactic::intro::intro1_core(meta(t), &g, preserve)?;
        replace_main_goal(t, &List::cons(g, List::nil()))?;
        Ok(fvar_id)
    })
}

lean_obj::import! {
    // `MessageData.hint hint suggestions ref? codeActionPrefix? forceList`.
    #[slot]
    fn message_data_hint_constructor(m: &mut lean_types::monad::CoreM<'_>, msg: lean_types::lean::message::MessageData, suggestions: &LArray<lean_types::lean::meta::hint::Suggestion>, r: lean_types::Option<Syntax>, prefix: lean_types::Option<lean_obj::LString>, force_list: bool) -> core::result::Result<lean_types::lean::message::MessageData, lean_types::lean::exception::Exception> = "l_Lean_MessageData_hint"(msg, suggestions, r, prefix, force_list, m..2);
}

/// `evalConstructorCore stx cfg`: the first matching constructor applied, with a warning (and a
/// `constructor!` suggestion) when others match too and `cfg.first` is off.
fn eval_constructor_core(t: &mut TacticM<'_>, stx: &Syntax, first: bool) -> TacticResult<()> {
    use lean_types::lean::meta::hint::{DiffGranularity, Suggestion, SuggestionApi};
    use lean_types::lean::meta::try_this::{
        Suggestion as TryThisSuggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi,
    };
    with_main_context(t, |t| {
        let g = get_main_goal(t)?;
        // `{} : ApplyConfig`
        let cfg = lean_types::init::meta::defs::ApplyConfig::mk(
            lean_types::init::meta::defs::ApplyNewGoals::NonDependentFirst,
            true,
            false,
            true,
        );
        let (gs, ctors) = crate::tactic::meta::tactic::constructor::constructor_core(
            t.inner_mut().inner_mut(),
            &g,
            &cfg,
            !first,
        )?;
        if ctors.len() > 1 {
            let others = &ctors[1..];
            let items: Vec<lean_types::lean::message::MessageData> = others
                .iter()
                .map(|c| {
                    m!(
                        "`",
                        crate::data::vocab::message_format::of_const_name_port(c.clone(), false),
                        "`"
                    )
                })
                .collect();
            let others_msg = crate::data::vocab::message::message_and_list(List::from_vec(items));
            let suggestion = Suggestion::mk(
                TryThisSuggestion::mk(
                    SuggestionText::string(lean_obj::LString::new("constructor!")),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                ),
                lean_types::Option::some(syntax::arg(stx, 0)),
                lean_types::Option::none(),
                DiffGranularity::None,
            );
            let hint = message_data_hint_constructor(
                t.inner_mut().inner_mut().inner_mut(),
                m!(
                    "Use `constructor!` to apply the first matching constructor without this warning:"
                ),
                &LArray::from_vec(vec![suggestion]),
                lean_types::Option::none(),
                lean_types::Option::none(),
                false,
            )?;
            let verb = if others.len() == 1 {
                "matches"
            } else {
                "match"
            };
            let msg = m!(
                m!(
                    "Tactic `constructor` applied constructor `",
                    crate::data::vocab::message_format::of_const_name_port(ctors[0].clone(), false),
                    "`, but ",
                    others_msg,
                    " also ",
                    verb,
                    " the goal."
                ),
                hint
            );
            crate::core::rt::log::log_warning(t, msg)?;
        }
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(
            t.inner_mut(),
            false,
        )?;
        replace_main_goal(t, &gs)
    })
}

/// `evalConstructor`: `constructor` (with its configuration).
pub fn eval_constructor(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let first = crate::tactic::elab::tactic::config_elabs::elab_constructor_config(
        t,
        syntax::arg(stx, 1),
        false,
        true,
    )?;
    eval_constructor_core(t, stx, first)
}

/// `evalRename`: `rename t => h`, the last hypothesis (not an implementation detail) whose type is
/// definitionally `t` renamed `h`.
pub fn eval_rename(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::meta::basic::LocalDeclExt;
    use crate::tactic::runtime::TacticOps;
    use lean_types::init::prelude::SyntaxView;
    if !syntax::is_node_of(stx, KIND_RENAME.get(), 4)
        || !matches!(syntax::arg(stx, 3).view(), SyntaxView::Ident { .. })
    {
        return throw_unsupported_syntax();
    }
    let (type_stx, h) = (syntax::arg(stx, 1), syntax::arg(stx, 3));
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        // `withoutModifyingState <| withNewMCtxDepth <| withoutRecover do ...`
        let saved = crate::tactic::elab::tactic::basic::save_state(t)?;
        let r = (|| -> TacticResult<FVarId> {
            let (mctx, postponed) =
                meta(t).with_state(|s| (s.mctx().clone(), s.postponed().clone()));
            meta(t).state().update(|s| {
                let m = s.mctx().clone();
                s.with_mctx(crate::data::vocab::metavar_context::inc_depth(m, false))
                    .with_postponed(crate::core::rt::imports::persistent_array_empty())
            });
            let r = t.without_recover(|t| {
                let ty = elab_term(t, &type_stx, None, true)?;
                let lctx = meta(t).lctx().clone();
                let decls = crate::tactic::calls::lctx_decls(&lctx);
                for d in decls.iter().rev() {
                    if !d.is_implementation_detail()
                        && meta(t).is_def_eq(ty.clone(), d.type_().clone())?
                    {
                        return Ok(d.fvar_id().clone());
                    }
                }
                crate::tactic::meta::tactic::util::throw_error(
                    meta(t),
                    m!(
                        "Failed to find a hypothesis with type",
                        crate::core::rt::message::indent_expr(&ty)
                    ),
                )
            });
            meta(t)
                .state()
                .update(|s| s.with_mctx(mctx).with_postponed(postponed));
            r
        })();
        crate::tactic::elab::tactic::basic::saved_state_restore(t, &saved, false)?;
        let fvar_id = r?;
        let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
        let g2 =
            crate::tactic::meta::tactic::rename::rename(meta(t), &g, &fvar_id, syntax::get_id(&h))?;
        crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::cons(g2, List::nil()))
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    // ----- Monad-generic entries: compiled callers pass the instance dictionaries -----

    fn dict_field(o: &Obj, i: usize) -> Obj {
        o.ctor().expect("an instance structure").field(i).clone()
    }

    /// `bind x f` through a `Monad m` dictionary (`toBind`, a one-field class).
    fn monad_bind(inst: &Obj, x: Obj, f: Closure) -> Obj {
        Closure::from_obj(dict_field(inst, 1)).apply(vec![
            Obj::boxed(0),
            Obj::boxed(0),
            x,
            f.into_obj(),
        ])
    }

    /// `pure a` (`toApplicative.toPure`, a one-field class).
    fn monad_pure(inst: &Obj, a: Obj) -> Obj {
        Closure::from_obj(dict_field(&dict_field(inst, 0), 1)).apply(vec![Obj::boxed(0), a])
    }

    /// `mvarIds.qsort` by declaration index, then `Name.quickLt` (`sortMVarIdArrayByIndex`'s order).
    fn sort_with_mctx(
        mctx: &lean_types::lean::metavar_context::MetavarContext,
        ids: Vec<MVarId>,
    ) -> Vec<MVarId> {
        use lean_types::lean::expr::MVarIdApi;
        use lean_types::lean::metavar_context::MetavarDeclApi;
        let keyed: Vec<(Nat, MVarId)> = ids
            .into_iter()
            .map(|g| {
                (
                    crate::data::vocab::metavar_context::mctx_get_decl(mctx, g.clone())
                        .index()
                        .clone(),
                    g,
                )
            })
            .collect();
        let lt = |a: &(Nat, MVarId), b: &(Nat, MVarId)| -> bool {
            if a.0 != b.0 {
                a.0 < b.0
            } else {
                crate::data::data::name::quick_lt(a.1.name(), b.1.name())
            }
        };
        calls::qsort(keyed, lt)
            .into_iter()
            .map(|(_, g)| g)
            .collect()
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.sortMVarIdArrayByIndex", erased = [0], red_arg(x1, x2, x3))]
    pub fn sort_mvar_id_array_by_index(
        inst_mctx: lean_types::lean::metavar_context::MonadMCtx<Obj>,
        inst_monad: lean_types::init::prelude::Monad<Obj>,
        mvar_ids: LArray<MVarId>,
    ) -> Obj {
        crate::tactic::init_ports();
        let (inst_mctx, inst_monad) = (inst_mctx.into_obj(), inst_monad.into_obj());
        let get_mctx = dict_field(&inst_mctx, 0);
        let caps = vec![inst_monad.clone(), mvar_ids.into_obj()];
        let f = Closure::from_fn_with(caps, 1, |c, args| {
            let mctx = lean_types::lean::metavar_context::MetavarContext::from_obj(args[0].clone());
            let ids: Vec<MVarId> = LArray::<MVarId>::cast_ref(&c[1]).iter().cloned().collect();
            monad_pure(
                &c[0],
                LArray::from_vec(sort_with_mctx(&mctx, ids)).into_obj(),
            )
        });
        monad_bind(&inst_monad, get_mctx, f)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.sortMVarIdsByIndex", erased = [0], red_arg(x1, x2, x3))]
    pub fn sort_mvar_ids_by_index(
        inst_mctx: lean_types::lean::metavar_context::MonadMCtx<Obj>,
        inst_monad: lean_types::init::prelude::Monad<Obj>,
        mvar_ids: LArray<MVarId>,
    ) -> Obj {
        crate::tactic::init_ports();
        // `return (← sortMVarIdArrayByIndex mvarIds)`
        let im = inst_monad.clone().into_obj();
        let x = sort_mvar_id_array_by_index(inst_mctx, inst_monad, mvar_ids);
        let pure = Closure::from_fn_with(vec![im.clone()], 1, |c, args| {
            monad_pure(&c[0], args[0].clone())
        });
        monad_bind(&im, x, pure)
    }

    /// `liftMetaM a`: `MonadLiftT.monadLift` (a one-field class) applied to the `MetaM` action.
    fn lift_meta(inst_lift: &Obj, a: Closure) -> Obj {
        Closure::from_obj(inst_lift.clone()).apply(vec![Obj::boxed(0), a.into_obj()])
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.collectFreshMVars", erased = [0], red_arg(x1, x2, x3))]
    pub fn collect_fresh_mvars(
        inst_monad: lean_types::init::prelude::Monad<Obj>,
        inst_lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
        k: Obj,
    ) -> Obj {
        crate::tactic::init_ports();
        let (inst_monad, inst_lift) = (inst_monad.into_obj(), inst_lift.into_obj());
        let get_mctx = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, |m, _| {
            Ok(m.with_state(|s| s.mctx().clone()).into_obj())
        });
        // Each continuation's Lean values are its captures: the instances, `k`, then what the
        // earlier steps produced.
        let caps = vec![inst_monad.clone(), inst_lift.clone(), k];
        let f = Closure::from_fn_with(caps, 1, |c, args| {
            use lean_types::lean::metavar_context::MetavarContextApi;
            let saved =
                lean_types::lean::metavar_context::MetavarContext::from_obj(args[0].clone())
                    .mvar_counter()
                    .clone();
            let caps = vec![c[0].clone(), c[1].clone(), saved.into_obj()];
            let g = Closure::from_fn_with(caps, 1, |c, args| {
                let val = args[0].clone();
                let action = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
                    vec![val.clone(), c[2].clone()],
                    0,
                    |m, c, _| {
                        let ids = crate::meta::collect_mvars::exports::get_mvars_no_delayed(
                            m,
                            Expr::cast_ref(&c[0]).clone(),
                        )
                        .map_err(|e| e.into_obj())?;
                        let ids: Vec<MVarId> = ids.iter().cloned().collect();
                        let ids = super::filter_old_mvars(m, &ids, Nat::cast_ref(&c[1]));
                        Ok(LArray::from_vec(super::sort_mvar_ids_by_index(m, ids)).into_obj())
                    },
                );
                let h = Closure::from_fn_with(vec![c[0].clone(), val], 1, |c, args| {
                    let ids = LArray::<MVarId>::from_obj(args[0].clone());
                    let val = Expr::cast_ref(&c[1]).clone();
                    monad_pure(&c[0], lean_types::Prod::new(val, ids).into_obj())
                });
                monad_bind(&c[0], lift_meta(&c[1], action), h)
            });
            monad_bind(&c[0], c[2].clone(), g)
        });
        monad_bind(&inst_monad, lift_meta(&inst_lift, get_mctx), f)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.withCollectingNewGoalsFrom", boxed)]
    pub fn with_collecting_new_goals_from(
        t: &mut TacticM<'_>,
        k: Obj,
        parent_tag: Name,
        tag_suffix: Name,
        allow_natural_holes: bool,
    ) -> TacticResult<lean_types::Prod<Expr, List<MVarId>>> {
        crate::tactic::init_ports();
        let k = Closure::from_obj(k);
        let (e, gs) = super::with_collecting_new_goals_from(
            t,
            |t| {
                k.call(t, Vec::new())
                    .map(Expr::from_obj)
                    .map_err(lean_types::lean::exception::Exception::from_obj)
            },
            &parent_tag,
            &tag_suffix,
            allow_natural_holes,
        )?;
        Ok(lean_types::Prod::new(e, gs))
    }
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.constructor",
        decl = "Lean.Elab.Tactic.evalConstructor",
        lean_src = "Lean/Elab/Tactic/ElabTerm.lean:308",
        range = "308:49-312:28",
        selection = "308:53-308:68"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalConstructor", boxed)]
    pub fn eval_constructor(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_constructor(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.filterOldMVars", boxed, red_arg(x0 borrowed, x1 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn filter_old_mvars(
        m: &mut MetaM<'_>,
        mvar_ids: &LArray<MVarId>,
        saved: &Nat,
    ) -> crate::meta::imports::MetaResult<LArray<MVarId>> {
        crate::tactic::init_ports();
        let gs: Vec<MVarId> = mvar_ids.iter().cloned().collect();
        Ok(LArray::from_vec(super::filter_old_mvars(m, &gs, saved)))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.evalApplyLikeTactic", boxed)]
    pub fn eval_apply_like_tactic(t: &mut TacticM<'_>, tac: Obj, e: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        let tac = Closure::from_obj(tac);
        super::eval_apply_like_tactic(
            t,
            |m, g, e| {
                tac.call(m, vec![g.into_obj(), e.into_obj()])
                    .map(List::<MVarId>::from_obj)
                    .map_err(lean_types::lean::exception::Exception::from_obj)
            },
            &e,
        )
    }
    use lean_types::{Option as LOption, Prod};

    fn opt<T: Clone + lean_obj::Value>(o: &LOption<T>) -> Option<T> {
        o.get().cloned()
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.runTermElab", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn run_term_elab(t: &mut TacticM<'_>, k: Obj, may_postpone: bool) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let k = Closure::from_obj(k);
        super::run_term_elab(
            t,
            |term| k.call(term, vec![]).map_err(Exception::from_obj),
            may_postpone,
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.elabTerm", boxed)]
    pub fn elab_term(
        t: &mut TacticM<'_>,
        stx: Syntax,
        expected: LOption<Expr>,
        may_postpone: bool,
    ) -> TacticResult<Expr> {
        crate::tactic::init_ports();
        super::elab_term(t, &stx, opt(&expected), may_postpone)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.elabTermEnsuringType", boxed)]
    pub fn elab_term_ensuring_type(
        t: &mut TacticM<'_>,
        stx: Syntax,
        expected: LOption<Expr>,
        may_postpone: bool,
    ) -> TacticResult<Expr> {
        crate::tactic::init_ports();
        super::elab_term_ensuring_type(t, &stx, opt(&expected), may_postpone)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.logUnassignedAndAbort", boxed)]
    pub fn log_unassigned_and_abort(
        t: &mut TacticM<'_>,
        mvar_ids: &LArray<MVarId>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let ids: Vec<MVarId> = mvar_ids.iter().cloned().collect();
        super::log_unassigned_and_abort(t, &ids)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.closeMainGoalUsing", boxed)]
    pub fn close_main_goal_using(
        t: &mut TacticM<'_>,
        tac_name: Name,
        x: Obj,
        check_new_unassigned: bool,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        super::close_main_goal_using(
            t,
            &tac_name,
            |t, ty, tag| {
                x.call(t, vec![ty.into_obj(), tag.into_obj()])
                    .map(Expr::from_obj)
                    .map_err(Exception::from_obj)
            },
            check_new_unassigned,
        )
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.exact",
        decl = "Lean.Elab.Tactic.evalExact",
        lean_src = "Lean/Elab/Tactic/ElabTerm.lean:71",
        range = "71:26-78:31",
        selection = "71:30-71:39"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalExact", boxed)]
    pub fn eval_exact(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_exact(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.elabTermWithHoles", boxed)]
    pub fn elab_term_with_holes(
        t: &mut TacticM<'_>,
        stx: Syntax,
        expected: LOption<Expr>,
        tag_suffix: Name,
        allow_natural_holes: bool,
        parent_tag: LOption<Name>,
    ) -> TacticResult<Prod<Expr, List<MVarId>>> {
        crate::tactic::init_ports();
        let (e, gs) = super::elab_term_with_holes(
            t,
            &stx,
            opt(&expected),
            &tag_suffix,
            allow_natural_holes,
            opt(&parent_tag),
        )?;
        Ok(Prod::new(e, gs))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.refineCore", boxed)]
    pub fn refine_core(
        t: &mut TacticM<'_>,
        stx: Syntax,
        tag_suffix: Name,
        allow_natural_holes: bool,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::refine_core(t, &stx, &tag_suffix, allow_natural_holes)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.refine",
        decl = "Lean.Elab.Tactic.evalRefine",
        lean_src = "Lean/Elab/Tactic/ElabTerm.lean:189",
        range = "189:27-192:50",
        selection = "189:31-189:41"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalRefine", boxed)]
    pub fn eval_refine(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_refine(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.refine'",
        decl = "Lean.Elab.Tactic.evalRefine'",
        lean_src = "Lean/Elab/Tactic/ElabTerm.lean:194",
        range = "194:28-197:51",
        selection = "194:32-194:43"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalRefine'", boxed)]
    pub fn eval_refine_prime(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_refine_prime(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.specialize",
        decl = "Lean.Elab.Tactic.evalSpecialize",
        lean_src = "Lean/Elab/Tactic/ElabTerm.lean:199",
        range = "199:31-212:31",
        selection = "199:35-199:49"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSpecialize", boxed)]
    pub fn eval_specialize(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_specialize(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.elabTermForApply", boxed)]
    pub fn elab_term_for_apply(
        t: &mut TacticM<'_>,
        stx: Syntax,
        may_postpone: bool,
    ) -> TacticResult<Expr> {
        crate::tactic::init_ports();
        super::elab_term_for_apply(t, &stx, may_postpone)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.getFVarId", boxed)]
    pub fn get_fvar_id(t: &mut TacticM<'_>, id: Syntax) -> TacticResult<FVarId> {
        crate::tactic::init_ports();
        super::get_fvar_id(t, &id)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.getFVarIds", boxed)]
    pub fn get_fvar_ids(t: &mut TacticM<'_>, ids: LArray<Syntax>) -> TacticResult<LArray<FVarId>> {
        crate::tactic::init_ports();
        let ids: Vec<Syntax> = ids.iter().cloned().collect();
        Ok(LArray::from_vec(super::get_fvar_ids(t, &ids)?))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.apply",
        decl = "Lean.Elab.Tactic.evalApply",
        lean_src = "Lean/Elab/Tactic/ElabTerm.lean:303",
        range = "303:43-306:31",
        selection = "303:47-303:56"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalApply", boxed)]
    pub fn eval_apply(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_apply(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.rename",
        decl = "Lean.Elab.Tactic.evalRename",
        lean_src = "Lean/Elab/Tactic/ElabTerm.lean:344",
        range = "344:44-359:31",
        selection = "344:48-344:58"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalRename", boxed)]
    pub fn eval_rename(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_rename(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.withImplicit",
        decl = "Lean.Elab.Tactic.evalWithImplicit",
        lean_src = "Lean/Elab/Tactic/ElabTerm.lean:335"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalWithImplicit", boxed)]
    pub fn eval_with_implicit(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_with_implicit(t, stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.withReducible",
        decl = "Lean.Elab.Tactic.evalWithReducible",
        lean_src = "Lean/Elab/Tactic/ElabTerm.lean:314",
        range = "314:51-315:36",
        selection = "314:55-314:72"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalWithReducible", boxed)]
    pub fn eval_with_reducible(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_with_reducible(t, stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.withReducibleAndInstances",
        decl = "Lean.Elab.Tactic.evalWithReducibleAndInstances",
        lean_src = "Lean/Elab/Tactic/ElabTerm.lean:317",
        range = "317:63-318:48",
        selection = "317:67-317:96"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalWithReducibleAndInstances", boxed)]
    pub fn eval_with_reducible_and_instances(
        t: &mut TacticM<'_>,
        stx: &Syntax,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_with_reducible_and_instances(t, stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.withUnfoldingAll",
        decl = "Lean.Elab.Tactic.evalWithUnfoldingAll",
        lean_src = "Lean/Elab/Tactic/ElabTerm.lean:320",
        range = "320:54-321:60",
        selection = "320:58-320:78"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalWithUnfoldingAll", boxed)]
    pub fn eval_with_unfolding_all(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_with_unfolding_all(t, stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.elabAsFVar", boxed)]
    pub fn elab_as_fvar(
        t: &mut TacticM<'_>,
        stx: Syntax,
        user_name: LOption<Name>,
    ) -> TacticResult<FVarId> {
        crate::tactic::init_ports();
        super::elab_as_fvar(t, &stx, opt(&user_name))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.withUnfoldingNone",
        decl = "Lean.Elab.Tactic.evalWithUnfoldingNone",
        lean_src = "Lean/Elab/Tactic/ElabTerm.lean:341"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalWithUnfoldingNone", boxed)]
    pub fn eval_with_unfolding_none(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_with_unfolding_none(t, stx)
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_private_lean_elab_tactic_elabterm_0_lean_elab_tactic_instevalexprconstructorconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_ElabTerm_0__Lean_Elab_Tactic_instEvalExprConstructorConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.ElabTerm.0.Lean.Elab.Tactic.instEvalExprConstructorConfig", module = "Lean.Elab.Tactic.ElabTerm")] pub c_l_private_lean_elab_tactic_elabterm_0_lean_elab_tactic_instevalexprconstructorconfig "_private.Lean.Elab.Tactic.ElabTerm.0.Lean.Elab.Tactic.instEvalExprConstructorConfig" = {
        let v1966_x_1 = boxed(0);
        let v1970_x_1 = s("ConstructorConfig");
        let v1970_x_2 = s("Tactic");
        let v1970_x_3 = s("Parser");
        let v1970_x_4 = s("Lean");
        let v1966_x_2 = f_l_lean_name_mkstr4(v1970_x_4.clone(), v1970_x_3.clone(), v1970_x_2.clone(), v1970_x_1.clone());
        let v1967_x_1 = f_l_lean_expr_const_override(v1966_x_2.clone(), v1966_x_1.clone());
        let v1968_x_1 = ctor(1, [v1967_x_1.clone()], 0).finish();
        let v1968_x_2 = obj(p_l_private_lean_elab_tactic_elabterm_0_lean_elab_tactic_instevalexprconstructorconfig_evalexpr_boxed_0());
        ctor(0, [v1968_x_2.clone(), v1968_x_1.clone()], 0).finish()
    } }
}
