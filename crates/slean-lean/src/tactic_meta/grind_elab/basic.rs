//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Basic.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the `GrindTacticM` monad's goal list, backtracking, info trees and
//! the lifts of `GrindM`, `SymM`, `GoalM` and grind actions.
//!
//! Stay Lean's: the data types (derived instances), the attribute, `evalGrindTactic` (snapshots,
//! macro expansion and the elaborator attribute, called through lean-calls), `mkInitialTacticInfo`
//! and `adaptExpander` (they return actions), `mkEvalTactic'`/`mkEvalTactic` and
//! `GrindTacticM.runAtGoal` (they build closures compiled `GrindM` code applies).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::term::TermOps;
use crate::name;
use crate::tactic_meta::grind_elab::runtime::{
    Res, core, core_ctx, get, goals, log_exception, meta, modify, set, term, throw_error,
    throw_error_at, with_core_ctx, with_ctx, with_info_context, with_macro_expansion_info,
    with_mvar_context, with_term_ctx,
};
use lean_obj::closure::Closure;
use lean_obj::except::{try_catch, try_catch_runtime};
use lean_obj::monad::{Layer, MonadHandle, ReaderLayer, StateLayer};
use lean_obj::{LArray, Obj, Value};
use lean_types::List;
use lean_types::containers::ListView;
use lean_types::init::prelude::Syntax;
use lean_types::lean::core_m::ContextApi as CoreContextApi;
use lean_types::lean::data::kv_map::{KVMap, KVMapApi};
use lean_types::lean::elab::info_tree::types::{
    ElabInfo, ElabInfoApi, Info, InfoApi, TacticInfo, TacticInfoApi,
};
use lean_types::lean::elab::tactic::basic::ContextApi as TacticContextApi;
use lean_types::lean::elab::tactic::grind::basic::{
    ContextApi, LiftActionCoreResult, SavedState, SavedStateApi, State, StateApi,
};
use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi};
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::expr::MVarId;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::grind::types::{
    ActionResult, ActionResultApi, ActionResultView, ContextApi as GrindContextApi, Goal, GoalApi,
    GoalStateApi,
};
use lean_types::lean::metavar_context::MetavarContext;
use lean_types::monad::{GoalM, GrindFamily, GrindM, GrindTacticM, SymM};
use lean_types::prelude::*;

name! {
    TACTIC_UNSOLVED_GOALS = "Tactic.unsolvedGoals",
}

/// `getGoals`: the goal list, solved goals included.
pub fn get_goals(t: &mut GrindTacticM<'_>) -> Res<List<Goal>> {
    Ok(goals(t))
}

/// `setGoals goals`.
pub fn set_goals(t: &mut GrindTacticM<'_>, gs: List<Goal>) -> Res<()> {
    modify(t, move |s| s.with_goals(gs));
    Ok(())
}

/// `pruneSolvedGoals`: drops the inconsistent goals and those whose metavariable is assigned.
pub fn prune_solved_goals(t: &mut GrindTacticM<'_>) -> Res<()> {
    let gs = goals(t);
    let mut kept = Vec::new();
    for g in gs.iter() {
        if g.to_goal_state().inconsistent() {
            continue;
        }
        if meta(t).get_expr_mvar_assignment(g.mvar_id()).is_some() {
            continue;
        }
        kept.push(g.clone());
    }
    set_goals(t, List::from_vec(kept))
}

/// `getUnsolvedGoals`.
pub fn get_unsolved_goals(t: &mut GrindTacticM<'_>) -> Res<List<Goal>> {
    prune_solved_goals(t)?;
    get_goals(t)
}

/// `getUnsolvedGoalMVarIds`.
pub fn get_unsolved_goal_mvar_ids(t: &mut GrindTacticM<'_>) -> Res<List<MVarId>> {
    prune_solved_goals(t)?;
    let gs = get_goals(t)?;
    Ok(List::from_vec(
        gs.iter().map(|g| g.mvar_id().clone()).collect(),
    ))
}

/// `Grind.saveState`: the `TermElabM` state and this layer's.
pub fn save_state(t: &mut GrindTacticM<'_>) -> Res<SavedState> {
    let term_s = term(t).save_state()?;
    Ok(SavedState::mk(term_s, get(t)))
}

/// `SavedState.restore b restoreInfo`.
pub fn saved_state_restore(
    t: &mut GrindTacticM<'_>,
    b: &SavedState,
    restore_info: bool,
) -> Res<()> {
    TermOps::restore(term(t), b.term(), restore_info)?;
    set(t, b.tactic().clone());
    Ok(())
}

/// The export of `SavedState.restore` (the saved state owned).
pub fn entry_saved_state_restore(
    t: &mut GrindTacticM<'_>,
    b: SavedState,
    restore_info: bool,
) -> Res<()> {
    saved_state_restore(t, &b, restore_info)
}

/// `mkTacticInfo mctxBefore goalsBefore stx`.
pub fn mk_tactic_info(
    t: &mut GrindTacticM<'_>,
    mctx_before: MetavarContext,
    goals_before: List<MVarId>,
    stx: Syntax,
) -> Res<Info> {
    let elaborator = t.ctx().to_context().elaborator().clone();
    let mctx_after = meta(t).mctx();
    // Note: `get_unsolved_goal_mvar_ids` prunes solved goals as a side effect; always call it.
    let goals_after = get_unsolved_goal_mvar_ids(t)?;
    Ok(Info::of_tactic_info(TacticInfo::mk(
        ElabInfo::mk(elaborator, stx),
        mctx_before,
        goals_before,
        mctx_after,
        goals_after,
    )))
}

/// `withTacticInfoContext stx x`: `mkInitialTacticInfo stx` (the metavariable context and the
/// unsolved goals before), then `x` as a new info node.
pub fn with_tactic_info_context<R>(
    t: &mut GrindTacticM<'_>,
    stx: &Syntax,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    let goals_before = get_unsolved_goal_mvar_ids(t)?;
    if !meta(t).inner().with_state(|s| s.info_state().enabled()) {
        let r = x(t)?;
        let _ = get_unsolved_goal_mvar_ids(t)?;
        return Ok(r);
    }
    let mctx_before = if crate::elab::info_tree::batch::elide_tactic_before_state() {
        crate::core::rt::imports::metavar_context_default()
    } else {
        meta(t).mctx()
    };
    let stx = stx.clone();
    with_info_context(t, x, move |t| {
        mk_tactic_info(t, mctx_before, goals_before, stx)
    })
}

crate::name! {
    N_ELAB_STEP = "Elab.step",
    N_ELAB_TACTIC_BACKTRACK = "Elab.tactic.backtrack",
    N_NULL_KIND = "null",
}

/// The elaborators and macros registered for a syntax kind.
type KeyedEntries = List<lean_types::lean::keyed_decls_attribute::AttributeEntry<Obj>>;

/// `profileitM Exception category opts x (decl := decl)`: `x`, timed under `profiler` like the
/// original (through `profileitIOUnsafe`) when that option is on.
fn profileit(
    t: &mut GrindTacticM<'_>,
    category: &str,
    opts: &lean_types::lean::data::options::Options,
    decl: lean_types::init::prelude::Name,
    stx: Syntax,
    x: fn(&mut GrindTacticM<'_>, &Syntax) -> Res<()>,
) -> Res<()> {
    if !crate::data::util::profile::get_profiler(opts.clone()) {
        return x(t, &stx);
    }
    let action = Closure::from_monadic_fn_with::<lean_types::monad::GrindTacticFamily>(
        vec![stx.into_obj()],
        0,
        move |t, caps, _| match x(t, Syntax::cast_ref(&caps[0])) {
            Ok(()) => Ok(Obj::boxed(0)),
            Err(e) => Err(e.into_obj()),
        },
    );
    let n = <GrindTacticM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn_with(vec![action.into_obj()], n + 1, |caps, mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(Closure::cast_ref(&caps[0]).apply(args)))
    });
    let eio = bind
        .call(t, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r: Result<Obj, Exception> =
        ::lean_obj::retype_result(crate::data::util::profile::profileit_io_unsafe(
            &lean_obj::LString::new(category),
            opts,
            eio,
            decl,
        ));
    r.map(drop)
}

/// `withRef stx <| withIncRecDepth <| withFreshMacroScope` around `f`.
fn with_ref_rec_depth_fresh_scope<R>(
    t: &mut GrindTacticM<'_>,
    stx: &Syntax,
    f: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::core_m::{ColdApi as _, StateApi as _};
    let ctx = core_ctx(t).clone();
    let r = slean_init::core_data::init::prelude::replace_ref(stx, ctx.r#ref());
    let ctx = ctx.with_ref(r.clone());
    let curr = ctx.curr_rec_depth().clone();
    // a maximum of `0` is no limit (Lean/Exception.lean's `withIncRecDepth`)
    if !ctx.to_cold().max_rec_depth().is_zero() && curr == *ctx.to_cold().max_rec_depth() {
        // `throwMaxRecDepthAt ref`
        use lean_types::init::data::format::basic::{Format, FormatApi};
        let msg = crate::data::vocab::message::message_of_format(Format::text(
            slean_init::lean_globals::init::prelude::MAX_REC_DEPTH_ERROR_MESSAGE
                .get()
                .clone(),
        ));
        return Err(Exception::error(r, msg));
    }
    let ctx = ctx.with_curr_rec_depth(curr.add(&lean_obj::Nat::small(1)));
    let st = core(t).with_state(|s| s.clone());
    let fresh = st.next_macro_scope().clone();
    core(t)
        .state()
        .set(st.with_next_macro_scope(fresh.add(&lean_obj::Nat::small(1))));
    let cold = ctx.to_cold().clone().with_curr_macro_scope(fresh);
    let ctx = ctx.with_to_cold(cold);
    with_core_ctx(t, &ctx, f)
}

/// `evalGrindTactic stx`: a grind tactic sequence, or the macros then the elaborators of its
/// kind, the first to succeed winning (each failure recorded, the state restored between them).
pub fn eval_grind_tactic(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    crate::env::core_m_ops::check_system(
        core(t),
        lean_obj::LString::new("grind tactic execution"),
    )?;
    let opts = crate::env::core_m_ops::checked_options(core_ctx(t));
    let decl = crate::tactic_meta::grind_elab::runtime::stx_kind(&stx);
    profileit(t, "grind tactic execution", &opts, decl, stx, |t, stx| {
        with_ref_rec_depth_fresh_scope(t, stx, |t| eval_grind_tactic_body(t, stx))
    })
}

fn eval_grind_tactic_body(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    use lean_types::init::prelude::SyntaxView;
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => {
            if kind == N_NULL_KIND.get() {
                let args: Vec<Syntax> = args.iter().cloned().collect();
                return crate::tactic_meta::grind_elab::runtime::without_tactic_incrementality(
                    t,
                    true,
                    |t| {
                        with_tactic_info_context(t, stx, |t| {
                            for a in args {
                                eval_grind_tactic(t, a)?;
                            }
                            Ok(())
                        })
                    },
                );
            }
            let kind = kind.clone();
            let tag = slean_init::core_data::init::data::to_string::name::name_to_string(
                kind.clone(),
                true,
            );
            let stx_msg = stx.clone();
            crate::core::rt::trace::with_trace_node(
                t,
                N_ELAB_STEP.get(),
                crate::core::rt::trace::default_trace_result,
                move |_, _| Ok(crate::data::vocab::message_format::of_syntax(stx_msg)),
                |t| {
                    let env = meta(t).env();
                    let eval_fns: KeyedEntries = crate::env::keyed_decls_attribute::get_entries(
                        crate::lean_globals::lean::elab::tactic::grind::basic::GRIND_TAC_ELAB_ATTRIBUTE
                            .get(),
                        env.clone(),
                        &kind,
                    );
                    let macros: KeyedEntries = crate::env::keyed_decls_attribute::get_entries(
                        crate::lean_globals::lean::elab::util::MACRO_ATTRIBUTE.get(),
                        env,
                        &kind,
                    );
                    if matches!(eval_fns.view(), ListView::Nil)
                        && matches!(macros.view(), ListView::Nil)
                    {
                        return throw_error_at(
                            t,
                            stx,
                            m!(
                                "Grind tactic `",
                                crate::core::rt::message::of_name(&kind),
                                "` has not been implemented"
                            ),
                        );
                    }
                    let s = save_state(t)?;
                    expand_eval(t, stx, &s, &macros, &eval_fns, LArray::new())
                },
                true,
                tag.as_str(),
            )
        }
        SyntaxView::Missing => Ok(()),
        _ => throw_error(
            t,
            m!(
                "Unexpected grind tactic",
                crate::core::rt::message::indent_d(crate::data::vocab::message_format::of_syntax(
                    stx.clone()
                ))
            ),
        ),
    }
}

/// `throwExs failures`: the last failure's state restored (with its info) and its exception
/// rethrown, else "Unexpected syntax".
fn throw_exs(
    t: &mut GrindTacticM<'_>,
    stx: &Syntax,
    failures: &LArray<lean_types::lean::elab::tactic::grind::basic::EvalTacticFailure>,
) -> Res<()> {
    use lean_types::lean::elab::tactic::grind::basic::EvalTacticFailureApi;
    match failures.iter().last() {
        Some(fail) => {
            saved_state_restore(t, fail.state(), true)?;
            Err(fail.exception().clone())
        }
        None => throw_error_at(
            t,
            stx,
            m!(
                "Unexpected syntax",
                crate::core::rt::message::indent_d(crate::data::vocab::message_format::of_syntax(
                    stx.clone()
                ))
            ),
        ),
    }
}

/// `handleEx s failures ex k`: a tactic failure recorded (its state saved, `s` restored with its
/// info) and the next alternatives tried with `k`; an unsupported syntax just moves on; anything
/// else propagates.
fn handle_ex(
    t: &mut GrindTacticM<'_>,
    s: &SavedState,
    failures: LArray<lean_types::lean::elab::tactic::grind::basic::EvalTacticFailure>,
    ex: Exception,
    k: impl FnOnce(
        &mut GrindTacticM<'_>,
        LArray<lean_types::lean::elab::tactic::grind::basic::EvalTacticFailure>,
    ) -> Res<()>,
) -> Res<()> {
    use lean_types::lean::elab::tactic::grind::basic::{EvalTacticFailure, EvalTacticFailureApi};
    use lean_types::lean::exception::ExceptionView;
    match ex.view() {
        ExceptionView::Error { .. } => {
            let ex2 = ex.clone();
            crate::core::rt::trace::trace(t, N_ELAB_TACTIC_BACKTRACK.get(), || {
                crate::env::exception::to_message_data(ex2)
            })?;
            let saved = save_state(t)?;
            let failures = failures.push(EvalTacticFailure::mk(ex, saved));
            saved_state_restore(t, s, true)?;
            k(t, failures)
        }
        ExceptionView::Internal { id, .. } => {
            use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
            let unsupported =
                crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID.get();
            if id.idx() == unsupported.idx() {
                saved_state_restore(t, s, true)?;
                k(t, failures)
            } else if id.idx()
                == crate::lean_globals::lean::elab::exception::ABORT_TACTIC_EXCEPTION_ID
                    .get()
                    .idx()
            {
                let log = crate::tactic_meta::grind_elab::runtime::get_message_log(t);
                for msg in crate::data::vocab::message::to_list(&log).iter() {
                    use lean_types::lean::message::BaseMessageApi;
                    let data = msg.data().clone();
                    crate::core::rt::trace::trace(t, N_ELAB_TACTIC_BACKTRACK.get(), || data)?;
                }
                let saved = save_state(t)?;
                let failures = failures.push(EvalTacticFailure::mk(ex, saved));
                saved_state_restore(t, s, true)?;
                k(t, failures)
            } else {
                Err(ex)
            }
        }
    }
}

/// `withReader ({ · with elaborator := declName }) x` at `GrindTacticM`.
fn with_elaborator<R>(
    t: &mut GrindTacticM<'_>,
    decl: &lean_types::init::prelude::Name,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::elab::tactic::basic::ContextApi as TacticContextApi2;
    let c = t.ctx().clone();
    let tc = c.to_context().clone().with_elaborator(decl.clone());
    let c = c.with_to_context(tc);
    with_ctx(t, &c, x)
}

/// `expandEval s macros evalFns failures`: the macros in turn (each expansion elaborated as a
/// grind tactic), then the elaborators.
fn expand_eval(
    t: &mut GrindTacticM<'_>,
    stx: &Syntax,
    s: &SavedState,
    macros: &KeyedEntries,
    eval_fns: &KeyedEntries,
    failures: LArray<lean_types::lean::elab::tactic::grind::basic::EvalTacticFailure>,
) -> Res<()> {
    use lean_types::lean::keyed_decls_attribute::{AttributeEntryApi, OLeanEntryApi};
    let (mac, ms) = match macros.view() {
        ListView::Nil => return eval(t, stx, s, eval_fns, failures),
        ListView::Cons { head, tail } => (head.clone(), tail.clone()),
    };
    let decl_name = mac.to_o_lean_entry().decl_name().clone();
    try_catch(
        t,
        |t| {
            with_elaborator(t, &decl_name, |t| {
                with_tactic_info_context(t, stx, |t| {
                    // `adaptMacro m.value stx`
                    let x =
                        Closure::from_obj(mac.value().clone()).apply(vec![stx.clone().into_obj()]);
                    // `liftMacroM` (GrindTacticM's instances are TermElabM's, lifted).
                    let stx2 = crate::elab::term::term_elab_m::lift_macro_m_spec(
                        crate::tactic_meta::grind_elab::runtime::term(t),
                        x,
                    )?;
                    eval_grind_tactic(t, Syntax::from_obj(stx2))
                })
            })
        },
        |t, ex| {
            handle_ex(t, s, failures, ex, |t, failures| {
                expand_eval(t, stx, s, &ms, eval_fns, failures)
            })
        },
    )
}

/// `eval s evalFns failures`: the elaborators of the kind in turn, until one succeeds.
fn eval(
    t: &mut GrindTacticM<'_>,
    stx: &Syntax,
    s: &SavedState,
    eval_fns: &KeyedEntries,
    failures: LArray<lean_types::lean::elab::tactic::grind::basic::EvalTacticFailure>,
) -> Res<()> {
    use lean_types::lean::keyed_decls_attribute::{AttributeEntryApi, OLeanEntryApi};
    let (eval_fn, rest) = match eval_fns.view() {
        ListView::Nil => return throw_exs(t, stx, &failures),
        ListView::Cons { head, tail } => (head.clone(), tail.clone()),
    };
    let decl_name = eval_fn.to_o_lean_entry().decl_name().clone();
    let f = Closure::from_obj(eval_fn.value().clone());
    try_catch(
        t,
        |t| {
            crate::tactic_meta::grind_elab::runtime::without_tactic_incrementality(t, true, |t| {
                with_elaborator(t, &decl_name, |t| {
                    with_tactic_info_context(t, stx, |t| {
                        f.call(t, vec![stx.clone().into_obj()])
                            .map(drop)
                            .map_err(Exception::from_obj)
                    })
                })
            })
        },
        |t, ex| {
            handle_ex(t, s, failures, ex, |t, failures| {
                eval(t, stx, s, &rest, failures)
            })
        },
    )
}

/// `throwNoGoalsToBeSolved`.
pub fn throw_no_goals_to_be_solved<T>(t: &mut GrindTacticM<'_>) -> Res<T> {
    throw_error(t, m!("No goals to be solved"))
}

/// `focus k`: `k` with the first unsolved goal as the only goal, the rest appended after.
pub fn focus<R>(
    t: &mut GrindTacticM<'_>,
    k: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    let gs = get_unsolved_goals(t)?;
    let (goal, rest) = match gs.view() {
        ListView::Nil => return throw_no_goals_to_be_solved(t),
        ListView::Cons { head, tail } => (head.clone(), tail.clone()),
    };
    set_goals(t, List::cons(goal, List::nil()))?;
    let a = k(t)?;
    let gs2 = get_unsolved_goals(t)?;
    set_goals(t, append(&gs2, rest))?;
    Ok(a)
}

/// `xs ++ ys`.
fn append<T: Value + Clone>(xs: &List<T>, ys: List<T>) -> List<T> {
    let v: Vec<T> = xs.iter().cloned().collect();
    v.into_iter().rev().fold(ys, |acc, x| List::cons(x, acc))
}

/// `Grind.tryCatch x h`: the non-backtracking `try`/`catch`.
pub fn try_catch_grind<R>(
    t: &mut GrindTacticM<'_>,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
    h: impl FnOnce(&mut GrindTacticM<'_>, Exception) -> Res<R>,
) -> Res<R> {
    try_catch(t, |t| x(t), |t, e| h(t, e))
}

/// `Grind.tryCatchRestore x h`, the `MonadExcept Exception GrindTacticM` instance: the state
/// saved before `x` is restored (without info) before `h` runs.
pub fn try_catch_restore<R>(
    t: &mut GrindTacticM<'_>,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
    h: impl FnOnce(&mut GrindTacticM<'_>, Exception) -> Res<R>,
) -> Res<R> {
    let b = save_state(t)?;
    try_catch(
        t,
        |t| x(t),
        |t, e| {
            saved_state_restore(t, &b, false)?;
            h(t, e)
        },
    )
}

/// `withoutRecover x`.
pub fn without_recover<R>(
    t: &mut GrindTacticM<'_>,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> R,
) -> R {
    let c = t.ctx().clone();
    let tc = c.to_context().clone().with_recover(false);
    let c = c.with_to_context(tc);
    with_ctx(t, &c, x)
}

/// `throwOrLogErrorAt ref msg`: logged when error recovery is on.
pub fn throw_or_log_error_at(t: &mut GrindTacticM<'_>, r: &Syntax, msg: MessageData) -> Res<()> {
    if t.ctx().to_context().recover() {
        crate::core::rt::log::log_error_at(t, r, msg)
    } else {
        throw_error_at(t, r, msg)
    }
}

/// `throwOrLogError msg`.
pub fn throw_or_log_error(t: &mut GrindTacticM<'_>, msg: MessageData) -> Res<()> {
    let r = core_ctx(t).r#ref().clone();
    throw_or_log_error_at(t, &r, msg)
}

/// `Grind.orElse x y` (`x <|> y`): `x` without recovery, backtracking to `y` on failure.
pub fn or_else<R>(
    t: &mut GrindTacticM<'_>,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
    y: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    try_catch_restore(t, |t| without_recover(t, x), |t, _| y(t))
}

/// `saveTacticInfoForToken stx`: the tactic state at `stx` when it has a position.
pub fn save_tactic_info_for_token(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    if slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false)
        .get()
        .is_some()
    {
        with_tactic_info_context(t, stx, |_| Ok(()))?;
    }
    Ok(())
}

/// The export of `saveTacticInfoForToken`.
pub fn entry_save_tactic_info_for_token(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    save_tactic_info_for_token(t, &stx)
}

/// `withMacroExpansion beforeStx afterStx x`: `x` with the expansion on the macro stack.
pub fn with_macro_expansion<R>(
    t: &mut GrindTacticM<'_>,
    before: &Syntax,
    after: &Syntax,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    let (b, a) = (before.clone(), after.clone());
    with_macro_expansion_info(t, before, after, move |t| {
        let tc = t.inner().ctx().clone();
        let stack = List::cons(MacroStackElem::mk(b, a), tc.macro_stack().clone());
        let tc = tc.with_macro_stack(stack);
        with_term_ctx(t, &tc, x)
    })
}

/// `getMainGoal`: the first consistent goal (the inconsistent ones before it are dropped).
pub fn get_main_goal(t: &mut GrindTacticM<'_>) -> Res<Goal> {
    let gs = get_goals(t)?;
    get_main_goal_loop(t, gs)
}

/// `getMainGoal.loop goals`.
pub fn get_main_goal_loop(t: &mut GrindTacticM<'_>, mut gs: List<Goal>) -> Res<Goal> {
    loop {
        let (goal, rest) = match gs.view() {
            ListView::Nil => return throw_no_goals_to_be_solved(t),
            ListView::Cons { head, tail } => (head.clone(), tail.clone()),
        };
        if goal.to_goal_state().inconsistent() {
            gs = rest;
            continue;
        }
        // `setGoals (goal :: goals)` rebuilds the list it matched: the list itself.
        set_goals(t, gs)?;
        return Ok(goal);
    }
}

/// `withMainContext x`: `x` in the main goal's local context and instances.
pub fn with_main_context<R>(
    t: &mut GrindTacticM<'_>,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    let g = get_main_goal(t)?;
    with_mvar_context(t, g.mvar_id(), x)
}

/// `tryTactic? tac`: `none`, and the state before, when `tac` fails.
pub fn try_tactic_q<R>(
    t: &mut GrindTacticM<'_>,
    tac: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<Option<R>> {
    try_catch_restore(t, |t| tac(t).map(Some), |_, _| Ok(None))
}

/// `tryTactic tac`: whether `tac` succeeded (its state undone when it failed).
pub fn try_tactic<R>(
    t: &mut GrindTacticM<'_>,
    tac: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<bool> {
    try_catch_restore(t, |t| tac(t).map(|_| true), |_, _| Ok(false))
}

/// `withGTransparency k` at `GrindM`: `k` at reducible transparency when `Config.reducible`,
/// default otherwise.
fn with_g_transparency<R>(g: &mut GrindM<'_>, k: impl FnOnce(&mut GrindM<'_>) -> Res<R>) -> Res<R> {
    use crate::meta::basic::TransparencyMode;
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let reducible = g.inner().ctx().config().reducible();
    let mode = if reducible {
        TransparencyMode::Reducible
    } else {
        TransparencyMode::Default
    };
    let m = g.inner().inner().inner();
    if m.transparency() == mode {
        return k(g);
    }
    let keyed = crate::meta::basic_state::exports::config_with_key_set_transparency(
        lean_types::init::meta_types::TransparencyMode::from_repr(mode as u8),
        m.ctx().keyed_config().clone(),
    );
    let ctx = m.ctx().clone().with_keyed_config(keyed);
    let mut g2 = g.map_inner(|gl| gl.map_inner(|sym| sym.map_inner(|meta| meta.rebind(&ctx))));
    k(&mut g2)
}

/// `liftGrindM k`: `k` run on this layer's grind and Sym states (with grind's transparency),
/// which are written back when it succeeds.
pub fn lift_grind_m<R>(
    t: &mut GrindTacticM<'_>,
    k: impl FnOnce(&mut GrindM<'_>) -> Res<R>,
) -> Res<R> {
    let c = t.ctx().clone();
    let s = get(t);
    let meta = meta(t);
    let ((r, grind_state), sym_state) =
        Layer::run(c.sctx(), s.sym_state().clone(), meta.reborrow(), |sym| {
            Layer::run(c.ctx(), s.grind_state().clone(), sym.reborrow(), |gl| {
                let mut g = ReaderLayer::new(c.methods(), gl.reborrow());
                with_g_transparency(&mut g, k)
            })
        });
    let a = r?;
    modify(t, move |s| {
        s.with_grind_state(grind_state).with_sym_state(sym_state)
    });
    Ok(a)
}

/// `liftSymM k`.
pub fn lift_sym_m<R>(t: &mut GrindTacticM<'_>, k: impl FnOnce(&mut SymM<'_>) -> Res<R>) -> Res<R> {
    lift_grind_m(t, |g| k(g.inner_mut().inner_mut()))
}

/// `ensureSym`: fails outside `sym =>` mode.
pub fn ensure_sym(t: &mut GrindTacticM<'_>) -> Res<()> {
    if !t.ctx().sym() {
        return throw_error(t, m!("tactic is only available in `sym =>` mode"));
    }
    Ok(())
}

/// `replaceMainGoal goals`: the main goal replaced by the consistent `goals`.
pub fn replace_main_goal(t: &mut GrindTacticM<'_>, gs: List<Goal>) -> Res<()> {
    let kept: Vec<Goal> = gs
        .iter()
        .filter(|g| !g.to_goal_state().inconsistent())
        .cloned()
        .collect();
    let cur = get_goals(t)?;
    let rest = match cur.view() {
        ListView::Nil => return throw_no_goals_to_be_solved(t),
        ListView::Cons { tail, .. } => tail.clone(),
    };
    let new = append(&List::from_vec(kept), rest);
    modify(t, move |s| s.with_goals(new));
    Ok(())
}

/// `liftGoalM k`: `k` on the main goal, which it replaces.
pub fn lift_goal_m<R>(
    t: &mut GrindTacticM<'_>,
    k: impl FnOnce(&mut GoalM<'_>) -> Res<R>,
) -> Res<R> {
    let goal = get_main_goal(t)?;
    let (a, goal) = lift_grind_m(t, |g| goal_m_run(g, goal, k))?;
    replace_main_goal(t, List::cons(goal, List::nil()))?;
    Ok(a)
}

/// `liftActionCore a`: the action on the main goal, failing when it does not apply.
pub fn lift_action_core(t: &mut GrindTacticM<'_>, a: &Closure) -> Res<LiftActionCoreResult> {
    let goal = get_main_goal(t)?;
    let ka = Closure::from_monadic_fn::<GrindFamily>(1, |g, _| {
        let r: Res<()> = crate::tactic::meta::tactic::util::throw_error(
            g.inner_mut().inner_mut().inner_mut(),
            m!("tactic is not applicable"),
        );
        r.map(|_| Obj::boxed(0)).map_err(|e| e.into_obj())
    });
    let kp = Closure::from_monadic_fn::<GrindFamily>(1, |_, mut args| {
        let goal = Goal::from_obj(args.remove(0));
        Ok(ActionResult::stuck(List::cons(goal, List::nil())).into_obj())
    });
    let r = lift_grind_m(t, |g| {
        a.call(g, vec![goal.into_obj(), ka.into_obj(), kp.into_obj()])
            .map(ActionResult::from_obj)
            .map_err(Exception::from_obj)
    })?;
    match r.view() {
        ActionResultView::Closed { .. } => {
            replace_main_goal(t, List::nil())?;
            Ok(LiftActionCoreResult::Closed)
        }
        ActionResultView::Stuck { gs } => {
            replace_main_goal(t, gs.clone())?;
            Ok(LiftActionCoreResult::Subgoals)
        }
    }
}

/// The export of `liftActionCore` (the action owned).
pub fn entry_lift_action_core(t: &mut GrindTacticM<'_>, a: Obj) -> Res<LiftActionCoreResult> {
    lift_action_core(t, &Closure::from_obj(a))
}

/// `liftAction a`.
pub fn lift_action(t: &mut GrindTacticM<'_>, a: &Closure) -> Res<()> {
    lift_action_core(t, a).map(drop)
}

/// The export of `liftAction` (the action owned).
pub fn entry_lift_action(t: &mut GrindTacticM<'_>, a: Obj) -> Res<()> {
    lift_action(t, &Closure::from_obj(a))
}

/// `done`: reports the unsolved goals (admitting them) and aborts when there are any.
pub fn done(t: &mut GrindTacticM<'_>) -> Res<()> {
    prune_solved_goals(t)?;
    let gs = get_goals(t)?;
    if matches!(gs.view(), ListView::Nil) {
        return Ok(());
    }
    let params = t.ctx().params().clone();
    let gs2 = gs.clone();
    let results = lift_grind_m(t, move |g| {
        let mut rs = Vec::new();
        for goal in gs2.iter() {
            rs.push(crate::grind::main_run::mk_result(
                g,
                &params,
                lean_types::Option::some(goal.clone()),
            )?);
        }
        Ok(rs)
    })?;
    let mut msgs = Vec::new();
    for r in results {
        msgs.push(crate::grind::main_result::entry_result_to_message_data(
            meta(t),
            r,
        )?);
    }
    let msg = crate::data::vocab::message::message_join_sep(List::from_vec(msgs), m!("\n\n"));
    let msg = MessageData::tagged(
        TACTIC_UNSOLVED_GOALS.get().clone(),
        m!("unsolved goals\n", msg),
    );
    crate::core::rt::log::log_error(t, msg)?;
    for goal in gs.iter() {
        crate::tactic::elab::tactic::basic::admit_goal(meta(t), goal.mvar_id(), true)?;
    }
    Err(Exception::internal(
        crate::lean_globals::lean::elab::exception::ABORT_TACTIC_EXCEPTION_ID
            .get()
            .clone(),
        KVMap::mk(List::nil()),
    ))
}

/// `focusAndDone tactic`: `tactic` on the first unsolved goal, which it must close.
pub fn focus_and_done<R>(
    t: &mut GrindTacticM<'_>,
    tactic: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    focus(t, |t| {
        let a = tactic(t)?;
        done(t)?;
        Ok(a)
    })
}

/// `closeUsingOrAdmit tac`: the main goal closed by `tac`; on failure with recovery on, the error
/// is logged and the goal admitted.
pub fn close_using_or_admit(
    t: &mut GrindTacticM<'_>,
    tac: impl FnOnce(&mut GrindTacticM<'_>) -> Res<()>,
) -> Res<()> {
    let gs = get_unsolved_goals(t)?;
    let (goal, rest) = match gs.view() {
        ListView::Nil => return throw_no_goals_to_be_solved(t),
        ListView::Cons { head, tail } => (head.clone(), tail.clone()),
    };
    try_catch_runtime(
        t,
        |t| focus_and_done(t, tac),
        |t, ex| {
            if t.ctx().to_context().recover() {
                log_exception(t, ex)?;
                crate::tactic::elab::tactic::basic::admit_goal(meta(t), goal.mvar_id(), true)?;
                set_goals(t, rest)
            } else {
                Err(ex)
            }
        },
    )
}

/// `GrindTacticM.run x ctx s` from `TermElabM`: `x`'s result and final state.
pub fn grind_tactic_m_run<R>(
    m: &mut lean_types::monad::TermM<'_>,
    ctx: &lean_types::lean::elab::tactic::grind::basic::Context,
    s: State,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<(R, State)> {
    let (r, s) = Layer::run(ctx, s, m.reborrow(), |l| x(&mut l.reborrow()));
    r.map(|a| (a, s))
}

/// The entries taking a `GrindTacticM α` closure: the Lean closure run on the handle.
pub mod exports {
    use super::*;

    /// Runs a `GrindTacticM α` closure.
    fn run(t: &mut GrindTacticM<'_>, x: &Closure) -> Res<Obj> {
        x.call(t, vec![]).map_err(Exception::from_obj)
    }

    /// `withTacticInfoContext stx x`.
    pub fn with_tactic_info_context(t: &mut GrindTacticM<'_>, stx: Syntax, x: Obj) -> Res<Obj> {
        let x = Closure::from_obj(x);
        super::with_tactic_info_context(t, &stx, |t| run(t, &x))
    }

    /// `throwNoGoalsToBeSolved`.
    pub fn throw_no_goals_to_be_solved(t: &mut GrindTacticM<'_>) -> Res<Obj> {
        super::throw_no_goals_to_be_solved(t)
    }

    /// `Grind.tryCatch x h`.
    pub fn try_catch(t: &mut GrindTacticM<'_>, x: Obj, h: Obj) -> Res<Obj> {
        let (x, h) = (Closure::from_obj(x), Closure::from_obj(h));
        super::try_catch_grind(
            t,
            |t| run(t, &x),
            |t, e| h.call(t, vec![e.into_obj()]).map_err(Exception::from_obj),
        )
    }

    /// `Grind.orElse x y` (`y` takes `()`).
    pub fn or_else(t: &mut GrindTacticM<'_>, x: Obj, y: Obj) -> Res<Obj> {
        let (x, y) = (Closure::from_obj(x), Closure::from_obj(y));
        super::or_else(
            t,
            |t| run(t, &x),
            |t| y.call(t, vec![Obj::boxed(0)]).map_err(Exception::from_obj),
        )
    }

    /// `withMacroExpansion beforeStx afterStx x`.
    pub fn with_macro_expansion(
        t: &mut GrindTacticM<'_>,
        before: Syntax,
        after: Syntax,
        x: Obj,
    ) -> Res<Obj> {
        let x = Closure::from_obj(x);
        super::with_macro_expansion(t, &before, &after, |t| run(t, &x))
    }

    /// `adaptExpander exp stx`: `stx` expanded by `exp`, the expansion evaluated on the macro
    /// stack.
    pub fn adapt_expander(t: &mut GrindTacticM<'_>, exp: Obj, stx: Syntax) -> Res<()> {
        let exp = Closure::from_obj(exp);
        let stx2 = Syntax::from_obj(
            exp.call(t, vec![stx.clone().into_obj()])
                .map_err(Exception::from_obj)?,
        );
        let s2 = stx2.clone();
        super::with_macro_expansion(t, &stx, &stx2, move |t| super::eval_grind_tactic(t, s2))
    }

    /// `GrindTacticM.run x ctx s` from `TermElabM`.
    pub fn grind_tactic_m_run(
        m: &mut lean_types::monad::TermM<'_>,
        x: Obj,
        ctx: lean_types::lean::elab::tactic::grind::basic::Context,
        s: State,
    ) -> Res<lean_types::Prod<Obj, State>> {
        let x = Closure::from_obj(x);
        let (r, s) = super::grind_tactic_m_run(m, &ctx, s, |t| run(t, &x))?;
        Ok(lean_types::Prod::new(r, s))
    }

    /// `focus k`.
    pub fn focus(t: &mut GrindTacticM<'_>, k: Obj) -> Res<Obj> {
        let k = Closure::from_obj(k);
        super::focus(t, |t| run(t, &k))
    }

    /// `withoutRecover x`.
    pub fn without_recover(t: &mut GrindTacticM<'_>, x: Obj) -> Res<Obj> {
        let x = Closure::from_obj(x);
        super::without_recover(t, |t| run(t, &x))
    }

    /// `withMainContext x`.
    pub fn with_main_context(t: &mut GrindTacticM<'_>, x: Obj) -> Res<Obj> {
        let x = Closure::from_obj(x);
        super::with_main_context(t, |t| run(t, &x))
    }

    /// `tryTactic? tac`.
    pub fn try_tactic_q(t: &mut GrindTacticM<'_>, tac: Obj) -> Res<lean_types::Option<Obj>> {
        let tac = Closure::from_obj(tac);
        super::try_tactic_q(t, |t| run(t, &tac)).map(lean_types::Option::from_option)
    }

    /// `tryTactic tac`.
    pub fn try_tactic(t: &mut GrindTacticM<'_>, tac: Obj) -> Res<bool> {
        let tac = Closure::from_obj(tac);
        super::try_tactic(t, |t| run(t, &tac))
    }

    /// `liftGrindM k`.
    pub fn lift_grind_m(t: &mut GrindTacticM<'_>, k: Obj) -> Res<Obj> {
        let k = Closure::from_obj(k);
        super::lift_grind_m(t, |g| k.call(g, vec![]).map_err(Exception::from_obj))
    }

    /// `liftSymM k`.
    pub fn lift_sym_m(t: &mut GrindTacticM<'_>, k: Obj) -> Res<Obj> {
        let k = Closure::from_obj(k);
        super::lift_sym_m(t, |s| k.call(s, vec![]).map_err(Exception::from_obj))
    }

    /// `liftGoalM k`.
    pub fn lift_goal_m(t: &mut GrindTacticM<'_>, k: Obj) -> Res<Obj> {
        let k = Closure::from_obj(k);
        super::lift_goal_m(t, |g| k.call(g, vec![]).map_err(Exception::from_obj))
    }

    /// `focusAndDone tactic`.
    pub fn focus_and_done(t: &mut GrindTacticM<'_>, tactic: Obj) -> Res<Obj> {
        let tactic = Closure::from_obj(tactic);
        super::focus_and_done(t, |t| run(t, &tactic))
    }

    /// `closeUsingOrAdmit tac`.
    pub fn close_using_or_admit(t: &mut GrindTacticM<'_>, tac: Obj) -> Res<()> {
        let tac = Closure::from_obj(tac);
        super::close_using_or_admit(t, |t| run(t, &tac).map(drop))
    }
}

/// `GoalM.run goal x` (Grind/Types.lean): `x` from the goal, under the goal's local context.
pub fn goal_m_run<R>(
    g: &mut GrindM<'_>,
    goal: Goal,
    x: impl FnOnce(&mut GoalM<'_>) -> Res<R>,
) -> Res<(R, Goal)> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let mvar_id = goal.mvar_id().clone();
    let meta = g.inner_mut().inner_mut().inner_mut();
    let d = meta.get_mvar_decl(&mvar_id)?;
    let ctx = crate::core::rt::core_m::copy_of(meta.ctx())
        .with_lctx(d.lctx().clone())
        .with_local_instances(d.local_instances().clone());
    let mut g2 = g.map_inner(|gctx| gctx.map_inner(|sym| sym.map_inner(|meta| meta.rebind(&ctx))));
    let (r, goal) = StateLayer::run(goal, g2.reborrow(), |sl| x(&mut sl.reborrow()));
    r.map(|a| (a, goal))
}

/// `({} : Cache)`: empty backward-rule maps and simp/dsimp state caches.
pub fn empty_cache() -> lean_types::lean::elab::tactic::grind::basic::Cache {
    use lean_containers::{HashMapExt, PersistentHashMapExt};
    use lean_types::lean::elab::tactic::grind::basic::{Cache, CacheApi};
    let phm = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            lean_types::init::prelude::Name,
            Obj,
        >::empty()
        .into_obj()
    };
    let hm = || {
        lean_types::lean_std::data::hash_map::basic::HashMap::<lean_types::init::prelude::Name, Obj>::empty().into_obj()
    };
    Cache::mk(phm(), phm(), Value::from_obj(hm()), Value::from_obj(hm()))
}

/// `mkEvalTactic' elaborator params sym`: the evaluator `grind` runs `grind => ...` steps with
/// (from its own search), in the elaboration context of this call (changes to its `Term.State`
/// are discarded). The evaluator is stored in grind's methods, so the Lean values it uses are the
/// closure's own fixed arguments (spec 003 FR13).
pub fn mk_eval_tactic_prime(
    m: &mut lean_types::monad::TermM<'_>,
    elaborator: lean_types::init::prelude::Name,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    sym: bool,
) -> Res<Closure> {
    let term_state = m.with_state(|s| s.clone());
    let term_ctx = m.ctx().clone();
    Ok(Closure::from_monadic_fn_with::<GrindFamily>(
        crate::tactic_meta::grind_elab::runtime::pack_captures(vec![
            elaborator.into_obj(),
            params.into_obj(),
            term_state.into_obj(),
            term_ctx.into_obj(),
        ]),
        2,
        move |g, caps, mut args| {
            let caps = crate::tactic_meta::grind_elab::runtime::unpack_captures(caps);
            let stx = Syntax::from_obj(args.pop().unwrap_or_else(|| unreachable!("two arguments")));
            let goal = Goal::from_obj(args.pop().unwrap_or_else(|| unreachable!("two arguments")));
            eval_tactic_at(g, &caps, sym, goal, stx)
                .map(|gs| gs.into_obj())
                .map_err(|e| e.into_obj())
        },
    ))
}

/// The body of `mkEvalTactic'`'s evaluator on `goal` and the step `stx`; `caps` are its
/// elaborator name, parameters, `Term.State` and `Term.Context`.
fn eval_tactic_at(
    g: &mut GrindM<'_>,
    caps: &[Obj],
    sym: bool,
    goal: Goal,
    stx: Syntax,
) -> Res<List<Goal>> {
    use lean_types::lean::elab::tactic::grind::basic::{
        Context as GtContext, ContextApi as GtContextApi, State as GtState, StateApi as GtStateApi,
    };
    let elab = lean_types::init::prelude::Name::cast_ref(&caps[0]).clone();
    let prms = lean_types::lean::meta::tactic::grind::main::Params::cast_ref(&caps[1]).clone();
    let term_state =
        lean_types::lean::elab::term::term_elab_m::TermState::cast_ref(&caps[2]).clone();
    let term_ctx = lean_types::lean::elab::term::term_elab_m::Context::cast_ref(&caps[3]);
    let methods = crate::grind::action::get_methods(g)?;
    let grind_ctx = g.inner().ctx().clone();
    let sym_ctx = g.inner().inner().ctx().clone();
    let grind_state = g.inner().with_state(|s| s.clone());
    let sym_state = g.inner().inner().with_state(|s| s.clone());
    let meta = g.inner_mut().inner_mut().inner_mut();
    // `Term.TermElabM.run' (ctx := termCtx) (s := termState)`
    let (r, _) = Layer::run(term_ctx, term_state, meta.reborrow(), move |tm| {
        let ctx = GtContext::mk(
            lean_types::lean::elab::tactic::basic::Context::mk(elab, false),
            grind_ctx,
            sym_ctx,
            methods,
            prms,
            sym,
        );
        let s = GtState::mk(
            sym_state,
            grind_state,
            List::cons(goal, List::nil()),
            empty_cache(),
        );
        let ((), s) = grind_tactic_m_run(&mut tm.reborrow(), &ctx, s, move |t| {
            eval_grind_tactic(t, stx)?;
            prune_solved_goals(t)
        })?;
        Ok((
            s.goals().clone(),
            s.grind_state().clone(),
            s.sym_state().clone(),
        ))
    });
    let (subgoals, grind_state2, sym_state2) = r?;
    g.inner_mut().state().set(grind_state2);
    g.inner_mut().inner_mut().state().set(sym_state2);
    Ok(subgoals)
}

/// `mkEvalTactic params sym`.
pub fn mk_eval_tactic(
    t: &mut lean_types::monad::TacticM<'_>,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    sym: bool,
) -> Res<Closure> {
    use lean_types::lean::elab::tactic::basic::ContextApi;
    let elaborator = t.ctx().elaborator().clone();
    mk_eval_tactic_prime(t.inner_mut(), elaborator, params, sym)
}

/// `GrindTacticM.runAtGoal mvarId params k sym`: grind's search state at `mvarId` (introduced and
/// asserted, or preprocessed in `sym` mode), then `k` from it.
pub fn grind_tactic_m_run_at_goal<R>(
    t: &mut lean_types::monad::TacticM<'_>,
    mvar_id: MVarId,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    k: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
    sym: bool,
) -> Res<(R, State)> {
    use lean_types::init::grind::config::ConfigApi;
    use lean_types::lean::elab::tactic::grind::basic::{
        Context as GtContext, ContextApi as GtContextApi, State as GtState, StateApi as GtStateApi,
    };
    use lean_types::lean::meta::tactic::grind::main::ParamsApi;
    use lean_types::lean::meta::tactic::grind::types::{
        ActionResultView, ContextApi as GrindContextApi, GoalApi, GoalStateApi,
    };
    let eval_tactic = mk_eval_tactic(t, params.clone(), sym)?;
    let params2 = params
        .clone()
        .with_config(params.config().clone().with_use_sorry(false));
    let config = params.config().clone();
    let k0 = Closure::from_monadic_fn_with::<GrindFamily>(
        vec![config.into_obj()],
        1,
        move |g, caps, mut args| {
            let config = lean_types::init::grind::config::Config::cast_ref(&caps[0]);
            let goal = Goal::from_obj(args.remove(0));
            let r: Res<Obj> = (|| {
                let goals = if sym {
                    if goal.to_goal_state().inconsistent() {
                        List::nil()
                    } else {
                        let mvar_id = crate::sym::util::preprocess_mvar(
                            g.inner_mut().inner_mut(),
                            goal.mvar_id().clone(),
                        )?;
                        List::cons(goal.with_mvar_id(mvar_id), List::nil())
                    }
                } else {
                    let a = crate::tactic_meta::grind_elab::builtin_tactic::action(
                        |g, goal, kna, kp| {
                            let intros = crate::tactic_meta::grind_elab::builtin_tactic::action(
                                |g, goal, kna, kp| {
                                    crate::grind::action::entry_intros(
                                        g,
                                        lean_obj::Nat::small(0),
                                        goal,
                                        kna,
                                        kp,
                                    )
                                },
                            );
                            let assert_all =
                                crate::tactic_meta::grind_elab::builtin_tactic::assert_all_action();
                            crate::grind::action::entry_and_then(
                                g,
                                intros.into_obj(),
                                assert_all.into_obj(),
                                goal,
                                kna,
                                kp,
                            )
                        },
                    );
                    let r = crate::grind::action::entry_run(g, goal, a.into_obj())?;
                    match r.view() {
                        ActionResultView::Closed { .. } => List::nil(),
                        ActionResultView::Stuck { gs } => gs.clone(),
                        _ => unreachable!("an ActionResult"),
                    }
                };
                let methods = crate::grind::action::get_methods(g)?;
                // Restore the original configuration.
                let ctx = g.inner().ctx().clone().with_config(config.clone());
                let sctx = g.inner().inner().ctx().clone();
                let grind_state = g.inner().with_state(|s| s.clone());
                let sym_state = g.inner().inner().with_state(|s| s.clone());
                let st = GtState::mk(sym_state, grind_state, goals, empty_cache());
                Ok(lean_types::Prod::new(
                    methods,
                    lean_types::Prod::new(ctx, lean_types::Prod::new(sctx, st)),
                )
                .into_obj())
            })();
            r.map_err(|e| e.into_obj())
        },
    );
    let r: lean_types::Prod<
        lean_types::lean::meta::tactic::grind::types::Methods,
        lean_types::Prod<
            lean_types::lean::meta::tactic::grind::types::Context,
            lean_types::Prod<lean_types::lean::meta::sym::sym_m::Context, GtState>,
        >,
    > = ::lean_obj::retype(crate::grind::main_run::run_at_goal(
        t.inner_mut().inner_mut(),
        mvar_id,
        params2,
        k0.into_obj(),
        lean_types::Option::some(eval_tactic.into_obj()),
    )?);
    let methods = r.fst().clone();
    let ctx = r.snd().fst().clone();
    let sctx = r.snd().snd().fst().clone();
    let state = r.snd().snd().snd().clone();
    let tctx = t.ctx().clone();
    let c = GtContext::mk(tctx, ctx, sctx, methods, params, sym);
    grind_tactic_m_run(t.inner_mut(), &c, state, k)
}

/// The export of `mkEvalTactic'` (the evaluator as its closure object).
pub fn entry_mk_eval_tactic_prime(
    m: &mut lean_types::monad::TermM<'_>,
    elaborator: lean_types::init::prelude::Name,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    sym: bool,
) -> Res<Obj> {
    mk_eval_tactic_prime(m, elaborator, params, sym).map(|c| c.into_obj())
}

/// The export of `mkEvalTactic`.
pub fn entry_mk_eval_tactic(
    t: &mut lean_types::monad::TacticM<'_>,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    sym: bool,
) -> Res<Obj> {
    mk_eval_tactic(t, params, sym).map(|c| c.into_obj())
}

/// The export of `GrindTacticM.runAtGoal`: `k` is the Lean closure.
pub fn entry_grind_tactic_m_run_at_goal(
    t: &mut lean_types::monad::TacticM<'_>,
    mvar_id: MVarId,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    k: Obj,
    sym: bool,
) -> Res<lean_types::Prod<Obj, State>> {
    let k = Closure::from_obj(k);
    let (a, s) = grind_tactic_m_run_at_goal(
        t,
        mvar_id,
        params,
        |gt| k.call(gt, vec![]).map_err(Exception::from_obj),
        sym,
    )?;
    Ok(lean_types::Prod::new(a, s))
}

/// A `GrindTacticM` action given as a closure, run on this handle.
fn run_action(t: &mut GrindTacticM<'_>, x: &Obj, args: Vec<Obj>) -> Res<Obj> {
    Closure::cast_ref(x)
        .call(t, args)
        .map_err(Exception::from_obj)
}

/// The export of `Grind.tryCatchRestore x h` (the actions given as closures).
pub fn entry_try_catch_restore(t: &mut GrindTacticM<'_>, x: Obj, h: Obj) -> Res<Obj> {
    try_catch_restore(
        t,
        |t| run_action(t, &x, Vec::new()),
        |t, e| run_action(t, &h, vec![e.into_obj()]),
    )
}

/// The eight `GrindTacticM` state slots a compiled lambda receives, owned again, followed by the
/// world token, as arguments for applying a `GrindTacticM` closure.
#[allow(clippy::too_many_arguments)]
fn slot_args(s: [&Obj; 8]) -> Vec<Obj> {
    let mut v: Vec<Obj> = s.iter().map(|o| (*o).clone()).collect();
    v.push(Obj::boxed(0));
    v
}

/// `instMonadGrindTacticM`'s `pure` (`i.pure` of the `ReaderT` monad over `StateRefT'`): the value.
#[allow(clippy::too_many_arguments)]
pub fn inst_monad_lam_0(
    a: Obj,
    _: &Obj,
    _: &Obj,
    _: &Obj,
    _: &Obj,
    _: &Obj,
    _: &Obj,
    _: &Obj,
    _: &Obj,
) -> Obj {
    lean_obj::closure::est_out(Ok(a))
}

/// `instMonadGrindTacticM`'s `bind` (`i.bind`): `x`, then `f` on its value.
#[allow(clippy::too_many_arguments)]
pub fn inst_monad_lam_1(
    x: Obj,
    f: Obj,
    s1: &Obj,
    s2: &Obj,
    s3: &Obj,
    s4: &Obj,
    s5: &Obj,
    s6: &Obj,
    s7: &Obj,
    s8: &Obj,
) -> Obj {
    let args = slot_args([s1, s2, s3, s4, s5, s6, s7, s8]);
    match lean_obj::closure::decode_est_out(Closure::cast_ref(&x).apply(args.clone())) {
        Ok(a) => {
            let mut fa = vec![a];
            fa.extend(args);
            Closure::cast_ref(&f).apply(fa)
        }
        Err(e) => lean_obj::closure::est_out(Err(e)),
    }
}

/// `instMonadBacktrackSavedStateGrindTacticM`'s `restoreState b := b.restore` (`restoreInfo :=
/// false`), through `SavedState.restore`'s export.
#[allow(clippy::too_many_arguments)]
pub fn inst_monad_backtrack_lam_0(
    b: Obj,
    s1: &Obj,
    s2: &Obj,
    s3: &Obj,
    s4: &Obj,
    s5: &Obj,
    s6: &Obj,
    s7: &Obj,
    s8: &Obj,
) -> Obj {
    let mut args = vec![b, Obj::boxed(0)];
    args.extend(slot_args([s1, s2, s3, s4, s5, s6, s7, s8]));
    saved_state_restore_pap().apply(args)
}

/// `instMonadExceptExceptionGrindTacticM`'s `throw := throw`: the exception.
#[allow(clippy::too_many_arguments)]
pub fn inst_monad_except_lam_0(
    e: Obj,
    _: &Obj,
    _: &Obj,
    _: &Obj,
    _: &Obj,
    _: &Obj,
    _: &Obj,
    _: &Obj,
    _: &Obj,
) -> Obj {
    lean_obj::closure::est_out(Err(e))
}

lean_obj::import! {
    /// `Grind.saveState` (its export).
    pap fn save_state_pap() -> Closure = "l_Lean_Elab_Tactic_Grind_saveState___boxed" / 9;
    /// `SavedState.restore` (its export).
    pap fn saved_state_restore_pap() -> Closure = "l_Lean_Elab_Tactic_Grind_SavedState_restore___boxed" / 11;
    /// The `restoreState` lambda (its export).
    pap fn backtrack_restore_pap() -> Closure = "l_Lean_Elab_Tactic_Grind_instMonadBacktrackSavedStateGrindTacticM___lam__0___boxed" / 10;
    /// The `throw` lambda (its export).
    pap fn except_throw_pap() -> Closure = "l_Lean_Elab_Tactic_Grind_instMonadExceptExceptionGrindTacticM___lam__0___boxed" / 11;
    /// `Grind.tryCatchRestore` (its export).
    pap fn try_catch_restore_pap() -> Closure = "l_Lean_Elab_Tactic_Grind_tryCatchRestore___boxed" / 12;
    /// The `pure` lambda (its export).
    pap fn monad_pure_pap() -> Closure = "l_Lean_Elab_Tactic_Grind_instMonadGrindTacticM___lam__0___boxed" / 11;
    /// The `bind` lambda (its export).
    pap fn monad_bind_pap() -> Closure = "l_Lean_Elab_Tactic_Grind_instMonadGrindTacticM___lam__1___boxed" / 13;
}

/// `instMonadGrindTacticM` (spec 002 FR16): `{ pure := i.pure, bind := i.bind }` for `i` the
/// `ReaderT` monad over `StateRefT'` over `TermElabM`'s; its functor and `seq` fields are the
/// `ReaderT` ones over the same inner monad (as the instance elaborates).
static INST_MONAD: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::{Applicative, ApplicativeApi, Bind, Monad, MonadApi, Pure};
    let term_monad = crate::lean_globals::lean::elab::term::term_elab_m::INST_MONAD_TERM_ELAB_M
        .get()
        .clone();
    let st = slean_init::system::init::control::state_ref::inst_monad(term_monad);
    let functor = slean_init::core_data::init::prelude::reader_t_inst_functor_of_monad(st.clone());
    let app = slean_init::core_data::init::prelude::reader_t_inst_applicative_of_monad(st);
    let a = Applicative::<Obj>::mk(
        functor,
        Pure::from_obj(monad_pure_pap().into_obj()),
        app.to_seq().clone(),
        app.to_seq_left().clone(),
        app.to_seq_right().clone(),
    );
    Monad::<Obj>::mk(a, Bind::from_obj(monad_bind_pap().into_obj())).into_obj()
});

/// The value of `instMonadGrindTacticM`.
pub fn inst_monad_grind_tactic_m() -> Obj {
    INST_MONAD.get().clone()
}

/// `instMonadBacktrackSavedStateGrindTacticM`: `{ saveState := Grind.saveState, restoreState b :=
/// b.restore }`.
static INST_MONAD_BACKTRACK: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::lean::util::monad_backtrack::{MonadBacktrack, MonadBacktrackApi};
    MonadBacktrack::<Obj>::mk(
        save_state_pap().into_obj(),
        backtrack_restore_pap().into_obj(),
    )
    .into_obj()
});

/// The value of `instMonadBacktrackSavedStateGrindTacticM`.
pub fn inst_monad_backtrack_saved_state_grind_tactic_m() -> Obj {
    INST_MONAD_BACKTRACK.get().clone()
}

/// `instMonadExceptExceptionGrindTacticM`: `{ throw := throw, tryCatch := Grind.tryCatchRestore }`.
static INST_MONAD_EXCEPT: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::{MonadExcept, MonadExceptApi};
    MonadExcept::<Obj>::mk(
        except_throw_pap().into_obj(),
        try_catch_restore_pap().into_obj(),
    )
    .into_obj()
});

/// The value of `instMonadExceptExceptionGrindTacticM`.
pub fn inst_monad_except_exception_grind_tactic_m() -> Obj {
    INST_MONAD_EXCEPT.get().clone()
}

lean_obj::import! {
    /// `mkTacticInfo mctxBefore goalsBefore stx` as an action (its export).
    pap fn mk_tactic_info_pap(mctx: Obj, goals: Obj, stx: Obj) -> Closure = "l_Lean_Elab_Tactic_Grind_mkTacticInfo___boxed" / 12;
}

/// `mkInitialTacticInfo stx`: the action building the tactic's info node from the metavariable
/// context and unsolved goals before it runs.
pub fn mk_initial_tactic_info(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    let goals_before = get_unsolved_goal_mvar_ids(t)?;
    let mctx_before = if !meta(t).inner().with_state(|s| s.info_state().enabled())
        || crate::elab::info_tree::batch::elide_tactic_before_state()
    {
        crate::core::rt::imports::metavar_context_default()
    } else {
        meta(t).mctx()
    };
    Ok(mk_tactic_info_pap(
        mctx_before.into_obj(),
        goals_before.into_obj(),
        stx.into_obj(),
    )
    .into_obj())
}

/// `instAlternativeGrindTacticM`'s `failure` (`_lam_0`; the captured `Monad` and `MonadError`
/// dictionaries unused): `throwError "Failed"`.
pub fn alternative_failure(t: &mut GrindTacticM<'_>, _monad: Obj, _error: Obj) -> Res<Obj> {
    throw_error(t, crate::m!("Failed"))
}
