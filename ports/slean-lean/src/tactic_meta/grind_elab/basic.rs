//! Port of Lean v4.37.0's `src/Lean/Elab/Tactic/Grind/Basic.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the `GrindTacticM` monad's goal list, backtracking, info trees and
//! the lifts of `GrindM`, `SymM`, `GoalM` and grind actions.
//!
//! Stay Lean's: the data types (derived instances), the attribute, `evalGrindTactic` (snapshots,
//! macro expansion and the elaborator attribute), `mkInitialTacticInfo`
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.getGoals", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_goals(t: &mut GrindTacticM<'_>) -> Res<List<Goal>> {
    Ok(goals(t))
}

/// `setGoals goals`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.setGoals", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn set_goals(t: &mut GrindTacticM<'_>, gs: List<Goal>) -> Res<()> {
    modify(t, move |s| s.with_goals(gs));
    Ok(())
}

/// `pruneSolvedGoals`: drops the inconsistent goals and those whose metavariable is assigned.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.pruneSolvedGoals", boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.getUnsolvedGoals", boxed)]
pub fn get_unsolved_goals(t: &mut GrindTacticM<'_>) -> Res<List<Goal>> {
    prune_solved_goals(t)?;
    get_goals(t)
}

/// `getUnsolvedGoalMVarIds`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.getUnsolvedGoalMVarIds", boxed)]
pub fn get_unsolved_goal_mvar_ids(t: &mut GrindTacticM<'_>) -> Res<List<MVarId>> {
    prune_solved_goals(t)?;
    let gs = get_goals(t)?;
    Ok(List::from_vec(
        gs.iter().map(|g| g.mvar_id().clone()).collect(),
    ))
}

/// `Grind.saveState`: the `TermElabM` state and this layer's.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.saveState", boxed, red_arg(x1 borrowed, x3 borrowed, x5 borrowed, x7 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.SavedState.restore", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_saved_state_restore(
    t: &mut GrindTacticM<'_>,
    b: SavedState,
    restore_info: bool,
) -> Res<()> {
    saved_state_restore(t, &b, restore_info)
}

/// `mkTacticInfo mctxBefore goalsBefore stx`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.mkTacticInfo", boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.evalGrindTactic", boxed)]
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
                        return throw_not_accepted(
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
/// rethrown, else "Unexpected syntax" (`throwNotAccepted`).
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
        None => throw_not_accepted(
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

/// `evalGrindTactic.throwNotAccepted stx msg` (private): `msg` thrown at `stx`, which no macro or
/// elaborator accepted, after the warning when `stx` is deprecated (`withDeprecatedSyntaxCheck`
/// did not run, or its warning was backtracked), inside `stx`'s tactic info context.
fn throw_not_accepted(
    t: &mut GrindTacticM<'_>,
    stx: &Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Res<()> {
    let kind = crate::tactic_meta::grind_elab::runtime::stx_kind(stx);
    if !crate::elab::deprecated_syntax::is_deprecated_syntax(meta(t).env(), &kind) {
        return throw_error_at(t, stx, msg);
    }
    with_tactic_info_context(t, stx, |t| {
        crate::elab::term::term_elab_m::report_deprecated_syntax(term(t), stx)?;
        throw_error_at(t, stx, msg)
    })
}

/// The export of `evalGrindTactic.throwNotAccepted`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Basic.0.Lean.Elab.Tactic.Grind.evalGrindTactic.throwNotAccepted",
    boxed
)]
pub fn entry_throw_not_accepted(
    t: &mut GrindTacticM<'_>,
    stx: Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Res<()> {
    throw_not_accepted(t, &stx, msg)
}

/// `withDeprecatedSyntaxCheck stx x` (private): `x`, which elaborates `stx` or its macro
/// expansion; when `stx`'s kind is deprecated, `stx` is reported first and `x` reports
/// deprecations only in syntax written by the user (`Term.withoutCheckDeprecatedSynthetic`).
fn with_deprecated_syntax_check<R>(
    t: &mut GrindTacticM<'_>,
    stx: &Syntax,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::core_m::DeprecationCheck;
    let kind = crate::tactic_meta::grind_elab::runtime::stx_kind(stx);
    if !crate::elab::deprecated_syntax::is_deprecated_syntax(meta(t).env(), &kind) {
        return x(t);
    }
    crate::elab::term::term_elab_m::report_deprecated_syntax(term(t), stx)?;
    let ctx = core_ctx(t).clone();
    let ctx = if matches!(ctx.check_deprecated(), DeprecationCheck::All) {
        ctx.with_check_deprecated(DeprecationCheck::UserWritten)
    } else {
        ctx
    };
    with_core_ctx(t, &ctx, x)
}

/// The export of `withDeprecatedSyntaxCheck`.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Basic.0.Lean.Elab.Tactic.Grind.withDeprecatedSyntaxCheck", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_with_deprecated_syntax_check(
    t: &mut GrindTacticM<'_>,
    stx: Syntax,
    x: Obj,
) -> Res<Obj> {
    with_deprecated_syntax_check(t, &stx, |t| {
        Closure::cast_ref(&x)
            .call(t, Vec::new())
            .map_err(Exception::from_obj)
    })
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
                    with_deprecated_syntax_check(t, stx, |t| {
                        // `adaptMacro m.value stx`
                        let x = Closure::from_obj(mac.value().clone())
                            .apply(vec![stx.clone().into_obj()]);
                        // `liftMacroM` (GrindTacticM's instances are TermElabM's, lifted).
                        let stx2 = crate::elab::term::term_elab_m::lift_macro_m_spec(
                            crate::tactic_meta::grind_elab::runtime::term(t),
                            x,
                        )?;
                        eval_grind_tactic(t, Syntax::from_obj(stx2))
                    })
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
                        with_deprecated_syntax_check(t, stx, |t| {
                            f.call(t, vec![stx.clone().into_obj()])
                                .map(drop)
                                .map_err(Exception::from_obj)
                        })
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.throwOrLogErrorAt", boxed)]
pub fn throw_or_log_error_at(t: &mut GrindTacticM<'_>, r: &Syntax, msg: MessageData) -> Res<()> {
    if t.ctx().to_context().recover() {
        crate::core::rt::log::log_error_at(t, r, msg)
    } else {
        throw_error_at(t, r, msg)
    }
}

/// `throwOrLogError msg`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.throwOrLogError", boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.saveTacticInfoForToken", boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.getMainGoal", boxed, red_arg(x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn get_main_goal(t: &mut GrindTacticM<'_>) -> Res<Goal> {
    let gs = get_goals(t)?;
    get_main_goal_loop(t, gs)
}

/// `getMainGoal.loop goals`.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Basic.0.Lean.Elab.Tactic.Grind.getMainGoal.loop", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.ensureSym", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn ensure_sym(t: &mut GrindTacticM<'_>) -> Res<()> {
    if !t.ctx().sym() {
        return throw_error(t, m!("tactic is only available in `sym =>` mode"));
    }
    Ok(())
}

/// `replaceMainGoal goals`: the main goal replaced by the consistent `goals`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.replaceMainGoal", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.liftActionCore", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed, ret_repr = u8)]
pub fn entry_lift_action_core(t: &mut GrindTacticM<'_>, a: Obj) -> Res<LiftActionCoreResult> {
    lift_action_core(t, &Closure::from_obj(a))
}

/// `liftAction a`.
pub fn lift_action(t: &mut GrindTacticM<'_>, a: &Closure) -> Res<()> {
    lift_action_core(t, a).map(drop)
}

/// The export of `liftAction` (the action owned).
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.liftAction", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn entry_lift_action(t: &mut GrindTacticM<'_>, a: Obj) -> Res<()> {
    lift_action(t, &Closure::from_obj(a))
}

/// `done`: reports the unsolved goals (admitting them) and aborts when there are any.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.done", boxed)]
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
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.withTacticInfoContext", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_tactic_info_context(t: &mut GrindTacticM<'_>, stx: Syntax, x: Obj) -> Res<Obj> {
        let x = Closure::from_obj(x);
        super::with_tactic_info_context(t, &stx, |t| run(t, &x))
    }

    /// `throwNoGoalsToBeSolved`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.throwNoGoalsToBeSolved", erased = [0], boxed, red_arg(x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn throw_no_goals_to_be_solved(t: &mut GrindTacticM<'_>) -> Res<Obj> {
        super::throw_no_goals_to_be_solved(t)
    }

    /// `Grind.tryCatch x h`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.tryCatch", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn try_catch(t: &mut GrindTacticM<'_>, x: Obj, h: Obj) -> Res<Obj> {
        let (x, h) = (Closure::from_obj(x), Closure::from_obj(h));
        super::try_catch_grind(
            t,
            |t| run(t, &x),
            |t, e| h.call(t, vec![e.into_obj()]).map_err(Exception::from_obj),
        )
    }

    /// `Grind.orElse x y` (`y` takes `()`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.orElse", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn or_else(t: &mut GrindTacticM<'_>, x: Obj, y: Obj) -> Res<Obj> {
        let (x, y) = (Closure::from_obj(x), Closure::from_obj(y));
        super::or_else(
            t,
            |t| run(t, &x),
            |t| y.call(t, vec![Obj::boxed(0)]).map_err(Exception::from_obj),
        )
    }

    /// `withMacroExpansion beforeStx afterStx x`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.withMacroExpansion", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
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
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.adaptExpander", boxed)]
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
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.GrindTacticM.run", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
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
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.focus", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn focus(t: &mut GrindTacticM<'_>, k: Obj) -> Res<Obj> {
        let k = Closure::from_obj(k);
        super::focus(t, |t| run(t, &k))
    }

    /// `withoutRecover x`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.withoutRecover", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn without_recover(t: &mut GrindTacticM<'_>, x: Obj) -> Res<Obj> {
        let x = Closure::from_obj(x);
        super::without_recover(t, |t| run(t, &x))
    }

    /// `withMainContext x`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.withMainContext", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_main_context(t: &mut GrindTacticM<'_>, x: Obj) -> Res<Obj> {
        let x = Closure::from_obj(x);
        super::with_main_context(t, |t| run(t, &x))
    }

    /// `tryTactic? tac`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.tryTactic?", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn try_tactic_q(t: &mut GrindTacticM<'_>, tac: Obj) -> Res<lean_types::Option<Obj>> {
        let tac = Closure::from_obj(tac);
        super::try_tactic_q(t, |t| run(t, &tac)).map(lean_types::Option::from_option)
    }

    /// `tryTactic tac`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.tryTactic", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn try_tactic(t: &mut GrindTacticM<'_>, tac: Obj) -> Res<bool> {
        let tac = Closure::from_obj(tac);
        super::try_tactic(t, |t| run(t, &tac))
    }

    /// `liftGrindM k`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.liftGrindM", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn lift_grind_m(t: &mut GrindTacticM<'_>, k: Obj) -> Res<Obj> {
        let k = Closure::from_obj(k);
        super::lift_grind_m(t, |g| k.call(g, vec![]).map_err(Exception::from_obj))
    }

    /// `liftSymM k`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.liftSymM", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn lift_sym_m(t: &mut GrindTacticM<'_>, k: Obj) -> Res<Obj> {
        let k = Closure::from_obj(k);
        super::lift_sym_m(t, |s| k.call(s, vec![]).map_err(Exception::from_obj))
    }

    /// `liftGoalM k`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.liftGoalM", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn lift_goal_m(t: &mut GrindTacticM<'_>, k: Obj) -> Res<Obj> {
        let k = Closure::from_obj(k);
        super::lift_goal_m(t, |g| k.call(g, vec![]).map_err(Exception::from_obj))
    }

    /// `focusAndDone tactic`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.focusAndDone", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn focus_and_done(t: &mut GrindTacticM<'_>, tactic: Obj) -> Res<Obj> {
        let tactic = Closure::from_obj(tactic);
        super::focus_and_done(t, |t| run(t, &tactic))
    }

    /// `closeUsingOrAdmit tac`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.closeUsingOrAdmit", boxed)]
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
    use lean_types::lean::elab::tactic::grind::basic::{Cache, CacheApi};
    use slean_rt::containers::{HashMapExt, PersistentHashMapExt};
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
    // `{ params with config.useSorry := false, interactive := true }`
    let params2 = params
        .clone()
        .with_config(params.config().clone().with_use_sorry(false))
        .with_interactive(true);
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.mkEvalTactic'", boxed, red_arg(x0, x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn entry_mk_eval_tactic_prime(
    m: &mut lean_types::monad::TermM<'_>,
    elaborator: lean_types::init::prelude::Name,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    sym: bool,
) -> Res<Obj> {
    mk_eval_tactic_prime(m, elaborator, params, sym).map(|c| c.into_obj())
}

/// The export of `mkEvalTactic`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.mkEvalTactic", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn entry_mk_eval_tactic(
    t: &mut lean_types::monad::TacticM<'_>,
    params: lean_types::lean::meta::tactic::grind::main::Params,
    sym: bool,
) -> Res<Obj> {
    mk_eval_tactic(t, params, sym).map(|c| c.into_obj())
}

/// The export of `GrindTacticM.runAtGoal`: `k` is the Lean closure.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.GrindTacticM.runAtGoal", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.tryCatchRestore", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.instMonadGrindTacticM._lam_0", erased = [0], world, boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.instMonadGrindTacticM._lam_1", erased = [0, 1], world, boxed)]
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
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Grind.instMonadBacktrackSavedStateGrindTacticM._lam_0",
    world,
    boxed
)]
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.instMonadExceptExceptionGrindTacticM._lam_0", erased = [0], world, boxed)]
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
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Grind.instMonadGrindTacticM",
    module = "Lean.Elab.Tactic.Grind.Basic"
)]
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
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Grind.instMonadBacktrackSavedStateGrindTacticM",
    module = "Lean.Elab.Tactic.Grind.Basic"
)]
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
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Grind.instMonadExceptExceptionGrindTacticM",
    module = "Lean.Elab.Tactic.Grind.Basic"
)]
pub fn inst_monad_except_exception_grind_tactic_m() -> Obj {
    INST_MONAD_EXCEPT.get().clone()
}

lean_obj::import! {
    /// `mkTacticInfo mctxBefore goalsBefore stx` as an action (its export).
    pap fn mk_tactic_info_pap(mctx: Obj, goals: Obj, stx: Obj) -> Closure = "l_Lean_Elab_Tactic_Grind_mkTacticInfo___boxed" / 12;
}

/// `mkInitialTacticInfo stx`: the action building the tactic's info node from the metavariable
/// context and unsolved goals before it runs.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.mkInitialTacticInfo", boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.instAlternativeGrindTacticM._lam_0", erased = [2], via = "Lean.Elab.Tactic.Grind.GrindTacticM", boxed)]
pub fn alternative_failure(t: &mut GrindTacticM<'_>, _monad: Obj, _error: Obj) -> Res<Obj> {
    throw_error(t, crate::m!("Failed"))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        fn f_l_instmonadeio_redarg() -> lean_obj::Obj = "l_instMonadEIO___redArg";
        fn f_l_lean_instadderrormessagecontextofaddmessagecontextofmonad_redarg(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg";
        fn f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg";
        fn f_l_statereft_x27_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
        pap fn p_l_lean_core_instmonadcorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
        pap fn p_l_lean_core_instmonadcorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
        pap fn p_l_lean_elab_tactic_grind_instalternativegrindtacticm_lam_0_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Grind_instAlternativeGrindTacticM___lam__0___boxed" / 12;
        pap fn p_l_lean_elab_tactic_grind_instmonadgrindtacticm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Grind_instMonadGrindTacticM___lam__0___boxed" / 11;
        pap fn p_l_lean_elab_tactic_grind_instmonadgrindtacticm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Grind_instMonadGrindTacticM___lam__1___boxed" / 13;
        pap fn p_l_lean_elab_tactic_grind_orelse_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Grind_orElse___boxed" / 12;
        pap fn p_l_lean_elab_term_instmonadtermelabm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instMonadTermElabM___lam__0___boxed" / 9;
        pap fn p_l_lean_elab_term_instmonadtermelabm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Term_instMonadTermElabM___lam__1___boxed" / 11;
        pap fn p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0" / 3;
        pap fn p_l_lean_meta_instmonadmetam_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__0___boxed" / 7;
        pap fn p_l_lean_meta_instmonadmetam_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__1___boxed" / 9;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_3_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instmonadexceptof_redarg_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed" / 4;
        pap fn p_l_readert_instmonadexceptof_redarg_lam_2_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instMonadExceptOf___redArg___lam__2" / 5;
        pap fn p_l_readert_instmonadfunctor_redarg_lam_0_0() -> lean_obj::closure::Closure = "l_ReaderT_instMonadFunctor___redArg___lam__0" / 4;
        pap fn p_l_readert_instmonadlift_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_ReaderT_instMonadLift___redArg___lam__0___boxed" / 3;
        pap fn p_l_readert_pure_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_pure___boxed" / 6;
        pap fn p_l_statereft_x27_instmonadexceptof_redarg_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed" / 4;
        pap fn p_l_statereft_x27_instmonadexceptof_redarg_lam_2_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_instMonadExceptOf___redArg___lam__2" / 5;
        pap fn p_l_statereft_x27_instmonadfunctor_aux_1_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_instMonadFunctor___aux__1___boxed" / 7;
        pap fn p_l_statereft_x27_lift_boxed_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateRefT_x27_lift___boxed" / 6;
    }
    lean_obj::global! {
        pub static G_L_LEAN_ELAB_TERM_INSTMONADMACROADAPTERTERMELABM: lean_obj::Obj = "l_Lean_Elab_Term_instMonadMacroAdapterTermElabM";
        pub static G_L_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM: lean_obj::Obj = "l_Lean_instMonadExceptOfExceptionCoreM";
        pub static G_L_LEAN_META_INSTADDMESSAGECONTEXTMETAM: lean_obj::Obj = "l_Lean_Meta_instAddMessageContextMetaM";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.Grind.instAlternativeGrindTacticM", module = "Lean.Elab.Tactic.Grind.Basic")] pub c_l_lean_elab_tactic_grind_instalternativegrindtacticm "Lean.Elab.Tactic.Grind.instAlternativeGrindTacticM" = {
        let v478_x_1 = f_l_instmonadeio_redarg();
        let x_1 = f_l_statereft_x27_instmonad_redarg(v478_x_1.clone());
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = obj(p_l_lean_core_instmonadcorem_lam_0_boxed_0());
        let x_8 = obj(p_l_lean_core_instmonadcorem_lam_1_boxed_0());
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = obj(p_l_lean_meta_instmonadmetam_lam_0_boxed_0());
        let x_28 = obj(p_l_lean_meta_instmonadmetam_lam_1_boxed_0());
        let x_29 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_30 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_31 = ctor(0, [x_29.clone(), x_30.clone()], 0).finish();
        let x_32 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_33 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_186 = ctor(0, [x_31.clone(), x_27.clone(), x_34.clone(), x_33.clone(), x_32.clone()], 0).finish();
        let x_35 = x_186.clone();
        let x_185 = ctor(0, [x_35.clone(), x_28.clone()], 0).finish();
        let x_36 = x_185.clone();
        let x_37 = f_l_statereft_x27_instmonad_redarg(x_36.clone());
        let x_38 = x_37.ctor().expect("a constructor object").field(0).clone();
        let _x_39 = boxed(0);
        let x_41 = x_38.ctor().expect("a constructor object").field(0).clone();
        let x_42 = x_38.ctor().expect("a constructor object").field(2).clone();
        let x_43 = x_38.ctor().expect("a constructor object").field(3).clone();
        let x_44 = x_38.ctor().expect("a constructor object").field(4).clone();
        let _x_45 = boxed(0);
        let x_47 = obj(p_l_lean_elab_term_instmonadtermelabm_lam_0_boxed_0());
        let x_48 = obj(p_l_lean_elab_term_instmonadtermelabm_lam_1_boxed_0());
        let x_49 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_41.clone()));
        let x_50 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_41.clone()));
        let x_51 = ctor(0, [x_49.clone(), x_50.clone()], 0).finish();
        let x_52 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_44.clone()));
        let x_53 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_43.clone()));
        let x_54 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_42.clone()));
        let x_180 = ctor(0, [x_51.clone(), x_47.clone(), x_54.clone(), x_53.clone(), x_52.clone()], 0).finish();
        let x_55 = x_180.clone();
        let x_179 = ctor(0, [x_55.clone(), x_48.clone()], 0).finish();
        let x_56 = x_179.clone();
        let x_57 = f_l_statereft_x27_instmonad_redarg(x_56.clone());
        let x_58 = x_57.ctor().expect("a constructor object").field(0).clone();
        let x_59 = x_58.ctor().expect("a constructor object").field(0).clone();
        let x_60 = x_58.ctor().expect("a constructor object").field(2).clone();
        let x_61 = x_58.ctor().expect("a constructor object").field(3).clone();
        let x_62 = x_58.ctor().expect("a constructor object").field(4).clone();
        let _x_63 = boxed(0);
        let x_65 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_62.clone()));
        let x_66 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_61.clone()));
        let x_67 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_60.clone()));
        let x_68 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_59.clone()));
        let x_69 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_59.clone()));
        let x_70 = ctor(0, [x_68.clone(), x_69.clone()], 0).finish();
        let x_71 = obj(p_l_readert_pure_boxed_3(boxed(0), boxed(0), x_57.clone()));
        let x_176 = ctor(0, [x_70.clone(), x_71.clone(), x_67.clone(), x_66.clone(), x_65.clone()], 0).finish();
        let x_72 = x_176.clone();
        let x_73 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_74 = x_73.ctor().expect("a constructor object").field(0).clone();
        let x_75 = x_73.ctor().expect("a constructor object").field(2).clone();
        let x_76 = x_73.ctor().expect("a constructor object").field(3).clone();
        let x_77 = x_73.ctor().expect("a constructor object").field(4).clone();
        let x_78 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_74.clone()));
        let x_79 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_74.clone()));
        let x_80 = ctor(0, [x_78.clone(), x_79.clone()], 0).finish();
        let x_81 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_77.clone()));
        let x_82 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_76.clone()));
        let x_83 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_75.clone()));
        let x_84 = ctor(0, [x_80.clone(), x_7.clone(), x_83.clone(), x_82.clone(), x_81.clone()], 0).finish();
        let x_85 = ctor(0, [x_84.clone(), x_8.clone()], 0).finish();
        let x_86 = f_l_statereft_x27_instmonad_redarg(x_85.clone());
        let x_87 = x_86.ctor().expect("a constructor object").field(0).clone();
        let _x_88 = boxed(0);
        let x_90 = x_87.ctor().expect("a constructor object").field(0).clone();
        let x_91 = x_87.ctor().expect("a constructor object").field(2).clone();
        let x_92 = x_87.ctor().expect("a constructor object").field(3).clone();
        let x_93 = x_87.ctor().expect("a constructor object").field(4).clone();
        let _x_94 = boxed(0);
        let x_96 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_90.clone()));
        let x_97 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_90.clone()));
        let x_98 = ctor(0, [x_96.clone(), x_97.clone()], 0).finish();
        let x_99 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_93.clone()));
        let x_100 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_92.clone()));
        let x_101 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_91.clone()));
        let x_171 = ctor(0, [x_98.clone(), x_27.clone(), x_101.clone(), x_100.clone(), x_99.clone()], 0).finish();
        let x_102 = x_171.clone();
        let x_170 = ctor(0, [x_102.clone(), x_28.clone()], 0).finish();
        let x_103 = x_170.clone();
        let x_104 = f_l_statereft_x27_instmonad_redarg(x_103.clone());
        let x_105 = x_104.ctor().expect("a constructor object").field(0).clone();
        let _x_106 = boxed(0);
        let x_108 = x_105.ctor().expect("a constructor object").field(0).clone();
        let x_109 = x_105.ctor().expect("a constructor object").field(2).clone();
        let x_110 = x_105.ctor().expect("a constructor object").field(3).clone();
        let x_111 = x_105.ctor().expect("a constructor object").field(4).clone();
        let _x_112 = boxed(0);
        let x_114 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_108.clone()));
        let x_115 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_108.clone()));
        let x_116 = ctor(0, [x_114.clone(), x_115.clone()], 0).finish();
        let x_117 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_111.clone()));
        let x_118 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_110.clone()));
        let x_119 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_109.clone()));
        let x_165 = ctor(0, [x_116.clone(), x_47.clone(), x_119.clone(), x_118.clone(), x_117.clone()], 0).finish();
        let x_120 = x_165.clone();
        let x_164 = ctor(0, [x_120.clone(), x_48.clone()], 0).finish();
        let x_121 = x_164.clone();
        let x_122 = f_l_statereft_x27_instmonad_redarg(x_121.clone());
        let x_123 = x_122.ctor().expect("a constructor object").field(0).clone();
        let _x_124 = boxed(0);
        let x_126 = x_123.ctor().expect("a constructor object").field(0).clone();
        let x_127 = x_123.ctor().expect("a constructor object").field(2).clone();
        let x_128 = x_123.ctor().expect("a constructor object").field(3).clone();
        let x_129 = x_123.ctor().expect("a constructor object").field(4).clone();
        let _x_130 = boxed(0);
        let x_132 = obj(p_l_lean_elab_tactic_grind_instmonadgrindtacticm_lam_0_boxed_0());
        let x_133 = obj(p_l_lean_elab_tactic_grind_instmonadgrindtacticm_lam_1_boxed_0());
        let x_134 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_126.clone()));
        let x_135 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_126.clone()));
        let x_136 = ctor(0, [x_134.clone(), x_135.clone()], 0).finish();
        let x_137 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_129.clone()));
        let x_138 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_128.clone()));
        let x_139 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_127.clone()));
        let x_159 = ctor(0, [x_136.clone(), x_132.clone(), x_139.clone(), x_138.clone(), x_137.clone()], 0).finish();
        let x_140 = x_159.clone();
        let x_158 = ctor(0, [x_140.clone(), x_133.clone()], 0).finish();
        let x_141 = x_158.clone();
        let v469_x_1 = c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_14();
        let v470_x_1 = obj(p_l_readert_instmonadexceptof_redarg_lam_2_1(v469_x_1.clone()));
        let v468_x_1 = c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_14();
        let v470_x_2 = obj(p_l_readert_instmonadexceptof_redarg_lam_0_boxed_1(v468_x_1.clone()));
        let x_142 = ctor(0, [v470_x_2.clone(), v470_x_1.clone()], 0).finish();
        let x_143 = G_L_LEAN_ELAB_TERM_INSTMONADMACROADAPTERTERMELABM.get().clone();
        let x_144 = x_143.ctor().expect("a constructor object").field(0).clone();
        let x_145 = obj(p_l_readert_instmonadfunctor_redarg_lam_0_0());
        let x_146 = c_l_lean_elab_tactic_grind_withtacticinfocontext_redarg_closed_0();
        let x_147 = obj(p_l_statereft_x27_instmonadfunctor_aux_1_boxed_3(boxed(0), boxed(0), boxed(0)));
        let x_148 = c_l_lean_elab_tactic_grind_withtacticinfocontext_redarg_closed_1();
        let x_149 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(x_147.clone(), x_148.clone(), x_144.clone());
        let x_150 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(x_145.clone(), x_146.clone(), x_149.clone());
        let x_151 = x_150.ctor().expect("a constructor object").field(0).clone();
        let v1972_x_1 = c_l_lean_elab_tactic_grind_withtacticinfocontext_redarg_closed_0();
        let v1971_x_1 = c_l_lean_elab_tactic_grind_withtacticinfocontext_redarg_closed_1();
        let v1976_x_1 = c_l_lean_elab_tactic_grind_withtacticinfocontext_redarg_closed_0();
        let v1975_x_1 = c_l_lean_elab_tactic_grind_withtacticinfocontext_redarg_closed_1();
        let v1975_x_2 = G_L_LEAN_META_INSTADDMESSAGECONTEXTMETAM.get().clone();
        let v1976_x_2 = obj(p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(v1975_x_2.clone(), v1975_x_1.clone()));
        let v1971_x_2 = obj(p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(v1976_x_2.clone(), v1976_x_1.clone()));
        let v1972_x_2 = obj(p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(v1971_x_2.clone(), v1971_x_1.clone()));
        let x_152 = obj(p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(v1972_x_2.clone(), v1972_x_1.clone()));
        let x_153 = f_l_lean_instadderrormessagecontextofaddmessagecontextofmonad_redarg(x_152.clone(), x_141.clone());
        let x_154 = ctor(0, [x_142.clone(), x_151.clone(), x_153.clone()], 0).finish();
        let x_155 = obj(p_l_lean_elab_tactic_grind_instalternativegrindtacticm_lam_0_boxed_2(x_141.clone(), x_154.clone()));
        let x_156 = obj(p_l_lean_elab_tactic_grind_orelse_boxed_0());
        ctor(0, [x_72.clone(), x_155.clone(), x_156.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_11 "Lean.Elab.Tactic.Grind.instAlternativeGrindTacticM._closed_11" = {
        let v465_x_1 = c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_8();
        let x_1 = obj(p_l_readert_instmonadexceptof_redarg_lam_2_1(v465_x_1.clone()));
        let v476_x_1 = c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_8();
        let x_2 = obj(p_l_readert_instmonadexceptof_redarg_lam_0_boxed_1(v476_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_14 "Lean.Elab.Tactic.Grind.instAlternativeGrindTacticM._closed_14" = {
        let v467_x_1 = c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_11();
        let x_1 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_2_1(v467_x_1.clone()));
        let v466_x_1 = c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_11();
        let x_2 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_0_boxed_1(v466_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_2 "Lean.Elab.Tactic.Grind.instAlternativeGrindTacticM._closed_2" = {
        let v464_x_1 = G_L_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM.get().clone();
        let x_1 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_2_1(v464_x_1.clone()));
        let v463_x_1 = G_L_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM.get().clone();
        let x_2 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_0_boxed_1(v463_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_5 "Lean.Elab.Tactic.Grind.instAlternativeGrindTacticM._closed_5" = {
        let v473_x_1 = c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_2();
        let x_1 = obj(p_l_readert_instmonadexceptof_redarg_lam_2_1(v473_x_1.clone()));
        let v472_x_1 = c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_2();
        let x_2 = obj(p_l_readert_instmonadexceptof_redarg_lam_0_boxed_1(v472_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_8 "Lean.Elab.Tactic.Grind.instAlternativeGrindTacticM._closed_8" = {
        let v475_x_1 = c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_5();
        let x_1 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_2_1(v475_x_1.clone()));
        let v474_x_1 = c_l_lean_elab_tactic_grind_instalternativegrindtacticm_closed_5();
        let x_2 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_0_boxed_1(v474_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_grind_withtacticinfocontext_redarg_closed_0 "Lean.Elab.Tactic.Grind.withTacticInfoContext._redArg._closed_0" = {
        obj(p_l_readert_instmonadlift_redarg_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_grind_withtacticinfocontext_redarg_closed_1 "Lean.Elab.Tactic.Grind.withTacticInfoContext._redArg._closed_1" = {
        obj(p_l_statereft_x27_lift_boxed_3(boxed(0), boxed(0), boxed(0)))
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic/derived.rs"]
pub mod derived;
