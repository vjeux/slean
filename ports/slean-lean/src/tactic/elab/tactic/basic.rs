//! `Lean.Elab.Tactic.Basic` (`Lean/Elab/Tactic/Basic.lean`): the goal list operations of
//! `TacticM` (`getMainGoal`, `replaceMainGoal`, `focus`, ...), `admitGoal`, `done`, `tryTactic`,
//! `tagUntaggedGoals` and `closeMainGoal`, over the `TacticM` layer ([`crate::tactic::runtime`]).
//!
//! Not ported yet, so the compiled originals run (as the module's
//! forwarders once it swaps): `evalTactic` (snapshots, macro expansion, the elaborator
//! attribute), `run`, the info-tree functions (`mkTacticInfo`, `withTacticInfoContext`,
//! `saveTacticInfoForToken`), `closeUsingOrAdmit` and the message-log helpers, which need
//! `logException` at `TacticM`.

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{throw_error, throw_tactic_ex};
use crate::tactic::names;
use crate::tactic::runtime::{TacticOps, TacticResult};
use lean_obj::{LArray, LeanStatic, Nat};
use lean_types::List;
use lean_types::containers::ListView;
use lean_types::init::prelude::{Name, NameView, Syntax, SyntaxView};
use lean_types::lean::data::kv_map::{KVMap, KVMapApi};
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::message::MessageData;
use lean_types::lean::metavar_context::{MetavarDecl, MetavarDeclApi};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

static MSG_NO_GOALS: LeanStatic<MessageData> = LeanStatic::new();
static UNDERSCORE: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    MSG_NO_GOALS.set(calls::string_to_message_data("No goals to be solved"));
    UNDERSCORE.set(names::simple("_"));
    N_NULL_KIND.set(names::simple("null"));
    N_TACTIC_UNSOLVED_GOALS.set(crate::tactic::elab::deriving::dotted(&[
        "Tactic",
        "unsolvedGoals",
    ]));
    N_EXPAND_EVAL_DECL.set(
        ["Lean", "Elab", "Tactic", "evalTactic", "expandEval"]
            .iter()
            .fold(
                Name::num(
                    crate::tactic::elab::deriving::dotted(&[
                        "_private", "Lean", "Elab", "Tactic", "Basic",
                    ]),
                    Nat::small(0),
                ),
                |acc, s| Name::str(acc, lean_obj::LString::new(s)),
            ),
    );
    N_ELAB_STEP.set(crate::tactic::elab::deriving::dotted(&["Elab", "step"]));
    N_ELAB_TACTIC_BACKTRACK.set(crate::tactic::elab::deriving::dotted(&[
        "Elab",
        "tactic",
        "backtrack",
    ]));
    N_TRACE_ELAB_REUSE.set(crate::tactic::elab::deriving::dotted(&[
        "trace", "Elab", "reuse",
    ]));
}

/// The `MetaM` handle under a `TacticM` one.
fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `admitGoal mvarId synthetic`: `mvarId := sorry`.
pub fn admit_goal(m: &mut MetaM<'_>, mvar_id: &MVarId, synthetic: bool) -> MetaResult<()> {
    m.with_mvar_context(mvar_id, |m| {
        let ty = m.infer_type(Expr::mvar(mvar_id.clone()))?;
        let sorry = calls::mk_labeled_sorry(m, ty, synthetic, true)?;
        calls::assign(m, mvar_id, sorry);
        Ok(())
    })
}

/// `pruneSolvedGoals`: drops the assigned goals.
pub fn prune_solved_goals(t: &mut TacticM<'_>) {
    let gs = t.get_goals();
    let kept: Vec<MVarId> = {
        let m = meta(t);
        gs.iter()
            .filter(|g| m.get_expr_mvar_assignment(g).is_none())
            .cloned()
            .collect()
    };
    t.set_goals(List::from_vec(kept));
}

/// `getUnsolvedGoals`.
pub fn get_unsolved_goals(t: &mut TacticM<'_>) -> List<MVarId> {
    prune_solved_goals(t);
    t.get_goals()
}

/// `throwNoGoalsToBeSolved`.
pub fn throw_no_goals_to_be_solved<T>(t: &mut TacticM<'_>) -> TacticResult<T> {
    throw_error(meta(t), MSG_NO_GOALS.get().clone())
}

/// `throwAbortTactic`: the internal exception `done` and friends end with.
pub fn throw_abort_tactic<T>() -> TacticResult<T> {
    Err(Exception::internal(
        crate::lean_globals::lean::elab::exception::ABORT_TACTIC_EXCEPTION_ID
            .get()
            .clone(),
        KVMap::mk(List::nil()),
    ))
}

/// `done`: reports the unsolved goals (admitting them) and aborts when there are any.
pub fn done(t: &mut TacticM<'_>) -> TacticResult<()> {
    let gs = get_unsolved_goals(t);
    if matches!(gs.view(), ListView::Nil) {
        return Ok(());
    }
    crate::tactic::elab::tactic::basic::exports::report_unsolved_goals(meta(t), gs)?;
    throw_abort_tactic()
}

/// `focus x`: runs `x` with only the first unsolved goal; the goals it leaves come first.
pub fn focus<R>(
    t: &mut TacticM<'_>,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    let gs = get_unsolved_goals(t);
    let ListView::Cons { head, tail } = gs.view() else {
        return throw_no_goals_to_be_solved(t);
    };
    let (g, rest) = (head.clone(), tail.clone());
    t.set_goals(List::cons(g, List::nil()));
    let a = x(t)?;
    let after = get_unsolved_goals(t);
    t.set_goals(append(&after, rest));
    Ok(a)
}

/// `focusAndDone tactic`.
pub fn focus_and_done<R>(
    t: &mut TacticM<'_>,
    tactic: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    focus(t, |t| {
        let a = tactic(t)?;
        done(t)?;
        Ok(a)
    })
}

/// `xs ++ ys`.
fn append(xs: &List<MVarId>, ys: List<MVarId>) -> List<MVarId> {
    let v: Vec<MVarId> = xs.iter().cloned().collect();
    v.into_iter().rev().fold(ys, |acc, g| List::cons(g, acc))
}

/// `pushGoal mvarId`.
pub fn push_goal(t: &mut TacticM<'_>, mvar_id: MVarId) {
    t.modify_goals(|gs| List::cons(mvar_id, gs));
}

/// `pushGoals mvarIds`.
pub fn push_goals(t: &mut TacticM<'_>, mvar_ids: &List<MVarId>) {
    t.modify_goals(|gs| append(mvar_ids, gs));
}

/// `appendGoals mvarIds`.
pub fn append_goals(t: &mut TacticM<'_>, mvar_ids: List<MVarId>) {
    t.modify_goals(|gs| append(&gs, mvar_ids));
}

/// `replaceMainGoal mvarIds`: the first goal replaced by `mvarIds`.
pub fn replace_main_goal(t: &mut TacticM<'_>, mvar_ids: &List<MVarId>) -> TacticResult<()> {
    let gs = t.get_goals();
    let ListView::Cons { tail, .. } = gs.view() else {
        return throw_no_goals_to_be_solved(t);
    };
    let rest = tail.clone();
    t.set_goals(append(mvar_ids, rest));
    Ok(())
}

/// `getMainGoal`: the first unassigned goal (the assigned ones before it are dropped).
pub fn get_main_goal(t: &mut TacticM<'_>) -> TacticResult<MVarId> {
    let mut gs = t.get_goals();
    loop {
        let (g, rest) = match gs.view() {
            ListView::Nil => return throw_no_goals_to_be_solved(t),
            ListView::Cons { head, tail } => (head.clone(), tail.clone()),
        };
        if meta(t).get_expr_mvar_assignment(&g).is_some() {
            gs = rest;
            continue;
        }
        // `setGoals (mvarId :: mvarIds)` rebuilds the list it matched: the list itself, as
        // Lean's compiled code stores it.
        t.set_goals(gs);
        return Ok(g);
    }
}

/// `popMainGoal`.
pub fn pop_main_goal(t: &mut TacticM<'_>) -> TacticResult<MVarId> {
    let g = get_main_goal(t)?;
    replace_main_goal(t, &List::nil())?;
    Ok(g)
}

/// `getMainDecl`.
pub fn get_main_decl(t: &mut TacticM<'_>) -> TacticResult<MetavarDecl> {
    let g = get_main_goal(t)?;
    meta(t).get_mvar_decl(&g)
}

/// `getMainTag`.
pub fn get_main_tag(t: &mut TacticM<'_>) -> TacticResult<Name> {
    Ok(get_main_decl(t)?.user_name().clone())
}

/// `getMainTarget`: the main goal's type, metavariables instantiated.
pub fn get_main_target(t: &mut TacticM<'_>) -> TacticResult<Expr> {
    let ty = get_main_decl(t)?.r#type().clone();
    Ok(meta(t).instantiate_mvars(ty))
}

/// `withMainContext x`.
pub fn with_main_context<R>(
    t: &mut TacticM<'_>,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    let g = get_main_goal(t)?;
    t.with_mvar_context_tactic(&g, x)
}

/// `evalTactic stx`.
pub fn eval_tactic(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
    eval_tactic_impl(t, &stx)
}

/// `Term.withoutCheckDeprecated x` at `TacticM`: Core's `checkDeprecated := .none`.
pub(crate) fn without_check_deprecated_tactic<R>(
    t: &mut TacticM<'_>,
    x: impl FnOnce(&mut TacticM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi as _;
    let ctx = core(t)
        .ctx()
        .clone()
        .with_check_deprecated(lean_types::lean::core_m::DeprecationCheck::None);
    with_core_ctx(t, &ctx, x)
}

/// `evalTacticAt tac mvarId`: the goals `tac` leaves on `mvarId`; the goal list is restored.
pub fn eval_tactic_at(
    t: &mut TacticM<'_>,
    tac: Syntax,
    mvar_id: MVarId,
) -> TacticResult<List<MVarId>> {
    let gs = t.get_goals();
    let r = (|| {
        t.set_goals(List::cons(mvar_id, List::nil()));
        eval_tactic(t, tac)?;
        prune_solved_goals(t);
        Ok(t.get_goals())
    })();
    t.set_goals(gs);
    r
}

/// `evalTacticAtRaw tac mvarId`.
pub fn eval_tactic_at_raw(
    t: &mut TacticM<'_>,
    tac: Syntax,
    mvar_id: MVarId,
) -> TacticResult<List<MVarId>> {
    t.set_goals(List::cons(mvar_id, List::nil()));
    eval_tactic(t, tac)?;
    Ok(t.get_goals())
}

/// `closeMainGoal tacName val checkUnassigned`.
pub fn close_main_goal(
    t: &mut TacticM<'_>,
    tac_name: &Name,
    val: Expr,
    check_unassigned: bool,
) -> TacticResult<()> {
    if check_unassigned {
        ensure_has_no_mvars(t, val.clone())?;
    }
    let g = get_main_goal(t)?;
    if calls::checked_assign(meta(t), &g, val.clone())? {
        return replace_main_goal(t, &List::nil());
    }
    let msg = m!(
        "attempting to close the goal using",
        indent_expr(&val),
        // v4.33/v4.34's wording (spec 036).
        "\nthis is often due to an occurs-check failure"
    );
    throw_tactic_ex(meta(t), tac_name, &g, Some(&msg))
}

/// `ensureHasNoMVars e`: logs the unassigned metavariables of `e` (with their error infos) and
/// fails if any remain.
pub fn ensure_has_no_mvars(t: &mut TacticM<'_>, e: Expr) -> TacticResult<()> {
    let e = meta(t).instantiate_mvars(e);
    let pending = calls::get_mvars(meta(t), e.clone())?;
    calls::log_unassigned_using_error_infos(t.inner_mut(), &pending)?;
    if e.has_expr_mvar() {
        let msg = m!(
            "Tactic failed: Resulting expression contains metavariables",
            indent_expr(&e)
        );
        return throw_error(meta(t), msg);
    }
    Ok(())
}

/// `tryTactic? tactic`: `none`, and the state before, when `tactic` fails (the backtracking
/// `try`/`catch`).
pub fn try_tactic_q<R>(
    t: &mut TacticM<'_>,
    tactic: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<Option<R>> {
    t.try_catch_restore(|t| tactic(t).map(Some), |_, _| Ok(None))
}

/// `tryTactic tactic`: whether `tactic` succeeded (its state undone when it failed).
pub fn try_tactic<R>(
    t: &mut TacticM<'_>,
    tactic: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<bool> {
    t.try_catch_restore(|t| tactic(t).map(|_| true), |_, _| Ok(false))
}

/// `mctx.isAnonymousMVar g`: declared, with an anonymous user name.
fn is_anonymous_mvar(m: &MetaM<'_>, g: &MVarId) -> bool {
    calls::find_mvar_decl(m, g).is_some_and(|d| matches!(d.user_name().view(), NameView::Anonymous))
}

/// `tagUntaggedGoals parentTag newSuffix newGoals`: the only untagged new goal gets `parentTag`;
/// several get `parentTag ++ newSuffix_<i>`.
pub fn tag_untagged_goals(
    t: &mut TacticM<'_>,
    parent_tag: &Name,
    new_suffix: &Name,
    new_goals: &List<MVarId>,
) {
    let m = meta(t);
    let num_anonymous = new_goals.iter().filter(|g| is_anonymous_mvar(m, g)).count();
    // As Lean's loop: anonymity is read from the context being updated (a goal listed twice is
    // named once), and the index counts the goals named so far.
    m.modify_mctx(|mut mctx| {
        let mut idx = 1;
        for g in new_goals.iter() {
            if is_anonymous_in(&mctx, g) {
                let name = if num_anonymous == 1 {
                    parent_tag.clone()
                } else {
                    calls::name_append(parent_tag, &calls::name_append_index_after(new_suffix, idx))
                };
                mctx = calls::set_mvar_user_name(mctx, g, name);
                idx += 1;
            }
        }
        mctx
    });
}

/// `mctx.isAnonymousMVar g`.
fn is_anonymous_in(mctx: &lean_types::lean::metavar_context::MetavarContext, g: &MVarId) -> bool {
    crate::data::vocab::metavar_context::find_decl_q(mctx, g)
        .get()
        .is_some_and(|d| matches!(d.user_name().view(), NameView::Anonymous))
}

/// `getNameOfIdent' id`: an identifier's name, `` `_ `` for a hole.
pub fn get_name_of_ident_prime(id: &Syntax) -> Name {
    match id.view() {
        SyntaxView::Ident { val, .. } => val.clone(),
        _ => UNDERSCORE.get().clone(),
    }
}

/// The generated entries' signatures (their `#[lean_export]` attributes). A `TacticM α` argument is
/// the Lean closure, run on the handle; each entry builds the ports' closed terms first.
/// `Tactic.saveState`.
pub fn save_state(
    t: &mut TacticM<'_>,
) -> TacticResult<lean_types::lean::elab::term::term_elab_m::TacticSavedState> {
    t.save_state()
}

/// `SavedState.restore b restoreInfo`.
pub fn saved_state_restore(
    t: &mut TacticM<'_>,
    b: &lean_types::lean::elab::term::term_elab_m::TacticSavedState,
    restore_info: bool,
) -> TacticResult<()> {
    t.restore(b, restore_info)
}

/// `mkTacticInfo mctxBefore goalsBefore stx`: the tactic info of `stx`, from the goals before and
/// the current ones.
pub fn mk_tactic_info(
    t: &mut TacticM<'_>,
    mctx_before: lean_types::lean::metavar_context::MetavarContext,
    goals_before: List<MVarId>,
    stx: Syntax,
) -> lean_types::lean::elab::info_tree::types::Info {
    use lean_types::lean::elab::info_tree::types::{
        ElabInfo, ElabInfoApi, Info, InfoApi, TacticInfo, TacticInfoApi,
    };
    use lean_types::lean::elab::tactic::basic::ContextApi;
    let elaborator = t.ctx().elaborator().clone();
    let mctx_after = meta(t).with_mctx_ref(|mctx| mctx.clone());
    // Note: `get_unsolved_goals` prunes solved goals from `t.state.goals` as a side effect, so it
    // MUST always run.
    let goals_after = get_unsolved_goals(t);
    Info::of_tactic_info(TacticInfo::mk(
        ElabInfo::mk(elaborator, stx),
        mctx_before,
        goals_before,
        mctx_after,
        goals_after,
    ))
}

/// `mkInitialTacticInfo stx`: the `TacticM Info` that `mkTacticInfo` builds later from the goals
/// now.
pub fn mk_initial_tactic_info(t: &mut TacticM<'_>, stx: &Syntax) -> lean_obj::Obj {
    use lean_obj::Value;
    // spec 023 FR8: avoid cloning `meta.mctx` (which pins `mctx` to `rc >= 2` and forces
    // copy-on-write during the tactic) when info trees are disabled or slim batch mode elides
    // `mctxBefore`. `get_unsolved_goals` MUST still run because it prunes solved goals.
    // On >= v4.37, stock `evalTactic` may call this function while omitting unused `Core.State`
    // (`x8`), so avoid reading `core(t)` there (defense in depth, spec 036 FR4).
    let goals_before = get_unsolved_goals(t);
    let info_disabled = false;
    let mctx_before = if info_disabled || crate::elab::info_tree::batch::elide_tactic_before_state()
    {
        crate::core::rt::imports::metavar_context_default()
    } else {
        meta(t).with_mctx_ref(|mctx| mctx.clone())
    };
    let stx = stx.clone();
    lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TacticFamily>(
        0,
        move |t, _| {
            Ok(
                mk_tactic_info(t, mctx_before.clone(), goals_before.clone(), stx.clone())
                    .into_obj(),
            )
        },
    )
    .into_obj()
}

/// `isAbortTacticException ex`.
fn is_abort_tactic_exception(ex: &Exception) -> bool {
    use lean_types::lean::exception::ExceptionView;
    matches!(ex.view(), ExceptionView::Internal { id, .. } if { use lean_types::lean::internal_exception_id::InternalExceptionIdApi; calls::nat_to_usize(id.idx()) == calls::nat_to_usize(crate::lean_globals::lean::elab::exception::ABORT_TACTIC_EXCEPTION_ID.get().idx()) })
}

/// `Tactic.run mvarId x`: runs `x` on the single goal `mvarId` (in its context, with no pending
/// metavariables), the unsolved goals after it (also when it aborts).
pub fn run(
    t: &mut lean_types::monad::TermM<'_>,
    mvar_id: &MVarId,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<()>,
) -> TacticResult<List<MVarId>> {
    use lean_obj::monad::MonadHandle;
    use lean_types::lean::elab::term::term_elab_m::TermStateApi as _;
    let decl = t.inner_mut().get_mvar_decl(mvar_id)?;
    let mctx = crate::core::rt::core_m::copy_of(t.inner().ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    let mvar_id = mvar_id.clone();
    t.with_inner(
        |m| m.rebind(&mctx),
        move |t| {
            let pending_saved = t.with_state(|s| s.pending_m_vars().clone());
            t.state().update(|s| s.with_pending_m_vars(List::nil()));
            let tctx = <lean_types::lean::elab::tactic::basic::Context as lean_types::lean::elab::tactic::basic::ContextApi>::mk(
                names::anonymous(),
                true,
            );
            let init = lean_types::lean::elab::term::term_elab_m::TacticState::mk(List::cons(mvar_id, List::nil()));
            let (r, _) = lean_obj::monad::Layer::run(&tctx, init, t.reborrow(), |l| l.with_ctx(&tctx, |tm| {
                lean_obj::except::try_catch(
                    tm,
                    |tm| {
                        x(tm)?;
                        Ok(get_unsolved_goals(tm))
                    },
                    |tm, ex| {
                        if is_abort_tactic_exception(&ex) {
                            Ok(get_unsolved_goals(tm))
                        } else {
                            Err(ex)
                        }
                    },
                )
            }));
            t.state().update(|s| s.with_pending_m_vars(pending_saved));
            r
        },
    )
}

// ---- evalTactic ----

type TacticFn = lean_types::lean::keyed_decls_attribute::AttributeEntry<lean_obj::Obj>;

fn core<'m, 'a>(t: &'m mut TacticM<'a>) -> &'m mut lean_types::monad::CoreM<'a> {
    meta(t).inner_mut()
}

/// `f` with `Core.Context` replaced by `ctx`, seen from `TacticM`.
fn with_core_ctx<R>(
    t: &mut TacticM<'_>,
    ctx: &lean_types::lean::core_m::Context,
    f: impl FnOnce(&mut TacticM<'_>) -> R,
) -> R {
    t.with_inner(
        |term| term.map_inner(|meta| meta.map_inner(|core| core.rebind(ctx))),
        f,
    )
}

/// `Term.withoutCheckDeprecated x` seen from `TacticM`: `x` with Core's `checkDeprecated := .none`
/// (Lean v4.37's switch).
pub(crate) fn without_check_deprecated<R>(
    t: &mut TacticM<'_>,
    f: impl FnOnce(&mut TacticM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi as _;
    let ctx = core(t)
        .ctx()
        .clone()
        .with_check_deprecated(lean_types::lean::core_m::DeprecationCheck::None);
    with_core_ctx(t, &ctx, f)
}

/// `f` with `Term.Context` updated by `g`, seen from `TacticM`.
pub(crate) fn with_term_ctx<R>(
    t: &mut TacticM<'_>,
    g: impl FnOnce(
        lean_types::lean::elab::term::term_elab_m::Context,
    ) -> lean_types::lean::elab::term::term_elab_m::Context,
    f: impl FnOnce(&mut TacticM<'_>) -> R,
) -> R {
    let ctx = g(t.inner().ctx().clone());
    t.with_inner(|term| term.rebind(&ctx), f)
}

/// `f` with the tactic context's `elaborator` set to `decl`.
fn with_elaborator<R>(
    t: &mut TacticM<'_>,
    decl: &Name,
    f: impl FnOnce(&mut TacticM<'_>) -> R,
) -> R {
    use lean_types::lean::elab::tactic::basic::ContextApi;
    let ctx = t.ctx().clone().with_elaborator(decl.clone());
    t.with_ctx(&ctx, f)
}

/// `Term.withoutTacticIncrementality cond act`: `act` without the tactic snapshot when `cond`
/// (reporting, under `trace.Elab.reuse`, where reuse stops).
pub fn without_tactic_incrementality<R>(
    t: &mut TacticM<'_>,
    cond: bool,
    act: impl FnOnce(&mut TacticM<'_>) -> R,
) -> R {
    use lean_types::lean::elab::term::term_elab_m::ContextApi;
    use lean_types::lean::language::basic::{SnapshotBundleApi, SyntaxGuardedApi};
    let opts = crate::env::core_m_ops::checked_options(core(t).ctx());
    with_term_ctx(
        t,
        |ctx| {
            let snap = ctx.tac_snap_q().clone();
            let snap = match snap.get() {
                Some(tac_snap) => {
                    if let Some(old) = tac_snap.old_q().get() {
                        if cond
                            && crate::data::data::options::get_bool(
                                &opts,
                                N_TRACE_ELAB_REUSE.get(),
                                false,
                            )
                        {
                            dbg_trace_reuse_stopped(old.stx());
                        }
                    }
                    if cond {
                        lean_types::Option::none()
                    } else {
                        snap.clone()
                    }
                }
                None => snap.clone(),
            };
            ctx.with_tac_snap_q(snap)
        },
        act,
    )
}

/// `withTacticInfoContext stx x`: `x` as a child node with `stx`'s tactic info (goals before and
/// after).
pub fn with_tactic_info_context<R>(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    // spec 023 FR8: skip capturing `mctxBefore` when info trees are disabled or slim batch mode
    // elides `mctxBefore` so `meta.mctx` stays exclusive (`rc == 1`) throughout the tactic.
    // `get_unsolved_goals` MUST still run because it prunes solved goals from `t.state.goals`.
    let goals_before = get_unsolved_goals(t);
    if !core(t).with_state(|s| s.info_state().enabled()) {
        let r = x(t)?;
        let _ = get_unsolved_goals(t);
        return Ok(r);
    }
    let mctx_before = if crate::elab::info_tree::batch::elide_tactic_before_state() {
        crate::core::rt::imports::metavar_context_default()
    } else {
        meta(t).with_mctx_ref(|mctx| mctx.clone())
    };
    let stx = stx.clone();
    with_info_tree_context(t, x, move |t, trees| {
        use lean_types::lean::elab::info_tree::types::{InfoTree, InfoTreeApi};
        let info = mk_tactic_info(t, mctx_before, goals_before, stx);
        Ok(InfoTree::node(info, trees))
    })
}

/// `withInfoTreeContext x mkInfoTree` at `TacticM` (Lean/Elab/InfoTree/Main.lean): `x`'s trees
/// replaced by the one `mkInfoTree` builds from them, appended to the saved ones (also when `x`
/// fails).
pub(crate) fn with_info_tree_context<R>(
    t: &mut TacticM<'_>,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
    mk_info_tree: impl FnOnce(
        &mut TacticM<'_>,
        lean_types::lean::data::persistent_array::PersistentArray<
            lean_types::lean::elab::info_tree::types::InfoTree,
        >,
    ) -> TacticResult<lean_types::lean::elab::info_tree::types::InfoTree>,
) -> TacticResult<R> {
    use lean_types::lean::core_m::StateApi;
    use lean_types::lean::elab::info_tree::types::InfoStateApi;
    let enabled = core(t).with_state(|s| s.info_state().enabled());
    if !enabled {
        return x(t);
    }
    // getResetInfoTrees
    let trees_saved = core(t).with_state(|s| s.info_state().trees().clone());
    core(t).state().update(|s| {
        let i = s.info_state().clone().with_trees(::lean_obj::retype(
            crate::data::data::persistent_array::empty(),
        ));
        s.with_info_state(i)
    });
    let r = x(t);
    let trees = core(t).with_state(|s| s.info_state().trees().clone());
    let tree = mk_info_tree(t, trees)?;
    core(t).state().update(|s| {
        let i = s
            .info_state()
            .clone()
            .with_trees(crate::data::data::persistent_array::push(trees_saved, tree));
        s.with_info_state(i)
    });
    r
}

/// `profileitM Exception category opts x decl` at `TacticM`: `x` timed under `category` when the
/// profiler is on (Lean's `profileitIOUnsafe` over the action applied to the handle's context);
/// `lean_profileit` runs it directly otherwise.
fn profileit_tactic(
    t: &mut TacticM<'_>,
    category: &str,
    opts: &lean_types::lean::data::options::Options,
    decl: Name,
    caps: Vec<lean_obj::Obj>,
    x: fn(&mut TacticM<'_>, &[lean_obj::Obj]) -> TacticResult<()>,
) -> TacticResult<()> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    if !crate::data::util::profile::get_profiler(opts.clone()) {
        return x(t, &caps);
    }
    let action = Closure::from_monadic_fn_with::<lean_types::monad::TacticFamily>(
        caps,
        0,
        move |t, c, _| match x(t, c) {
            Ok(()) => Ok(lean_obj::Obj::boxed(0)),
            Err(e) => Err(e.into_obj()),
        },
    );
    let n = <TacticM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn_with(vec![action.into_obj()], n + 1, |c, mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(Closure::cast_ref(&c[0]).apply(args)))
    });
    let eio = bind
        .call(t, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r: Result<lean_obj::Obj, Exception> =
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
    t: &mut TacticM<'_>,
    stx: &Syntax,
    f: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    let ctx = core(t).ctx().clone();
    let r = slean_init::core_data::init::prelude::replace_ref(stx, ctx.r#ref());
    let ctx = ctx.with_ref(r.clone());
    let curr = ctx.curr_rec_depth().clone();
    // a maximum of `0` is no limit (Lean/Exception.lean's `withIncRecDepth`)
    if !ctx.to_cold().max_rec_depth().is_zero() && curr == *ctx.to_cold().max_rec_depth() {
        return Err(crate::core::rt::core_m::max_rec_depth_error(r));
    }
    let ctx = ctx.with_curr_rec_depth(curr.add(&Nat::small(1)));
    let st = core(t).with_state(|s| s.clone());
    let fresh = st.next_macro_scope().clone();
    core(t)
        .state()
        .set(st.with_next_macro_scope(fresh.add(&Nat::small(1))));
    let cold = ctx.to_cold().clone().with_curr_macro_scope(fresh);
    let ctx = ctx.with_to_cold(cold);
    with_core_ctx(t, &ctx, f)
}

/// `evalTactic stx`: runs the tactic `stx` (a sequence, the elaborators of its kind, or its
/// macros), backtracking between alternatives and reporting the last failure.
pub fn eval_tactic_impl(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_obj::Value;
    crate::env::core_m_ops::check_system(core(t), lean_obj::LString::new("tactic execution"))?;
    let opts = crate::env::core_m_ops::checked_options(core(t).ctx());
    let decl = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    profileit_tactic(
        t,
        "tactic execution",
        &opts,
        decl,
        vec![stx.clone().into_obj()],
        |t, c| {
            let stx = Syntax::cast_ref(&c[0]);
            with_ref_rec_depth_fresh_scope(t, stx, |t| eval_tactic_body(t, stx))
        },
    )
}

fn eval_tactic_body(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => {
            if crate::tactic::calls::name_beq(kind, N_NULL_KIND.get()) {
                let args: Vec<Syntax> = args.iter().cloned().collect();
                return without_tactic_incrementality(t, true, |t| {
                    with_tactic_info_context(t, stx, |t| {
                        for a in &args {
                            eval_tactic_impl(t, a)?;
                        }
                        Ok(())
                    })
                });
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
                    let eval_fns = crate::env::keyed_decls_attribute::get_entries(
                        crate::lean_globals::lean::elab::tactic::basic::TACTIC_ELAB_ATTRIBUTE.get(),
                        env.clone(),
                        &kind,
                    );
                    let macros = crate::env::keyed_decls_attribute::get_entries(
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
                                "Tactic `",
                                crate::core::rt::message::of_name(&kind),
                                "` has not been implemented"
                            ),
                        );
                    }
                    let s = t.save_state()?;
                    expand_eval_entry(t, stx, s, macros, eval_fns)
                },
                true,
                tag.as_str(),
            )
        }
        SyntaxView::Missing => Ok(()),
        _ => throw_error(
            meta(t),
            m!(
                "Unexpected tactic",
                crate::core::rt::message::indent_d(crate::data::vocab::message_format::of_syntax(
                    stx.clone()
                ))
            ),
        ),
    }
}

/// `expandEval s macros evalFns #[]`: the macros first (compiled), then the elaborators.
fn expand_eval_entry(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    s: lean_types::lean::elab::term::term_elab_m::TacticSavedState,
    macros: List<TacticFn>,
    eval_fns: List<TacticFn>,
) -> TacticResult<()> {
    if matches!(macros.view(), ListView::Nil) {
        return eval(t, stx, &s, &eval_fns, LArray::new());
    }
    expand_eval_impl(t, stx, &s, &macros, &eval_fns, LArray::new())
}

/// `throwExs failures`: the last failure's state restored and its exception rethrown.
pub fn throw_exs(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    failures: &LArray<lean_types::lean::elab::tactic::basic::EvalTacticFailure>,
) -> TacticResult<()> {
    use lean_types::lean::elab::tactic::basic::EvalTacticFailureApi;
    match failures.iter().last() {
        Some(fail) => {
            t.restore(fail.state(), true)?;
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

/// `evalTactic.throwNotAccepted stx msg` (private): `msg` thrown at `stx`, which no macro or
/// elaborator accepted, after the warning when `stx` is deprecated (`withDeprecatedSyntaxCheck`
/// did not run, or its warning was backtracked), inside `stx`'s tactic info context.
pub fn throw_not_accepted(t: &mut TacticM<'_>, stx: &Syntax, msg: MessageData) -> TacticResult<()> {
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if !crate::elab::deprecated_syntax::is_deprecated_syntax(meta(t).env(), &kind) {
        return calls::throw_error_at(meta(t), stx, msg);
    }
    with_tactic_info_context(t, stx, |t| {
        crate::elab::term::term_elab_m::report_deprecated_syntax(t.inner_mut(), stx)?;
        calls::throw_error_at(meta(t), stx, msg)
    })
}

/// The export of `evalTactic.throwNotAccepted`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.evalTactic.throwNotAccepted",
    boxed
)]
pub fn entry_throw_not_accepted(
    t: &mut TacticM<'_>,
    stx: Syntax,
    msg: MessageData,
) -> TacticResult<()> {
    throw_not_accepted(t, &stx, msg)
}

/// `withDeprecatedSyntaxCheck stx x` (private): `x`, which elaborates `stx` or its macro
/// expansion; when `stx`'s kind is deprecated, `stx` is reported first and `x` reports
/// deprecations only in syntax written by the user (`Term.withoutCheckDeprecatedSynthetic`).
pub fn with_deprecated_syntax_check<R>(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if !crate::elab::deprecated_syntax::is_deprecated_syntax(meta(t).env(), &kind) {
        return x(t);
    }
    crate::elab::term::term_elab_m::report_deprecated_syntax(t.inner_mut(), stx)?;
    without_check_deprecated_synthetic_tactic(t, x)
}

/// The export of `withDeprecatedSyntaxCheck`.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.withDeprecatedSyntaxCheck", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_with_deprecated_syntax_check(
    t: &mut TacticM<'_>,
    stx: Syntax,
    x: lean_obj::Obj,
) -> TacticResult<lean_obj::Obj> {
    with_deprecated_syntax_check(t, &stx, |t| {
        <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x)
            .call(t, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// `Term.withoutCheckDeprecatedSynthetic x` at `TacticM`: Core's `checkDeprecated := .userWritten`
/// when it is `.all`.
pub(crate) fn without_check_deprecated_synthetic_tactic<R>(
    t: &mut TacticM<'_>,
    x: impl FnOnce(&mut TacticM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::{ContextApi as _, DeprecationCheck};
    let ctx = core(t).ctx().clone();
    let ctx = if matches!(ctx.check_deprecated(), DeprecationCheck::All) {
        ctx.with_check_deprecated(DeprecationCheck::UserWritten)
    } else {
        ctx
    };
    with_core_ctx(t, &ctx, x)
}

/// `handleEx declName s failures ex k`: a failure of the alternative `declName` recorded (its
/// state saved, the original restored) and the next alternatives tried with `k`, unless it
/// disallows fallback or the exception is not a tactic failure.
pub fn handle_ex(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    decl_name: &Name,
    s: &lean_types::lean::elab::term::term_elab_m::TacticSavedState,
    failures: LArray<lean_types::lean::elab::tactic::basic::EvalTacticFailure>,
    ex: Exception,
    k: impl FnOnce(
        &mut TacticM<'_>,
        LArray<lean_types::lean::elab::tactic::basic::EvalTacticFailure>,
    ) -> TacticResult<()>,
) -> TacticResult<()> {
    use lean_types::lean::elab::tactic::basic::{EvalTacticFailure, EvalTacticFailureApi};
    use lean_types::lean::exception::ExceptionView;
    use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
    let _ = stx;
    let no_fallback = crate::env::attributes::has_tag(
        crate::lean_globals::lean::elab::tactic::basic::NO_FALLBACK_ATTR.get(),
        meta(t).env(),
        decl_name.clone(),
    );
    match ex.view() {
        ExceptionView::Error { .. } => {
            if no_fallback {
                return Err(ex);
            }
            let ex2 = ex.clone();
            crate::core::rt::trace::trace(t, N_ELAB_TACTIC_BACKTRACK.get(), || {
                crate::env::exception::to_message_data(ex2)
            })?;
            let saved = t.save_state()?;
            let failures = failures.push(EvalTacticFailure::mk(ex, saved));
            t.restore(s, true)?;
            k(t, failures)
        }
        ExceptionView::Internal { id, .. } => {
            let id = calls::nat_to_usize(id.idx());
            if id
                == calls::nat_to_usize(
                    crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID
                        .get()
                        .idx(),
                )
            {
                t.restore(s, true)?;
                k(t, failures)
            } else if id
                == calls::nat_to_usize(
                    crate::lean_globals::lean::elab::exception::ABORT_TACTIC_EXCEPTION_ID
                        .get()
                        .idx(),
                )
            {
                if no_fallback {
                    return Err(ex);
                }
                use lean_types::lean::core_m::StateApi;
                let log = core(t).with_state(|s| s.messages().clone());
                for msg in crate::data::vocab::message::to_list(&log).iter() {
                    use lean_types::lean::message::BaseMessageApi;
                    let data = msg.data().clone();
                    crate::core::rt::trace::trace(t, N_ELAB_TACTIC_BACKTRACK.get(), || data)?;
                }
                let saved = t.save_state()?;
                let failures = failures.push(EvalTacticFailure::mk(ex, saved));
                t.restore(s, true)?;
                k(t, failures)
            } else {
                Err(ex)
            }
        }
    }
}

/// `eval s evalFns failures`: the elaborators of the tactic's kind in turn, until one succeeds.
pub fn eval(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    s: &lean_types::lean::elab::term::term_elab_m::TacticSavedState,
    eval_fns: &List<TacticFn>,
    failures: LArray<lean_types::lean::elab::tactic::basic::EvalTacticFailure>,
) -> TacticResult<()> {
    use lean_obj::Value;
    use lean_types::lean::keyed_decls_attribute::{AttributeEntryApi, OLeanEntryApi};
    let (eval_fn, rest) = match eval_fns.view() {
        ListView::Nil => return throw_exs(t, stx, &failures),
        ListView::Cons { head, tail } => (head.clone(), tail.clone()),
    };
    let decl_name = eval_fn.to_o_lean_entry().decl_name().clone();
    lean_obj::except::try_catch(
        t,
        |t| {
            let incremental = is_incremental_elab(t, &decl_name);
            without_tactic_incrementality(t, !incremental, |t| {
                with_elaborator(t, &decl_name, |t| {
                    with_tactic_info_context(t, stx, |t| {
                        with_deprecated_syntax_check(t, stx, |t| {
                            let f = lean_obj::closure::Closure::from_obj(eval_fn.value().clone());
                            f.call(t, vec![stx.clone().into_obj()])
                                .map_err(Exception::from_obj)?;
                            if !eval_fn.is_builtin() {
                                // TacticM's `modifyEnv` is MetaM's: the Meta cache is reset too.
                                record_extra_mod_use_from_decl(t, &decl_name, true)?;
                            }
                            Ok(())
                        })
                    })
                })
            })
        },
        |t, ex| {
            handle_ex(t, stx, &decl_name, s, failures, ex, |t, failures| {
                eval(t, stx, s, &rest, failures)
            })
        },
    )
}

lean_obj::import! {
    fn snapshot_task_get(t: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Language_SnapshotTask_get___redArg";
    fn snapshot_task_finished(stx: lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Language_SnapshotTask_finished___redArg";
    fn snapshot_task_cancel_rec(inst: lean_obj::Obj, t: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Language_SnapshotTask_cancelRec___redArg";
    fn to_snapshot_tree_go(s: lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Elab_Tactic_instToSnapshotTreeTacticParsedSnapshot_go___boxed";
    fn task_map_core(f: lean_obj::Obj, t: lean_obj::Obj, prio: u32, sync: u8, keep_alive: u8) -> lean_obj::Obj = "lean_task_map_core";
    fn promise_result_opt(p: &lean_obj::Obj) -> lean_obj::Obj = "lean_io_promise_result_opt";
}

/// The `Snapshot` fields a structure instance in `expandEval` gets by default (`desc` is the
/// declaration's name, `traces` empty).
fn expand_eval_snapshot() -> lean_types::lean::language::basic::Snapshot {
    use lean_types::lean::language::basic::{Snapshot, SnapshotApi};
    use lean_types::lean::util::trace::{TraceState, TraceStateApi};
    let desc = slean_init::core_data::init::data::to_string::name::name_to_string(
        N_EXPAND_EVAL_DECL.get().clone(),
        true,
    );
    Snapshot::mk(
        desc,
        crate::lean_globals::lean::language::basic::EMPTY
            .get()
            .clone(),
        lean_types::Option::none(),
        TraceState::mk(
            0,
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        ),
        false,
    )
}

/// `promise.resultD default` (`IO.Promise.resultD`, macro-inline: the result task mapped with
/// `getD`, synchronously).
fn promise_result_d(
    promise: &lean_types::init::system::promise::Promise<
        lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
    >,
) -> lean_obj::Obj {
    use lean_obj::Value;
    let dflt =
        crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_TACTIC_PARSED_SNAPSHOT_DEFAULT
            .get()
            .clone();
    let f = lean_obj::closure::Closure::from_fn_with(vec![dflt.into_obj()], 1, |c, mut args| {
        let o = lean_types::Option::<lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot>::from_obj(args.remove(0));
        match o.get() {
            Some(v) => v.clone().into_obj(),
            None => c[0].clone(),
        }
    });
    let p = promise.clone().into_obj();
    let t = promise_result_opt(&p);
    task_map_core(f.into_obj(), t, 0, 1, 0)
}

/// `expandEval s macros evalFns failures`: the macros of the tactic's kind in turn (the last one
/// reusing or creating the incremental snapshot), then its elaborators.
pub fn expand_eval_impl(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    s: &lean_types::lean::elab::term::term_elab_m::TacticSavedState,
    macros: &List<TacticFn>,
    eval_fns: &List<TacticFn>,
    failures: LArray<lean_types::lean::elab::tactic::basic::EvalTacticFailure>,
) -> TacticResult<()> {
    use lean_obj::Value;
    use lean_types::lean::keyed_decls_attribute::{AttributeEntryApi, OLeanEntryApi};
    let (mac, ms) = match macros.view() {
        ListView::Nil => return eval(t, stx, s, eval_fns, failures),
        ListView::Cons { head, tail } => (head.clone(), tail.clone()),
    };
    let decl_name = mac.to_o_lean_entry().decl_name().clone();
    lean_obj::except::try_catch(
        t,
        |t| {
            with_elaborator(t, &decl_name, |t| {
                with_tactic_info_context(t, stx, |t| {
                    with_deprecated_syntax_check(t, stx, |t| {
                        let x = lean_obj::closure::Closure::from_obj(mac.value().clone())
                            .apply(vec![stx.clone().into_obj()]);
                        let stx2 = Syntax::from_obj(crate::elab::util::lift_macro_m(t, &x)?);
                        record_extra_mod_use_from_decl(t, &decl_name, true)?;
                        if matches!(eval_fns.view(), ListView::Nil)
                            && matches!(ms.view(), ListView::Nil)
                        {
                            if let Some(r) = expand_eval_incremental(t, stx, &stx2)? {
                                return Ok(r);
                            }
                        }
                        eval_tactic_impl(t, &stx2)
                    })
                })
            })
        },
        |t, ex| {
            handle_ex(t, stx, &decl_name, s, failures, ex, |t, failures| {
                expand_eval_impl(t, stx, s, &ms, eval_fns, failures)
            })
        },
    )
}

/// The incremental branch of `expandEval` (only for a single macro and no elaborators): with a
/// tactic snapshot, reuses the old one when the macro expansion ran in the same state, resolves the
/// new one, and evaluates `stx'` under the next snapshot (`Some`); `None` without a snapshot.
fn expand_eval_incremental(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    stx2: &Syntax,
) -> TacticResult<Option<()>> {
    use lean_obj::Value;
    use lean_types::lean::core_m::{
        ColdApi as _, ContextApi as _, SavedStateApi as _, StateApi as _,
    };
    use lean_types::lean::data::persistent_array::PersistentArrayApi;
    use lean_types::lean::elab::term::term_elab_m::{
        ContextApi, TacticFinishedSnapshot, TacticFinishedSnapshotApi, TacticParsedSnapshot,
        TacticParsedSnapshotApi, TacticParsedSnapshotInner, TacticParsedSnapshotInnerApi,
        TacticSavedStateApi, TermSavedStateApi,
    };
    use lean_types::lean::language::basic::{
        SnapshotBundle, SnapshotBundleApi, SnapshotTask, SnapshotTaskApi, SyntaxGuarded,
        SyntaxGuardedApi, TransformedSnap, TransformedSnapApi,
    };
    use lean_types::lean::meta::basic::SavedStateApi as _;
    use lean_types::lean::util::trace::TraceStateApi;
    let term_ctx = t.inner().ctx().clone();
    let snap = match term_ctx.tac_snap_q().get() {
        Some(snap) => snap.clone(),
        None => return Ok(None),
    };
    let next_macro_scope = core(t).with_state(|s| s.next_macro_scope().clone());
    let trace_state = core(t).with_state(|s| s.trace_state().clone());
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    let old_q: Option<TacticParsedSnapshot> = (|| {
        let old = snap.old_q().get()?.clone();
        if !slean_init::core_data::init::prelude::syntax_is_of_kind(old.stx().clone(), &kind) {
            return None;
        }
        let val = TacticParsedSnapshot::from_obj(snapshot_task_get(old.val().clone().into_obj()));
        let finished = TacticFinishedSnapshot::from_obj(snapshot_task_get(
            val.transformed().raw().finished().clone().into_obj(),
        ));
        let state = finished.state_q().get()?.clone();
        let core_saved = state.term().meta().core().to_state().clone();
        if *core_saved.next_macro_scope() != next_macro_scope {
            return None;
        }
        if calls::nat_to_usize(core_saved.trace_state().traces().size()) != 0 {
            return None;
        }
        if calls::nat_to_usize(trace_state.traces().size()) != 0 {
            return None;
        }
        Some(val)
    })();
    if snap.old_q().get().is_some() && old_q.is_none() {
        if let Some(old) = snap.old_q().get() {
            let inst = lean_obj::closure::Closure::from_fn(2, |mut args| {
                let x = args.pop().expect("two arguments");
                let s = args.pop().expect("two arguments");
                to_snapshot_tree_go(s, x)
            });
            let _ = snapshot_task_cancel_rec(inst.into_obj(), old.val().clone().into_obj());
        }
    }
    let promise = lean_types::externs::init::system::promise::new::<TacticParsedSnapshot>();
    let cancel_tk_q = core(t).ctx().to_cold().cancel_tk_q().clone();
    let saved = t.save_state()?;
    let finished_snap = TacticFinishedSnapshot::mk(
        expand_eval_snapshot(),
        lean_types::Option::some(saved),
        LArray::new(),
    );
    let finished = SnapshotTask::<TacticFinishedSnapshot>::from_obj(snapshot_task_finished(
        lean_types::Option::some(stx2.clone()).into_obj(),
        finished_snap.into_obj(),
    ));
    let raw = TacticParsedSnapshotInner::<TacticParsedSnapshot>::mk(
        expand_eval_snapshot(),
        stx2.clone(),
        lean_types::Option::none(),
        finished,
    );
    let transform = lean_types::lean::language::basic::SnapshotTreeTransform::from_obj(
        crate::lean_globals::lean::language::basic::INST_INHABITED_SNAPSHOT_TREE_TRANSFORM_DEFAULT
            .get()
            .clone()
            .into_obj(),
    );
    let stx2_q = lean_types::Option::some(stx2.clone());
    let next_task = SnapshotTask::<TacticParsedSnapshot>::mk(
        stx2_q.clone(),
        crate::elab::language::basic::default_reporting_range(&stx2_q),
        cancel_tk_q,
        lean_types::Task::from_obj(promise_result_d(&promise)),
    );
    let new_snap = TacticParsedSnapshot::mk(
        TransformedSnap::mk(raw, transform),
        LArray::from_vec(vec![next_task]),
    );
    let _ = lean_types::externs::init::system::promise::resolve(new_snap, snap.new());
    let next_old = old_q.and_then(|old| {
        let next0 = old.next().iter().next()?.clone();
        Some(SyntaxGuarded::mk(
            old.transformed().raw().stx().clone(),
            next0,
        ))
    });
    let bundle = SnapshotBundle::mk(lean_types::Option::from_option(next_old), promise);
    with_term_ctx(
        t,
        |ctx| ctx.with_tac_snap_q(lean_types::Option::some(bundle)),
        |t| eval_tactic_impl(t, stx2),
    )?;
    Ok(Some(()))
}

// ---- the rest of Tactic.Basic ----

/// `goalsToMessageData goals`: the goals, separated by blank lines.
pub fn goals_to_message_data(goals: &List<MVarId>) -> MessageData {
    let items: Vec<MessageData> = goals
        .iter()
        .map(|g| MessageData::of_goal(g.clone()))
        .collect();
    crate::data::vocab::message::message_join_sep(List::from_vec(items), m!("\n\n"))
}

/// `Term.reportUnsolvedGoals goals`: logs the unsolved goals and admits them.
pub fn report_unsolved_goals(m: &mut MetaM<'_>, goals: &List<MVarId>) -> MetaResult<()> {
    let msg = MessageData::tagged(
        N_TACTIC_UNSOLVED_GOALS.get().clone(),
        m!("unsolved goals\n", goals_to_message_data(goals)),
    );
    crate::core::rt::log::log_error(m, msg)?;
    for g in goals.iter() {
        admit_goal(m, g, true)?;
    }
    Ok(())
}

/// `closeUsingOrAdmit tac`: closes the main goal with `tac`; on failure (runtime exceptions
/// included), with recovery on, logs the exception and admits the goal.
pub fn close_using_or_admit(
    t: &mut TacticM<'_>,
    tac: impl FnOnce(&mut TacticM<'_>) -> TacticResult<()>,
) -> TacticResult<()> {
    let (mvar_id, mvar_ids) = match get_unsolved_goals(t).view() {
        ListView::Cons { head, tail } => (head.clone(), tail.clone()),
        ListView::Nil => return throw_no_goals_to_be_solved(t),
    };
    lean_obj::except::try_catch_runtime(
        t,
        |t| focus_and_done(t, tac),
        |t, ex| {
            if t.recover() {
                crate::core::rt::log::log_exception(t, &ex)?;
                admit_goal(meta(t), &mvar_id, true)?;
                t.set_goals(mvar_ids);
                Ok(())
            } else {
                Err(ex)
            }
        },
    )
}

/// `withSuppressedMessages action`: the message log restored after `action` (also when it fails).
pub fn with_suppressed_messages<R>(
    t: &mut TacticM<'_>,
    action: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    use lean_types::lean::core_m::StateApi;
    let initial = core(t).with_state(|s| s.messages().clone());
    let r = action(t);
    core(t).state().update(|s| s.with_messages(initial));
    r
}

/// `withCapturedMessages action`: `action`'s result with the messages it logged, which are taken
/// back out of the log.
pub fn with_captured_messages<R>(
    t: &mut TacticM<'_>,
    action: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<(R, List<lean_types::lean::message::BaseMessage<MessageData>>)> {
    use lean_types::lean::core_m::StateApi;
    let initial = core(t).with_state(|s| s.messages().clone());
    let initial_count = crate::data::vocab::message::to_list(&initial)
        .iter()
        .count();
    let r = action(t)?;
    let now = core(t).with_state(|s| s.messages().clone());
    let new_msgs: Vec<lean_types::lean::message::BaseMessage<MessageData>> =
        crate::data::vocab::message::to_list(&now)
            .iter()
            .skip(initial_count)
            .cloned()
            .collect();
    core(t).state().update(|s| s.with_messages(initial));
    Ok((r, List::from_vec(new_msgs)))
}

/// `hasErrorMessages msgs`.
pub fn has_error_messages(
    msgs: &List<lean_types::lean::message::BaseMessage<MessageData>>,
) -> bool {
    use lean_types::lean::message::{BaseMessageApi, MessageSeverity};
    msgs.iter()
        .any(|m| matches!(m.severity(), MessageSeverity::Error))
}

/// `throwOrLogErrorAt ref msg`: logged with recovery on, thrown otherwise.
pub fn throw_or_log_error_at(
    t: &mut TacticM<'_>,
    r: &Syntax,
    msg: MessageData,
) -> TacticResult<()> {
    if t.recover() {
        crate::core::rt::log::log_exception(t, &Exception::error(r.clone(), msg))
    } else {
        calls::throw_error_at(meta(t), r, msg)
    }
}

/// `throwOrLogError msg`, at the current reference.
pub fn throw_or_log_error(t: &mut TacticM<'_>, msg: MessageData) -> TacticResult<()> {
    use lean_types::lean::core_m::ContextApi;
    let r = core(t).ctx().r#ref().clone();
    throw_or_log_error_at(t, &r, msg)
}

/// `withMacroExpansion beforeStx afterStx x`: `x` under a macro expansion info node and with the
/// expansion on the macro stack.
pub fn with_macro_expansion<R>(
    t: &mut TacticM<'_>,
    before: &Syntax,
    after: &Syntax,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi;
    use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi};
    let (b, a) = (before.clone(), after.clone());
    let (b2, a2) = (before.clone(), after.clone());
    with_info_tree_context(
        t,
        move |t| {
            with_term_ctx(
                t,
                |ctx| {
                    let stack = List::cons(MacroStackElem::mk(b, a), ctx.macro_stack().clone());
                    ctx.with_macro_stack(stack)
                },
                x,
            )
        },
        move |t, trees| {
            use lean_types::lean::elab::info_tree::types::{
                Info, InfoApi, InfoTree, InfoTreeApi, MacroExpansionInfo, MacroExpansionInfoApi,
            };
            let lctx = meta(t).lctx().clone();
            let info = Info::of_macro_expansion_info(MacroExpansionInfo::mk(lctx, b2, a2));
            Ok(InfoTree::node(info, trees))
        },
    )
}

/// `adaptExpander exp stx`: evaluates the expansion `exp stx` under its macro expansion.
pub fn adapt_expander(
    t: &mut TacticM<'_>,
    exp: impl FnOnce(&mut TacticM<'_>, &Syntax) -> TacticResult<Syntax>,
    stx: &Syntax,
) -> TacticResult<()> {
    let stx2 = exp(t, stx)?;
    with_macro_expansion(t, stx, &stx2, |t| eval_tactic_impl(t, &stx2))
}

/// `withRef stx f` at `TacticM`: `f` with `stx` as the reference (when it has a position).
pub fn with_ref<R>(t: &mut TacticM<'_>, stx: &Syntax, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R {
    use lean_types::lean::core_m::ContextApi as _;
    let ctx = core(t).ctx().clone();
    let r = slean_init::core_data::init::prelude::replace_ref(stx, ctx.r#ref());
    let ctx = ctx.with_ref(r);
    with_core_ctx(t, &ctx, f)
}

/// `logException ex` at `TacticM`.
pub fn log_exception_tactic(t: &mut TacticM<'_>, ex: Exception) -> TacticResult<()> {
    crate::core::rt::log::log_exception(t, &ex)
}

/// `withRestoreOrSaveFull reusableResult? tacSnap? act` (Tactic, with Term's, Meta's and Core's
/// layers inlined): with a reusable result, restores its states (resolving the new snapshot with
/// the old one) and skips `act`; otherwise runs `act` under `tacSnap?` and saves the full state,
/// the heartbeats `act` used included.
pub fn with_restore_or_save_full<R: Clone>(
    t: &mut TacticM<'_>,
    reusable: Option<(
        R,
        lean_types::lean::elab::term::term_elab_m::TacticSavedState,
    )>,
    tac_snap: lean_types::Option<
        lean_types::lean::language::basic::SnapshotBundle<
            lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
        >,
    >,
    act: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<(
    R,
    lean_types::lean::elab::term::term_elab_m::TacticSavedState,
)> {
    use lean_types::lean::core_m::{
        ContextApi as _, SavedState as CoreSavedState, SavedStateApi as _,
    };
    use lean_types::lean::elab::term::term_elab_m::{
        ContextApi as _, TacticSavedState, TacticSavedStateApi, TermSavedState, TermSavedStateApi,
    };
    use lean_types::lean::language::basic::{SnapshotBundleApi, SyntaxGuardedApi};
    use lean_types::lean::meta::basic::{SavedState as MetaSavedState, SavedStateApi as _};
    if let Some((_, state)) = &reusable {
        t.state().set(state.tactic().clone());
        // Term
        t.inner_mut().state().set(state.term().elab().clone());
        if let Some(snap) = tac_snap.get() {
            match snap.old_q().get() {
                None => {
                    return throw_error(
                        meta(t),
                        calls::string_to_message_data(
                            "withRestoreOrSaveFull: expected old snapshot in `tacSnap?`",
                        ),
                    );
                }
                Some(old) => {
                    let v =
                        lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot::from_obj(
                            snapshot_task_get(old.val().clone().into_obj()),
                        );
                    let _ = lean_types::externs::init::system::promise::resolve(v, snap.new());
                }
            }
        }
    }
    let tac_snap2 = tac_snap.clone();
    let (a, term_meta, core_saved) = with_term_ctx(
        t,
        move |c| c.with_tac_snap_q(tac_snap2),
        |t| {
            // Meta
            if let Some((_, state)) = &reusable {
                meta(t).state().set(state.term().meta().meta().clone());
            }
            // Core
            let (a, core_saved) = match &reusable {
                Some((val, state)) => {
                    if lean_types::compat::core_ctx_is_recording_deps(core(t).ctx()) {
                        calls::lean_panic("assertion violation: !(← read).isRecordingDeps");
                    }
                    let saved: CoreSavedState = state.term().meta().core().clone();
                    core(t).state().set(saved.to_state().clone());
                    let _ = slean_init::system::init::system::io::add_heartbeats(
                        saved.passed_heartbeats(),
                    );
                    (val.clone(), saved)
                }
                None => {
                    let start = lean_types::externs::init::system::io::get_num_heartbeats();
                    let a = act(t)?;
                    let s = core(t).with_state(|s| s.clone());
                    let stop = lean_types::externs::init::system::io::get_num_heartbeats();
                    (a, CoreSavedState::mk(s, stop.sub(&start)))
                }
            };
            let meta_state = meta(t).with_state(|s| s.clone());
            Ok::<_, Exception>((a, meta_state, core_saved))
        },
    )?;
    let meta_saved = MetaSavedState::mk(core_saved, term_meta);
    let elab = t.inner().with_state(|s| s.clone());
    let term_saved = TermSavedState::mk(meta_saved, elab);
    let tactic = t.get_state();
    Ok((a, TacticSavedState::mk(term_saved, tactic)))
}

/// `promise.resultD dflt` (`IO.Promise.resultD`, macro-inline: the result task mapped with
/// `getD`, synchronously).
pub fn promise_result_d_with<T: lean_obj::Value + Clone + 'static>(
    promise: &lean_types::init::system::promise::Promise<T>,
    dflt: T,
) -> lean_obj::Obj {
    use lean_obj::Value;
    let f = lean_obj::closure::Closure::from_fn_with(vec![dflt.into_obj()], 1, |c, mut args| {
        let o = lean_types::Option::<T>::from_obj(args.remove(0));
        match o.get() {
            Some(v) => v.clone().into_obj(),
            None => c[0].clone(),
        }
    });
    let p = promise.clone().into_obj();
    let t = promise_result_opt(&p);
    task_map_core(f.into_obj(), t, 0, 1, 0)
}

/// `withSaveInfoContext x` at `TacticM` (Lean/Elab/InfoTree/Main.lean): with info trees enabled,
/// the trees `x` adds (its metavariables substituted) wrapped in the command context after it
/// ran, failing or not, after the trees that were there before.
pub fn with_save_info_context<R>(
    t: &mut TacticM<'_>,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    with_save_info_context_in(t, |t| t.inner_mut().inner_mut(), x)
}

/// `withSaveInfoContext x` at `TermElabM`.
pub fn with_save_info_context_term<R>(
    t: &mut lean_types::monad::TermM<'_>,
    x: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    with_save_info_context_in(t, |t| t.inner_mut(), x)
}

/// `withSaveInfoContext x` at a monad over `MetaM` (`meta_of` reaches its `MetaM` layer): `x` with
/// fresh info trees, then each tree it made wrapped in the current command context and appended to
/// the saved ones (also when `x` throws).
pub fn with_save_info_context_in<'b, H, R>(
    t: &mut H,
    meta_of: impl for<'x> Fn(&'x mut H) -> &'x mut MetaM<'b>,
    x: impl FnOnce(&mut H) -> TacticResult<R>,
) -> TacticResult<R> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfo, CommandContextInfoApi, InfoStateApi, InfoTree, InfoTreeApi,
        PartialContextInfo, PartialContextInfoApi,
    };
    use lean_types::lean::meta::basic::StateApi as _;
    if !meta_of(t)
        .inner_mut()
        .with_state(|s| s.info_state().enabled())
    {
        return x(t);
    }
    // getResetInfoTrees
    let trees_saved = meta_of(t)
        .inner_mut()
        .with_state(|s| s.info_state().trees().clone());
    meta_of(t).inner_mut().state().update(|s| {
        let i = s.info_state().clone().with_trees(::lean_obj::retype(
            crate::data::data::persistent_array::empty(),
        ));
        s.with_info_state(i)
    });
    let r = x(t);
    // The finalizer: `CommandContextInfo.save` (each tree's context; nothing changes between them).
    let ctx = meta_of(t).inner_mut().ctx().clone();
    let (env, ngen, st) = meta_of(t)
        .inner_mut()
        .with_state(|s| (s.env().clone(), s.ngen().clone(), s.info_state().clone()));
    let info = CommandContextInfo::mk(
        env,
        lean_types::Option::none(),
        ctx.to_cold().file_map().clone(),
        meta_of(t).with_state(|s| s.mctx().clone()),
        crate::env::core_m_ops::checked_options(&ctx),
        ctx.to_cold().curr_namespace().clone(),
        ctx.to_cold().open_decls().clone(),
        ngen,
    );
    let assignment = st.assignment().clone();
    use lean_obj::Value;
    let caps = vec![assignment.into_obj(), info.into_obj()];
    let f = lean_obj::closure::Closure::from_fn_with(caps, 1, |c, mut args| {
        let tree = InfoTree::from_obj(args.remove(0));
        let assignment = lean_obj::Value::cast_ref(&c[0]);
        let tree = crate::elab::info_tree::basic::substitute(tree, assignment);
        let info = CommandContextInfo::cast_ref(&c[1]).clone();
        InfoTree::context(PartialContextInfo::command_ctx(info), tree).into_obj()
    });
    let trees = crate::data::data::persistent_array::map(
        f.into_obj(),
        ::lean_obj::retype(st.trees().clone()),
    );
    let merged = ::lean_obj::retype(crate::data::data::persistent_array::append(
        ::lean_obj::retype(trees_saved),
        &trees,
    ));
    meta_of(t).inner_mut().state().update(|s| {
        let i = s.info_state().clone().with_trees(merged);
        s.with_info_state(i)
    });
    r
}

/// `withOptions f x` at `TacticM` (Core's, Lean/CoreM.lean): `x` with the options replaced,
/// their flags, `maxRecDepth` and the kernel's diagnostics switched to match
/// (`withOptionsUnrestricted`); inside a computation recording its dependencies, a panic and the
/// options unchanged.
pub fn with_options<R>(
    t: &mut TacticM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
    x: impl FnOnce(&mut TacticM<'_>) -> R,
) -> R {
    let ctx = with_options_ctx(core(t), f);
    with_core_ctx(t, &ctx, x)
}

/// `withOptions f x` at `MetaM`: [`with_options`]'s context, seen from `MetaM`.
pub fn with_options_meta<R>(
    m: &mut crate::meta::basic::MetaM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
    x: impl FnOnce(&mut crate::meta::basic::MetaM<'_>) -> R,
) -> R {
    let ctx = with_options_ctx(m.inner_mut(), f);
    m.with_inner(|core| core.rebind(&ctx), x)
}

/// The core context `withOptions f` runs its computation in (the kernel's diagnostics switched
/// in the environment first, when the new options change them).
fn with_options_ctx(
    c: &mut crate::core::rt::core_m::CoreM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
) -> lean_types::lean::core_m::Context {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ctx = c.ctx().clone();
    let current = ctx.to_cold().options().clone();
    let options = if lean_types::compat::core_ctx_is_recording_deps(&ctx) {
        calls::lean_panic(
            "`withOptions` called inside a computation recording its dependencies; a transformer may derive a recorded option's value from the ambient options, which the dependency log does not capture. Use `Lean.withSetOption` for a value independent of the ambient options",
        );
        current
    } else {
        f(current)
    };
    let flags = crate::core::rt::imports::option_flags_of_options(&options);
    let diag = flags & crate::core::rt::core_m::OPTION_FLAG_DIAG != 0;
    if crate::core::rt::imports::kernel_is_diagnostics_enabled(&c.env()) != diag {
        c.modify_env(|env| crate::core::rt::imports::kernel_enable_diag(env, diag));
    }
    let (name, default) = crate::core::rt::imports::max_rec_depth_option();
    let max_rec_depth = crate::core::rt::options::get_nat(&options, &name, default);
    let cold = ctx
        .to_cold()
        .clone()
        .with_options(options)
        .with_max_rec_depth(lean_obj::Nat::small(max_rec_depth));
    lean_types::compat::core_ctx_with_option_flags(ctx.with_to_cold(cold), flags)
}

/// `saveTacticInfoForToken stx`: a tactic info node for the token `stx` (a separator), when it
/// has a position.
pub fn save_tactic_info_for_token(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false)
        .get()
        .is_none()
    {
        return Ok(());
    }
    with_tactic_info_context(t, stx, |_| Ok(()))
}

/// `dbg_trace "reuse stopped: guard failed at {stx}"` (`Term.withoutTacticIncrementality`).
fn dbg_trace_reuse_stopped(stx: &Syntax) {
    use lean_obj::Value;
    let to_string = lean_obj::closure::Closure::from_obj(
        slean_init::lean_globals::init::data::format::syntax::INST_TO_STRING
            .get()
            .clone()
            .into_obj(),
    );
    let s = lean_obj::LString::from_obj(to_string.apply(vec![stx.clone().into_obj()]));
    let msg = format!("reuse stopped: guard failed at {}", s.as_str());
    let k = lean_obj::closure::Closure::from_fn(1, |_| lean_obj::Obj::boxed(0));
    let _: lean_obj::Obj =
        lean_types::externs::init::util::dbg_trace(lean_obj::LString::new(&msg), k.into_obj());
}

static N_NULL_KIND: LeanStatic<Name> = LeanStatic::new();
static N_TACTIC_UNSOLVED_GOALS: LeanStatic<Name> = LeanStatic::new();
static N_EXPAND_EVAL_DECL: LeanStatic<Name> = LeanStatic::new();
static N_ELAB_STEP: LeanStatic<Name> = LeanStatic::new();
static N_ELAB_TACTIC_BACKTRACK: LeanStatic<Name> = LeanStatic::new();
static N_TRACE_ELAB_REUSE: LeanStatic<Name> = LeanStatic::new();

pub mod exports {
    use super::*;

    /// `instMonadBacktrackSavedStateTacticM._lam_0`: `restoreState b := b.restore`.
    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.instMonadBacktrackSavedStateTacticM._lam_0",
        via = "Lean.Elab.Tactic.TacticM",
        boxed
    )]
    pub fn restore_state_lam(t: &mut TacticM<'_>, b: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let b = lean_types::lean::elab::term::term_elab_m::TacticSavedState::from_obj(b);
        super::saved_state_restore(t, &b, false)?;
        Ok(Obj::boxed(0))
    }

    /// `instMonadExceptExceptionTacticM._lam_0`: `throw`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.instMonadExceptExceptionTacticM._lam_0", erased = [0], via = "Lean.Elab.Tactic.TacticM", boxed)]
    pub fn throw_lam(_t: &mut TacticM<'_>, ex: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        Err(Exception::from_obj(ex))
    }

    lean_obj::import! {
        // The instances' fields: `saveState`, `tryCatchRestore` and the lambdas above.
        pub pap fn save_state_pap() -> Closure = "l_Lean_Elab_Tactic_saveState___boxed" / 9;
        pub pap fn restore_state_pap() -> Closure = "l_Lean_Elab_Tactic_instMonadBacktrackSavedStateTacticM___lam__0___boxed" / 10;
        pub pap fn throw_pap() -> Closure = "l_Lean_Elab_Tactic_instMonadExceptExceptionTacticM___lam__0___boxed" / 11;
        pub pap fn try_catch_restore_pap() -> Closure = "l_Lean_Elab_Tactic_tryCatchRestore___boxed" / 12;
    }

    /// `instance : MonadBacktrack SavedState TacticM`.
    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.instMonadBacktrackSavedStateTacticM",
        module = "Lean.Elab.Tactic.Basic"
    )]
    pub fn inst_monad_backtrack_saved_state_tactic_m() -> Obj {
        use lean_types::lean::util::monad_backtrack::{MonadBacktrack, MonadBacktrackApi};
        MonadBacktrack::<Obj>::mk(save_state_pap().into_obj(), restore_state_pap().into_obj())
            .into_obj()
    }

    /// `instance : MonadExcept Exception TacticM` (`throw`, `Tactic.tryCatchRestore`).
    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.instMonadExceptExceptionTacticM",
        module = "Lean.Elab.Tactic.Basic"
    )]
    pub fn inst_monad_except_exception_tactic_m() -> Obj {
        use lean_types::init::prelude::{MonadExcept, MonadExceptApi};
        MonadExcept::<Obj>::mk(throw_pap().into_obj(), try_catch_restore_pap().into_obj())
            .into_obj()
    }

    /// `withCaseRef arrow body x` through the `Monad m` and `MonadRef m` dictionaries:
    /// `withRef (mkNullNode #[arrow, body]) x`, i.e. `bind getRef fun old => MonadRef.withRef
    /// (replaceRef ref old) x`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.withCaseRef", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
    pub fn with_case_ref(
        inst_monad: lean_types::init::prelude::Monad<Obj>,
        inst_ref: lean_types::init::prelude::MonadRef<Obj>,
        arrow: Syntax,
        body: Syntax,
        x: Obj,
    ) -> Obj {
        crate::tactic::init_ports();
        let (inst_monad, inst_ref) = (inst_monad.into_obj(), inst_ref.into_obj());
        let field = |o: &Obj, i: usize| o.ctor().expect("an instance structure").field(i).clone();
        let r = crate::tactic::syntax::mk_null_node(vec![arrow, body]);
        let get_ref = field(&inst_ref, 0);
        let with_ref = field(&inst_ref, 1);
        let caps = vec![r.into_obj(), with_ref, x];
        let f = Closure::from_fn_with(caps, 1, |c, args| {
            let old = Syntax::from_obj(args[0].clone());
            let r = crate::tactic::syntax::replace_ref(Syntax::cast_ref(&c[0]), &old);
            Closure::from_obj(c[1].clone()).apply(vec![Obj::boxed(0), r.into_obj(), c[2].clone()])
        });
        Closure::from_obj(field(&inst_monad, 1)).apply(vec![
            Obj::boxed(0),
            Obj::boxed(0),
            get_ref,
            f.into_obj(),
        ])
    }

    /// `instInhabitedTacticM._redArg._lam_0`: `default : TermElabM α`, `throw default` (its
    /// arguments, the tactic monad's contexts and state references, unused).
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Elab.Tactic.instInhabitedTacticM._redArg._lam_0", world, boxed)]
    pub fn inst_inhabited_tactic_m_lam(
        _x0: &Obj,
        _x1: &Obj,
        _x2: &Obj,
        _x3: &Obj,
        _x4: &Obj,
        _x5: &Obj,
        _x6: &Obj,
        _x7: &Obj,
    ) -> Obj {
        crate::tactic::init_ports();
        use lean_types::lean::exception::ExceptionApi;
        let ex = Exception::error(
            Syntax::from_obj(Obj::boxed(0)),
            crate::lean_globals::lean::message::INST_INHABITED_MESSAGE_DATA_DEFAULT
                .get()
                .clone(),
        );
        lean_obj::closure::est_out(Err(ex.into_obj()))
    }

    lean_obj::import! {
        // The instances' functions: the lambda above and `Tactic.orElse` (Rust exports).
        pub pap fn inst_inhabited_tactic_m_pap() -> Closure = "l_Lean_Elab_Tactic_instInhabitedTacticM___redArg___lam__0___boxed" / 9;
        pub pap fn or_else_pap(alpha: Obj) -> Closure = "l_Lean_Elab_Tactic_orElse___boxed" / 12;
    }

    /// `instance : Inhabited (TacticM α)`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.instInhabitedTacticM", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn inst_inhabited_tactic_m() -> lean_types::init::prelude::Inhabited<Obj> {
        crate::tactic::init_ports();
        lean_types::init::prelude::Inhabited::from_obj(inst_inhabited_tactic_m_pap().into_obj())
    }

    /// `instance : OrElse (TacticM α) := ⟨Tactic.orElse⟩`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.instOrElseTacticM", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn inst_or_else_tactic_m() -> lean_types::init::prelude::OrElse<Obj> {
        crate::tactic::init_ports();
        lean_types::init::prelude::OrElse::from_obj(or_else_pap(Obj::boxed(0)).into_obj())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.withRestoreOrSaveFull", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn with_restore_or_save_full(
        t: &mut TacticM<'_>,
        reusable: lean_types::Option<
            lean_types::Prod<Obj, lean_types::lean::elab::term::term_elab_m::TacticSavedState>,
        >,
        tac_snap: lean_types::Option<
            lean_types::lean::language::basic::SnapshotBundle<
                lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot,
            >,
        >,
        act: Obj,
    ) -> TacticResult<
        lean_types::Prod<Obj, lean_types::lean::elab::term::term_elab_m::TacticSavedState>,
    > {
        crate::tactic::init_ports();
        let act = Closure::from_obj(act);
        let reusable = reusable.get().map(|p| (p.fst().clone(), p.snd().clone()));
        let (a, s) = super::with_restore_or_save_full(t, reusable, tac_snap, |t| run(t, &act))?;
        Ok(lean_types::Prod::new(a, s))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.saveState", boxed, red_arg(x1 borrowed, x3 borrowed, x5 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn save_state(
        t: &mut TacticM<'_>,
    ) -> TacticResult<lean_types::lean::elab::term::term_elab_m::TacticSavedState> {
        crate::tactic::init_ports();
        super::save_state(t)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.SavedState.restore", boxed, red_arg(x0, x1, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn saved_state_restore(
        t: &mut TacticM<'_>,
        b: lean_types::lean::elab::term::term_elab_m::TacticSavedState,
        restore_info: bool,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::saved_state_restore(t, &b, restore_info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.mkTacticInfo", boxed)]
    pub fn mk_tactic_info(
        t: &mut TacticM<'_>,
        mctx_before: lean_types::lean::metavar_context::MetavarContext,
        goals_before: List<MVarId>,
        stx: Syntax,
    ) -> TacticResult<lean_types::lean::elab::info_tree::types::Info> {
        crate::tactic::init_ports();
        Ok(super::mk_tactic_info(t, mctx_before, goals_before, stx))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.mkInitialTacticInfo", boxed)]
    pub fn mk_initial_tactic_info(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<lean_obj::Obj> {
        crate::tactic::init_ports();
        Ok(super::mk_initial_tactic_info(t, &stx))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.run", boxed)]
    pub fn tactic_run(
        t: &mut lean_types::monad::TermM<'_>,
        mvar_id: MVarId,
        x: lean_obj::Obj,
    ) -> TacticResult<List<MVarId>> {
        crate::tactic::init_ports();
        let x = lean_obj::closure::Closure::from_obj(x);
        super::run(t, &mvar_id, move |tm| {
            x.call(tm, Vec::new())
                .map(drop)
                .map_err(Exception::from_obj)
        })
    }
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    use lean_types::Option as LOption;

    /// Runs a `TacticM α` closure.
    fn run(t: &mut TacticM<'_>, x: &Closure) -> TacticResult<Obj> {
        x.call(t, vec![]).map_err(Exception::from_obj)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.evalTactic", boxed)]
    pub fn eval_tactic_export(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        // Through `eval_tactic`, so that Rust callers reach v4.37's compiled original, where the port
        // is held (`if_else_ge_4_37!`). The port's own version breaks are gated in
        // `eval_tactic_body`: v4.34's `checkDeprecated` test (`if_else_ge_4_34!`) and v4.36's
        // deprecated-tactic switch (`if_else_ge_4_36!`).
        super::eval_tactic(t, stx)
    }

    /// [`eval_tactic_export`] with its unit result an object, for Rust callers
    /// (spec 016).
    pub fn eval_tactic_obj(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<lean_obj::Obj> {
        eval_tactic_export(t, stx).map(|()| lean_obj::Obj::boxed(0))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.evalTactic.eval",
        boxed
    )]
    pub fn eval_alts(
        t: &mut TacticM<'_>,
        stx: Syntax,
        s: lean_types::lean::elab::term::term_elab_m::TacticSavedState,
        eval_fns: List<super::TacticFn>,
        failures: lean_obj::LArray<lean_types::lean::elab::tactic::basic::EvalTacticFailure>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval(t, &stx, &s, &eval_fns, failures)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.evalTactic.expandEval",
        boxed
    )]
    pub fn expand_eval(
        t: &mut TacticM<'_>,
        stx: Syntax,
        s: lean_types::lean::elab::term::term_elab_m::TacticSavedState,
        macros: List<super::TacticFn>,
        eval_fns: List<super::TacticFn>,
        failures: lean_obj::LArray<lean_types::lean::elab::tactic::basic::EvalTacticFailure>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::expand_eval_impl(t, &stx, &s, &macros, &eval_fns, failures)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.evalTactic.throwExs",
        boxed
    )]
    pub fn throw_exs(
        t: &mut TacticM<'_>,
        stx: Syntax,
        failures: &lean_obj::LArray<lean_types::lean::elab::tactic::basic::EvalTacticFailure>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::throw_exs(t, &stx, failures)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.withTacticInfoContext", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_tactic_info_context(t: &mut TacticM<'_>, stx: Syntax, x: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        super::with_tactic_info_context(t, &stx, |t| run(t, &x))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.saveTacticInfoForToken", boxed)]
    pub fn save_tactic_info_for_token(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::save_tactic_info_for_token(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.getGoals", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_goals(t: &mut TacticM<'_>) -> TacticResult<List<MVarId>> {
        crate::tactic::init_ports();
        Ok(t.get_goals())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.setGoals", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn set_goals(t: &mut TacticM<'_>, goals: List<MVarId>) -> TacticResult<()> {
        crate::tactic::init_ports();
        t.set_goals(goals);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.getCurrMacroScope", boxed, red_arg(x6 borrowed, void), red_arg_boxed)]
    pub fn get_curr_macro_scope(t: &mut TacticM<'_>) -> TacticResult<Nat> {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        crate::tactic::init_ports();
        Ok(super::core(t).ctx().to_cold().curr_macro_scope().clone())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.getMainModule", boxed, red_arg(x7 borrowed, void), red_arg_boxed)]
    pub fn get_main_module(t: &mut TacticM<'_>) -> TacticResult<Name> {
        crate::tactic::init_ports();
        let env = super::meta(t).env();
        Ok(crate::env::environment::main_module(&env))
    }

    #[lean_obj::lean_export("Lean.Elab.goalsToMessageData")]
    pub fn goals_to_message_data(goals: List<MVarId>) -> MessageData {
        crate::tactic::init_ports();
        super::goals_to_message_data(&goals)
    }

    #[lean_obj::lean_export("Lean.Elab.Term.reportUnsolvedGoals", boxed)]
    pub fn report_unsolved_goals(m: &mut MetaM<'_>, goals: List<MVarId>) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::report_unsolved_goals(m, &goals)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.closeUsingOrAdmit", boxed)]
    pub fn close_using_or_admit(t: &mut TacticM<'_>, tac: Obj) -> TacticResult<()> {
        crate::tactic::init_ports();
        let tac = Closure::from_obj(tac);
        super::close_using_or_admit(t, |t| run(t, &tac).map(drop))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.tryCatch", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn try_catch(t: &mut TacticM<'_>, x: Obj, h: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let (x, h) = (Closure::from_obj(x), Closure::from_obj(h));
        lean_obj::except::try_catch(
            t,
            |t| run(t, &x),
            |t, ex| h.call(t, vec![ex.into_obj()]).map_err(Exception::from_obj),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.tryCatchRestore", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn try_catch_restore(t: &mut TacticM<'_>, x: Obj, h: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let (x, h) = (Closure::from_obj(x), Closure::from_obj(h));
        t.try_catch_restore(
            |t| run(t, &x),
            |t, ex| h.call(t, vec![ex.into_obj()]).map_err(Exception::from_obj),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.withoutRecover", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn without_recover(t: &mut TacticM<'_>, x: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        t.without_recover(|t| run(t, &x))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.withRecover", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_recover(t: &mut TacticM<'_>, recover: bool, x: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        t.with_recover(recover, |t| run(t, &x))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.withSuppressedMessages", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_suppressed_messages(t: &mut TacticM<'_>, x: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        super::with_suppressed_messages(t, |t| run(t, &x))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.withCapturedMessages", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_captured_messages(
        t: &mut TacticM<'_>,
        x: Obj,
    ) -> TacticResult<
        lean_types::Prod<Obj, List<lean_types::lean::message::BaseMessage<MessageData>>>,
    > {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        let (r, msgs) = super::with_captured_messages(t, |t| run(t, &x))?;
        Ok(lean_types::Prod::new(r, msgs))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.hasErrorMessages", boxed)]
    pub fn has_error_messages(
        msgs: &List<lean_types::lean::message::BaseMessage<MessageData>>,
    ) -> bool {
        crate::tactic::init_ports();
        super::has_error_messages(msgs)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.throwOrLogErrorAt", boxed)]
    pub fn throw_or_log_error_at(
        t: &mut TacticM<'_>,
        r: &Syntax,
        msg: MessageData,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::throw_or_log_error_at(t, r, msg)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.throwOrLogError", boxed)]
    pub fn throw_or_log_error(t: &mut TacticM<'_>, msg: MessageData) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::throw_or_log_error(t, msg)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.orElse", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn or_else(t: &mut TacticM<'_>, x: Obj, y: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let (x, y) = (Closure::from_obj(x), Closure::from_obj(y));
        t.or_else(
            |t| run(t, &x),
            |t| y.call(t, vec![Obj::boxed(0)]).map_err(Exception::from_obj),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.withMacroExpansion", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn with_macro_expansion(
        t: &mut TacticM<'_>,
        before: Syntax,
        after: Syntax,
        x: Obj,
    ) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        super::with_macro_expansion(t, &before, &after, |t| run(t, &x))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.adaptExpander", boxed)]
    pub fn adapt_expander(t: &mut TacticM<'_>, exp: Obj, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        let exp = Closure::from_obj(exp);
        super::adapt_expander(
            t,
            |t, stx| {
                exp.call(t, vec![stx.clone().into_obj()])
                    .map(Syntax::from_obj)
                    .map_err(Exception::from_obj)
            },
            &stx,
        )
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.getMainGoal.loop", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn get_main_goal_loop(t: &mut TacticM<'_>, mvar_ids: List<MVarId>) -> TacticResult<MVarId> {
        crate::tactic::init_ports();
        let mut gs = mvar_ids;
        loop {
            let (g, rest) = match gs.view() {
                ListView::Nil => return super::throw_no_goals_to_be_solved(t),
                ListView::Cons { head, tail } => (head.clone(), tail.clone()),
            };
            if super::meta(t).get_expr_mvar_assignment(&g).is_some() {
                gs = rest;
                continue;
            }
            t.set_goals(gs);
            return Ok(g);
        }
    }

    fn call_meta(m: &mut MetaM<'_>, f: &Closure, g: MVarId) -> MetaResult<Obj> {
        f.call(m, vec![g.into_obj()]).map_err(Exception::from_obj)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.liftMetaMAtMain", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn lift_meta_m_at_main(t: &mut TacticM<'_>, x: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        super::lift_meta_m_at_main(t, |m, g| call_meta(m, &x, g))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.liftMetaTacticAux", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn lift_meta_tactic_aux(t: &mut TacticM<'_>, tac: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let tac = Closure::from_obj(tac);
        super::lift_meta_tactic_aux(t, |m, g| {
            let r = lean_types::Prod::<Obj, List<MVarId>>::from_obj(call_meta(m, &tac, g)?);
            Ok((r.fst().clone(), r.snd().clone()))
        })
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.liftMetaTactic", boxed)]
    pub fn lift_meta_tactic(t: &mut TacticM<'_>, tactic: Obj) -> TacticResult<()> {
        crate::tactic::init_ports();
        let tactic = Closure::from_obj(tactic);
        super::lift_meta_tactic(t, |m, g| {
            Ok(List::<MVarId>::from_obj(call_meta(m, &tactic, g)?))
        })
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.liftMetaTactic1", boxed)]
    pub fn lift_meta_tactic1(t: &mut TacticM<'_>, tactic: Obj) -> TacticResult<()> {
        crate::tactic::init_ports();
        let tactic = Closure::from_obj(tactic);
        super::lift_meta_tactic1(t, |m, g| {
            Ok(LOption::<MVarId>::from_obj(call_meta(m, &tactic, g)?)
                .get()
                .cloned())
        })
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.liftMetaFinishingTactic", boxed)]
    pub fn lift_meta_finishing_tactic(t: &mut TacticM<'_>, tac: Obj) -> TacticResult<()> {
        crate::tactic::init_ports();
        let tac = Closure::from_obj(tac);
        super::lift_meta_finishing_tactic(t, |m, g| call_meta(m, &tac, g).map(drop))
    }

    #[lean_obj::lean_export("Lean.Elab.admitGoal", boxed)]
    pub fn admit_goal(m: &mut MetaM<'_>, mvar_id: MVarId, synthetic: bool) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::admit_goal(m, &mvar_id, synthetic)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.pruneSolvedGoals", boxed)]
    pub fn prune_solved_goals(t: &mut TacticM<'_>) -> TacticResult<()> {
        super::prune_solved_goals(t);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.getUnsolvedGoals", boxed)]
    pub fn get_unsolved_goals(t: &mut TacticM<'_>) -> TacticResult<List<MVarId>> {
        Ok(super::get_unsolved_goals(t))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.throwNoGoalsToBeSolved", erased = [0], boxed, red_arg(x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn throw_no_goals_to_be_solved(t: &mut TacticM<'_>) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        super::throw_no_goals_to_be_solved(t)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.done", boxed)]
    pub fn done(t: &mut TacticM<'_>) -> TacticResult<()> {
        super::done(t)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.focus", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn focus(t: &mut TacticM<'_>, x: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        super::focus(t, |t| run(t, &x))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.focusAndDone", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn focus_and_done(t: &mut TacticM<'_>, x: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        super::focus_and_done(t, |t| run(t, &x))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.pushGoal", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn push_goal(t: &mut TacticM<'_>, mvar_id: MVarId) -> TacticResult<()> {
        super::push_goal(t, mvar_id);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.pushGoals", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn push_goals(t: &mut TacticM<'_>, mvar_ids: List<MVarId>) -> TacticResult<()> {
        super::push_goals(t, &mvar_ids);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.appendGoals", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn append_goals(t: &mut TacticM<'_>, mvar_ids: List<MVarId>) -> TacticResult<()> {
        super::append_goals(t, mvar_ids);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.replaceMainGoal", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn replace_main_goal(t: &mut TacticM<'_>, mvar_ids: List<MVarId>) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::replace_main_goal(t, &mvar_ids)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.getMainGoal", boxed, red_arg(x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn get_main_goal(t: &mut TacticM<'_>) -> TacticResult<MVarId> {
        crate::tactic::init_ports();
        super::get_main_goal(t)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.popMainGoal", boxed, red_arg(x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn pop_main_goal(t: &mut TacticM<'_>) -> TacticResult<MVarId> {
        crate::tactic::init_ports();
        super::pop_main_goal(t)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.getMainDecl", boxed, red_arg(x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn get_main_decl(t: &mut TacticM<'_>) -> TacticResult<MetavarDecl> {
        crate::tactic::init_ports();
        super::get_main_decl(t)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.getMainTag", boxed, red_arg(x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn get_main_tag(t: &mut TacticM<'_>) -> TacticResult<Name> {
        crate::tactic::init_ports();
        super::get_main_tag(t)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.getMainTarget", boxed)]
    pub fn get_main_target(t: &mut TacticM<'_>) -> TacticResult<Expr> {
        crate::tactic::init_ports();
        super::get_main_target(t)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.withMainContext", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_main_context(t: &mut TacticM<'_>, x: Obj) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        super::with_main_context(t, |t| run(t, &x))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.evalTacticAt", boxed)]
    pub fn eval_tactic_at(
        t: &mut TacticM<'_>,
        tac: Syntax,
        mvar_id: MVarId,
    ) -> TacticResult<List<MVarId>> {
        super::eval_tactic_at(t, tac, mvar_id)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.evalTacticAtRaw", boxed)]
    pub fn eval_tactic_at_raw(
        t: &mut TacticM<'_>,
        tac: Syntax,
        mvar_id: MVarId,
    ) -> TacticResult<List<MVarId>> {
        super::eval_tactic_at_raw(t, tac, mvar_id)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.ensureHasNoMVars", boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn ensure_has_no_mvars(t: &mut TacticM<'_>, e: Expr) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::ensure_has_no_mvars(t, e)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.closeMainGoal", boxed, red_arg(x0, x1, x2, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn close_main_goal(
        t: &mut TacticM<'_>,
        tac_name: Name,
        val: Expr,
        check_unassigned: bool,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::close_main_goal(t, &tac_name, val, check_unassigned)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.tryTactic?", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn try_tactic_q(t: &mut TacticM<'_>, x: Obj) -> TacticResult<LOption<Obj>> {
        let x = Closure::from_obj(x);
        Ok(LOption::from_option(super::try_tactic_q(t, |t| {
            run(t, &x)
        })?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.tryTactic", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn try_tactic(t: &mut TacticM<'_>, x: Obj) -> TacticResult<bool> {
        let x = Closure::from_obj(x);
        super::try_tactic(t, |t| run(t, &x))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.tagUntaggedGoals", boxed)]
    pub fn tag_untagged_goals(
        t: &mut TacticM<'_>,
        parent_tag: Name,
        new_suffix: Name,
        new_goals: &List<MVarId>,
    ) -> TacticResult<()> {
        super::tag_untagged_goals(t, &parent_tag, &new_suffix, new_goals);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.getNameOfIdent'", boxed)]
    pub fn get_name_of_ident_prime(id: &Syntax) -> Name {
        crate::tactic::init_ports();
        super::get_name_of_ident_prime(id)
    }
}

/// `liftMetaMAtMain x`: `x` on the main goal, in its context.
pub fn lift_meta_m_at_main<R>(
    t: &mut TacticM<'_>,
    x: impl FnOnce(&mut MetaM<'_>, MVarId) -> MetaResult<R>,
) -> TacticResult<R> {
    with_main_context(t, |t| {
        let g = get_main_goal(t)?;
        x(meta(t), g)
    })
}

/// `liftMetaTacticAux tac`: the main goal replaced by the goals `tac` returns.
pub fn lift_meta_tactic_aux<R>(
    t: &mut TacticM<'_>,
    tac: impl FnOnce(&mut MetaM<'_>, MVarId) -> MetaResult<(R, List<MVarId>)>,
) -> TacticResult<R> {
    with_main_context(t, |t| {
        let g = get_main_goal(t)?;
        let (a, gs) = tac(meta(t), g)?;
        replace_main_goal(t, &gs)?;
        Ok(a)
    })
}

/// `liftMetaTactic tactic`.
pub fn lift_meta_tactic(
    t: &mut TacticM<'_>,
    tactic: impl FnOnce(&mut MetaM<'_>, MVarId) -> MetaResult<List<MVarId>>,
) -> TacticResult<()> {
    lift_meta_tactic_aux(t, |m, g| Ok(((), tactic(m, g)?)))
}

/// `liftMetaTactic1 tactic`: the main goal replaced by the goal `tactic` returns, if any.
pub fn lift_meta_tactic1(
    t: &mut TacticM<'_>,
    tactic: impl FnOnce(&mut MetaM<'_>, MVarId) -> MetaResult<Option<MVarId>>,
) -> TacticResult<()> {
    with_main_context(t, |t| {
        let g = get_main_goal(t)?;
        match tactic(meta(t), g)? {
            Some(g) => replace_main_goal(t, &List::cons(g, List::nil())),
            None => replace_main_goal(t, &List::nil()),
        }
    })
}

/// `liftMetaFinishingTactic tac`.
pub fn lift_meta_finishing_tactic(
    t: &mut TacticM<'_>,
    tac: impl FnOnce(&mut MetaM<'_>, MVarId) -> MetaResult<()>,
) -> TacticResult<()> {
    lift_meta_tactic(t, |m, g| {
        tac(m, g)?;
        Ok(List::nil())
    })
}

/// `isIncrementalElab decl` at `TacticM`: `decl` registered by `[builtin_incremental]` (the
/// `builtinIncrementalElabs` reference) or tagged `[incremental]`.
fn is_incremental_elab(t: &mut TacticM<'_>, decl: &Name) -> bool {
    use slean_rt::containers::TreeSetExt as _;
    let builtin = lean_obj::monad::LeanRef::<
        lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    >::new(
        crate::lean_globals::lean::elab::term::BUILTIN_INCREMENTAL_ELABS
            .get()
            .clone(),
    )
    .expect("builtinIncrementalElabs: an IO.Ref")
    .get();
    if builtin.contains(slean_rt::containers::name::quick_cmp, decl) {
        return true;
    }
    let env = crate::core::rt::core_m::CoreOps::env(meta(t).inner());
    crate::env::attributes::has_tag(
        crate::lean_globals::lean::elab::term::INCREMENTAL_ATTR.get(),
        env,
        decl.clone(),
    )
}

/// `addMacroStack msg macroStack` (Lean/Elab/Util.lean) under the options `opts`: with
/// `pp.macroStack`, the innermost expansion and then each macro call the message came from.
pub fn add_macro_stack(
    opts: &lean_types::lean::data::options::Options,
    msg: MessageData,
    stack: &List<lean_types::lean::elab::util::MacroStackElem>,
) -> MessageData {
    use crate::core::rt::message::{indent_d, of_format, of_syntax, of_text};
    use lean_types::lean::data::options::OptionApi as _;
    use lean_types::lean::elab::util::MacroStackElemApi as _;
    use lean_types::lean::message::MessageDataApi as _;
    let opt = crate::lean_globals::lean::elab::util::MACRO_STACK.get();
    if !crate::core::rt::options::get_bool(opts, opt.name(), opt.def_value().get()) {
        return msg;
    }
    let Some(top) = stack.iter().next() else {
        return msg;
    };
    let line = || of_format(lean_types::init::data::format::basic::Format::line());
    let mut msg = MessageData::compose(
        MessageData::compose(
            MessageData::compose(msg, line()),
            of_text("with resulting expansion"),
        ),
        indent_d(of_syntax(top.after())),
    );
    for elem in stack.iter() {
        msg = MessageData::compose(
            MessageData::compose(
                MessageData::compose(msg, line()),
                of_text("while expanding"),
            ),
            indent_d(of_syntax(elem.before())),
        );
    }
    msg
}

/// `throwErrorAt ref msg` at `TermElabM`: at `ref` (`withRef`), through `TermElabM`'s
/// `AddErrorMessageContext` (`getBetterRef` over the macro stack, the message in its context and
/// `addMacroStack`).
pub fn throw_error_at_term<T>(
    t: &mut lean_types::monad::TermM<'_>,
    r: &Syntax,
    msg: MessageData,
) -> TacticResult<T> {
    use lean_types::lean::core_m::ContextApi as _;
    let cur = t.inner().inner().ctx().r#ref().clone();
    let r = slean_init::core_data::init::prelude::replace_ref(r, &cur);
    let (r, msg) = add_error_message_context_term(t, r, msg)?;
    Err(Exception::error(r, msg))
}

/// `AddErrorMessageContext.add ref msg` at `TermElabM` (src/Lean/Elab/Term/TermElabM.lean):
/// `getBetterRef` over the macro stack, the message in its context, then `addMacroStack`.
pub fn add_error_message_context_term(
    t: &mut lean_types::monad::TermM<'_>,
    r: Syntax,
    msg: MessageData,
) -> TacticResult<(Syntax, MessageData)> {
    use crate::core::rt::trace::TraceM as _;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    let stack = t.ctx().macro_stack().clone();
    let r = crate::elab::util::get_better_ref(&r, &stack);
    let msg = t.inner_mut().add_message_context(msg)?;
    let opts = crate::env::core_m_ops::checked_options(t.inner().inner().ctx());
    Ok((r, add_macro_stack(&opts, msg, &stack)))
}

/// `Linter.logLintIf linterOption stx msg` (src/Lean/Linter/Init.lean) at any handle over
/// `CoreM`: `getLinterOptions` (the options with the environment's linter sets), then `logLint`
/// (`logWarningAt stx` of slean-linter's lint message) when the option is on.
pub fn log_lint_if<'a, H: crate::core::rt::trace::TraceM<'a>>(
    h: &mut H,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    stx: &Syntax,
    msg: MessageData,
) -> TacticResult<()> {
    use lean_types::BoxedApi as _;
    use lean_types::lean::data::options::OptionApi as _;
    let opts = crate::env::core_m_ops::checked_options(h.trace_core().ctx());
    let env = crate::core::rt::core_m::CoreOps::env(h.trace_core());
    let lo = lean_types::lean::linter::init::LinterOptions::mk(
        opts,
        lean_obj::Value::from_obj(crate::elab::linter::init::linter_sets_of(env)),
    );
    if !crate::elab::linter::init::get_linter_value(opt.name(), opt.def_value().get(), &lo) {
        return Ok(());
    }
    let msg = crate::elab::linter::init::lint_message(opt.name().clone(), stx.clone(), msg);
    crate::core::rt::log::log_warning_at(h, stx, msg)
}

/// `recordExtraModUseFromDecl declName isMeta` at `TacticM`: slean-env's port, its environment
/// change made `TacticM`'s `modifyEnv` (MetaM's, which also resets the Meta cache).
pub fn record_extra_mod_use_from_decl(
    t: &mut TacticM<'_>,
    decl_name: &Name,
    is_meta: bool,
) -> TacticResult<()> {
    let before = crate::core::rt::core_m::CoreOps::env(t.inner().inner().inner());
    crate::env::extra_mod_uses::record_extra_mod_use_from_decl(t, decl_name, is_meta)?;
    reset_meta_cache_if_env_changed(t, &before);
    Ok(())
}

/// `TacticM`'s `modifyEnv` is MetaM's: after a Core-level environment change, the Meta cache
/// reset as MetaM's `modifyEnv` does.
pub fn reset_meta_cache_if_env_changed(
    t: &mut TacticM<'_>,
    before: &lean_types::lean::environment::LeanEnvironment,
) {
    use lean_types::lean::meta::basic::StateApi as _;
    let after = crate::core::rt::core_m::CoreOps::env(t.inner().inner().inner());
    if !lean_obj::Value::as_obj(&after).ptr_eq(lean_obj::Value::as_obj(before)) {
        let cache = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
            .get()
            .clone();
        meta(t).state().update(|s| s.with_cache(cache));
    }
}

/// The paps TacticM's `Monad` instance is built from: its exported `pure` and `bind` lambdas.
mod tactic_m_monad_paps {
    lean_obj::import! {
        pub pap fn pure() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_instMonadTacticM___lam__0___boxed" / 11;
        pub pap fn bind() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_instMonadTacticM___lam__1___boxed" / 13;
    }
}

/// `instance : Monad TacticM := let i : Monad TacticM := inferInstance; { pure := i.pure, bind :=
/// i.bind }`: the ReaderT-over-StateRefT instance over TermElabM's (Init's compiled builders), its
/// `pure` and `bind` the exported `_lam_0`/`_lam_1`.
#[lean_obj::lean_export("Lean.Elab.Tactic.instMonadTacticM", module = "Lean.Elab.Tactic.Basic")]
pub fn inst_monad_tactic_m() -> lean_types::init::prelude::Monad<lean_obj::Obj> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Applicative, ApplicativeApi as _, Monad, MonadApi as _};
    let term = crate::lean_globals::lean::elab::term::term_elab_m::INST_MONAD_TERM_ELAB_M
        .get()
        .clone();
    let inner = slean_init::system::init::control::state_ref::inst_monad(term);
    let i = slean_init::core_data::init::prelude::reader_t_inst_monad(inner);
    let app: Applicative<lean_obj::Obj> = i.to_applicative().clone();
    let app = app.with_to_pure(lean_types::init::prelude::Pure::from_obj(
        tactic_m_monad_paps::pure().into_obj(),
    ));
    Monad::mk(
        app,
        lean_types::init::prelude::Bind::from_obj(tactic_m_monad_paps::bind().into_obj()),
    )
}

/// TacticM's `pure` and `bind` (`instMonadTacticM._lam_0`/`_lam_1`), over its eight context
/// arguments (Tactic, Term, Meta and Core: each a context and a state reference).
pub mod monad_lambdas {
    use lean_obj::{Obj, Value as _};

    /// `pure a`: the value, whatever the contexts.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Elab.Tactic.instMonadTacticM._lam_0", erased = [0], world, boxed)]
    pub fn inst_monad_tactic_m_pure(
        a: Obj,
        _c0: &Obj,
        _c1: &Obj,
        _c2: &Obj,
        _c3: &Obj,
        _c4: &Obj,
        _c5: &Obj,
        _c6: &Obj,
        _c7: &Obj,
    ) -> Obj {
        lean_obj::closure::est_out(Ok(a))
    }

    /// `bind x f`: `x` run with the eight contexts, then `f a` on its value; an exception passes
    /// through.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Elab.Tactic.instMonadTacticM._lam_1", erased = [0, 1], world, boxed)]
    pub fn inst_monad_tactic_m_bind(
        x: Obj,
        f: Obj,
        c0: &Obj,
        c1: &Obj,
        c2: &Obj,
        c3: &Obj,
        c4: &Obj,
        c5: &Obj,
        c6: &Obj,
        c7: &Obj,
    ) -> Obj {
        let args = |v: Option<Obj>| {
            let mut a: Vec<Obj> = v.into_iter().collect();
            a.extend([
                c0.clone(),
                c1.clone(),
                c2.clone(),
                c3.clone(),
                c4.clone(),
                c5.clone(),
                c6.clone(),
                c7.clone(),
                Obj::boxed(0),
            ]);
            a
        };
        let r = lean_obj::closure::Closure::from_obj(x).apply(args(None));
        match lean_obj::closure::decode_est_out(r) {
            Ok(a) => lean_obj::closure::Closure::from_obj(f).apply(args(Some(a))),
            Err(e) => lean_obj::closure::est_out(Err(e)),
        }
    }
}

/// `instAlternativeTacticM`'s `failure` (`_lam_0`; the captured `Monad` and `MonadError`
/// dictionaries unused): `throwError "Failed"`.
#[lean_obj::lean_export("Lean.Elab.Tactic.instAlternativeTacticM._lam_0", erased = [2], via = "Lean.Elab.Tactic.TacticM", boxed)]
pub fn alternative_failure(
    t: &mut TacticM<'_>,
    _monad: lean_obj::Obj,
    _error: lean_obj::Obj,
) -> TacticResult<lean_obj::Obj> {
    crate::tactic::meta::tactic::util::throw_error(t.inner_mut().inner_mut(), crate::m!("Failed"))
}
/// The export of `evalTactic.handleEx declName s failures ex k` (private; `k` a `TacticM` closure
/// over the failures).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.evalTactic.handleEx",
    boxed
)]
pub fn entry_handle_ex(
    t: &mut TacticM<'_>,
    decl_name: Name,
    s: lean_types::lean::elab::term::term_elab_m::TacticSavedState,
    failures: LArray<lean_types::lean::elab::tactic::basic::EvalTacticFailure>,
    ex: Exception,
    k: lean_obj::Obj,
) -> TacticResult<()> {
    use lean_obj::Value as _;
    let k = lean_obj::closure::Closure::from_obj(k);
    handle_ex(
        t,
        &Syntax::missing(),
        &decl_name,
        &s,
        failures,
        ex,
        |t, fs| {
            k.call(t, vec![fs.into_obj()])
                .map(drop)
                .map_err(Exception::from_obj)
        },
    )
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
        pap fn p_l_lean_elab_tactic_instalternativetacticm_lam_0_boxed_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_instAlternativeTacticM___lam__0___boxed" / 12;
        pap fn p_l_lean_elab_tactic_instmonadtacticm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_instMonadTacticM___lam__0___boxed" / 11;
        pap fn p_l_lean_elab_tactic_instmonadtacticm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_instMonadTacticM___lam__1___boxed" / 13;
        pap fn p_l_lean_elab_tactic_orelse_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_orElse___boxed" / 12;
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
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.instAlternativeTacticM", module = "Lean.Elab.Tactic.Basic")] pub c_l_lean_elab_tactic_instalternativetacticm "Lean.Elab.Tactic.instAlternativeTacticM" = {
        let v521_x_1 = f_l_instmonadeio_redarg();
        let x_1 = f_l_statereft_x27_instmonad_redarg(v521_x_1.clone());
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
        let x_132 = obj(p_l_lean_elab_tactic_instmonadtacticm_lam_0_boxed_0());
        let x_133 = obj(p_l_lean_elab_tactic_instmonadtacticm_lam_1_boxed_0());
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
        let v499_x_1 = c_l_lean_elab_tactic_instalternativetacticm_closed_14();
        let v500_x_1 = obj(p_l_readert_instmonadexceptof_redarg_lam_2_1(v499_x_1.clone()));
        let v498_x_1 = c_l_lean_elab_tactic_instalternativetacticm_closed_14();
        let v500_x_2 = obj(p_l_readert_instmonadexceptof_redarg_lam_0_boxed_1(v498_x_1.clone()));
        let x_142 = ctor(0, [v500_x_2.clone(), v500_x_1.clone()], 0).finish();
        let x_143 = G_L_LEAN_ELAB_TERM_INSTMONADMACROADAPTERTERMELABM.get().clone();
        let x_144 = x_143.ctor().expect("a constructor object").field(0).clone();
        let x_145 = obj(p_l_readert_instmonadfunctor_redarg_lam_0_0());
        let x_146 = c_l_lean_elab_tactic_withtacticinfocontext_redarg_closed_0();
        let x_147 = obj(p_l_statereft_x27_instmonadfunctor_aux_1_boxed_3(boxed(0), boxed(0), boxed(0)));
        let x_148 = c_l_lean_elab_tactic_withtacticinfocontext_redarg_closed_1();
        let x_149 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(x_147.clone(), x_148.clone(), x_144.clone());
        let x_150 = f_l_lean_instmonadquotationofmonadfunctorofmonadlift_redarg(x_145.clone(), x_146.clone(), x_149.clone());
        let x_151 = x_150.ctor().expect("a constructor object").field(0).clone();
        let v1939_x_1 = c_l_lean_elab_tactic_withtacticinfocontext_redarg_closed_0();
        let v1938_x_1 = c_l_lean_elab_tactic_withtacticinfocontext_redarg_closed_1();
        let v1943_x_1 = c_l_lean_elab_tactic_withtacticinfocontext_redarg_closed_0();
        let v1942_x_1 = c_l_lean_elab_tactic_withtacticinfocontext_redarg_closed_1();
        let v1942_x_2 = G_L_LEAN_META_INSTADDMESSAGECONTEXTMETAM.get().clone();
        let v1943_x_2 = obj(p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(v1942_x_2.clone(), v1942_x_1.clone()));
        let v1938_x_2 = obj(p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(v1943_x_2.clone(), v1943_x_1.clone()));
        let v1939_x_2 = obj(p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(v1938_x_2.clone(), v1938_x_1.clone()));
        let x_152 = obj(p_l_lean_instaddmessagecontextofmonadlift_redarg_lam_0_2(v1939_x_2.clone(), v1939_x_1.clone()));
        let x_153 = f_l_lean_instadderrormessagecontextofaddmessagecontextofmonad_redarg(x_152.clone(), x_141.clone());
        let x_154 = ctor(0, [x_142.clone(), x_151.clone(), x_153.clone()], 0).finish();
        let x_155 = obj(p_l_lean_elab_tactic_instalternativetacticm_lam_0_boxed_2(x_141.clone(), x_154.clone()));
        let x_156 = obj(p_l_lean_elab_tactic_orelse_boxed_0());
        ctor(0, [x_72.clone(), x_155.clone(), x_156.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_instalternativetacticm_closed_11 "Lean.Elab.Tactic.instAlternativeTacticM._closed_11" = {
        let v495_x_1 = c_l_lean_elab_tactic_instalternativetacticm_closed_8();
        let x_1 = obj(p_l_readert_instmonadexceptof_redarg_lam_2_1(v495_x_1.clone()));
        let v506_x_1 = c_l_lean_elab_tactic_instalternativetacticm_closed_8();
        let x_2 = obj(p_l_readert_instmonadexceptof_redarg_lam_0_boxed_1(v506_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_instalternativetacticm_closed_14 "Lean.Elab.Tactic.instAlternativeTacticM._closed_14" = {
        let v497_x_1 = c_l_lean_elab_tactic_instalternativetacticm_closed_11();
        let x_1 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_2_1(v497_x_1.clone()));
        let v496_x_1 = c_l_lean_elab_tactic_instalternativetacticm_closed_11();
        let x_2 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_0_boxed_1(v496_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_instalternativetacticm_closed_2 "Lean.Elab.Tactic.instAlternativeTacticM._closed_2" = {
        let v494_x_1 = G_L_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM.get().clone();
        let x_1 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_2_1(v494_x_1.clone()));
        let v493_x_1 = G_L_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM.get().clone();
        let x_2 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_0_boxed_1(v493_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_instalternativetacticm_closed_5 "Lean.Elab.Tactic.instAlternativeTacticM._closed_5" = {
        let v503_x_1 = c_l_lean_elab_tactic_instalternativetacticm_closed_2();
        let x_1 = obj(p_l_readert_instmonadexceptof_redarg_lam_2_1(v503_x_1.clone()));
        let v502_x_1 = c_l_lean_elab_tactic_instalternativetacticm_closed_2();
        let x_2 = obj(p_l_readert_instmonadexceptof_redarg_lam_0_boxed_1(v502_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_instalternativetacticm_closed_8 "Lean.Elab.Tactic.instAlternativeTacticM._closed_8" = {
        let v505_x_1 = c_l_lean_elab_tactic_instalternativetacticm_closed_5();
        let x_1 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_2_1(v505_x_1.clone()));
        let v504_x_1 = c_l_lean_elab_tactic_instalternativetacticm_closed_5();
        let x_2 = obj(p_l_statereft_x27_instmonadexceptof_redarg_lam_0_boxed_1(v504_x_1.clone()));
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_withtacticinfocontext_redarg_closed_0 "Lean.Elab.Tactic.withTacticInfoContext._redArg._closed_0" = { obj(p_l_readert_instmonadlift_redarg_lam_0_boxed_0()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_withtacticinfocontext_redarg_closed_1 "Lean.Elab.Tactic.withTacticInfoContext._redArg._closed_1" = {
        obj(p_l_statereft_x27_lift_boxed_3(boxed(0), boxed(0), boxed(0)))
    } }
}
