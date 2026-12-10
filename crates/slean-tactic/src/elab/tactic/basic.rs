//! `Lean.Elab.Tactic.Basic` (`Lean/Elab/Tactic/Basic.lean`): the goal list operations of
//! `TacticM` (`getMainGoal`, `replaceMainGoal`, `focus`, ...), `admitGoal`, `done`, `tryTactic`,
//! `tagUntaggedGoals` and `closeMainGoal`, over the `TacticM` layer ([`crate::runtime`]).
//!
//! Not ported yet, so the compiled originals run (through lean-calls, and as the module's
//! forwarders once it swaps): `evalTactic` (snapshots, macro expansion, the elaborator
//! attribute), `run`, the info-tree functions (`mkTacticInfo`, `withTacticInfoContext`,
//! `saveTacticInfoForToken`), `closeUsingOrAdmit` and the message-log helpers, which need
//! `logException` at `TacticM`.

use crate::calls;
use crate::meta::tactic::util::{throw_error, throw_tactic_ex};
use crate::names;
use crate::runtime::{TacticOps, TacticResult};
use lean_calls::lean::elab::exception::ABORT_TACTIC_EXCEPTION_ID;
use lean_calls::lean::elab::tactic::basic as basic_calls;
use lean_obj::LeanStatic;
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
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;

static MSG_NO_GOALS: LeanStatic<MessageData> = LeanStatic::new();
static UNDERSCORE: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    MSG_NO_GOALS.set(calls::string_to_message_data("No goals to be solved"));
    UNDERSCORE.set(names::simple("_"));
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
        ABORT_TACTIC_EXCEPTION_ID.get().clone(),
        KVMap::mk(List::nil()),
    ))
}

/// `done`: reports the unsolved goals (admitting them) and aborts when there are any.
pub fn done(t: &mut TacticM<'_>) -> TacticResult<()> {
    let gs = get_unsolved_goals(t);
    if matches!(gs.view(), ListView::Nil) {
        return Ok(());
    }
    basic_calls::report_unsolved_goals(meta(t), gs)?;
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

/// `evalTactic stx` (the compiled original).
pub fn eval_tactic(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
    basic_calls::eval_tactic(t, stx).map(drop)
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
    lean_calls::lean::metavar_context::find_decl_q(mctx, g)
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

/// The generated entries' signatures (ports.txt, src/gen/exports.rs). A `TacticM α` argument is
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
    let mctx_before = meta(t).with_mctx_ref(|mctx| mctx.clone());
    let goals_before = get_unsolved_goals(t);
    let stx = stx.clone();
    lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TacticFamily>(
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
    matches!(ex.view(), ExceptionView::Internal { id, .. } if { use lean_types::lean::internal_exception_id::InternalExceptionIdApi; calls::nat_to_usize(id.idx()) == calls::nat_to_usize(ABORT_TACTIC_EXCEPTION_ID.get().idx()) })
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
    let mctx = slean_core::rt::core_m::copy_of(t.inner().ctx())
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

pub mod exports {
    use super::*;

    pub fn save_state(
        t: &mut TacticM<'_>,
    ) -> TacticResult<lean_types::lean::elab::term::term_elab_m::TacticSavedState> {
        crate::init_ports();
        super::save_state(t)
    }

    pub fn saved_state_restore(
        t: &mut TacticM<'_>,
        b: lean_types::lean::elab::term::term_elab_m::TacticSavedState,
        restore_info: bool,
    ) -> TacticResult<()> {
        crate::init_ports();
        super::saved_state_restore(t, &b, restore_info)
    }

    pub fn mk_tactic_info(
        t: &mut TacticM<'_>,
        mctx_before: lean_types::lean::metavar_context::MetavarContext,
        goals_before: List<MVarId>,
        stx: Syntax,
    ) -> TacticResult<lean_types::lean::elab::info_tree::types::Info> {
        crate::init_ports();
        Ok(super::mk_tactic_info(t, mctx_before, goals_before, stx))
    }

    pub fn mk_initial_tactic_info(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<lean_obj::Obj> {
        crate::init_ports();
        Ok(super::mk_initial_tactic_info(t, &stx))
    }

    pub fn tactic_run(
        t: &mut lean_types::monad::TermM<'_>,
        mvar_id: MVarId,
        x: lean_obj::Obj,
    ) -> TacticResult<List<MVarId>> {
        crate::init_ports();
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

    pub fn admit_goal(m: &mut MetaM<'_>, mvar_id: MVarId, synthetic: bool) -> MetaResult<()> {
        crate::init_ports();
        super::admit_goal(m, &mvar_id, synthetic)
    }

    pub fn prune_solved_goals(t: &mut TacticM<'_>) -> TacticResult<()> {
        super::prune_solved_goals(t);
        Ok(())
    }

    pub fn get_unsolved_goals(t: &mut TacticM<'_>) -> TacticResult<List<MVarId>> {
        Ok(super::get_unsolved_goals(t))
    }

    pub fn throw_no_goals_to_be_solved(t: &mut TacticM<'_>) -> TacticResult<Obj> {
        crate::init_ports();
        super::throw_no_goals_to_be_solved(t)
    }

    pub fn done(t: &mut TacticM<'_>) -> TacticResult<()> {
        super::done(t)
    }

    pub fn focus(t: &mut TacticM<'_>, x: Obj) -> TacticResult<Obj> {
        crate::init_ports();
        let x = Closure::from_obj(x);
        super::focus(t, |t| run(t, &x))
    }

    pub fn focus_and_done(t: &mut TacticM<'_>, x: Obj) -> TacticResult<Obj> {
        crate::init_ports();
        let x = Closure::from_obj(x);
        super::focus_and_done(t, |t| run(t, &x))
    }

    pub fn push_goal(t: &mut TacticM<'_>, mvar_id: MVarId) -> TacticResult<()> {
        super::push_goal(t, mvar_id);
        Ok(())
    }

    pub fn push_goals(t: &mut TacticM<'_>, mvar_ids: List<MVarId>) -> TacticResult<()> {
        super::push_goals(t, &mvar_ids);
        Ok(())
    }

    pub fn append_goals(t: &mut TacticM<'_>, mvar_ids: List<MVarId>) -> TacticResult<()> {
        super::append_goals(t, mvar_ids);
        Ok(())
    }

    pub fn replace_main_goal(t: &mut TacticM<'_>, mvar_ids: List<MVarId>) -> TacticResult<()> {
        crate::init_ports();
        super::replace_main_goal(t, &mvar_ids)
    }

    pub fn get_main_goal(t: &mut TacticM<'_>) -> TacticResult<MVarId> {
        crate::init_ports();
        super::get_main_goal(t)
    }

    pub fn pop_main_goal(t: &mut TacticM<'_>) -> TacticResult<MVarId> {
        crate::init_ports();
        super::pop_main_goal(t)
    }

    pub fn get_main_decl(t: &mut TacticM<'_>) -> TacticResult<MetavarDecl> {
        crate::init_ports();
        super::get_main_decl(t)
    }

    pub fn get_main_tag(t: &mut TacticM<'_>) -> TacticResult<Name> {
        crate::init_ports();
        super::get_main_tag(t)
    }

    pub fn get_main_target(t: &mut TacticM<'_>) -> TacticResult<Expr> {
        crate::init_ports();
        super::get_main_target(t)
    }

    pub fn with_main_context(t: &mut TacticM<'_>, x: Obj) -> TacticResult<Obj> {
        crate::init_ports();
        let x = Closure::from_obj(x);
        super::with_main_context(t, |t| run(t, &x))
    }

    pub fn eval_tactic_at(
        t: &mut TacticM<'_>,
        tac: Syntax,
        mvar_id: MVarId,
    ) -> TacticResult<List<MVarId>> {
        super::eval_tactic_at(t, tac, mvar_id)
    }

    pub fn eval_tactic_at_raw(
        t: &mut TacticM<'_>,
        tac: Syntax,
        mvar_id: MVarId,
    ) -> TacticResult<List<MVarId>> {
        super::eval_tactic_at_raw(t, tac, mvar_id)
    }

    pub fn ensure_has_no_mvars(t: &mut TacticM<'_>, e: Expr) -> TacticResult<()> {
        crate::init_ports();
        super::ensure_has_no_mvars(t, e)
    }

    pub fn close_main_goal(
        t: &mut TacticM<'_>,
        tac_name: Name,
        val: Expr,
        check_unassigned: bool,
    ) -> TacticResult<()> {
        crate::init_ports();
        super::close_main_goal(t, &tac_name, val, check_unassigned)
    }

    pub fn try_tactic_q(t: &mut TacticM<'_>, x: Obj) -> TacticResult<LOption<Obj>> {
        let x = Closure::from_obj(x);
        Ok(LOption::from_option(super::try_tactic_q(t, |t| {
            run(t, &x)
        })?))
    }

    pub fn try_tactic(t: &mut TacticM<'_>, x: Obj) -> TacticResult<bool> {
        let x = Closure::from_obj(x);
        super::try_tactic(t, |t| run(t, &x))
    }

    pub fn tag_untagged_goals(
        t: &mut TacticM<'_>,
        parent_tag: Name,
        new_suffix: Name,
        new_goals: &List<MVarId>,
    ) -> TacticResult<()> {
        super::tag_untagged_goals(t, &parent_tag, &new_suffix, new_goals);
        Ok(())
    }

    pub fn get_name_of_ident_prime(id: &Syntax) -> Name {
        crate::init_ports();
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
