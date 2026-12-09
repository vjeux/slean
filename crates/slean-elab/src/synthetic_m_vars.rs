//! Port of Lean v4.36.0's `src/Lean/Elab/SyntheticMVars.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): the drivers around `synthesizeSyntheticMVars` (which, with the synthesis loop's
//! mutual block, stays compiled for now).

use lean_calls::lean::elab::synthetic_m_vars::{
    run_tactic, synthesize_synthetic_m_vars, term_synthesize_using_default,
};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::term::term_elab_m::SyntheticMVarKindView;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, OptionApi};

type TermResult<T> = Result<T, Exception>;

use lean_types::lean::elab::synthetic_m_vars::PostponeBehavior;

const YES: u8 = PostponeBehavior::Yes as u8;
const NO: u8 = PostponeBehavior::No as u8;

/// `PostponeBehavior.ofBool b`.
pub fn postpone_behavior_of_bool(b: bool) -> PostponeBehavior {
    if b {
        PostponeBehavior::Yes
    } else {
        PostponeBehavior::No
    }
}

/// `synthesizeSyntheticMVarsNoPostponing ignoreStuckTC`.
pub fn synthesize_synthetic_mvars_no_postponing(
    m: &mut TermM<'_>,
    ignore_stuck_tc: bool,
) -> TermResult<()> {
    synthesize_synthetic_m_vars(m, NO, ignore_stuck_tc)?;
    Ok(())
}

/// `synthesizeUsingDefaultLoop`: `synthesizeUsingDefault` and a postponing synthesis pass until
/// the former makes no progress.
pub fn synthesize_using_default_loop(m: &mut TermM<'_>) -> TermResult<()> {
    while term_synthesize_using_default(m)? {
        synthesize_synthetic_m_vars(m, YES, false)?;
    }
    Ok(())
}

/// `synthesizeSyntheticMVarsUsingDefault`.
pub fn synthesize_synthetic_mvars_using_default(m: &mut TermM<'_>) -> TermResult<()> {
    synthesize_synthetic_m_vars(m, YES, false)?;
    synthesize_using_default_loop(m)
}

/// The shared part of `withSynthesizeImp` and `withSynthesizeLightImp`: `k` with no pending
/// metavariables, then `after`; the saved pending metavariables are appended back after (also on
/// error).
fn with_pending_saved<T>(
    m: &mut TermM<'_>,
    k: impl FnOnce(&mut TermM<'_>) -> TermResult<T>,
    after: impl FnOnce(&mut TermM<'_>) -> TermResult<()>,
) -> TermResult<T> {
    let saved = m.with_state(|s| s.pending_m_vars().clone());
    m.state().update(|s| s.with_pending_m_vars(List::nil()));
    let r = k(m).and_then(|a| after(m).map(|()| a));
    m.state().update(|s| {
        let mut v: Vec<MVarId> = s.pending_m_vars().iter().cloned().collect();
        v.extend(saved.iter().cloned());
        s.with_pending_m_vars(List::from_vec(v))
    });
    r
}

fn synthesize_after(postpone: u8) -> impl FnOnce(&mut TermM<'_>) -> TermResult<()> {
    move |m| {
        synthesize_synthetic_m_vars(m, postpone, false)?;
        if postpone == YES {
            synthesize_using_default_loop(m)?;
        }
        Ok(())
    }
}

fn run(m: &mut TermM<'_>, k: &Obj) -> TermResult<Obj> {
    Closure::cast_ref(k)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// `withSynthesizeImp k postpone`: `k`, then the synthesis of the pending synthetic
/// metavariables it created.
pub fn with_synthesize_imp(
    m: &mut TermM<'_>,
    k: Obj,
    postpone: PostponeBehavior,
) -> TermResult<Obj> {
    with_pending_saved(m, |m| run(m, &k), synthesize_after(postpone as u8))
}

/// `withSynthesizeLightImp k`: as `withSynthesizeImp k .yes`, without `synthesizeUsingDefault`.
pub fn with_synthesize_light_imp(m: &mut TermM<'_>, k: Obj) -> TermResult<Obj> {
    with_pending_saved(
        m,
        |m| run(m, &k),
        |m| synthesize_synthetic_m_vars(m, YES, false).map(|_| ()),
    )
}

/// `elabTermAndSynthesize stx expectedType?`: `stx` elaborated, with every pending synthetic
/// metavariable it created synthesized.
pub fn elab_term_and_synthesize(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: lean_types::Option<Expr>,
) -> TermResult<Expr> {
    crate::term::term_elab_m::with_ref(m, &stx.clone(), |m| {
        let e = with_pending_saved(
            m,
            |m| {
                lean_calls::lean::elab::term::term_elab_m::elab_term(
                    m,
                    stx,
                    expected_type_q,
                    true,
                    true,
                )
            },
            synthesize_after(NO),
        )?;
        lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m, e)
    })
}

/// `getSomeSyntheticMVarsRef`: the syntax of the first pending synthetic metavariable that has a
/// position, or `missing`.
pub fn get_some_synthetic_mvars_ref(m: &mut TermM<'_>) -> TermResult<Syntax> {
    let pending = m.with_state(|s| s.pending_m_vars().clone());
    for mvar_id in pending.iter() {
        let decl = crate::term::term_elab_m::get_synthetic_mvar_decl_q(m, mvar_id)?;
        if let Some(d) = decl.get() {
            if lean_calls::init::prelude::syntax_get_pos_q(d.stx(), false)
                .get()
                .is_some()
            {
                return Ok(d.stx().clone());
            }
        }
    }
    Ok(lean_types::init::prelude::Syntax::missing())
}

/// `markAsResolved mvarId`: `mvarId` removed from the synthetic metavariables.
pub fn mark_as_resolved(m: &mut TermM<'_>, mvar_id: &MVarId) -> TermResult<()> {
    m.state().update(|s| {
        let map = lean_calls::lean::elab::synthetic_m_vars::mvar_id_map_erase(
            mvar_id,
            s.synthetic_m_vars().clone(),
        );
        s.with_synthetic_m_vars(map)
    });
    Ok(())
}

/// `runPendingTacticsAt e`: the tactic blocks of the unassigned metavariables in `e`, run now.
pub fn run_pending_tactics_at(m: &mut TermM<'_>, e: Expr) -> TermResult<()> {
    let mvars = lean_calls::lean::meta::collect_m_vars::get_m_vars(m.inner_mut(), e)?;
    for mvar_id in mvars.iter() {
        let mvar_id = lean_calls::lean::elab::synthetic_m_vars::get_delayed_mvar_root_at_run_pending_tactics_at(m, mvar_id.clone())?;
        let decl = crate::term::term_elab_m::get_synthetic_mvar_decl_q(m, &mvar_id)?;
        let Some(d) = decl.get().cloned() else {
            continue;
        };
        if let SyntheticMVarKindView::Tactic {
            tactic_code,
            ctx,
            kind,
            ..
        } = d.kind().view()
        {
            let (code, kind) = (tactic_code.clone(), kind.clone());
            crate::term::term_elab_m::with_saved_context_r(m, ctx, |m| {
                run_tactic(m, mvar_id.clone(), code, kind, true)?;
                mark_as_resolved(m, &mvar_id)
            })?;
        }
    }
    Ok(())
}
