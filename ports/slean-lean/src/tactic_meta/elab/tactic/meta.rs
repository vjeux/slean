//! Port of Lean v4.37.0's `Lean.Elab.Tactic.Meta` (Lean/Elab/Tactic/Meta.lean): running tactic
//! code on a goal from `MetaM`.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::term::term_elab_m::{Context as TermContext, TermState};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::monad::{MetaM, TacticFamily, TermFamily};
use lean_types::{List, Prod};

type Res<T> = Result<T, Exception>;

/// `runTactic mvarId tacticCode ctx s`: `tacticCode` run on `mvarId` (then the solved goals
/// pruned) in `TermElabM` from `ctx` and `s`, synthesizing what it postpones; the goals left and
/// the final term state.
pub fn run_tactic(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    tactic_code: &Syntax,
    ctx: TermContext,
    s: TermState,
) -> Res<Prod<List<MVarId>, TermState>> {
    crate::meta::instantiate_mvar_decl::instantiate_mvar_decl_mvars(m, mvar_id);
    let (mvar_id, code) = (mvar_id.clone(), tactic_code.clone());
    let go =
        Closure::monadic_over::<TermFamily, _>((mvar_id, code), 0, move |t, (mvar_id, code), _| {
            let (mvar_id, code) = (mvar_id.clone(), code.clone());
            let k = Closure::monadic_over::<TermFamily, _>(
                (code, mvar_id),
                0,
                move |t, (code, mvar_id), _| {
                    let tac =
                        Closure::monadic_over::<TacticFamily, _>(code, 0, move |t, code, _| {
                            (|| -> Res<()> {
                                let _: Obj =
                                    crate::tactic::elab::tactic::basic::exports::eval_tactic_obj(
                                        t,
                                        code.clone(),
                                    )?;
                                crate::tactic::elab::tactic::basic::prune_solved_goals(t);
                                Ok(())
                            })()
                            .map(|()| Obj::boxed(0))
                            .map_err(Value::into_obj)
                        });
                    crate::tactic::elab::tactic::basic::exports::tactic_run(
                        t,
                        mvar_id.clone(),
                        tac.into_obj(),
                    )
                    .map(Value::into_obj)
                    .map_err(Value::into_obj)
                },
            );
            // `withSynthesize` (`postpone := .no`)
            crate::elab::synthetic_m_vars::with_synthesize_imp(
                t,
                k.into_obj(),
                lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
            )
            .map(Value::into_obj)
            .map_err(Value::into_obj)
        });
    ::lean_obj::retype_result(crate::elab::term::term_elab_m::term_elab_m_run(
        m,
        go.into_obj(),
        ctx,
        s,
    ))
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.runTactic", boxed)]
    pub fn run_tactic(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        tactic_code: Syntax,
        ctx: TermContext,
        s: TermState,
    ) -> Res<Prod<List<MVarId>, TermState>> {
        super::run_tactic(m, &mvar_id, &tactic_code, ctx, s)
    }
}
