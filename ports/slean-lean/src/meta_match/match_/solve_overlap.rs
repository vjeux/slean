//! `Lean.Meta.Match.SolveOverlap` (`Lean/Meta/Match/SolveOverlap.lean`): a quick
//! `contradiction`, `injection` on any hypothesis, and the solver of a splitter alternative's
//! overlap assumptions.

use crate::core::rt::message::{indent_d, of_format};
use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps};
use crate::meta_match::util::*;
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, FVarId, MVarId};
use lean_types::lean::meta::tactic::contradiction::{Config, ConfigApi};
use lean_types::lean::meta::tactic::injection::InjectionResultView;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt;
use std::collections::HashMap;

crate::meta_match_name! {
    MATCH_EQS = "Meta.Match.matchEqs",
}

/// `mvarId.contradictionQuick`: closes the goal when hypotheses `h₁ : p` and `h₂ : ¬ p` with
/// structurally equal `p`s are found (not quadratic, unlike `contradiction`).
pub fn contradiction_quick(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<bool> {
    m.with_mvar_context(mvar_id, |m| {
        let mut pos_map: HashMap<ExprKey, FVarId> = HashMap::new();
        let mut neg_map: HashMap<ExprKey, FVarId> = HashMap::new();
        for local_decl in lctx_decls(m.lctx()) {
            if local_decl.is_implementation_detail() {
                continue;
            }
            let ty = local_decl.type_().clone();
            if let Some(p) = crate::meta::match_util::match_not_q(m, &ty)? {
                let key = ExprKey(p);
                if let Some(p_fvar_id) = pos_map.get(&key).cloned() {
                    let target = get_mvar_type(m, mvar_id)?;
                    let v = crate::meta::app_builder::exports::mk_absurd(
                        m,
                        target,
                        mk_fvar(&p_fvar_id),
                        local_decl_to_expr(&local_decl),
                    )?;
                    assign(m, mvar_id, v);
                    return Ok(true);
                }
                neg_map.insert(key, local_decl.fvar_id().clone());
            }
            if crate::meta::infer_type::exports::is_prop(m, ty.clone())? {
                let key = ExprKey(ty);
                if let Some(n_fvar_id) = neg_map.get(&key).cloned() {
                    let target = get_mvar_type(m, mvar_id)?;
                    let v = crate::meta::app_builder::exports::mk_absurd(
                        m,
                        target,
                        local_decl_to_expr(&local_decl),
                        mk_fvar(&n_fvar_id),
                    )?;
                    assign(m, mvar_id, v);
                    return Ok(true);
                }
                pos_map.insert(key, local_decl.fvar_id().clone());
            }
        }
        Ok(false)
    })
}

/// `InjectionAnyResult`.
enum InjectionAnyResult {
    Solved,
    Failed,
    /// The hypothesis `injection` was applied to, and the new goal.
    Subgoal(FVarId, MVarId),
}

/// `injectionAnyCandidate? type`.
fn injection_any_candidate_q(m: &mut MetaM<'_>, ty: &Expr) -> R<Option<(Expr, Expr)>> {
    if let Some((_, lhs, rhs)) = crate::meta::match_util::match_eq_q(m, ty)? {
        return Ok(Some((lhs, rhs)));
    } else if let Some((alpha, lhs, beta, rhs)) = crate::meta::match_util::match_heq_q(m, ty)?
        && is_def_eq(m, &alpha, &beta)?
    {
        return Ok(Some((lhs, rhs)));
    }
    Ok(None)
}

/// `injectionAny mvarId forbidden`: `injection` on a hypothesis not in `forbidden`.
fn injection_any(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    forbidden: &TreeSet<FVarId>,
) -> R<InjectionAnyResult> {
    m.with_mvar_context(mvar_id, |m| {
        for local_decl in lctx_decls(m.lctx()) {
            if forbidden.contains(fvar_id_cmp, local_decl.fvar_id()) {
                continue;
            }
            let Some((lhs, rhs)) = injection_any_candidate_q(m, local_decl.type_())? else {
                continue;
            };
            if is_def_eq(m, &lhs, &rhs)? {
                continue;
            }
            if crate::tactic::meta::tactic::contradiction::close_if_distinct_float_lits(
                m,
                mvar_id,
                &mk_fvar(local_decl.fvar_id()),
                &lhs,
                &rhs,
            )? {
                return Ok(InjectionAnyResult::Solved);
            }
            let lhs = whnf(m, &lhs)?;
            let rhs = whnf(m, &rhs)?;
            if is_raw_nat_lit(&lhs) && is_raw_nat_lit(&rhs) {
                continue;
            }
            let r = lean_obj::except::try_catch(
                m,
                |m| {
                    crate::meta::meta_tactic::injection::exports::injection(
                        m,
                        mvar_id.clone(),
                        local_decl.fvar_id().clone(),
                        lean_types::List::nil(),
                    )
                    .map(Ok)
                },
                |_, ex| Ok(Err(ex)),
            )?;
            match r {
                Ok(r) => match r.view() {
                    InjectionResultView::Solved => return Ok(InjectionAnyResult::Solved),
                    InjectionResultView::Subgoal { mvar_id, .. } => {
                        return Ok(InjectionAnyResult::Subgoal(
                            local_decl.fvar_id().clone(),
                            mvar_id.clone(),
                        ));
                    }
                    _ => unreachable!(),
                },
                Err(ex) => {
                    let user_name = local_decl_user_name(&local_decl);
                    trace(m, MATCH_EQS.get(), || {
                        m!(
                            "injectionAnyFailed at ",
                            user_name,
                            ", error\n",
                            crate::env::exception::to_message_data(ex)
                        )
                    })?;
                }
            }
        }
        Ok(InjectionAnyResult::Failed)
    })
}

/// `solveOverlap mvarId`: solves the overlap assumptions a splitter's alternative expects.
pub fn solve_overlap(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<()> {
    trace_m(m, MATCH_EQS.get(), |m| {
        let kind = m.get_mvar_decl(mvar_id)?.kind();
        let kind = of_format(
            ::lean_types::lean::metavar_context::lean_inst_repr_metavar_kind_repr::<
                crate::data::derive_rt::Rt,
            >(
                lean_types::lean::metavar_context::MetavarKind::from_repr(kind as u8),
                &Nat::small(0),
            ),
        );
        Ok(m!(
            "solveOverlap ",
            mk_mvar(mvar_id),
            ", ",
            kind,
            "\n",
            indent_d(of_goal(mvar_id))
        ))
    })?;
    let r = crate::meta::meta_tactic::intro::exports::intros(m, mvar_id.clone())?;
    let mvar_id = r.snd().clone();
    solve_overlap_loop(m, mvar_id, TreeSet::empty())
}

/// `solveOverlap.loop mvarId forbidden`.
fn solve_overlap_loop(m: &mut MetaM<'_>, mvar_id: MVarId, forbidden: TreeSet<FVarId>) -> R<()> {
    let mut mvar_id = mvar_id;
    let mut forbidden = forbidden;
    loop {
        trace(m, MATCH_EQS.get(), || {
            m!("proveSubgoalLoop\n", of_goal(&mvar_id))
        })?;
        if contradiction_quick(m, &mvar_id)? {
            return Ok(());
        }
        match injection_any(m, &mvar_id, &forbidden)? {
            InjectionAnyResult::Solved => return Ok(()),
            InjectionAnyResult::Failed => {
                let mvar_id2 =
                    crate::meta::meta_tactic::subst::exports::subst_vars(m, mvar_id.clone())?;
                if mvar_id2 == mvar_id {
                    let cfg = Config::mk(true, true, Nat::small(16), false);
                    if crate::tactic::meta::tactic::contradiction::exports::contradiction_core(
                        m,
                        mvar_id.clone(),
                        cfg,
                    )? {
                        return Ok(());
                    }
                    return throw_error(
                        m,
                        m!(
                            "failed to solve overlap assumption, unsolved subgoal",
                            indent_d(of_goal(&mvar_id))
                        ),
                    );
                }
                mvar_id = mvar_id2;
            }
            InjectionAnyResult::Subgoal(fvar_id, mvar_id2) => {
                mvar_id = mvar_id2;
                forbidden = forbidden.insert(fvar_id_cmp, fvar_id);
            }
        }
    }
}

/// The trace class `Meta.Match.matchEqs`.
pub fn match_eqs_cls() -> &'static Name {
    MATCH_EQS.get()
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.SolveOverlap.0.Lean.MVarId.contradictionQuick",
        boxed
    )]
    pub fn contradiction_quick(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<bool> {
        super::contradiction_quick(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.solveOverlap", boxed)]
    pub fn solve_overlap(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<()> {
        super::solve_overlap(m, &mvar_id)
    }

    /// `injectionAnyCandidate? type`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.SolveOverlap.0.Lean.Meta.Match.injectionAnyCandidate?",
        boxed
    )]
    pub fn injection_any_candidate_q_e(
        m: &mut MetaM<'_>,
        ty: Expr,
    ) -> R<lean_types::Option<lean_types::Prod<Expr, Expr>>> {
        let r = super::injection_any_candidate_q(m, &ty)?;
        Ok(lean_types::Option::from_option(
            r.map(|(l, r)| lean_types::Prod::new(l, r)),
        ))
    }
    /// `injectionAny mvarId forbidden`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.SolveOverlap.0.Lean.Meta.Match.injectionAny",
        boxed
    )]
    pub fn injection_any_e(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        forbidden: TreeSet<FVarId>,
    ) -> R<lean_types::lean::meta::r#match::solve_overlap::InjectionAnyResult> {
        use lean_types::lean::meta::r#match::solve_overlap::{
            InjectionAnyResult as L, InjectionAnyResultApi,
        };
        Ok(match super::injection_any(m, &mvar_id, &forbidden)? {
            InjectionAnyResult::Solved => L::solved(),
            InjectionAnyResult::Failed => L::failed(),
            InjectionAnyResult::Subgoal(f, g) => L::subgoal(f, g),
        })
    }
    /// `solveOverlap.loop mvarId forbidden`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.SolveOverlap.0.Lean.Meta.Match.solveOverlap.loop",
        boxed
    )]
    pub fn solve_overlap_loop_e(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        forbidden: TreeSet<FVarId>,
    ) -> R<()> {
        super::solve_overlap_loop(m, mvar_id, forbidden)
    }
}
