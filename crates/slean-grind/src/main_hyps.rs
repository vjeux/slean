//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Main.lean`, the hypotheses' processing:
//! `processHypotheses` (when `Config.revert := false`, the local declarations from
//! `goal.nextDeclIdx` preprocessed and added to the goal, at most `num?` of them) and
//! `assertExtra` (the extra facts and theorems of the parameters).
//!
//! Safe code over the `GrindM` / `GoalM` handles and lean-types views; entries from export!.

use crate::handles::Res;
use lean_containers::persistent_array::PersistentArrayExt;
use lean_obj::Nat;
use lean_obj::monad::{MonadHandle, StateLayer};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::local_context::LocalDecl;
use lean_types::lean::meta::tactic::grind::types::{Goal, GoalApi, GoalStateApi};
use lean_types::lean::meta::tactic::simp::types::ResultApi;
use lean_types::monad::{GoalM, GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_meta::basic::MetaOps;
use slean_sym::name;

name! {
    EQ_MP = "Eq.mp",
}

fn grind_meta<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

/// `processHypotheses.go` (the `ExceptT Unit` interruption is an early return that skips the
/// final `setNextDeclToEnd`).
fn go(g: &mut GoalM<'_>, goal: &Goal, num: &Option<Nat>) -> Res<()> {
    let decl = lean_calls::lean::meta::basic::m_var_id_get_decl(
        crate::handles::meta(g),
        goal.mvar_id().clone(),
    )?;
    let decls: PersistentArray<LOption<LocalDecl>> = decl.lctx().decls().clone();
    let next = goal.to_goal_state().next_decl_idx().clone();
    let start = next.to_u64().unwrap_or(u64::MAX) as usize;
    for i in start..PersistentArrayExt::size(&decls) {
        let Some(local_decl) = decls.get(i).and_then(|o| o.get().cloned()) else {
            continue;
        };
        if crate::goal_types::is_inconsistent(g)? {
            crate::goal_limits::set_next_decl_to_end(g)?;
            return Ok(());
        }
        if let Some(num) = num {
            let idx = lean_calls::lean::local_context::index(&local_decl);
            if idx >= next.add(num) {
                g.state().update(move |goal| {
                    let gs = goal.to_goal_state().clone().with_next_decl_idx(idx);
                    goal.with_to_goal_state(gs)
                });
                return Ok(());
            }
        }
        if !lean_calls::lean::local_context::is_implementation_detail(&local_decl) {
            let ty = lean_calls::lean::local_context::r_type(&local_decl);
            if lean_calls::lean::meta::infer_type::is_prop(crate::handles::meta(g), ty.clone())? {
                let r = crate::intro::preprocess_hypothesis(g, ty.clone())?;
                let fvar = lean_calls::lean::local_context::to_expr(local_decl.clone());
                let proof = match r.proof_q().get() {
                    None => fvar,
                    Some(h) => {
                        let c =
                            Expr::r#const(EQ_MP.get().clone(), List::from_vec(vec![Level::zero()]));
                        [ty, r.expr().clone(), h.clone(), fvar]
                            .into_iter()
                            .fold(c, Expr::app)
                    }
                };
                crate::core::add(g, r.expr().clone(), proof, Nat::small(0))?;
            } else {
                crate::types_misc::internalize_local_decl(g, local_decl)?;
            }
        }
    }
    crate::goal_limits::set_next_decl_to_end(g)
}

/// `processHypotheses goal num?`: the goal after its pending local declarations were added.
pub fn process_hypotheses(m: &mut GrindM<'_>, goal: Goal, num: Option<Nat>) -> Res<Goal> {
    let id = goal.mvar_id().clone();
    let ctx = grind_meta(m).with_mvar_context(&id, |mm| Ok(mm.ctx().clone()))?;
    let mut m2 = m.map_inner(|gctx| gctx.map_inner(|sym| sym.map_inner(|meta| meta.rebind(&ctx))));
    let g0 = goal.clone();
    let (r, g) = StateLayer::run(goal, m2.reborrow(), |sl| -> Res<()> {
        let mut g = sl.reborrow();
        go(&mut g, &g0, &num)
    });
    r?;
    Ok(g)
}

/// `processHypotheses`'s C entry signature.
pub fn entry_process_hypotheses(m: &mut GrindM<'_>, goal: Goal, num: LOption<Nat>) -> Res<Goal> {
    process_hypotheses(m, goal, num.get().cloned())
}

/// `assertExtra params`: the parameters' extra facts asserted, and their extra E-matching and
/// injectivity theorems activated (generation 0).
pub fn assert_extra(
    g: &mut GoalM<'_>,
    params: &lean_types::lean::meta::tactic::grind::main::Params,
) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::{EMatchTheorem, InjectiveTheorem};
    use lean_types::lean::meta::tactic::grind::main::ParamsApi;
    use lean_types::lean::meta::tactic::grind::types::{EMatchDiagSource, SplitSource};
    fn items<T: Clone>(o: &lean_obj::Obj) -> Vec<T>
    where
        T: lean_obj::Value,
    {
        use lean_obj::Value;
        let a = PersistentArray::<T>::cast_ref(o);
        (0..PersistentArrayExt::size(a))
            .filter_map(|i| a.get(i).cloned())
            .collect()
    }
    for proof in items::<Expr>(params.extra_facts()) {
        let prop =
            lean_calls::lean::meta::basic::infer_type(crate::handles::meta(g), proof.clone())?;
        crate::goal_limits::add_new_raw_fact(
            g,
            proof,
            prop,
            Nat::small(0),
            SplitSource::input(),
            EMatchDiagSource::other(),
        )?;
    }
    for thm in items::<EMatchTheorem>(params.extra()) {
        crate::internalize_thms::activate_theorem(g, thm, Nat::small(0))?;
    }
    for thm in items::<InjectiveTheorem>(params.extra_inj()) {
        crate::internalize_thms::activate_injective_theorem(g, thm, Nat::small(0))?;
    }
    Ok(())
}

name! {
    EQ_MPR = "Eq.mpr",
}

/// `discharge? e` (private, `Main.lean`): the legacy normalizer's `simp` discharger, without
/// assumptions: `e` simplified, then closed by `rfl` (through `Eq.mpr`) or by `True`.
pub fn discharge_q(m: &mut lean_types::monad::MetaSimpM<'_>, e: Expr) -> Res<LOption<Expr>> {
    use lean_calls::lean::meta::tactic::simp as s;
    let e = lean_calls::lean::expr::cleanup_annotations(e);
    let r = s::types::simp(m, e.clone())?;
    if let Some(p) = s::rewrite::discharge_rfl(m, r.expr().clone())?.get() {
        let p = p.clone();
        let meta = m.inner_mut().inner_mut();
        let h = s::types::get_proof(meta, r.clone())?;
        let c = Expr::r#const(EQ_MPR.get().clone(), List::from_vec(vec![Level::zero()]));
        return Ok(LOption::some(
            [e, r.expr().clone(), h, p].into_iter().fold(c, Expr::app),
        ));
    }
    if lean_calls::lean::expr::is_true(r.expr().clone()) {
        let meta = m.inner_mut().inner_mut();
        let h = s::types::get_proof(meta, r)?;
        return Ok(LOption::some(
            lean_calls::lean::meta::app_builder::mk_of_eq_true(meta, h)?,
        ));
    }
    Ok(LOption::none())
}
