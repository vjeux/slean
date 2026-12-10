//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, small helpers of the goal
//! and its E-graph: `isInterpreted`, `ENode.isRoot`, `ENode.isCongrRoot`, `ParentSet`'s
//! operations, the context flags (`isDebugEnabled`, `isEmatchDiagEnabled`), `getTarget?`, `throwNonInternalizedExpr`,
//! `MVarId.assignFalseProof`, `closeGoal`, `internalizeLocalDecl` and `getExtTheorems`.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::goal_types::{goal_get_target_q, mark_as_inconsistent};
use crate::handles::{Res, config, get_goal, meta, sym};
use lean_containers::PersistentHashMapExt;
use lean_obj::Value;
use lean_obj::{LArray, Nat};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::local_context::LocalDecl;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::ext::ExtTheorem;
use lean_types::lean::meta::tactic::grind::types::{
    ENode, ENodeApi, GoalApi, GoalStateApi, ParentSet, ParentSetApi,
};
use lean_types::monad::{GoalM, GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_meta::basic::MetaOps;
use slean_sym::name;

name! {
    TRUE = "True",
    FALSE = "False",
}

fn is_const_named(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

use lean_types::init::prelude::Name;

/// `isInterpreted e`: `True`, `False` or a literal value.
pub fn is_interpreted(m: &mut MetaM<'_>, e: Expr) -> Res<bool> {
    if is_const_named(&e, TRUE.get()) || is_const_named(&e, FALSE.get()) {
        return Ok(true);
    }
    lean_calls::lean::meta::lit_values::is_lit_value(m, e)
}

/// `ENode.isRoot n`.
pub fn enode_is_root(n: &ENode) -> bool {
    n.self_().ptr_eq(n.root())
}

/// `ENode.isCongrRoot n`.
pub fn enode_is_congr_root(n: &ENode) -> bool {
    n.self_().ptr_eq(n.congr())
}

/// `ParentSet.insert ps p` (`List.insert`: `p` added unless an equal parent is there).
pub fn parent_set_insert(ps: ParentSet, p: Expr) -> ParentSet {
    if ps
        .parents()
        .iter()
        .any(|q| lean_glue::instances::lean_expr_eqv(q.obj(), p.obj()))
    {
        return ps;
    }
    let parents = List::cons(p, ps.parents().clone());
    ParentSet::mk(parents)
}

/// `ParentSet.isEmpty ps`.
pub fn parent_set_is_empty(ps: &ParentSet) -> bool {
    ps.parents().is_nil()
}

/// `ParentSet.elems ps`.
pub fn parent_set_elems(ps: &ParentSet) -> List<Expr> {
    ps.parents().clone()
}

/// `isDebugEnabled`.
pub fn is_debug_enabled(m: &mut GrindM<'_>) -> Res<bool> {
    Ok(m.inner().ctx().debug())
}

/// `isEmatchDiagEnabled`.
pub fn is_ematch_diag_enabled(m: &mut GrindM<'_>) -> Res<bool> {
    Ok(m.inner().ctx().ematch_diag())
}

/// `getTarget? e`.
pub fn get_target_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Expr>> {
    Ok(g.with_state(|goal| goal_get_target_q(goal, e)))
}

/// `throwNonInternalizedExpr e`.
pub fn throw_non_internalized_expr<T>(m: &mut MetaM<'_>, e: &Expr) -> Res<T> {
    slean_meta::synth_instance::throw_error(
        m,
        m!(
            "internal `grind` error, term has not been internalized",
            indent_expr(e)
        ),
    )
}

/// `MVarId.assignFalseProof mvarId falseProof`: the goal closed by a proof of `False` (marked
/// with an expected-type hint when the goal is `False`).
pub fn mvar_id_assign_false_proof(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    false_proof: Expr,
) -> Res<()> {
    let id = mvar_id.clone();
    m.with_mvar_context(&id, |m| {
        let target = lean_calls::lean::meta::tactic::util::get_type(m, mvar_id.clone())?;
        if is_const_named(&target, FALSE.get()) {
            let hint = lean_calls::lean::meta::app_builder::mk_expected_prop_hint(
                false_proof,
                Expr::r#const(FALSE.get().clone(), List::nil()),
            );
            slean_meta::imports::mvar_id_assign(m, mvar_id, hint)
        } else {
            let v = lean_calls::lean::meta::app_builder::mk_false_elim(m, target, false_proof)?;
            slean_meta::imports::mvar_id_assign(m, mvar_id, v)
        }
    })
}

/// `closeGoal falseProof`: the goal marked inconsistent and closed by `falseProof` (unless
/// already assigned).
pub fn close_goal(g: &mut GoalM<'_>, false_proof: Expr) -> Res<()> {
    mark_as_inconsistent(g)?;
    let mvar_id = get_goal(g).mvar_id().clone();
    if meta(g).get_expr_mvar_assignment(&mvar_id).is_none() {
        mvar_id_assign_false_proof(meta(g), mvar_id, false_proof)?;
    }
    Ok(())
}

/// `internalizeLocalDecl localDecl`.
pub fn internalize_local_decl(g: &mut GoalM<'_>, local_decl: LocalDecl) -> Res<()> {
    let e = lean_calls::lean::local_context::to_expr(local_decl);
    let e = lean_calls::lean::meta::sym::sym_m::share_common(sym(g), e)?;
    lean_calls::lean::meta::tactic::grind::types::grind_internalize(
        g,
        e,
        Nat::small(0),
        LOption::none(),
    )?;
    crate::core::process_to_do(g)
}

/// `getExtTheorems type`: the extensionality theorems of `type` (cached per goal).
pub fn get_ext_theorems(g: &mut GoalM<'_>, ty: Expr) -> Res<LArray<ExtTheorem>> {
    if !(config(g).ext() || config(g).ext_all()) {
        return Ok(LArray::new());
    }
    let key = ExprPtr::mk(ty.clone());
    let cached = g.with_state(|goal| {
        PersistentHashMap::<ExprPtr, LArray<ExtTheorem>>::cast_ref(goal.to_goal_state().ext_thms())
            .find(&key)
            .cloned()
    });
    if let Some(thms) = cached {
        return Ok(thms);
    }
    let thms = lean_calls::lean::meta::tactic::ext::get_ext_theorems(meta(g), ty)?;
    let thms = if config(g).ext_all() {
        thms
    } else {
        let mut v = Vec::new();
        for thm in thms.iter() {
            if crate::grind_m::is_ext_theorem(crate::handles::grind(g), thm.decl_name())? {
                v.push(thm.clone());
            }
        }
        LArray::from_vec(v)
    };
    let (k, t) = (key, thms.clone());
    g.state().update(|goal| {
        let gs = goal.to_goal_state().clone();
        let map = PersistentHashMap::<ExprPtr, LArray<ExtTheorem>>::cast_ref(gs.ext_thms()).clone();
        let gs = gs.with_ext_thms(lean_obj::Obj::boxed(0));
        let map = map.insert(k, t);
        goal.with_to_goal_state(gs.with_ext_thms(map.into_obj()))
    });
    Ok(thms)
}
