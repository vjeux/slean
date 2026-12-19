//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Core.lean`, in part: the congruence
//! closure's merge step (`addEqStep`: proof-forest inversion, root updates, congruence-table
//! maintenance, parent propagation), the processing loop (`processToDoImpl`, Lean's
//! `lean_grind_process_to_do`), the assertion of facts and equalities, `propagateBeta` and
//! `propagateUnitConstFuns`.
//!
//! Safe code over lean-types handles and lean-containers; entries from export!.

use crate::grind::congr::{congr_hash, is_congruent};
use crate::grind::goal_types::{
    copy_parents_to, get_enode, get_parents, get_root, has_same_type, is_congr_root,
    is_inconsistent, mark_as_inconsistent, reset_parents_of, set_enode,
};
use crate::grind::handles::{Res, core, is_tracing_enabled, meta, sym, trace_goal};
use crate::grind::meta_calls::mk_eq;
use crate::grind::types_misc::close_goal;
use crate::grind::types_misc::{propagate_down, propagate_up};
use crate::grind::types_solvers::{
    pending_solver_propagations_propagate as propagate_pending, solvers_internalize,
    solvers_new_diseq, solvers_new_eq,
};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::types::{DelayedTheoremInstance, ENode, ParentSet};
use slean_rt::containers::key::KeyOps;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

use lean_types::lean::meta::tactic::grind::types::{ToProcessElement, ToProcessElementView};

use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

name! {
    CLS_DEBUG = "grind.debug",
    CLS_DEBUG_PARENT = "grind.debug.parent",
    CLS_DEBUG_CONGR = "grind.debug.congr",
    CLS_EQC = "grind.eqc",
    CLS_ASSERT = "grind.assert",
    EQ_MP = "Eq.mp",
    TRUE_INTRO = "True.intro",
    EQ_FALSE_OF_DECIDE = "eq_false_of_decide",
    EQ = "Eq",
    HEQ = "HEq",
    NOT = "Not",
    TRUE = "True",
}

/// The congruence table's `Hashable`/`BEq` (`CongrKey enodeMap`): `congrHash`/`isCongruent`
/// under the goal's current E-node map. A key is its term (`CongrKey` is a one-field structure).
struct CongrOps<'a> {
    enodes: &'a Obj,
}

impl KeyOps for CongrOps<'_> {
    fn hash(&self, k: &Obj) -> u64 {
        congr_hash(self.enodes, Expr::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        is_congruent(self.enodes, Expr::cast_ref(a), Expr::cast_ref(b))
    }
}

/// `s.congrTable.erase { e }`.
fn congr_table_erase(g: &mut GoalM<'_>, e: &Expr) {
    let addr = e.as_obj().addr();
    if crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        if let Some(id) = eg.core.find(addr) {
            eg.core.congr_erase(id);
        }
    })
    .is_some()
    {
        return;
    }
    use crate::grind::goal_types::{gs_field, modify_goal_state};
    use lean_types::lean::meta::tactic::grind::types::{GoalState, GoalStateApi};
    modify_goal_state(g, |gs| {
        let enodes = gs.get().enode_map().clone();
        let ops = CongrOps { enodes: &enodes };
        let h = congr_hash(&enodes, e);
        gs.modify_field(
            gs_field::CONGR_TABLE,
            <GoalState as GoalStateApi>::congr_table,
            |t| slean_rt::containers::phash_map::raw::erase_aux(&ops, t, h, e.obj()),
        );
    });
}

/// `s.congrTable.insert { e }` (an equal key's entry replaced by `e`).
fn congr_table_insert(g: &mut GoalM<'_>, e: &Expr) {
    let addr = e.as_obj().addr();
    if crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        if let Some(id) = eg.core.find(addr) {
            eg.core.congr_insert(id);
        }
    })
    .is_some()
    {
        return;
    }
    use crate::grind::goal_types::{gs_field, modify_goal_state};
    use lean_types::lean::meta::tactic::grind::types::{GoalState, GoalStateApi};
    modify_goal_state(g, |gs| {
        let enodes = gs.get().enode_map().clone();
        let ops = CongrOps { enodes: &enodes };
        let h = congr_hash(&enodes, e);
        gs.modify_field(
            gs_field::CONGR_TABLE,
            <GoalState as GoalStateApi>::congr_table,
            |t| {
                slean_rt::containers::phash_map::raw::insert_aux(
                    &ops,
                    t,
                    h,
                    1,
                    e.clone().into_obj(),
                    Obj::boxed(0),
                )
            },
        );
    });
}

/// `s.congrTable.find? { e }`: the stored congruent term.
pub(crate) fn congr_table_find(g: &mut GoalM<'_>, e: &Expr) -> Option<Expr> {
    if let Some(res) = crate::grind::egraph_store::congr_find(g, e) {
        return res;
    }
    g.with_state(|goal| {
        let gs = goal.to_goal_state();
        let enodes = gs.enode_map();
        let ops = CongrOps { enodes };
        let h = congr_hash(enodes, e);
        slean_rt::containers::phash_map::raw::find_entry_aux(&ops, gs.congr_table(), h, e.obj())
            .map(|(k, _)| Expr::cast_ref(k).clone())
    })
}

/// `invertTrans e` (private): the proof-forest path from `e` to its root reversed, so that `e`
/// becomes the root of its tree.
pub fn invert_trans(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
    let addr = e.as_obj().addr();
    let mut dropped: Option<Expr> = None;
    let mut missing = false;
    if crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        if let Some(id) = eg.core.find(addr) {
            dropped = eg.invert_trans(id);
        } else {
            missing = true;
        }
    })
    .is_some()
    {
        drop(dropped);
        if missing {
            let _ = get_enode(g, e)?;
        }
        return Ok(());
    }
    // `invertTrans.go`, iteratively: the path's nodes as read before any update.
    let mut chain: Vec<(Expr, ENode)> = Vec::new();
    let mut cur = e.clone();
    loop {
        let node = get_enode(g, &cur)?;
        let next = node.target_q().get().cloned();
        chain.push((cur, node));
        match next {
            Some(t) => cur = t,
            None => break,
        }
    }
    for i in (0..chain.len()).rev() {
        let (target, flipped, proof) = if i == 0 {
            (LOption::none(), false, LOption::none())
        } else {
            let (prev_e, prev_n) = &chain[i - 1];
            (
                LOption::some(prev_e.clone()),
                !prev_n.flipped(),
                prev_n.proof_q().clone(),
            )
        };
        let (ei, ni) = &chain[i];
        let n = ni
            .clone()
            .with_target_q(target)
            .with_flipped(flipped)
            .with_proof_q(proof);
        set_enode(g, ei.clone(), n)?;
    }
    Ok(())
}

/// `isCongrRelevant parent` (private): an application other than a match condition, or an arrow.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.isCongrRelevant",
    boxed
)]
pub fn is_congr_relevant(parent: &Expr) -> bool {
    match parent.view() {
        ExprView::App { .. } => !crate::grind::util::is_match_cond(parent),
        ExprView::ForallE { body, .. } => body.loose_bvar_range() == 0,
        _ => false,
    }
}

fn trace_parent(g: &mut GoalM<'_>, what: &str, parent: &Expr) -> Res<()> {
    let p = parent.clone();
    let w = what.to_string();
    trace_goal(g, CLS_DEBUG_PARENT.get(), |_| {
        Ok(m!(w.clone(), ": ", p.clone()))
    })
}

/// `removeParents root` (private): `root`'s congruence-root parents out of the congruence table.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.removeParents",
    boxed
)]
pub fn remove_parents(g: &mut GoalM<'_>, root: &Expr) -> Res<ParentSet> {
    let parents = get_parents(g, root)?;
    for parent in parents.parents().iter() {
        if is_congr_relevant(parent) && is_congr_root(g, parent)? {
            trace_parent(g, "remove", parent)?;
            congr_table_erase(g, parent);
        }
    }
    Ok(parents)
}

/// `reinsertParents parents` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.reinsertParents",
    boxed
)]
pub fn reinsert_parents(g: &mut GoalM<'_>, parents: &ParentSet) -> Res<()> {
    for parent in parents.parents().iter() {
        if is_congr_relevant(parent) && is_congr_root(g, parent)? {
            trace_parent(g, "reinsert", parent)?;
            add_congr_table_port(g, parent.clone())?;
        }
    }
    Ok(())
}

fn is_assigned(g: &mut GoalM<'_>) -> Res<bool> {
    let goal = crate::grind::handles::get_goal(g);
    use crate::meta::basic::MetaOps;
    Ok(meta(g).get_expr_mvar_assignment(goal.mvar_id()).is_some())
}

fn eq_mp(p: Expr, q: Expr, h: Expr, hp: Expr) -> Expr {
    [p, q, h, hp].into_iter().fold(
        Expr::r#const(EQ_MP.get().clone(), List::from_vec(vec![Level::zero()])),
        Expr::app,
    )
}

/// `closeGoalWithTrueEqFalse` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.closeGoalWithTrueEqFalse",
    boxed
)]
pub fn close_goal_with_true_eq_false(g: &mut GoalM<'_>) -> Res<()> {
    if is_assigned(g)? {
        return Ok(());
    }
    let t = crate::sym::sym_m::get_true_expr(sym(g))?;
    let true_eq_false = crate::grind::goal_types::mk_eq_false_proof(g, t)?;
    let t = crate::sym::sym_m::get_true_expr(sym(g))?;
    let f = crate::sym::sym_m::get_false_expr(sym(g))?;
    let false_proof = eq_mp(
        t,
        f,
        true_eq_false,
        Expr::r#const(TRUE_INTRO.get().clone(), List::nil()),
    );
    close_goal(g, false_proof)?;
    Ok(())
}

/// `closeGoalWithValuesEq lhs rhs` (private): distinct values decided different.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.closeGoalWithValuesEq",
    boxed
)]
pub fn close_goal_with_values_eq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<()> {
    let p = mk_eq(meta(g), lhs.clone(), rhs.clone())?;
    let hp = crate::grind::proof::mk_eq_proof(g, lhs, rhs)?;
    let d = crate::meta::app_builder::exports::mk_decide(meta(g), p.clone())?;
    let d_inst = match d.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => d.clone(),
    };
    let rfl_false = crate::lean_globals::lean::expr::EAGER_REFL_BOOL_FALSE
        .get()
        .clone();
    let p_eq_false = [p.clone(), d_inst, rfl_false].into_iter().fold(
        Expr::r#const(EQ_FALSE_OF_DECIDE.get().clone(), List::nil()),
        Expr::app,
    );
    let f = crate::sym::sym_m::get_false_expr(sym(g))?;
    let false_proof = eq_mp(p, f, p_eq_false, hp);
    close_goal(g, false_proof)?;
    Ok(())
}

/// `updateMT root` (private): the global modification time propagated up the parents.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.updateMT",
    boxed
)]
pub fn update_mt(g: &mut GoalM<'_>, root: &Expr) -> Res<()> {
    let gmt = g.with_state(|goal| goal.to_goal_state().ematch().gmt().clone());
    let gmt_u32 = gmt.to_u64().unwrap_or(u32::MAX as u64) as u32;
    let addr = root.as_obj().addr();
    if crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        if let Some(id) = eg.core.find(addr) {
            eg.core.update_mt(id, gmt_u32);
        }
    })
    .is_some()
    {
        return Ok(());
    }
    let parents = get_parents(g, root)?;
    for parent in parents.parents().iter() {
        let node = get_enode(g, parent)?;
        if *node.mt() < gmt {
            set_enode(g, parent.clone(), node.with_mt(gmt.clone()))?;
            update_mt(g, parent)?;
        }
    }
    Ok(())
}

/// `Expr.isTrue e`: `True` after `cleanupAnnotations`.
fn expr_is_true(e: &Expr) -> bool {
    let (h, a) = spine(e);
    app_of(&h, &a, TRUE.get(), 0).is_some()
}

/// `addEqStep.updateRoots lhs rootNew`: `lhs`'s class rooted at `rootNew`; an equality that
/// becomes false replaces a congruent one in the table unless that one is false already.
fn update_roots(g: &mut GoalM<'_>, lhs: &Expr, root_new: &Expr) -> Res<()> {
    let is_false_root = crate::sym::sym_m::is_false_expr(sym(g), root_new)?;
    let mut curr = lhs.clone();
    loop {
        let n0 = get_enode(g, &curr)?;
        let n = n0.clone().with_root(root_new.clone());
        let self_ = n.self_().clone();
        set_enode(g, self_.clone(), n.clone())?;
        let is_eq3 = {
            let mut f = &self_;
            let mut k = 0;
            while let ExprView::App { r#fn, .. } = f.view() {
                f = r#fn;
                k += 1;
            }
            k == 3 && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == EQ.get())
        };
        if is_false_root && is_eq3 && !n.self_().ptr_eq(n.congr()) {
            if let Some(e) = congr_table_find(g, &self_) {
                if !crate::sym::sym_m::is_false_expr(sym(g), &e)? {
                    congr_table_insert(g, &self_);
                    set_enode(g, self_.clone(), n.clone().with_congr(self_.clone()))?;
                    let ne = get_enode(g, &e)?;
                    set_enode(g, e, ne.with_congr(self_.clone()))?;
                }
            }
        }
        let next = n0.next().clone();
        if next.ptr_eq(lhs) {
            return Ok(());
        }
        curr = next;
    }
}

fn delayed_map(g: &mut GoalM<'_>) -> PersistentHashMap<ExprPtr, List<DelayedTheoremInstance>> {
    g.with_state(|goal| {
        PersistentHashMap::cast_ref(goal.to_goal_state().ematch().delayed_thm_insts()).clone()
    })
}

/// `addEqStep.checkDelayedThmInsts toPropagateDown`: the theorem instances waiting on a guard
/// that became true.
fn check_delayed_thm_insts(g: &mut GoalM<'_>, to_propagate_down: &[Expr]) -> Res<()> {
    if is_inconsistent(g)? {
        return Ok(());
    }
    if delayed_map(g).is_empty() {
        return Ok(());
    }
    for e in to_propagate_down {
        let Some(thms) = delayed_map(g).find(&ExprPtr::mk(e.clone())).cloned() else {
            continue;
        };
        let key = ExprPtr::mk(e.clone());
        crate::grind::goal_types::modify_goal_state(g, |gs| {
            use lean_types::lean::meta::tactic::grind::types::{
                EMatchState, EMatchStateApi as _, GoalState, GoalStateApi,
            };
            gs.modify_field(
                crate::grind::goal_types::gs_field::EMATCH,
                |s: &GoalState| s.ematch().as_obj(),
                |em| {
                    let em = EMatchState::from_obj(em);
                    let map = PersistentHashMap::<ExprPtr, List<DelayedTheoremInstance>>::cast_ref(
                        em.delayed_thm_insts(),
                    )
                    .clone();
                    let em = em.with_delayed_thm_insts(Obj::boxed(0));
                    em.with_delayed_thm_insts(map.erase(&key).into_obj())
                        .into_obj()
                },
            )
        });
        for d in thms.iter() {
            crate::grind::types_ematch::delayed_theorem_instance_check(g, d.clone())?;
        }
    }
    Ok(())
}

fn pp_ref(g: &mut GoalM<'_>, e: &Expr) -> Res<lean_types::lean::message::MessageData> {
    crate::grind::pp::pp_enode_ref(g, e.clone())
}

/// `addEqStep.go`: `lhs`'s class merged into `rhs`'s.
#[allow(clippy::too_many_arguments)]
fn add_eq_go(
    g: &mut GoalM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    lhs_node: &ENode,
    rhs_node: &ENode,
    lhs_root: &ENode,
    rhs_root: &ENode,
    flipped: bool,
    proof: &Expr,
    is_heq: bool,
) -> Res<()> {
    if is_tracing_enabled(g, CLS_DEBUG.get()) {
        let (a, b) = (pp_ref(g, lhs)?, pp_ref(g, rhs)?);
        trace_goal(g, CLS_DEBUG.get(), |_| {
            Ok(m!("adding ", a.clone(), " ↦ ", b.clone()))
        })?;
    }
    invert_trans(g, lhs)?;
    set_enode(
        g,
        lhs.clone(),
        lhs_node
            .clone()
            .with_target_q(LOption::some(rhs.clone()))
            .with_proof_q(LOption::some(proof.clone()))
            .with_flipped(flipped),
    )?;
    let lams1 = crate::grind::beta::get_eqc_lambdas(g, lhs_root)?;
    let lams2 = crate::grind::beta::get_eqc_lambdas(g, rhs_root)?;
    let fns1 = if lams1.is_empty() {
        LArray::new()
    } else {
        crate::grind::beta::get_fn_roots(g, rhs_root.self_().clone())?
    };
    let fns2 = if lams2.is_empty() {
        LArray::new()
    } else {
        crate::grind::beta::get_fn_roots(g, lhs_root.self_().clone())?
    };
    let parents = remove_parents(g, lhs_root.self_())?;
    update_roots(g, lhs, rhs_node.root())?;
    if is_tracing_enabled(g, CLS_DEBUG.get()) {
        let a = pp_ref(g, lhs)?;
        let b = pp_ref(g, rhs_node.root())?;
        let r = get_root(g, lhs)?;
        let c = pp_ref(g, &r)?;
        trace_goal(g, CLS_DEBUG.get(), |_| {
            Ok(m!(a.clone(), " new root ", b.clone(), ", ", c.clone()))
        })?;
    }
    reinsert_parents(g, &parents)?;
    let to_propagate_down: Vec<Expr> = crate::grind::split_info::get_eqc(g, lhs, false)?
        .iter()
        .cloned()
        .collect();
    let lr = get_enode(g, lhs_root.self_())?;
    set_enode(
        g,
        lhs_node.root().clone(),
        lr.with_next(rhs_root.next().clone()),
    )?;
    let heq_proofs = is_heq || rhs_root.heq_proofs() || lhs_root.heq_proofs();
    // v4.37 (#15871): `rhsRoot` is retrieved again, since it may be a parent of `lhsRoot.self` whose
    // `congr` field `reinsertParents` updated; the merge below uses the retrieved node.
    let rhs_root_now = rhs_root.clone();
    let rhs_root = &rhs_root_now;
    let new_rhs = rhs_root
        .clone()
        .with_next(lhs_root.next().clone())
        .with_size(rhs_root.size().add(lhs_root.size()))
        .with_has_lambdas(rhs_root.has_lambdas() || lhs_root.has_lambdas())
        .with_heq_proofs(heq_proofs);
    set_enode(g, rhs_node.root().clone(), new_rhs)?;
    propagate_beta(g, &lams1, &fns1)?;
    propagate_beta(g, &lams2, &fns2)?;
    let to_propagate_solvers =
        crate::grind::types_solvers::solvers_merge_terms(g, rhs_root, lhs_root)?;
    reset_parents_of(g, lhs_root.self_())?;
    copy_parents_to(g, &parents, rhs_node.root())?;
    if !is_inconsistent(g)? {
        update_mt(g, rhs_root.self_())?;
    }
    if !is_inconsistent(g)? {
        for parent in parents.parents().iter() {
            propagate_up(g, parent.clone())?;
        }
        for e in &to_propagate_down {
            propagate_down(g, e.clone())?;
        }
        propagate_unit_const_funs(g, &lams1, &lams2)?;
        propagate_pending(g, to_propagate_solvers)?;
        if expr_is_true(rhs_node.root()) {
            check_delayed_thm_insts(g, &to_propagate_down)?;
        }
    }
    Ok(())
}

/// Fast flat-arena path for `add_eq_go` (spec 027 FR26): runs proof-forest inversion, parent
/// removal, root updates, congruence-table maintenance, class ring splice, and `updateMT`
/// directly on `NodeId` indices in `EGraphSlot` with zero `ENode` / `ParentSet` `Obj`
/// materialization on the hot path.
#[allow(clippy::too_many_arguments)]
fn add_eq_go_arena(
    g: &mut GoalM<'_>,
    lhs: &Expr,
    rhs: &Expr,
    lhs_id: slean_meta_arena::grind::NodeId,
    rhs_id: slean_meta_arena::grind::NodeId,
    lhs_root_id: slean_meta_arena::grind::NodeId,
    rhs_root_id: slean_meta_arena::grind::NodeId,
    lhs_root_has_lambdas: bool,
    rhs_root_has_lambdas: bool,
    flipped: bool,
    proof: &Expr,
    is_heq: bool,
) -> Res<()> {
    use slean_meta_arena::grind::NodeId;
    use slean_meta_arena::grind::egraph::node_flag;

    let tracing_debug = is_tracing_enabled(g, CLS_DEBUG.get());
    let tracing_parent = is_tracing_enabled(g, CLS_DEBUG_PARENT.get());
    if tracing_debug {
        let (a, b) = (pp_ref(g, lhs)?, pp_ref(g, rhs)?);
        trace_goal(g, CLS_DEBUG.get(), |_| {
            Ok(m!("adding ", a.clone(), " ↦ ", b.clone()))
        })?;
    }

    let false_expr = crate::sym::sym_m::get_false_expr(sym(g))?;
    let false_addr = false_expr.as_obj().addr();

    // 1. Invert proof-forest path from `lhs`, install `(rhs, proof, flipped)` edge, and collect
    //    `lams1` / `lams2` if either class has lambdas.
    let mut dropped_proofs: (Option<Expr>, Option<Expr>) = (None, None);
    let mut lams1_vec: Vec<Expr> = Vec::new();
    let mut lams2_vec: Vec<Expr> = Vec::new();
    let mut fns1_vec: Vec<Expr> = Vec::new();
    let mut fns2_vec: Vec<Expr> = Vec::new();
    let mut lhs_root_expr = lhs.clone();
    let mut rhs_root_expr = rhs.clone();
    let mut parent_ids: Vec<NodeId> = Vec::new();
    let mut parent_exprs: Vec<Expr> = Vec::new();
    let mut removed_for_trace: Vec<Expr> = Vec::new();

    let proof_clone = proof.clone();
    crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        let collect_fn_roots =
            |eg: &crate::grind::egraph_store::EGraphSlot, root_id: NodeId, out: &mut Vec<Expr>| {
                let mut members = Vec::new();
                eg.core.eqc_members(root_id, &mut members);
                for id in members {
                    let mut f = &eg.exprs[id.0 as usize];
                    while let ExprView::App { r#fn, .. } = f.view() {
                        f = r#fn;
                    }
                    let root_e = match eg.core.find(f.as_obj().addr()) {
                        Some(fid) => {
                            let fr = eg.core.root_of(fid);
                            &eg.exprs[fr.0 as usize]
                        }
                        None => f,
                    };
                    if !out.iter().any(|x| x.ptr_eq(root_e)) {
                        out.push(root_e.clone());
                    }
                }
            };

        dropped_proofs.0 = eg.invert_trans(lhs_id);
        let ln = eg.core.node_mut(lhs_id);
        ln.target = rhs_id;
        ln.set_flag(node_flag::FLIPPED, flipped);
        ln.set_flag(node_flag::HAS_PROOF, true);
        dropped_proofs.1 = std::mem::replace(&mut eg.proofs[lhs_id.0 as usize], Some(proof_clone));

        lhs_root_expr = eg.exprs[lhs_root_id.0 as usize].clone();
        rhs_root_expr = eg.exprs[rhs_root_id.0 as usize].clone();

        if lhs_root_has_lambdas {
            let mut members = Vec::new();
            eg.core.eqc_members(lhs_root_id, &mut members);
            for id in members {
                let e = &eg.exprs[id.0 as usize];
                if matches!(e.view(), ExprView::Lam { .. }) {
                    lams1_vec.push(e.clone());
                }
            }
            if !lams1_vec.is_empty() {
                collect_fn_roots(eg, rhs_root_id, &mut fns1_vec);
            }
        }
        if rhs_root_has_lambdas {
            let mut members = Vec::new();
            eg.core.eqc_members(rhs_root_id, &mut members);
            for id in members {
                let e = &eg.exprs[id.0 as usize];
                if matches!(e.view(), ExprView::Lam { .. }) {
                    lams2_vec.push(e.clone());
                }
            }
            if !lams2_vec.is_empty() {
                // Must run BEFORE `update_roots` rewrites `lhs`'s class roots to `rhs_root_id`!
                collect_fn_roots(eg, lhs_root_id, &mut fns2_vec);
            }
        }

        // Remove congruence-root parents of `lhs_root` from `congr_table`.
        eg.core.remove_parents(lhs_root_id, &mut parent_ids);
        parent_exprs.reserve(parent_ids.len());
        for &pid in &parent_ids {
            let pe = eg.exprs[pid.0 as usize].clone();
            if tracing_parent {
                let pn = eg.core.node(pid);
                if pn.has_flag(node_flag::IS_CONGR_RELEVANT) && pn.congr == pid {
                    removed_for_trace.push(pe.clone());
                }
            }
            parent_exprs.push(pe);
        }

        // Update roots of `lhs`'s class to `rhs_root_id` in a tight integer loop.
        let is_false_root = eg.core.node(rhs_root_id).addr == false_addr;
        let mut false_eq_cands: smallvec::SmallVec<[NodeId; 4]> = smallvec::SmallVec::new();
        eg.core
            .update_roots(lhs_id, rhs_root_id, is_false_root, &mut false_eq_cands);
        for cid in false_eq_cands {
            if let Some(eid) = eg.core.congr_find_node(cid)
                && eg.core.node(eid).addr != false_addr
            {
                eg.core.congr_insert(cid);
                eg.core.node_mut(cid).congr = cid;
                eg.core.node_mut(eid).congr = cid;
            }
        }
    });
    drop(dropped_proofs);

    if tracing_parent {
        for p in removed_for_trace.iter().rev() {
            trace_parent(g, "remove", p)?;
        }
    }

    let lams1 = LArray::from_vec(lams1_vec);
    let lams2 = LArray::from_vec(lams2_vec);
    let fns1 = LArray::from_vec(fns1_vec);
    let fns2 = LArray::from_vec(fns2_vec);

    if tracing_debug {
        let a = pp_ref(g, lhs)?;
        let b = pp_ref(g, &rhs_root_expr)?;
        let r = get_root(g, lhs)?;
        let c = pp_ref(g, &r)?;
        trace_goal(g, CLS_DEBUG.get(), |_| {
            Ok(m!(a.clone(), " new root ", b.clone(), ", ", c.clone()))
        })?;
    }

    // Reinsert parents in newest-first order (matching `ParentSet`'s `List.cons` order), checking
    // `is_congr_root` AFTER `update_roots` (so false-eq congr swaps are reflected).
    for parent in parent_exprs.iter().rev() {
        if is_congr_relevant(parent) && is_congr_root(g, parent)? {
            if tracing_parent {
                trace_parent(g, "reinsert", parent)?;
            }
            add_congr_table_port(g, parent.clone())?;
        }
    }

    // Collect `to_propagate_down` (lhs's class BEFORE ring splice), splice rings, and check if
    // either root has solver terms.
    let mut to_propagate_down: Vec<Expr> = Vec::new();
    let mut need_solver_merge = false;
    let mut solver_roots: Option<(ENode, ENode)> = None;
    crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        let mut members = Vec::new();
        eg.core.eqc_members(lhs_id, &mut members);
        to_propagate_down.reserve(members.len());
        for id in members {
            to_propagate_down.push(eg.exprs[id.0 as usize].clone());
        }
        eg.core.merge_classes(lhs_root_id, rhs_root_id, is_heq);
        let has_r = !matches!(
            eg.solver_terms[rhs_root_id.0 as usize].view(),
            lean_types::lean::meta::tactic::grind::types::SolverTermsView::Nil
        );
        let has_l = !matches!(
            eg.solver_terms[lhs_root_id.0 as usize].view(),
            lean_types::lean::meta::tactic::grind::types::SolverTermsView::Nil
        );
        if has_r || has_l {
            need_solver_merge = true;
            solver_roots = Some((
                eg.materialize_enode(rhs_root_id),
                eg.materialize_enode(lhs_root_id),
            ));
        }
    });

    if !lams1.is_empty() {
        propagate_beta(g, &lams1, &fns1)?;
    }
    if !lams2.is_empty() {
        propagate_beta(g, &lams2, &fns2)?;
    }

    let to_propagate_solvers = if let Some((rr, lr)) = solver_roots {
        Some(crate::grind::types_solvers::solvers_merge_terms(
            g, &rr, &lr,
        )?)
    } else {
        None
    };

    // Fused `resetParentsOf lhs_root` + `copyParentsTo parents rhs_root` + `updateMT rhs_root`.
    let inconsistent_now = is_inconsistent(g)?;
    let gmt_u32 = if !inconsistent_now {
        g.with_state(|goal| {
            goal.to_goal_state()
                .ematch()
                .gmt()
                .to_u64()
                .unwrap_or(u32::MAX as u64) as u32
        })
    } else {
        0
    };
    parent_ids.reverse();
    crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        eg.core.reset_parents_of(lhs_root_id);
        eg.copy_parents_to(&parent_ids, rhs_root_id);
        if !inconsistent_now {
            eg.core.update_mt(rhs_root_id, gmt_u32);
        }
    });

    if !inconsistent_now && !is_inconsistent(g)? {
        // Iterate parents in newest-first order (matching `List.cons` order of `ParentSet`).
        for parent in parent_exprs.iter().rev() {
            propagate_up(g, parent.clone())?;
        }
        for e in &to_propagate_down {
            propagate_down(g, e.clone())?;
        }
        if !lams1.is_empty() || !lams2.is_empty() {
            propagate_unit_const_funs(g, &lams1, &lams2)?;
        }
        if let Some(pending) = to_propagate_solvers {
            propagate_pending(g, pending)?;
        }
        if expr_is_true(&rhs_root_expr) {
            check_delayed_thm_insts(g, &to_propagate_down)?;
        }
    }
    Ok(())
}

/// `addEqStep lhs rhs proof isHEq` (private): the classes of `lhs` and `rhs` merged (the smaller
/// into the larger, interpreted values and constructors kept as roots), with the conflicts it
/// reveals (`True = False`, distinct values, constructors).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.addEqStep",
    boxed
)]
pub fn add_eq_step(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr, is_heq: bool) -> Res<()> {
    // Fast flat-arena path (zero `ENode` `Obj` materialization).
    if let Some(info) = crate::grind::egraph_store::with_goal_egraph_ref(g, |eg| {
        use crate::grind::egraph_store::NodeMeta;
        let lid = eg.core.find(lhs.as_obj().addr())?;
        let rid = eg.core.find(rhs.as_obj().addr())?;
        let lroot = eg.core.root_of(lid);
        let rroot = eg.core.root_of(rid);
        Some((
            lid,
            rid,
            NodeMeta::from_data(lroot, eg.core.node(lroot)),
            NodeMeta::from_data(rroot, eg.core.node(rroot)),
            eg.exprs[lroot.0 as usize].clone(),
            eg.exprs[rroot.0 as usize].clone(),
        ))
    }) {
        let Some((lid, rid, lrm, rrm, lroot_e, rroot_e)) = info else {
            // Preserve exact non-internalized error.
            let _ = get_enode(g, &lhs)?;
            let _ = get_enode(g, &rhs)?;
            return Ok(());
        };
        if lrm.id == rrm.id {
            if is_tracing_enabled(g, CLS_DEBUG.get()) {
                let (a, b) = (pp_ref(g, &lhs)?, pp_ref(g, &rhs)?);
                trace_goal(g, CLS_DEBUG.get(), |_| {
                    Ok(m!(
                        a.clone(),
                        " and ",
                        b.clone(),
                        " are already in the same equivalence class"
                    ))
                })?;
            }
            return Ok(());
        }
        if is_tracing_enabled(g, CLS_EQC.get()) {
            let eq = if is_heq {
                crate::meta::app_builder::exports::mk_heq(meta(g), lhs.clone(), rhs.clone())?
            } else {
                mk_eq(meta(g), lhs.clone(), rhs.clone())?
            };
            trace_goal(g, CLS_EQC.get(), |_| Ok(m!(eq.clone())))?;
        }
        let mut value_inconsistency = false;
        let mut true_eq_false = false;
        if lrm.interpreted && rrm.interpreted {
            if expr_is_true(&lroot_e) || expr_is_true(&rroot_e) {
                mark_as_inconsistent(g)?;
                true_eq_false = true;
            } else {
                let has_heq = is_heq || lrm.heq_proofs || rrm.heq_proofs;
                if !has_heq || has_same_type(meta(g), lroot_e.clone(), rroot_e.clone())? {
                    value_inconsistency = true;
                }
            }
        }
        let swap = (lrm.interpreted && !rrm.interpreted)
            || (lrm.ctor && !rrm.ctor)
            || (lrm.size > rrm.size && !rrm.interpreted && !rrm.ctor);
        if swap {
            add_eq_go_arena(
                g,
                &rhs,
                &lhs,
                rid,
                lid,
                rrm.id,
                lrm.id,
                rrm.has_lambdas,
                lrm.has_lambdas,
                true,
                &proof,
                is_heq,
            )?;
        } else {
            add_eq_go_arena(
                g,
                &lhs,
                &rhs,
                lid,
                rid,
                lrm.id,
                rrm.id,
                lrm.has_lambdas,
                rrm.has_lambdas,
                false,
                &proof,
                is_heq,
            )?;
        }
        if true_eq_false {
            close_goal_with_true_eq_false(g)?;
        }
        if !is_inconsistent(g)? && lrm.ctor && rrm.ctor {
            crate::grind::ctor::propagate_ctor(g, lroot_e.clone(), rroot_e.clone())?;
        }
        if !is_inconsistent(g)? && value_inconsistency {
            close_goal_with_values_eq(g, lroot_e, rroot_e)?;
        }
        if is_tracing_enabled(g, CLS_DEBUG.get()) {
            let goal = crate::grind::handles::get_goal(g);
            let st = crate::grind::pp::entry_goal_pp_state(meta(g), &goal)?;
            trace_goal(g, CLS_DEBUG.get(), |_| {
                Ok(m!("after addEqStep, ", st.clone()))
            })?;
        }
        if crate::grind::handles::grind_ctx(g).debug() {
            crate::grind::inv::check_invariants(g, false)?;
        }
        return Ok(());
    }
    // Legacy PersistentHashMap fallback (goals not constructed via `mk_goal_core`).
    let lhs_node = get_enode(g, &lhs)?;
    let rhs_node = get_enode(g, &rhs)?;
    if lhs_node.root().ptr_eq(rhs_node.root()) {
        if is_tracing_enabled(g, CLS_DEBUG.get()) {
            let (a, b) = (pp_ref(g, &lhs)?, pp_ref(g, &rhs)?);
            trace_goal(g, CLS_DEBUG.get(), |_| {
                Ok(m!(
                    a.clone(),
                    " and ",
                    b.clone(),
                    " are already in the same equivalence class"
                ))
            })?;
        }
        return Ok(());
    }
    if is_tracing_enabled(g, CLS_EQC.get()) {
        let eq = if is_heq {
            crate::meta::app_builder::exports::mk_heq(meta(g), lhs.clone(), rhs.clone())?
        } else {
            mk_eq(meta(g), lhs.clone(), rhs.clone())?
        };
        trace_goal(g, CLS_EQC.get(), |_| Ok(m!(eq.clone())))?;
    }
    let lhs_root = get_enode(g, lhs_node.root())?;
    let rhs_root = get_enode(g, rhs_node.root())?;
    let mut value_inconsistency = false;
    let mut true_eq_false = false;
    if lhs_root.interpreted() && rhs_root.interpreted() {
        if expr_is_true(lhs_node.root()) || expr_is_true(rhs_node.root()) {
            mark_as_inconsistent(g)?;
            true_eq_false = true;
        } else {
            let has_heq = is_heq || lhs_root.heq_proofs() || rhs_root.heq_proofs();
            if !has_heq
                || has_same_type(meta(g), lhs_root.self_().clone(), rhs_root.self_().clone())?
            {
                value_inconsistency = true;
            }
        }
    }
    let swap = (lhs_root.interpreted() && !rhs_root.interpreted())
        || (lhs_root.ctor() && !rhs_root.ctor())
        || (lhs_root.size() > rhs_root.size() && !rhs_root.interpreted() && !rhs_root.ctor());
    if swap {
        add_eq_go(
            g, &rhs, &lhs, &rhs_node, &lhs_node, &rhs_root, &lhs_root, true, &proof, is_heq,
        )?;
    } else {
        add_eq_go(
            g, &lhs, &rhs, &lhs_node, &rhs_node, &lhs_root, &rhs_root, false, &proof, is_heq,
        )?;
    }
    if true_eq_false {
        close_goal_with_true_eq_false(g)?;
    }
    if !is_inconsistent(g)? && lhs_root.ctor() && rhs_root.ctor() {
        crate::grind::ctor::propagate_ctor(g, lhs_root.self_().clone(), rhs_root.self_().clone())?;
    }
    if !is_inconsistent(g)? && value_inconsistency {
        close_goal_with_values_eq(g, lhs_root.self_().clone(), rhs_root.self_().clone())?;
    }
    if is_tracing_enabled(g, CLS_DEBUG.get()) {
        let goal = crate::grind::handles::get_goal(g);
        let st = crate::grind::pp::entry_goal_pp_state(meta(g), &goal)?;
        trace_goal(g, CLS_DEBUG.get(), |_| {
            Ok(m!("after addEqStep, ", st.clone()))
        })?;
    }
    // `checkInvariants` checks only with `grind.debug` (its expensive part is off here).
    if crate::grind::handles::grind_ctx(g).debug() {
        crate::grind::inv::check_invariants(g, false)?;
    }
    Ok(())
}

/// `resetToProcess` (private).
fn reset_to_process(g: &mut GoalM<'_>) {
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        gsm.update(|gs| gs.with_to_process(LArray::new()))
    });
}

/// `popToProcess?` (private): the last queued element.
fn pop_to_process(g: &mut GoalM<'_>) -> Option<ToProcessElement> {
    let r = g.with_state(|goal| goal.to_goal_state().to_process().iter().last().cloned());
    if r.is_some() {
        crate::grind::goal_types::modify_goal_state(g, |gs| {
            use lean_types::lean::meta::tactic::grind::types::GoalState;
            gs.modify_field(
                crate::grind::goal_types::gs_field::TO_PROCESS,
                |s: &GoalState| s.to_process().as_obj(),
                |tp| {
                    let mut tp = LArray::<ToProcessElement>::from_obj(tp);
                    tp.make_mut().pop();
                    tp.into_obj()
                },
            )
        });
    }
    r
}

/// `processToDoImpl` (`lean_grind_process_to_do`): the queue drained until empty or
/// inconsistent.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.processToDoImpl", symbol = "lean_grind_process_to_do", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], boxed)]
pub fn process_to_do(g: &mut GoalM<'_>) -> Res<()> {
    loop {
        if is_inconsistent(g)? {
            reset_to_process(g);
            return Ok(());
        }
        crate::env::core_m_ops::check_system(core(g), LString::new("grind"))?;

        {
            let Some(next) = pop_to_process(g) else {
                return Ok(());
            };
            match next.view() {
                ToProcessElementView::Eq {
                    lhs,
                    rhs,
                    proof,
                    is_h_eq,
                } => {
                    let (l, r, p, h) = (lhs.clone(), rhs.clone(), proof.clone(), is_h_eq);
                    add_eq_step(g, l, r, p, h)?;
                }
                ToProcessElementView::Fact {
                    prop,
                    proof,
                    generation,
                } => {
                    let (p, q, gen_) = (prop.clone(), proof.clone(), generation.clone());
                    add_fact_step(g, p, q, gen_)?;
                }
                ToProcessElementView::PropagateUp { e } => {
                    let e = e.clone();
                    propagate_up(g, e)?;
                }
                ToProcessElementView::SolverEq {
                    solver_id,
                    lhs,
                    rhs,
                } => {
                    let (id, l, r) = (solver_id.clone(), lhs.clone(), rhs.clone());
                    solvers_new_eq(g, &id, l, r)?;
                }
                ToProcessElementView::SolverDiseq {
                    solver_id,
                    lhs,
                    rhs,
                } => {
                    let (id, l, r) = (solver_id.clone(), lhs.clone(), rhs.clone());
                    solvers_new_diseq(g, &id, l, r)?;
                }
                _ => {
                    return Ok(());
                }
            }
        };
    }
}

/// `addEqCore lhs rhs proof isHEq` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.addEqCore",
    boxed
)]
pub fn add_eq_core(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr, is_heq: bool) -> Res<()> {
    add_eq_step(g, lhs, rhs, proof, is_heq)?;
    process_to_do(g)
}

/// `storeFact fact` (private).
fn store_fact(g: &mut GoalM<'_>, fact: Expr) {
    crate::grind::goal_types::modify_goal_state(g, |gs| {
        use lean_types::lean::meta::tactic::grind::types::{GoalState, GoalStateApi};
        gs.modify_field(
            crate::grind::goal_types::gs_field::FACTS,
            <GoalState as GoalStateApi>::facts,
            |a| PersistentArray::<Expr>::from_obj(a).push(fact).into_obj(),
        )
    });
}

/// `addNewEq lhs rhs proof generation`.
#[lean_obj::lean_export("Lean.Meta.Grind.addNewEq", boxed)]
pub fn add_new_eq(
    g: &mut GoalM<'_>,
    lhs: Expr,
    rhs: Expr,
    proof: Expr,
    generation: Nat,
) -> Res<()> {
    let eq = mk_eq(meta(g), lhs.clone(), rhs.clone())?;
    store_fact(g, eq.clone());
    crate::grind::internalize::internalize_impl(
        g,
        lhs.clone(),
        generation.clone(),
        LOption::some(eq.clone()),
    )?;
    crate::grind::internalize::internalize_impl(g, rhs.clone(), generation, LOption::some(eq))?;
    add_eq_core(g, lhs, rhs, proof, false)
}

/// `addFactStep.goFact p isNeg`: a proposition equated with `True` or `False`.
fn go_fact(g: &mut GoalM<'_>, p: Expr, is_neg: bool, proof: &Expr, generation: &Nat) -> Res<()> {
    crate::grind::internalize::internalize_impl(g, p.clone(), generation.clone(), LOption::none())?;
    if is_neg {
        let f = crate::sym::sym_m::get_false_expr(sym(g))?;
        let h = crate::meta::app_builder::exports::mk_eq_false(meta(g), proof.clone())?;
        add_eq_core(g, p, f, h, false)
    } else {
        let t = crate::sym::sym_m::get_true_expr(sym(g))?;
        let h = crate::meta::app_builder::exports::mk_eq_true(meta(g), proof.clone())?;
        add_eq_core(g, p, t, h, false)
    }
}

/// `addFactStep fact proof generation` (private): a fact stored and asserted, an (H)equality as
/// a merge of its sides.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.addFactStep",
    boxed
)]
pub fn add_fact_step(g: &mut GoalM<'_>, fact: Expr, proof: Expr, generation: Nat) -> Res<()> {
    store_fact(g, fact.clone());
    let f2 = fact.clone();
    trace_goal(g, CLS_ASSERT.get(), |_| Ok(m!(f2.clone())))?;
    let (h, a) = spine(&fact);
    let (p, is_neg) = match app_of(&h, &a, NOT.get(), 1) {
        Some([p]) => (p.clone(), true),
        _ => (fact.clone(), false),
    };
    // `addFactStep.go p isNeg`
    let (h, a) = spine(&p);
    if let Some([alpha, lhs, rhs]) = app_of(&h, &a, EQ.get(), 3) {
        let is_prop = matches!(alpha.view(), ExprView::Sort { u } if *u == Level::zero());
        if is_prop {
            return go_fact(g, p.clone(), is_neg, &proof, &generation);
        }
        let (lhs, rhs) = (lhs.clone(), rhs.clone());
        return go_eq(g, p.clone(), lhs, rhs, is_neg, false, &proof, &generation);
    }
    if let Some([_, lhs, _, rhs]) = app_of(&h, &a, HEQ.get(), 4) {
        let (lhs, rhs) = (lhs.clone(), rhs.clone());
        return go_eq(g, p.clone(), lhs, rhs, is_neg, true, &proof, &generation);
    }
    go_fact(g, p, is_neg, &proof, &generation)
}

/// `addFactStep.goEq p lhs rhs isNeg isHEq`.
#[allow(clippy::too_many_arguments)]
fn go_eq(
    g: &mut GoalM<'_>,
    p: Expr,
    lhs: Expr,
    rhs: Expr,
    is_neg: bool,
    is_heq: bool,
    proof: &Expr,
    generation: &Nat,
) -> Res<()> {
    if is_neg {
        crate::grind::internalize::internalize_impl(
            g,
            p.clone(),
            generation.clone(),
            LOption::none(),
        )?;
        let f = crate::sym::sym_m::get_false_expr(sym(g))?;
        let h = crate::meta::app_builder::exports::mk_eq_false(meta(g), proof.clone())?;
        return add_eq_core(g, p, f, h, false);
    }
    crate::grind::internalize::internalize_impl(
        g,
        lhs.clone(),
        generation.clone(),
        LOption::some(p.clone()),
    )?;
    crate::grind::internalize::internalize_impl(
        g,
        rhs.clone(),
        generation.clone(),
        LOption::some(p.clone()),
    )?;
    solvers_internalize(g, p, LOption::none())?;
    add_eq_core(g, lhs, rhs, proof.clone(), is_heq)
}

/// `add fact proof generation`: a fact asserted after the queue is drained.
#[lean_obj::lean_export("Lean.Meta.Grind.add", boxed)]
pub fn add(g: &mut GoalM<'_>, fact: Expr, proof: Expr, generation: Nat) -> Res<()> {
    if expr_is_true(&fact) {
        return Ok(());
    }
    if is_inconsistent(g)? {
        return Ok(());
    }
    process_to_do(g)?;
    if is_inconsistent(g)? {
        return Ok(());
    }
    add_fact_step(g, fact, proof, generation)
}

/// `addEq lhs rhs proof` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.addEq", boxed)]
pub fn add_eq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    add_eq_core(g, lhs, rhs, proof, false)
}

/// `addHEq lhs rhs proof` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.addHEq", boxed)]
pub fn add_heq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    add_eq_core(g, lhs, rhs, proof, true)
}

/// `addHypothesis fvarId generation`.
#[lean_obj::lean_export("Lean.Meta.Grind.addHypothesis", boxed)]
pub fn add_hypothesis(
    g: &mut GoalM<'_>,
    fvar_id: lean_types::lean::expr::FVarId,
    generation: Nat,
) -> Res<()> {
    let ty = crate::meta::meta_basic::exports::fvar_id_get_type(meta(g), fvar_id.clone())?;
    add(g, ty, Expr::fvar(fvar_id), generation)
}

/// `isCongruentCheck e₁ e₂` (Internalize.lean, private): congruent applications whose functions
/// have the same type.
fn is_congruent_check(g: &mut GoalM<'_>, e1: &Expr, e2: &Expr) -> Res<bool> {
    if crate::grind::goal_types::use_fun_cc(g, e1)? {
        let (mut x, mut y) = (e1.clone(), e2.clone());
        loop {
            let ExprView::App { r#fn: f, .. } = x.view() else {
                return Ok(false);
            };
            let ExprView::App { r#fn: h, .. } = y.view() else {
                return Ok(false);
            };
            let (f, h) = (f.clone(), h.clone());
            if f.ptr_eq(&h) {
                return Ok(true);
            }
            if same_type_for_congr(g, &f, &h)? {
                return Ok(true);
            }
            x = f;
            y = h;
        }
    }
    let app_fn = |e: &Expr| {
        let mut f = e.clone();
        while let ExprView::App { r#fn, .. } = f.view() {
            let n = r#fn.clone();
            f = n;
        }
        f
    };
    let (f, h) = (app_fn(e1), app_fn(e2));
    if f.ptr_eq(&h) {
        return Ok(true);
    }
    same_type_for_congr(g, &f, &h)
}

/// The type comparison of `isCongruentCheck`: `hasSameType` (default transparency) until v4.36,
/// `hasSameTypeI` from v4.37 (the congruence is missed when the types are definitionally equal only
/// with `default` transparency).
fn same_type_for_congr(g: &mut GoalM<'_>, f: &Expr, h: &Expr) -> Res<bool> {
    has_same_type(meta(g), f.clone(), h.clone())
}

fn eq_args(e: &Expr) -> Option<(Expr, Expr)> {
    let (h, a) = spine(e);
    app_of(&h, &a, EQ.get(), 3).map(|a| (a[1].clone(), a[2].clone()))
}

/// `addCongrTable e` (Internalize.lean): `e` entered in the congruence table, or the equality
/// with the congruent term found there queued (the representative chosen so that a false
/// equality stays apart).
#[lean_obj::lean_export("Lean.Meta.Grind.addCongrTable", boxed)]
pub fn add_congr_table_port(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some(e2) = congr_table_find(g, &e) else {
        congr_table_insert(g, &e);
        return Ok(());
    };
    if matches!(e.view(), ExprView::App { .. }) && !is_congruent_check(g, &e, &e2)? {
        crate::grind::handles::report_issue(
            g,
            m!(
                "found congruence between",
                crate::core::rt::message::indent_expr(&e),
                "\nand",
                crate::core::rt::message::indent_expr(&e2),
                "\nbut functions have different types"
            ),
        )?;
        return Ok(());
    }
    let (a, b) = (e.clone(), e2.clone());
    trace_goal(g, CLS_DEBUG_CONGR.get(), |_| {
        Ok(m!(a.clone(), " = ", b.clone()))
    })?;
    // `addCongrTable.isEqCongrSymm`
    let symm = match (eq_args(&e), eq_args(&e2)) {
        (Some((a1, b1)), Some((a2, b2))) => {
            let goal = crate::grind::handles::get_goal(g);
            crate::grind::goal_types::goal_has_same_root(&goal, &a1, &b2)
                && crate::grind::goal_types::goal_has_same_root(&goal, &b1, &a2)
        }
        _ => false,
    };
    let proof = if symm {
        crate::grind::types_misc::eq_congr_symm_placeholder_proof()
    } else {
        crate::grind::types_misc::congr_placeholder_proof()
    };
    crate::grind::goal_types::push_eq_heq(g, e.clone(), e2.clone(), proof)?;
    // `addCongrTable.swapCgrRepr`
    let swap = eq_args(&e).is_some()
        && crate::grind::goal_types::is_eq_false(g, &e)?
        && !crate::grind::goal_types::is_eq_false(g, &e2)?;
    let e_addr = e.as_obj().addr();
    let e2_addr = e2.as_obj().addr();
    if crate::grind::egraph_store::with_egraph_mut(g, |eg| {
        if let (Some(id1), Some(id2)) = (eg.core.find(e_addr), eg.core.find(e2_addr)) {
            if swap {
                eg.core.congr_insert(id1);
                eg.core.node_mut(id2).congr = id1;
                eg.core.node_mut(id1).congr = id1;
            } else {
                eg.core.node_mut(id1).congr = id2;
            }
        }
    })
    .is_some()
    {
        return Ok(());
    }
    if swap {
        congr_table_insert(g, &e);
        let n2 = get_enode(g, &e2)?;
        set_enode(g, e2, n2.with_congr(e.clone()))?;
        let n = get_enode(g, &e)?;
        set_enode(g, e.clone(), n.with_congr(e.clone()))?;
    } else {
        let n = get_enode(g, &e)?;
        set_enode(g, e, n.with_congr(e2))?;
    }
    Ok(())
}

/// `isMorallyIff e` (Internalize.lean): an equality of propositions.
#[allow(unreachable_code)]
pub fn is_morally_iff(e: &Expr) -> bool {
    // spec 036 FR4: v4.37 changed this function (port-drift); its compiled original runs there.

    let (h, a) = spine(e);
    match app_of(&h, &a, EQ.get(), 3) {
        Some([alpha, _, _]) => matches!(alpha.view(), ExprView::Sort { u } if *u == Level::zero()),
        _ => false,
    }
}

/// `invertTrans`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.invertTrans", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_invert_trans(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    invert_trans(g, &e)
}

/// `isMorallyIff`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.isMorallyIff", boxed)]
pub fn entry_is_morally_iff(e: Expr) -> bool {
    is_morally_iff(&e)
}

// ---------------------------------------------------------------------------------------------
// `propagateBeta` and `propagateUnitConstFuns` (`Core.lean`).
// ---------------------------------------------------------------------------------------------

name! {
    CLS_DEBUG_BETA = "grind.debug.beta",
    C_INHABITED = "Inhabited",
    C_SUBSINGLETON = "Subsingleton",
    C_DEFAULT = "Inhabited.default",
}

fn exprs_msg(es: &[Expr]) -> lean_types::lean::message::MessageData {
    crate::core::rt::message::of_list(List::from_vec(es.iter().map(|e| m!(e.clone())).collect()))
}

/// `propagateBeta lams fns`: for each application of the functions `fns` (through their partial
/// applications, each internalized), the beta-reduction equalities when it meets the lambdas'
/// class.
pub fn propagate_beta(g: &mut GoalM<'_>, lams: &LArray<Expr>, fns: &LArray<Expr>) -> Res<()> {
    let lams_v: Vec<Expr> = lams.iter().cloned().collect();
    let Some(last) = lams_v.last() else {
        return Ok(());
    };
    let lam_root = get_root_e(g, last)?;
    let fns_v: Vec<Expr> = fns.iter().cloned().collect();
    {
        let (f, l) = (fns_v.clone(), lams_v.clone());
        trace_goal(g, CLS_DEBUG_BETA.get(), |_| {
            Ok(m!("fns: ", exprs_msg(&f), ", lams: ", exprs_msg(&l)))
        })?;
    }
    for f in fns_v.iter() {
        if is_tracing_enabled(g, CLS_DEBUG_BETA.get()) {
            let ps: Vec<Expr> = crate::grind::goal_types::get_parents(g, f)?
                .parents()
                .iter()
                .cloned()
                .collect();
            let f2 = f.clone();
            trace_goal(g, CLS_DEBUG_BETA.get(), |_| {
                Ok(m!("fn: ", f2, ", parents: ", exprs_msg(&ps)))
            })?;
        }
        let parents: Vec<Expr> = crate::grind::goal_types::get_parents(g, f)?
            .parents()
            .iter()
            .cloned()
            .collect();
        for parent in parents {
            let mut args: Vec<Expr> = Vec::new();
            let mut curr = parent.clone();
            {
                let p = parent.clone();
                trace_goal(g, CLS_DEBUG_BETA.get(), |_| Ok(m!("parent: ", p)))?;
            }
            loop {
                {
                    let c = curr.clone();
                    trace_goal(g, CLS_DEBUG_BETA.get(), |_| Ok(m!("curr: ", c)))?;
                }
                if crate::grind::goal_types::is_eqv(g, &curr, &lam_root)? {
                    let rev: LArray<Expr> = args.iter().rev().cloned().collect();
                    crate::grind::beta::propagate_beta_eqs(g, lams, curr.clone(), &rev)?;
                }
                let ExprView::App { r#fn, arg } = curr.view() else {
                    break;
                };
                let (f1, a1) = (r#fn.clone(), arg.clone());
                let generation = crate::grind::goal_types::get_generation(g, &parent)?;
                crate::grind::internalize::internalize_impl(
                    g,
                    curr.clone(),
                    generation,
                    LOption::none(),
                )?;
                args.push(a1);
                curr = f1;
            }
        }
    }
    Ok(())
}

fn get_root_e(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    crate::grind::goal_types::get_root(g, e)
}

/// `propagateUnitConstFuns lams₁ lams₂` (private): for a lambda of `lams₁` over an inhabited
/// domain whose body is constant or whose domain is a subsingleton, the instances at `default` of
/// it and of the lambda of `lams₂` with the same domain are equal.
pub fn propagate_unit_const_funs(
    g: &mut GoalM<'_>,
    lams1: &LArray<Expr>,
    lams2: &LArray<Expr>,
) -> Res<()> {
    let l1: Vec<Expr> = lams1.iter().cloned().collect();
    let l2: Vec<Expr> = lams2.iter().cloned().collect();
    if l1.is_empty() || l2.is_empty() {
        return Ok(());
    }
    for lam1 in l1.iter() {
        let ExprView::Lam {
            binder_type: d1,
            body: b1,
            ..
        } = lam1.view()
        else {
            continue;
        };
        let (d1, b1) = (d1.clone(), b1.clone());
        let u = crate::grind::meta_calls::get_level(meta(g), d1.clone())?;
        let us = List::from_vec(vec![u]);
        let inh = Expr::app(
            Expr::r#const(C_INHABITED.get().clone(), us.clone()),
            d1.clone(),
        );
        let Some(inh_inst) =
            crate::meta::synth_instance::exports::synth_instance_q(meta(g), inh, LOption::none())?
                .get()
                .cloned()
        else {
            continue;
        };
        let is_target = if b1.loose_bvar_range() == 0 {
            true
        } else {
            let sub = Expr::app(
                Expr::r#const(C_SUBSINGLETON.get().clone(), us.clone()),
                d1.clone(),
            );
            crate::meta::synth_instance::exports::synth_instance_q(meta(g), sub, LOption::none())?
                .get()
                .is_some()
        };
        if !is_target {
            continue;
        }
        // `getFunWithGivenDomain? lams₂ d₁`: the first lambda of `lams₂` whose domain is `d₁`
        // (pointer equality).
        let Some(lam2) = l2.iter().find(
            |l| matches!(l.view(), ExprView::Lam { binder_type, .. } if binder_type.ptr_eq(&d1)),
        ) else {
            continue;
        };
        let ExprView::Lam {
            binder_type: d1b,
            body: b2,
            ..
        } = lam2.view()
        else {
            continue;
        };
        let (d1b, b2) = (d1b.clone(), b2.clone());
        let dv = Expr::app(
            Expr::app(Expr::r#const(C_DEFAULT.get().clone(), us.clone()), d1b),
            inh_inst,
        );
        let val = crate::grind::simp::preprocess_light(g, dv)?;
        let lhs = slean_leanobj::instantiate::instantiate1(&b1, &val);
        let rhs = slean_leanobj::instantiate::instantiate1(&b2, &val);
        // v4.37: the proof relates the two lambdas used (v4.36 used each list's first).
        let h = crate::grind::proof::mk_eq_proof(g, l1[0].clone(), l2[0].clone())?;
        let cf = crate::meta::app_builder::exports::mk_congr_fun(meta(g), h, val)?;
        let eq = mk_eq(meta(g), lhs, rhs)?;
        let p = crate::grind::meta_calls::mk_expected_prop_hint(cf, eq);
        crate::grind::simp::push_new_fact(g, p, Nat::small(0))?;
    }
    Ok(())
}

/// `propagateBeta`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.propagateBeta", boxed)]
pub fn entry_propagate_beta(g: &mut GoalM<'_>, lams: LArray<Expr>, fns: LArray<Expr>) -> Res<()> {
    let fns = &fns;
    let lams = &lams;
    propagate_beta(g, lams, fns)
}

/// `propagateUnitConstFuns`' C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.propagateUnitConstFuns",
    boxed
)]
pub fn entry_propagate_unit_const_funs(
    g: &mut GoalM<'_>,
    lams1: &LArray<Expr>,
    lams2: &LArray<Expr>,
) -> Res<()> {
    // v4.37's change is gated in `propagate_unit_const_funs` (`if_else_ge_4_37!`).
    propagate_unit_const_funs(g, lams1, lams2)
}

/// `isCongruentCheck`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.isCongruentCheck", boxed, red_arg(x0, x1, x2 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_is_congruent_check(g: &mut GoalM<'_>, e1: Expr, e2: Expr) -> Res<bool> {
    // v4.37's `hasSameTypeI` is gated in `same_type_for_congr` (`if_else_ge_4_37!`).
    is_congruent_check(g, &e1, &e2)
}

/// `getFunWithGivenDomain? lams d` (private, `Core.lean`): the first lambda whose domain is `d`
/// (pointer equality).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.getFunWithGivenDomain?",
    boxed
)]
pub fn get_fun_with_given_domain_q(lams: &lean_obj::LArray<Expr>, d: &Expr) -> LOption<Expr> {
    for e in lams.iter() {
        if let ExprView::Lam { binder_type, .. } = e.view() {
            if binder_type.ptr_eq(d) {
                return LOption::some(e.clone());
            }
        }
    }
    LOption::none()
}
