//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Core.lean`, in part: the congruence
//! closure's merge step (`addEqStep`: proof-forest inversion, root updates, congruence-table
//! maintenance, parent propagation), the processing loop (`processToDoImpl`, Lean's
//! `lean_grind_process_to_do`), the assertion of facts and equalities, `propagateBeta` and
//! `propagateUnitConstFuns`.
//!
//! Safe code over lean-types handles and lean-containers; entries from export!.

use crate::congr::{congr_hash, is_congruent};
use crate::goal_types::{
    copy_parents_to, get_enode, get_parents, get_root, has_same_type, is_congr_root,
    is_inconsistent, mark_as_inconsistent, reset_parents_of, set_enode,
};
use crate::handles::{Res, core, is_tracing_enabled, meta, sym, trace_goal};
use crate::meta_calls::mk_eq;
use crate::types_misc::close_goal;
use crate::types_misc::{propagate_down, propagate_up};
use crate::types_solvers::{
    pending_solver_propagations_propagate as propagate_pending, solvers_internalize,
    solvers_new_diseq, solvers_new_eq,
};
use lean_containers::key::KeyOps;
use lean_containers::{PersistentArrayExt, PersistentHashMapExt};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::types::{DelayedTheoremInstance, ENode, ParentSet};
slean_version::if_ge_4_36! {
    use lean_types::lean::meta::tactic::grind::types::{ToProcessElement, ToProcessElementView};
}
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_core::m;
use slean_sym::expr_match::safe::{app_of, spine};
use slean_sym::name;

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
    use crate::goal_types::{gs_field, modify_goal_state};
    use lean_types::lean::meta::tactic::grind::types::{GoalState, GoalStateApi};
    modify_goal_state(g, |gs| {
        let enodes = gs.get().enode_map().clone();
        let ops = CongrOps { enodes: &enodes };
        let h = congr_hash(&enodes, e);
        gs.modify_field(
            gs_field::CONGR_TABLE,
            <GoalState as GoalStateApi>::congr_table,
            |t| lean_containers::phash_map::raw::erase_aux(&ops, t, h, e.obj()),
        );
    });
}

/// `s.congrTable.insert { e }` (an equal key's entry replaced by `e`).
fn congr_table_insert(g: &mut GoalM<'_>, e: &Expr) {
    use crate::goal_types::{gs_field, modify_goal_state};
    use lean_types::lean::meta::tactic::grind::types::{GoalState, GoalStateApi};
    modify_goal_state(g, |gs| {
        let enodes = gs.get().enode_map().clone();
        let ops = CongrOps { enodes: &enodes };
        let h = congr_hash(&enodes, e);
        gs.modify_field(
            gs_field::CONGR_TABLE,
            <GoalState as GoalStateApi>::congr_table,
            |t| {
                lean_containers::phash_map::raw::insert_aux(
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
    g.with_state(|goal| {
        let gs = goal.to_goal_state();
        let enodes = gs.enode_map();
        let ops = CongrOps { enodes };
        let h = congr_hash(enodes, e);
        lean_containers::phash_map::raw::find_entry_aux(&ops, gs.congr_table(), h, e.obj())
            .map(|(k, _)| Expr::cast_ref(k).clone())
    })
}

/// `invertTrans e` (private): the proof-forest path from `e` to its root reversed, so that `e`
/// becomes the root of its tree.
pub fn invert_trans(g: &mut GoalM<'_>, e: &Expr) -> Res<()> {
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
pub fn is_congr_relevant(parent: &Expr) -> bool {
    slean_version::if_4_35! { if true { return held_4_35_is_congr_relevant(parent); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    match parent.view() {
        ExprView::App { .. } => !crate::util::is_match_cond(parent),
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
    let goal = crate::handles::get_goal(g);
    use slean_meta::basic::MetaOps;
    Ok(meta(g).get_expr_mvar_assignment(goal.mvar_id()).is_some())
}

fn eq_mp(p: Expr, q: Expr, h: Expr, hp: Expr) -> Expr {
    [p, q, h, hp].into_iter().fold(
        Expr::r#const(EQ_MP.get().clone(), List::from_vec(vec![Level::zero()])),
        Expr::app,
    )
}

/// `closeGoalWithTrueEqFalse` (private).
pub fn close_goal_with_true_eq_false(g: &mut GoalM<'_>) -> Res<()> {
    if is_assigned(g)? {
        return Ok(());
    }
    let t = slean_sym::sym_m::get_true_expr(sym(g))?;
    let true_eq_false = crate::goal_types::mk_eq_false_proof(g, t)?;
    let t = slean_sym::sym_m::get_true_expr(sym(g))?;
    let f = slean_sym::sym_m::get_false_expr(sym(g))?;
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
pub fn close_goal_with_values_eq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr) -> Res<()> {
    let p = mk_eq(meta(g), lhs.clone(), rhs.clone())?;
    let hp = crate::proof::mk_eq_proof(g, lhs, rhs)?;
    let d = slean_meta::app_builder::exports::mk_decide(meta(g), p.clone())?;
    let d_inst = match d.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => d.clone(),
    };
    let rfl_false = slean_data::lean_globals::lean::expr::EAGER_REFL_BOOL_FALSE
        .get()
        .clone();
    let p_eq_false = [p.clone(), d_inst, rfl_false].into_iter().fold(
        Expr::r#const(EQ_FALSE_OF_DECIDE.get().clone(), List::nil()),
        Expr::app,
    );
    let f = slean_sym::sym_m::get_false_expr(sym(g))?;
    let false_proof = eq_mp(p, f, p_eq_false, hp);
    close_goal(g, false_proof)?;
    Ok(())
}

/// `updateMT root` (private): the global modification time propagated up the parents.
pub fn update_mt(g: &mut GoalM<'_>, root: &Expr) -> Res<()> {
    let gmt = g.with_state(|goal| goal.to_goal_state().ematch().gmt().clone());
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
    let is_false_root = slean_sym::sym_m::is_false_expr(sym(g), root_new)?;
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
                if !slean_sym::sym_m::is_false_expr(sym(g), &e)? {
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
        crate::goal_types::modify_goal_state(g, |gs| {
            use lean_types::lean::meta::tactic::grind::types::{
                EMatchState, EMatchStateApi as _, GoalState, GoalStateApi,
            };
            gs.modify_field(
                crate::goal_types::gs_field::EMATCH,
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
            crate::types_ematch::delayed_theorem_instance_check(g, d.clone())?;
        }
    }
    Ok(())
}

fn pp_ref(g: &mut GoalM<'_>, e: &Expr) -> Res<lean_types::lean::message::MessageData> {
    crate::pp::pp_enode_ref(g, e.clone())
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
    let lams1 = crate::beta::get_eqc_lambdas(g, lhs_root)?;
    let lams2 = crate::beta::get_eqc_lambdas(g, rhs_root)?;
    let fns1 = if lams1.is_empty() {
        LArray::new()
    } else {
        crate::beta::get_fn_roots(g, rhs_root.self_().clone())?
    };
    let fns2 = if lams2.is_empty() {
        LArray::new()
    } else {
        crate::beta::get_fn_roots(g, lhs_root.self_().clone())?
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
    let to_propagate_down: Vec<Expr> = crate::split_info::get_eqc(g, lhs, false)?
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
    let rhs_root_now = slean_version::if_else_ge_4_37!({
        get_enode(g, rhs_root.self_())?
    } else {
        rhs_root.clone()
    });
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
    let to_propagate_solvers = slean_version::if_else_ge_4_37!({
        crate::solvers_v437::merge_terms(g, rhs_root, lhs_root, heq_proofs)?
    } else {
        crate::types_solvers::solvers_merge_terms(g, rhs_root, lhs_root)?
    });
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

/// `addEqStep lhs rhs proof isHEq` (private): the classes of `lhs` and `rhs` merged (the smaller
/// into the larger, interpreted values and constructors kept as roots), with the conflicts it
/// reveals (`True = False`, distinct values, constructors).
pub fn add_eq_step(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr, is_heq: bool) -> Res<()> {
    slean_version::if_4_35! { if true { return held_4_35_add_eq_step(g, lhs, rhs, proof, is_heq).map(drop); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    // v4.37's re-read `rhsRoot` and `mergeTerms … heqProofs` are gated in `add_eq_go`
    // (`if_else_ge_4_37!`).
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
            slean_meta::app_builder::exports::mk_heq(meta(g), lhs.clone(), rhs.clone())?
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
        crate::ctor::propagate_ctor(g, lhs_root.self_().clone(), rhs_root.self_().clone())?;
    }
    if !is_inconsistent(g)? && value_inconsistency {
        close_goal_with_values_eq(g, lhs_root.self_().clone(), rhs_root.self_().clone())?;
    }
    if is_tracing_enabled(g, CLS_DEBUG.get()) {
        let goal = crate::handles::get_goal(g);
        let st = crate::pp::entry_goal_pp_state(meta(g), &goal)?;
        trace_goal(g, CLS_DEBUG.get(), |_| {
            Ok(m!("after addEqStep, ", st.clone()))
        })?;
    }
    // `checkInvariants` checks only with `grind.debug` (its expensive part is off here).
    if crate::handles::grind_ctx(g).debug() {
        crate::inv::check_invariants(g, false)?;
    }
    Ok(())
}

/// `resetToProcess` (private).
fn reset_to_process(g: &mut GoalM<'_>) {
    crate::goal_types::modify_goal_state(g, |gsm| {
        gsm.update(|gs| {
            slean_version::if_else_ge_4_36!({ gs.with_to_process(LArray::new()) } else { gs.with_new_facts(LArray::new()) })
        })
    });
}

slean_version::if_ge_4_36! {
/// `popToProcess?` (private): the last queued element.
fn pop_to_process(g: &mut GoalM<'_>) -> Option<ToProcessElement> {
    let r = g.with_state(|goal| goal.to_goal_state().to_process().iter().last().cloned());
    if r.is_some() {
        crate::goal_types::modify_goal_state(g, |gs| {
            use lean_types::lean::meta::tactic::grind::types::GoalState;
            gs.modify_field(
                crate::goal_types::gs_field::TO_PROCESS,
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
}

slean_version::if_lt_4_36! {
fn pop_new_fact(g: &mut GoalM<'_>) -> Option<lean_types::lean::meta::tactic::grind::types::NewFact> {
    use lean_types::lean::meta::tactic::grind::types::{GoalState, NewFact};
    let r = g.with_state(|goal| goal.to_goal_state().new_facts().iter().last().cloned());
    if r.is_some() {
        crate::goal_types::modify_goal_state(g, |gs| {
            gs.modify_field(
                crate::goal_types::gs_field::TO_PROCESS,
                |s: &GoalState| s.new_facts().as_obj(),
                |tp| {
                    let mut tp = LArray::<NewFact>::from_obj(tp);
                    tp.make_mut().pop();
                    tp.into_obj()
                },
            )
        });
    }
    r
}
}

slean_version::if_ge_4_37! {
    /// v4.37's `ToProcessElement.internalizeRhsAddEq lhs rhs proof gen` (`processToDoImpl`):
    /// `internalize rhs gen`, then `addEqStep lhs rhs proof false`. `false` for another element.
    fn process_internalize_rhs_add_eq(g: &mut GoalM<'_>, el: &ToProcessElement) -> Res<bool> {
        let ToProcessElementView::InternalizeRhsAddEq {
            lhs,
            rhs,
            proof,
            generation,
        } = el.view()
        else {
            return Ok(false);
        };
        let (l, r, p, gen_) = (lhs.clone(), rhs.clone(), proof.clone(), generation.clone());
        crate::internalize::internalize_impl(g, r.clone(), gen_, LOption::none())?;
        add_eq_step(g, l, r, p, false)?;
        Ok(true)
    }
}

/// `processToDoImpl` (`lean_grind_process_to_do`): the queue drained until empty or
/// inconsistent.
pub fn process_to_do(g: &mut GoalM<'_>) -> Res<()> {
    loop {
        if is_inconsistent(g)? {
            reset_to_process(g);
            return Ok(());
        }
        slean_env::core_m_ops::check_system(core(g), LString::new("grind"))?;
        slean_version::if_else_ge_4_36!({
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
                        slean_version::if_else_ge_4_37!({
                            if !process_internalize_rhs_add_eq(g, &next)? {
                                return Ok(());
                            }
                        } else {
                            return Ok(());
                        });
                    }
                }
            }
        } else {
            {
                use lean_types::lean::meta::tactic::grind::types::NewFactView;
                let Some(next) = pop_new_fact(g) else {
                    return Ok(());
                };
                match next.view() {
                    NewFactView::Eq {
                        lhs,
                        rhs,
                        proof,
                        is_h_eq,
                    } => {
                        let (l, r, p, h) = (lhs.clone(), rhs.clone(), proof.clone(), is_h_eq);
                        add_eq_step(g, l, r, p, h)?;
                    }
                    NewFactView::Fact {
                        prop,
                        proof,
                        generation,
                    } => {
                        let (p, q, gen_) = (prop.clone(), proof.clone(), generation.clone());
                        add_fact_step(g, p, q, gen_)?;
                    }
                    _ => return Ok(()),
                }
            }
        });
    }
}

/// `addEqCore lhs rhs proof isHEq` (private).
pub fn add_eq_core(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr, is_heq: bool) -> Res<()> {
    slean_version::if_4_35! { if true { return held_4_35_add_eq_core(g, lhs, rhs, proof, is_heq).map(drop); } } // port-drift --route: held on v4.35 (ports-compat.txt)
    add_eq_step(g, lhs, rhs, proof, is_heq)?;
    process_to_do(g)
}

/// `storeFact fact` (private).
fn store_fact(g: &mut GoalM<'_>, fact: Expr) {
    crate::goal_types::modify_goal_state(g, |gs| {
        use lean_types::lean::meta::tactic::grind::types::{GoalState, GoalStateApi};
        gs.modify_field(
            crate::goal_types::gs_field::FACTS,
            <GoalState as GoalStateApi>::facts,
            |a| PersistentArray::<Expr>::from_obj(a).push(fact).into_obj(),
        )
    });
}

/// `addNewEq lhs rhs proof generation`.
pub fn add_new_eq(
    g: &mut GoalM<'_>,
    lhs: Expr,
    rhs: Expr,
    proof: Expr,
    generation: Nat,
) -> Res<()> {
    let eq = mk_eq(meta(g), lhs.clone(), rhs.clone())?;
    store_fact(g, eq.clone());
    crate::internalize::internalize_impl(
        g,
        lhs.clone(),
        generation.clone(),
        LOption::some(eq.clone()),
    )?;
    crate::internalize::internalize_impl(g, rhs.clone(), generation, LOption::some(eq))?;
    add_eq_core(g, lhs, rhs, proof, false)
}

/// `addFactStep.goFact p isNeg`: a proposition equated with `True` or `False`.
fn go_fact(g: &mut GoalM<'_>, p: Expr, is_neg: bool, proof: &Expr, generation: &Nat) -> Res<()> {
    crate::internalize::internalize_impl(g, p.clone(), generation.clone(), LOption::none())?;
    if is_neg {
        let f = slean_sym::sym_m::get_false_expr(sym(g))?;
        let h = slean_meta::app_builder::exports::mk_eq_false(meta(g), proof.clone())?;
        add_eq_core(g, p, f, h, false)
    } else {
        let t = slean_sym::sym_m::get_true_expr(sym(g))?;
        let h = slean_meta::app_builder::exports::mk_eq_true(meta(g), proof.clone())?;
        add_eq_core(g, p, t, h, false)
    }
}

/// `addFactStep fact proof generation` (private): a fact stored and asserted, an (H)equality as
/// a merge of its sides.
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
        crate::internalize::internalize_impl(g, p.clone(), generation.clone(), LOption::none())?;
        let f = slean_sym::sym_m::get_false_expr(sym(g))?;
        let h = slean_meta::app_builder::exports::mk_eq_false(meta(g), proof.clone())?;
        return add_eq_core(g, p, f, h, false);
    }
    crate::internalize::internalize_impl(
        g,
        lhs.clone(),
        generation.clone(),
        LOption::some(p.clone()),
    )?;
    crate::internalize::internalize_impl(
        g,
        rhs.clone(),
        generation.clone(),
        LOption::some(p.clone()),
    )?;
    solvers_internalize(g, p, LOption::none())?;
    add_eq_core(g, lhs, rhs, proof.clone(), is_heq)
}

/// `add fact proof generation`: a fact asserted after the queue is drained.
pub fn add(g: &mut GoalM<'_>, fact: Expr, proof: Expr, generation: Nat) -> Res<()> {
    slean_version::if_4_35! { if true { return held_4_35_add(g, fact, proof, generation).map(drop); } } // port-drift --route: held on v4.35 (ports-compat.txt)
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
pub fn add_eq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    add_eq_core(g, lhs, rhs, proof, false)
}

/// `addHEq lhs rhs proof` (private).
pub fn add_heq(g: &mut GoalM<'_>, lhs: Expr, rhs: Expr, proof: Expr) -> Res<()> {
    add_eq_core(g, lhs, rhs, proof, true)
}

/// `addHypothesis fvarId generation`.
pub fn add_hypothesis(
    g: &mut GoalM<'_>,
    fvar_id: lean_types::lean::expr::FVarId,
    generation: Nat,
) -> Res<()> {
    let ty = slean_meta::meta_basic::exports::fvar_id_get_type(meta(g), fvar_id.clone())?;
    add(g, ty, Expr::fvar(fvar_id), generation)
}

/// `isCongruentCheck e₁ e₂` (Internalize.lean, private): congruent applications whose functions
/// have the same type.
fn is_congruent_check(g: &mut GoalM<'_>, e1: &Expr, e2: &Expr) -> Res<bool> {
    if crate::goal_types::use_fun_cc(g, e1)? {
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
    slean_version::if_else_ge_4_37!({
        crate::solvers_v437::has_same_type_i(g, f, h)
    } else {
        has_same_type(meta(g), f.clone(), h.clone())
    })
}

fn eq_args(e: &Expr) -> Option<(Expr, Expr)> {
    let (h, a) = spine(e);
    app_of(&h, &a, EQ.get(), 3).map(|a| (a[1].clone(), a[2].clone()))
}

/// `addCongrTable e` (Internalize.lean): `e` entered in the congruence table, or the equality
/// with the congruent term found there queued (the representative chosen so that a false
/// equality stays apart).
pub fn add_congr_table_port(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let Some(e2) = congr_table_find(g, &e) else {
        congr_table_insert(g, &e);
        return Ok(());
    };
    if matches!(e.view(), ExprView::App { .. }) && !is_congruent_check(g, &e, &e2)? {
        crate::handles::report_issue(
            g,
            m!(
                "found congruence between",
                slean_core::rt::message::indent_expr(&e),
                "\nand",
                slean_core::rt::message::indent_expr(&e2),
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
            let goal = crate::handles::get_goal(g);
            crate::goal_types::goal_has_same_root(&goal, &a1, &b2)
                && crate::goal_types::goal_has_same_root(&goal, &b1, &a2)
        }
        _ => false,
    };
    let proof = if symm {
        crate::types_misc::eq_congr_symm_placeholder_proof()
    } else {
        crate::types_misc::congr_placeholder_proof()
    };
    crate::goal_types::push_eq_heq(g, e.clone(), e2.clone(), proof)?;
    // `addCongrTable.swapCgrRepr`
    let swap = eq_args(&e).is_some()
        && crate::goal_types::is_eq_false(g, &e)?
        && !crate::goal_types::is_eq_false(g, &e2)?;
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
    slean_version::if_ge_4_37! {
        return crate::v437::is_morally_iff(e);
    }
    let (h, a) = spine(e);
    match app_of(&h, &a, EQ.get(), 3) {
        Some([alpha, _, _]) => matches!(alpha.view(), ExprView::Sort { u } if *u == Level::zero()),
        _ => false,
    }
}

/// `invertTrans`'s C entry signature.
pub fn entry_invert_trans(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    invert_trans(g, &e)
}

/// `isMorallyIff`'s C entry signature.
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
    slean_core::rt::message::of_list(List::from_vec(es.iter().map(|e| m!(e.clone())).collect()))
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
            let ps: Vec<Expr> = crate::goal_types::get_parents(g, f)?
                .parents()
                .iter()
                .cloned()
                .collect();
            let f2 = f.clone();
            trace_goal(g, CLS_DEBUG_BETA.get(), |_| {
                Ok(m!("fn: ", f2, ", parents: ", exprs_msg(&ps)))
            })?;
        }
        let parents: Vec<Expr> = crate::goal_types::get_parents(g, f)?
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
                if crate::goal_types::is_eqv(g, &curr, &lam_root)? {
                    let rev: LArray<Expr> = args.iter().rev().cloned().collect();
                    crate::beta::propagate_beta_eqs(g, lams, curr.clone(), &rev)?;
                }
                let ExprView::App { r#fn, arg } = curr.view() else {
                    break;
                };
                let (f1, a1) = (r#fn.clone(), arg.clone());
                let generation = crate::goal_types::get_generation(g, &parent)?;
                crate::internalize::internalize_impl(g, curr.clone(), generation, LOption::none())?;
                args.push(a1);
                curr = f1;
            }
        }
    }
    Ok(())
}

fn get_root_e(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    crate::goal_types::get_root(g, e)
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
        let u = crate::meta_calls::get_level(meta(g), d1.clone())?;
        let us = List::from_vec(vec![u]);
        let inh = Expr::app(
            Expr::r#const(C_INHABITED.get().clone(), us.clone()),
            d1.clone(),
        );
        let Some(inh_inst) =
            slean_meta::synth_instance::exports::synth_instance_q(meta(g), inh, LOption::none())?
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
            slean_meta::synth_instance::exports::synth_instance_q(meta(g), sub, LOption::none())?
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
        let val = crate::simp::preprocess_light(g, dv)?;
        let lhs = slean_leanobj::instantiate::instantiate1(&b1, &val);
        let rhs = slean_leanobj::instantiate::instantiate1(&b2, &val);
        // v4.37: the proof relates the two lambdas used (v4.36 used each list's first).
        let h = slean_version::if_else_ge_4_37!({
            crate::proof::mk_eq_proof(g, lam1.clone(), lam2.clone())?
        } else {
            crate::proof::mk_eq_proof(g, l1[0].clone(), l2[0].clone())?
        });
        let cf = slean_meta::app_builder::exports::mk_congr_fun(meta(g), h, val)?;
        let eq = mk_eq(meta(g), lhs, rhs)?;
        let p = crate::meta_calls::mk_expected_prop_hint(cf, eq);
        crate::simp::push_new_fact(g, p, Nat::small(0))?;
    }
    Ok(())
}

/// `propagateBeta`'s C entry signature.
pub fn entry_propagate_beta(g: &mut GoalM<'_>, lams: LArray<Expr>, fns: LArray<Expr>) -> Res<()> {
    let fns = &fns;
    let lams = &lams;
    propagate_beta(g, lams, fns)
}

/// `propagateUnitConstFuns`' C entry signature.
pub fn entry_propagate_unit_const_funs(
    g: &mut GoalM<'_>,
    lams1: &LArray<Expr>,
    lams2: &LArray<Expr>,
) -> Res<()> {
    // v4.37's change is gated in `propagate_unit_const_funs` (`if_else_ge_4_37!`).
    propagate_unit_const_funs(g, lams1, lams2)
}

/// `isCongruentCheck`'s C entry signature.
pub fn entry_is_congruent_check(g: &mut GoalM<'_>, e1: Expr, e2: Expr) -> Res<bool> {
    // v4.37's `hasSameTypeI` is gated in `same_type_for_congr` (`if_else_ge_4_37!`).
    is_congruent_check(g, &e1, &e2)
}

/// `getFunWithGivenDomain? lams d` (private, `Core.lean`): the first lambda whose domain is `d`
/// (pointer equality).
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

// ---- port-drift --route v4.35: the compiled originals of this file's ports held there ----
slean_version::if_4_35! {
    lean_obj::import! {
        /// `Lean.Meta.Grind.add` on v4.35: its compiled original.
        fn held_4_35_add(g: & mut GoalM < '_ >, fact: Expr, proof: Expr, generation: Nat) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l_Lean_Meta_Grind_add"(fact, proof, generation, g..10);
        /// `_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.addEqCore` on v4.35: its compiled original.
        fn held_4_35_add_eq_core(g: & mut GoalM < '_ >, lhs: Expr, rhs: Expr, proof: Expr, is_heq: bool) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore"(lhs, rhs, proof, is_heq, g..10);
        /// `_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.addEqStep` on v4.35: its compiled original.
        fn held_4_35_add_eq_step(g: & mut GoalM < '_ >, lhs: Expr, rhs: Expr, proof: Expr, is_heq: bool) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep"(lhs, rhs, proof, is_heq, g..10);
        /// `_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.isCongrRelevant` on v4.35: its compiled original.
        fn held_4_35_is_congr_relevant(parent: & Expr) -> bool = "l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant"(parent);
    }
}
// ---- end of port-drift --route v4.35 ----
