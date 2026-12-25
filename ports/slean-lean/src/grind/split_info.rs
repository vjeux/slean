//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, the case-split bookkeeping:
//! `SplitInfo`'s hash, equality, order and accessors, the known, resolved, candidate and
//! lookahead splits, and the argument-position map; and the equivalence-class listings
//! `getEqc`/`getEqcs`.
//!
//! Safe code over lean-types handles and lean-containers; entries from export!.

use crate::grind::egraph_store::{EGraphSlot, with_egraph_ref};
use crate::grind::handles::{Res, trace_goal};
use crate::m;
use lean_obj::{Nat, Obj, Value};
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::types::{
    Goal, SplitInfo, SplitInfoView, SplitSource, SplitState,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_meta_arena::grind::NodeId;
use slean_rt::containers::Key;
use slean_rt::containers::key::KeyOps;
use slean_rt::containers::{HashMapExt, PersistentHashSetExt};

names! {
    CLS_SPLIT_RESOLVED = "grind.split.resolved";
    CLS_SPLIT_CANDIDATE = "grind.split.candidate";
    CLS_LOOKAHEAD_ADD = "grind.lookahead.add";
}

fn expr_eq(a: &Expr, b: &Expr) -> bool {
    lean_glue::instances::lean_expr_eqv(a.obj(), b.obj())
}

/// `SplitInfo.hash s`: the hash of its term (`eq` for an argument split).
#[lean_obj::lean_export("Lean.Meta.Grind.SplitInfo.hash", boxed, slot)]
pub fn split_info_hash(s: &SplitInfo) -> u64 {
    match s.view() {
        SplitInfoView::Default { e, .. } | SplitInfoView::Imp { e, .. } => e.key_hash(),
        SplitInfoView::Arg { eq, .. } => eq.key_hash(),
        _ => 0,
    }
}

/// `SplitInfo.beq a b`: the same kind and structurally equal terms.
#[lean_obj::lean_export("Lean.Meta.Grind.SplitInfo.beq", boxed, slot)]
pub fn split_info_beq(a: &SplitInfo, b: &SplitInfo) -> bool {
    match (a.view(), b.view()) {
        (SplitInfoView::Default { e: e1, .. }, SplitInfoView::Default { e: e2, .. }) => {
            expr_eq(e1, e2)
        }
        (SplitInfoView::Imp { e: e1, .. }, SplitInfoView::Imp { e: e2, .. }) => expr_eq(e1, e2),
        (
            SplitInfoView::Arg {
                a: a1,
                b: b1,
                i: i1,
                eq: q1,
                ..
            },
            SplitInfoView::Arg {
                a: a2,
                b: b2,
                i: i2,
                eq: q2,
                ..
            },
        ) => expr_eq(a1, a2) && expr_eq(b1, b2) && i1 == i2 && expr_eq(q1, q2),
        _ => false,
    }
}

/// `SplitInfo.getExpr s`: the term, the domain of an implication, the equality of an argument
/// split.
pub fn split_info_get_expr(s: &SplitInfo) -> Expr {
    match s.view() {
        SplitInfoView::Default { e, .. } => e.clone(),
        SplitInfoView::Imp { e, .. } => match e.view() {
            ExprView::ForallE { binder_type, .. } => binder_type.clone(),
            _ => e.clone(),
        },
        SplitInfoView::Arg { eq, .. } => eq.clone(),
        _ => panic!("SplitInfo: no other constructor"),
    }
}

/// `SplitInfo.source s`.
pub fn split_info_source(s: &SplitInfo) -> SplitSource {
    match s.view() {
        SplitInfoView::Default { source, .. }
        | SplitInfoView::Imp { source, .. }
        | SplitInfoView::Arg { source, .. } => source.clone(),
        _ => panic!("SplitInfo: no other constructor"),
    }
}

/// `SplitInfo.lt a b`: by kind (`default` < `imp` < `arg`), then by `Expr.lt` of their terms.
pub fn split_info_lt(a: &SplitInfo, b: &SplitInfo) -> bool {
    match (a.view(), b.view()) {
        (SplitInfoView::Default { e: e1, .. }, SplitInfoView::Default { e: e2, .. }) => {
            slean_leanobj::expr_lt::lt(e1, e2)
        }
        (SplitInfoView::Imp { e: e1, .. }, SplitInfoView::Imp { e: e2, .. }) => {
            slean_leanobj::expr_lt::lt(e1, e2)
        }
        (SplitInfoView::Arg { eq: q1, .. }, SplitInfoView::Arg { eq: q2, .. }) => {
            slean_leanobj::expr_lt::lt(q1, q2)
        }
        (SplitInfoView::Default { .. }, _) | (SplitInfoView::Imp { .. }, _) => true,
        _ => false,
    }
}

/// `SplitInfo`'s `Hashable`/`BEq` instances, for `Split.State.added`.
struct SplitInfoOps;

impl KeyOps for SplitInfoOps {
    fn hash(&self, k: &Obj) -> u64 {
        split_info_hash(SplitInfo::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        split_info_beq(SplitInfo::cast_ref(a), SplitInfo::cast_ref(b))
    }
}

fn split_state(g: &mut GoalM<'_>) -> SplitState {
    g.with_state(|goal| goal.to_goal_state().split().clone())
}

/// `f` over the split state taken out of the goal state (in place when exclusive): a field `f`
/// takes out (`clone`, then `with_*` of a placeholder) is then exclusive too.
fn modify_split(g: &mut GoalM<'_>, f: impl FnOnce(SplitState) -> SplitState) {
    crate::grind::goal_types::modify_goal_state(g, |gsm| {
        gsm.modify_struct(
            crate::grind::goal_types::gs_field::SPLIT,
            |s: &lean_types::lean::meta::tactic::grind::types::GoalState| s.split(),
            f,
        )
    });
}

/// `isKnownCaseSplit s`.
pub fn is_known_case_split(g: &mut GoalM<'_>, s: &SplitInfo) -> Res<bool> {
    let st = split_state(g);
    Ok(
        slean_rt::containers::hash_map::raw::find_entry(&SplitInfoOps, st.added().obj(), s.obj())
            .is_some(),
    )
}

/// `isResolvedCaseSplit e`.
pub fn is_resolved_case_split(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let st = split_state(g);
    Ok(PersistentHashSet::<ExprPtr>::cast_ref(st.resolved()).contains(&ExprPtr::mk(e.clone())))
}

/// `markCaseSplitAsResolved e`.
pub fn mark_case_split_as_resolved(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if is_resolved_case_split(g, &e)? {
        return Ok(());
    }
    let e2 = e.clone();
    trace_goal(g, CLS_SPLIT_RESOLVED.get(), |_| Ok(m!(e2.clone())))?;
    modify_split(g, move |s| {
        let r = PersistentHashSet::<ExprPtr>::cast_ref(s.resolved()).clone();
        let s = s.with_resolved(Obj::boxed(0));
        s.with_resolved(r.insert(ExprPtr::mk(e)).into_obj())
    });
    Ok(())
}

/// `updateSplitArgPosMap sinfo` (private): an argument split's position recorded for its pair.
pub fn update_split_arg_pos_map(g: &mut GoalM<'_>, sinfo: &SplitInfo) -> Res<()> {
    let SplitInfoView::Arg { a, b, i, .. } = sinfo.view() else {
        return Ok(());
    };
    let key = Prod::new(a.clone(), b.clone());
    let i = i.clone();
    modify_split(g, move |s| {
        let map: HashMap<Prod<Expr, Expr>, List<Nat>> = s.arg_pos_map().clone();
        let is = map.get(&key).cloned().unwrap_or_else(List::nil);
        let s = s.with_arg_pos_map(Value::from_obj(Obj::boxed(0)));
        s.with_arg_pos_map(map.insert(key, List::cons(i, is)))
    });
    Ok(())
}

/// `addSplitCandidate sinfo`.
pub fn add_split_candidate(g: &mut GoalM<'_>, sinfo: SplitInfo) -> Res<()> {
    if is_known_case_split(g, &sinfo)? {
        return Ok(());
    }
    let ex = split_info_get_expr(&sinfo);
    trace_goal(g, CLS_SPLIT_CANDIDATE.get(), |_| Ok(m!(ex.clone())))?;
    let s2 = sinfo.clone();
    modify_split(g, move |s| {
        // `Std.HashSet.insert`: an equal element already present stays. The set is taken out of
        // the state first, so the insertion updates it in place.
        let added = s.added().obj().clone();
        let s = s.with_added(Value::from_obj(Obj::boxed(0)));
        let added = slean_rt::containers::hash_map::raw::insert(
            &SplitInfoOps,
            added,
            s2.clone().into_obj(),
            Obj::boxed(0),
            false,
        );
        let cands = List::cons(s2, s.candidates().clone());
        s.with_added(Value::from_obj(added)).with_candidates(cands)
    });
    update_split_arg_pos_map(g, &sinfo)
}

/// `addLookaheadCandidate sinfo`.
pub fn add_lookahead_candidate(g: &mut GoalM<'_>, sinfo: SplitInfo) -> Res<()> {
    let ex = split_info_get_expr(&sinfo);
    trace_goal(g, CLS_LOOKAHEAD_ADD.get(), |_| Ok(m!(ex.clone())))?;
    let s2 = sinfo.clone();
    modify_split(g, move |s| {
        let l = List::cons(s2, s.lookaheads().clone());
        s.with_lookaheads(l)
    });
    update_split_arg_pos_map(g, &sinfo)
}

/// The class of the node `id` from there around its `next` ring (`Goal.getEqc.go`), sorted if asked:
/// by generation, then `Expr.lt`, a strict total order on its terms, so any sort gives `qsort`'s
/// result.
fn class_from(eg: &EGraphSlot, id: NodeId, sort: bool) -> Vec<(u64, &Expr)> {
    let mut ids = Vec::new();
    eg.core.eqc_members(id, &mut ids);
    let with_generation = |id: NodeId| (eg.core.node(id).generation, &eg.exprs[id.0 as usize]);
    let mut class: Vec<_> = ids.into_iter().map(with_generation).collect();
    if sort {
        class.sort_by(by_generation);
    }
    class
}

/// The order of `Goal.getEqc`'s sort.
fn by_generation(a: &(u64, &Expr), b: &(u64, &Expr)) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    a.0.cmp(&b.0).then_with(|| {
        if slean_leanobj::expr_lt::lt(a.1, b.1) {
            Ordering::Less
        } else if slean_leanobj::expr_lt::lt(b.1, a.1) {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    })
}

fn terms_of(class: Vec<(u64, &Expr)>) -> List<Expr> {
    List::from_vec(class.into_iter().map(|(_, e)| e.clone()).collect())
}

/// `Goal.getEqc goal e sort`.
pub fn goal_get_eqc(goal: &Goal, e: &Expr, sort: bool) -> List<Expr> {
    with_egraph_ref(goal, |eg| match eg.core.find(e.as_obj().addr()) {
        Some(id) => terms_of(class_from(eg, id, sort)),
        None => List::nil(),
    })
}

/// `getEqc e sort`.
pub fn get_eqc(g: &mut GoalM<'_>, e: &Expr, sort: bool) -> Res<List<Expr>> {
    Ok(g.with_state(|goal| goal_get_eqc(goal, e, sort)))
}

/// `Goal.getEqcs goal sort`: every class, from its root, in `exprs` order (by generation and
/// `Expr.lt` of its first element when sorted).
pub fn goal_get_eqcs(goal: &Goal, sort: bool) -> List<List<Expr>> {
    let exprs = crate::grind::egraph_store::goal_exprs(goal);
    with_egraph_ref(goal, |eg| {
        let nodes = exprs.iter().filter_map(|e| eg.core.find(e.as_obj().addr()));
        let roots = nodes.filter(|&id| eg.core.is_root(id));
        let mut classes: Vec<_> = roots.map(|id| class_from(eg, id, sort)).collect();
        if sort {
            classes.sort_by(|a, b| by_generation(&a[0], &b[0]));
        }
        List::from_vec(classes.into_iter().map(terms_of).collect())
    })
}

/// `getEqcs`.
pub fn get_eqcs(g: &mut GoalM<'_>) -> Res<List<List<Expr>>> {
    Ok(g.with_state(|goal| goal_get_eqcs(goal, false)))
}

/// `Goal.getEqc`'s C entry signature.
pub fn entry_goal_get_eqc(goal: &Goal, e: Expr, sort: bool) -> List<Expr> {
    goal_get_eqc(goal, &e, sort)
}

/// `getEqc`'s C entry signature.
pub fn entry_get_eqc(g: &mut GoalM<'_>, e: Expr, sort: bool) -> Res<List<Expr>> {
    get_eqc(g, &e, sort)
}
