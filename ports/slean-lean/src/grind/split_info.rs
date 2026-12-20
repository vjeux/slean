//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, the case-split bookkeeping:
//! `SplitInfo`'s hash, equality, order and accessors, the known, resolved, candidate and
//! lookahead splits, and the argument-position map; and the equivalence-class listings
//! `getEqc`/`getEqcs`.
//!
//! Safe code over lean-types handles and lean-containers; entries from export!.

use crate::grind::goal_types::{goal_get_enode_q, goal_get_generation};
use crate::grind::handles::{Res, trace_goal};
use crate::m;
use crate::name;
use lean_obj::{Nat, Obj, Value};
use lean_types::lean::data::persistent_array::PersistentArray;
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
use slean_rt::containers::Key;
use slean_rt::containers::key::KeyOps;
use slean_rt::containers::{HashMapExt, PersistentArrayExt, PersistentHashSetExt};

name! {
    CLS_SPLIT_RESOLVED = "grind.split.resolved",
    CLS_SPLIT_CANDIDATE = "grind.split.candidate",
    CLS_LOOKAHEAD_ADD = "grind.lookahead.add",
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
#[lean_obj::lean_export("Lean.Meta.Grind.SplitInfo.getExpr", boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.SplitInfo.source", boxed)]
pub fn split_info_source(s: &SplitInfo) -> SplitSource {
    match s.view() {
        SplitInfoView::Default { source, .. }
        | SplitInfoView::Imp { source, .. }
        | SplitInfoView::Arg { source, .. } => source.clone(),
        _ => panic!("SplitInfo: no other constructor"),
    }
}

/// `SplitInfo.lt a b`: by kind (`default` < `imp` < `arg`), then by `Expr.lt` of their terms.
#[lean_obj::lean_export("Lean.Meta.Grind.SplitInfo.lt", boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.isKnownCaseSplit", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn is_known_case_split(g: &mut GoalM<'_>, s: &SplitInfo) -> Res<bool> {
    let st = split_state(g);
    Ok(
        slean_rt::containers::hash_map::raw::find_entry(&SplitInfoOps, st.added().obj(), s.obj())
            .is_some(),
    )
}

/// `isResolvedCaseSplit e`.
#[lean_obj::lean_export("Lean.Meta.Grind.isResolvedCaseSplit", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn is_resolved_case_split(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    let st = split_state(g);
    Ok(PersistentHashSet::<ExprPtr>::cast_ref(st.resolved()).contains(&ExprPtr::mk(e.clone())))
}

/// `markCaseSplitAsResolved e`.
#[lean_obj::lean_export("Lean.Meta.Grind.markCaseSplitAsResolved", boxed)]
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
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.updateSplitArgPosMap", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.addSplitCandidate", boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.addLookaheadCandidate", boxed)]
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

/// The class of `e` from `e` around its `next` ring (`Goal.getEqc.go`).
fn eqc_of(goal: &Goal, e: &Expr) -> Vec<Expr> {
    if let Some(v) = crate::grind::egraph_store::with_egraph_ref(goal, |eg| {
        let Some(start) = eg.core.find(e.as_obj().addr()) else {
            return Vec::new();
        };
        let mut ids = Vec::new();
        eg.core.eqc_members(start, &mut ids);
        ids.into_iter()
            .map(|id| eg.exprs[id.0 as usize].clone())
            .collect()
    }) {
        return v;
    }
    let mut acc = Vec::new();
    let mut cur = e.clone();
    loop {
        let Some(n) = goal_get_enode_q(goal, &cur).get().cloned() else {
            return acc;
        };
        acc.push(cur.clone());
        let next = n.next().clone();
        if next.ptr_eq(e) {
            return acc;
        }
        cur = next;
    }
}

/// By generation, then `Expr.lt`, as `Goal.getEqc`'s sort compares (a strict total order on the
/// distinct terms of a class, so any sort gives `qsort`'s result).
fn gen_lt(goal: &Goal, a: &Expr, b: &Expr) -> std::cmp::Ordering {
    let (g1, g2) = (goal_get_generation(goal, a), goal_get_generation(goal, b));
    if g1 != g2 {
        return g1.cmp(&g2);
    }
    if slean_leanobj::expr_lt::lt(a, b) {
        std::cmp::Ordering::Less
    } else if slean_leanobj::expr_lt::lt(b, a) {
        std::cmp::Ordering::Greater
    } else {
        std::cmp::Ordering::Equal
    }
}

/// `Goal.getEqc goal e sort`.
pub fn goal_get_eqc(goal: &Goal, e: &Expr, sort: bool) -> List<Expr> {
    let mut eqc = eqc_of(goal, e);
    if sort {
        eqc.sort_by(|a, b| gen_lt(goal, a, b));
    }
    List::from_vec(eqc)
}

/// `getEqc e sort`.
pub fn get_eqc(g: &mut GoalM<'_>, e: &Expr, sort: bool) -> Res<List<Expr>> {
    Ok(g.with_state(|goal| goal_get_eqc(goal, e, sort)))
}

/// `Goal.getEqcs goal sort`: every class, from its root, in `exprs` order (by generation and
/// `Expr.lt` of its first element when sorted).
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.getEqcs", boxed)]
pub fn goal_get_eqcs(goal: &Goal, sort: bool) -> List<List<Expr>> {
    let mut r: Vec<Vec<Expr>> = if let Some(classes) =
        crate::grind::egraph_store::with_egraph_ref(goal, |eg| {
            let cmp_id = |a: &slean_meta_arena::grind::NodeId,
                          b: &slean_meta_arena::grind::NodeId| {
                let ga = eg.core.node(*a).generation;
                let gb = eg.core.node(*b).generation;
                if ga != gb {
                    return ga.cmp(&gb);
                }
                let ea = &eg.exprs[a.0 as usize];
                let eb = &eg.exprs[b.0 as usize];
                if slean_leanobj::expr_lt::lt(ea, eb) {
                    std::cmp::Ordering::Less
                } else if slean_leanobj::expr_lt::lt(eb, ea) {
                    std::cmp::Ordering::Greater
                } else {
                    std::cmp::Ordering::Equal
                }
            };
            let mut out: Vec<Vec<slean_meta_arena::grind::NodeId>> = Vec::new();
            for i in 0..eg.core.nodes.len() {
                let id = slean_meta_arena::grind::NodeId(i as u32);
                if eg.core.is_root(id) {
                    let mut ids = Vec::new();
                    eg.core.eqc_members(id, &mut ids);
                    if sort {
                        ids.sort_by(&cmp_id);
                    }
                    out.push(ids);
                }
            }
            if sort {
                out.sort_by(|a, b| cmp_id(&a[0], &b[0]));
            }
            out.into_iter()
                .map(|ids| {
                    ids.into_iter()
                        .map(|m| eg.exprs[m.0 as usize].clone())
                        .collect::<Vec<Expr>>()
                })
                .collect::<Vec<Vec<Expr>>>()
        }) {
        return List::from_vec(classes.into_iter().map(List::from_vec).collect());
    } else {
        let exprs: Vec<Expr> = PersistentArray::<Expr>::cast_ref(goal.to_goal_state().exprs())
            .foldl(Vec::new(), |mut v, e| {
                v.push(e.clone());
                v
            });
        let mut out: Vec<Vec<Expr>> = Vec::new();
        for e in exprs {
            let Some(n) = goal_get_enode_q(goal, &e).get().cloned() else {
                continue;
            };
            if n.self_().ptr_eq(n.root()) {
                let mut eqc = eqc_of(goal, n.self_());
                if sort {
                    eqc.sort_by(|a, b| gen_lt(goal, a, b));
                }
                out.push(eqc);
            }
        }
        out
    };
    if sort {
        r.sort_by(|a, b| gen_lt(goal, &a[0], &b[0]));
    }
    List::from_vec(r.into_iter().map(List::from_vec).collect())
}

/// `getEqcs`.
#[lean_obj::lean_export("Lean.Meta.Grind.getEqcs", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_eqcs(g: &mut GoalM<'_>) -> Res<List<List<Expr>>> {
    Ok(g.with_state(|goal| goal_get_eqcs(goal, false)))
}

/// `Goal.getEqc`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.getEqc", boxed)]
pub fn entry_goal_get_eqc(goal: &Goal, e: Expr, sort: bool) -> List<Expr> {
    goal_get_eqc(goal, &e, sort)
}

/// `getEqc`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getEqc", boxed, red_arg(x0, x1, x2 borrowed, void), red_arg_boxed)]
pub fn entry_get_eqc(g: &mut GoalM<'_>, e: Expr, sort: bool) -> Res<List<Expr>> {
    get_eqc(g, &e, sort)
}
