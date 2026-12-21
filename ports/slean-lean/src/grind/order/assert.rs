//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Order/Assert.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the order solver's graph of weighted edges `u -(k)-> v`
//! (`u ≤ v + k`, strict for `<`), its all-pairs shortest-path closure, unsatisfiable cycles, and
//! the truth values and equalities it propagates to the core.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use super::order_m::{
    cnstr_get_weight, get_dist_q, get_expr, get_node_id, get_prime, get_proof, get_struct, has_lt,
    is_int, is_linear_preorder, is_partial_order, is_ring, modify_struct_with, run, sources,
    targets, weight_add, weight_is_neg, weight_is_zero, weight_le, weight_lt,
};
use crate::core::rt::message::{indent_expr, of_text};
use crate::grind::goal_types::already_internalized;
use crate::grind::handles::{Res, meta, sym, throw_error, trace};
use crate::grind::meta_calls::infer_type;
use crate::grind::order::order_m::{cnstr_pp, to_propagate_pp};
use crate::m;
use crate::name;
use lean_obj::{Int, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::order::types::{
    Cnstr, CnstrKind, ProofInfo, Struct, TermMapEntry, ToPropagate, ToPropagateView, Weight,
};
use lean_types::monad::{GoalM, OrderM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt};

name! {
    EQ_TRANS_TRUE = "Lean.Grind.Order.eq_trans_true",
    EQ_TRANS_FALSE = "Lean.Grind.Order.eq_trans_false",
    EQ_TRANS_TRUE_P = "Lean.Grind.Order.eq_trans_true'",
    EQ_TRANS_FALSE_P = "Lean.Grind.Order.eq_trans_false'",
    NAT_EQ = "Lean.Grind.Order.nat_eq",
    EQ_MP = "Lean.Grind.Order.eq_mp",
    EQ_MP_NOT = "Lean.Grind.Order.eq_mp_not",
    LE_OF_NOT_LT_K = "Lean.Grind.Order.le_of_not_lt_k",
    LT_OF_NOT_LE_K = "Lean.Grind.Order.lt_of_not_le_k",
    INT_LT = "Lean.Grind.Order.int_lt",
    LE_OF_NOT_LT = "Lean.Grind.Order.le_of_not_lt",
    LT_OF_NOT_LE = "Lean.Grind.Order.lt_of_not_le",
    LE_OF_NOT_LE = "Lean.Grind.Order.le_of_not_le",
    OF_NAT_EQ = "Lean.Grind.Order.of_nat_eq",
    OF_NAT_CAST_EQ = "Lean.Grind.Order.of_natCast_eq",
    NAT_CAST = "NatCast",
    LE_OF_EQ_1_K = "Lean.Grind.Order.le_of_eq_1_k",
    LE_OF_EQ_2_K = "Lean.Grind.Order.le_of_eq_2_k",
    LE_OF_EQ_1 = "Lean.Grind.Order.le_of_eq_1",
    LE_OF_EQ_2 = "Lean.Grind.Order.le_of_eq_2",
    INT = "Int",
    CLS_PROPAGATE = "grind.debug.order.propagate",
    CLS_CHECK_EQ_TRUE = "grind.debug.order.check_eq_true",
    CLS_CHECK_EQ_FALSE = "grind.debug.order.check_eq_false",
    CLS_ADD_EDGE = "grind.debug.order.add_edge",
    CLS_ASSERT = "grind.order.assert",
}

fn app_n(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `toString` of a weight: `k`, or `k-ε` when strict (`{k}` in a message).
fn weight_msg(k: &Weight) -> lean_types::lean::message::MessageData {
    let s = if k.strict() {
        format!("{}-ε", k.k())
    } else {
        format!("{}", k.k())
    };
    of_text(&s)
}

fn term_map_inv(g: &mut GoalM<'_>) -> Res<PersistentHashMap<ExprPtr, Prod<Expr, Expr>>> {
    let s = get_prime(g)?;
    Ok(PersistentHashMap::cast_ref(s.term_map_inv()).clone())
}

fn term_map(g: &mut GoalM<'_>) -> Res<PersistentHashMap<ExprPtr, TermMapEntry>> {
    let s = get_prime(g)?;
    Ok(PersistentHashMap::cast_ref(s.term_map()).clone())
}

/// `(← get').termMapInv.find? { expr := e }`.
fn find_term_map_inv(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<(Expr, Expr)>> {
    Ok(term_map_inv(g)?
        .find(&ExprPtr::mk(e.clone()))
        .map(|p| (p.fst().clone(), p.snd().clone())))
}

/// `mkProofForPath u v`: the proof of `u + k ≤ v` (or `u ≤ v + k`) for the shortest path from `u`
/// to `v`, through `zero?` when that path is shorter than the tables'.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.mkProofForPath",
    boxed
)]
pub fn mk_proof_for_path(m: &mut OrderM<'_>, u: &Nat, v: &Nat) -> Res<Expr> {
    if super::order_m::is_path_via_zero(m, u, v)? {
        let Some(z) = get_struct(m)?.zero_q().get().cloned() else {
            return crate::grind::handles::panic_m(
                "PANIC at _private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.mkProofForPath Lean.Meta.Tactic.Grind.Order.Assert:21:40: unreachable code has been reached",
            );
        };
        let puz = get_proof(m, u, &z)?;
        let puz = mk_proof_for_path_go(m, u, &z, puz)?;
        let pzv = get_proof(m, &z, v)?;
        let pzv = mk_proof_for_path_go(m, &z, v, pzv)?;
        return Ok(crate::grind::order::proof::mk_trans(m, puz, pzv, v)?
            .proof()
            .clone());
    }
    let p = get_proof(m, u, v)?;
    Ok(mk_proof_for_path_go(m, u, v, p)?.proof().clone())
}

/// `mkProofForPath.go u v p`: given `p` for the path from `p.w` to `v`, the one for the path from
/// `u` to `v` in the tables.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.mkProofForPath.go",
    boxed
)]
pub fn mk_proof_for_path_go(m: &mut OrderM<'_>, u: &Nat, v: &Nat, p: ProofInfo) -> Res<ProofInfo> {
    let mut p = p;
    loop {
        if u == p.w() {
            return Ok(p);
        }
        let w = p.w().clone();
        let p2 = get_proof(m, u, &w)?;
        p = crate::grind::order::proof::mk_trans(m, p2, p, v)?;
    }
}

/// `getDist u v`: the weight of the shortest path from `u` to `v`, which exists.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.getDist",
    boxed
)]
pub fn get_dist(m: &mut OrderM<'_>, u: &Nat, v: &Nat) -> Res<Weight> {
    if let Some(k) = get_dist_q(m, u, v)?.get().cloned() {
        return Ok(k);
    }
    let eu = get_expr(m, u)?;
    let ev = get_expr(m, v)?;
    throw_error(
        m.inner_mut(),
        m!(
            "internal `grind` error, order module failed to find path from",
            indent_expr(&eu),
            "\nto",
            indent_expr(&ev)
        ),
    )
}

/// `setUnsat u v kuv huv kvu`: closes the goal with the negative cycle `u → v → u`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.setUnsat",
    boxed
)]
pub fn set_unsat(
    m: &mut OrderM<'_>,
    u: &Nat,
    v: &Nat,
    kuv: &Weight,
    huv: Expr,
    kvu: &Weight,
) -> Res<()> {
    let hvu = mk_proof_for_path(m, v, u)?;
    let eu = get_expr(m, u)?;
    let ev = get_expr(m, v)?;
    let h = crate::grind::order::proof::mk_unsat_proof(m, eu, ev, kuv, huv, kvu, hvu)?;
    crate::grind::types_misc::close_goal(m.inner_mut(), h)?;
    Ok(())
}

/// `PersistentArray.modify a i f`: unchanged when `i` is out of range.
fn parr_modify<T: Value>(
    a: &PersistentArray<T>,
    i: &Nat,
    f: impl FnOnce(T) -> T,
) -> PersistentArray<T> {
    match i.to_small().and_then(|i| a.get(i).cloned().map(|x| (i, x))) {
        Some((_, x)) => crate::data::data::persistent_array::set(a.clone(), i, f(x)),
        None => a.clone(),
    }
}

/// `setDist u v k`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.setDist", boxed, red_arg(x0, x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn set_dist(m: &mut OrderM<'_>, u: Nat, v: Nat, k: Weight) -> Res<()> {
    modify_struct_with(m, |s: Struct| {
        let t = parr_modify(targets(&s), &u, |es| es.insert(v.clone(), k.clone()));
        let src = parr_modify(sources(&s), &v, |es| es.insert(u.clone(), k.clone()));
        s.with_targets(t.into_obj()).with_sources(src.into_obj())
    });
    Ok(())
}

/// `setProof u v p`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.setProof", boxed, red_arg(x0, x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn set_proof(m: &mut OrderM<'_>, u: Nat, v: Nat, p: ProofInfo) -> Res<()> {
    modify_struct_with(m, |s: Struct| {
        let ps = parr_modify(super::order_m::proofs(&s), &u, |es| es.insert(v, p));
        s.with_proofs(ps.into_obj())
    });
    Ok(())
}

/// The entries of a node's table (`for (j, k) in (← getStruct).targets[u]!`: the map's slot
/// order), read once.
fn table_entries(
    tables: &PersistentArray<PersistentHashMap<Nat, Weight>>,
    u: &Nat,
) -> Res<Vec<(Nat, Weight)>> {
    match u.to_small().and_then(|i| tables.get(i)) {
        Some(es) => Ok(es.foldl(Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        })),
        None => crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        ),
    }
}

/// The paths out of `u` in the tables (`(← getStruct).targets[u]!`).
fn targets_of(m: &mut OrderM<'_>, u: &Nat) -> Res<Vec<(Nat, Weight)>> {
    table_entries(targets(&get_struct(m)?), u)
}

/// The paths into `u` in the tables (`(← getStruct).sources[u]!`).
fn sources_of(m: &mut OrderM<'_>, u: &Nat) -> Res<Vec<(Nat, Weight)>> {
    table_entries(sources(&get_struct(m)?), u)
}

/// `isShorter u v k`: `k` is smaller than the distance from `u` to `v` in the tables (or there is
/// none).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.isShorter", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn is_shorter(m: &mut OrderM<'_>, u: &Nat, v: &Nat, k: &Weight) -> Res<bool> {
    Ok(match super::order_m::get_table_dist_q(m, u, v)?.get() {
        Some(k2) => weight_lt(k, k2),
        None => true,
    })
}

/// `pushToPropagate p`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.pushToPropagate",
    boxed
)]
pub fn push_to_propagate(m: &mut OrderM<'_>, p: ToPropagate) -> Res<()> {
    let p2 = p.clone();
    trace_order(m, CLS_PROPAGATE.get(), |m| to_propagate_pp(m, &p2))?;
    modify_struct_with(m, |s: Struct| {
        let l = List::cons(p, s.propagate().clone());
        s.with_propagate(l)
    });
    Ok(())
}

/// `trace[cls] msg` from `OrderM` (the message built only when the class is enabled).
fn trace_order(
    m: &mut OrderM<'_>,
    cls: &Name,
    msg: impl FnOnce(&mut OrderM<'_>) -> Res<lean_types::lean::message::MessageData>,
) -> Res<()> {
    if !crate::grind::handles::is_tracing_enabled(m.inner_mut(), cls) {
        return Ok(());
    }
    let msg = msg(m)?;
    trace(m.inner_mut(), cls, |_| Ok(msg))
}

/// The proof for a propagated truth value, through the constraint's normalization proof and the
/// term map's original term: `(target, proof)`.
fn adjust_proof(
    m: &mut OrderM<'_>,
    c: &Cnstr<Nat>,
    e: &Expr,
    h: Expr,
    trans: &Name,
) -> Res<(Expr, Expr)> {
    let mut h = h;
    if let Some(he) = c.h_q().get() {
        h = app_n(konst(trans), [e.clone(), c.e().clone(), he.clone(), h]);
    }
    if let Some((e2, he)) = find_term_map_inv(m.inner_mut(), e)? {
        h = app_n(konst(trans), [e2.clone(), e.clone(), he, h]);
        return Ok((e2, h));
    }
    Ok((e.clone(), h))
}

/// `propagateEqTrue c e u v k'`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.propagateEqTrue", boxed)]
pub fn propagate_eq_true(
    m: &mut OrderM<'_>,
    c: Cnstr<Nat>,
    e: Expr,
    u: &Nat,
    v: &Nat,
    k2: &Weight,
) -> Res<()> {
    let k = get_dist(m, u, v)?;
    let kuv = mk_proof_for_path(m, u, v)?;
    let eu = get_expr(m, u)?;
    let ev = get_expr(m, v)?;
    let h = crate::grind::order::proof::mk_propagate_eq_true_proof(m, eu, ev, &k, kuv, k2)?;
    let (t, h) = adjust_proof(m, &c, &e, h, EQ_TRANS_TRUE.get())?;
    crate::grind::goal_types::push_eq_true(m.inner_mut(), t, h)?;
    Ok(())
}

/// `propagateSelfEqTrue c e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.propagateSelfEqTrue", boxed)]
pub fn propagate_self_eq_true(m: &mut OrderM<'_>, c: Cnstr<Nat>, e: Expr) -> Res<()> {
    let u = get_expr(m, c.u())?;
    let h =
        crate::grind::order::proof::mk_propagate_self_eq_true_proof(m, u, &cnstr_get_weight(&c))?;
    let (t, h) = adjust_proof(m, &c, &e, h, EQ_TRANS_TRUE.get())?;
    crate::grind::goal_types::push_eq_true(m.inner_mut(), t, h)?;
    Ok(())
}

/// `propagateEqFalse c e u v k'`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.propagateEqFalse", boxed)]
pub fn propagate_eq_false(
    m: &mut OrderM<'_>,
    c: Cnstr<Nat>,
    e: Expr,
    u: &Nat,
    v: &Nat,
    k2: &Weight,
) -> Res<()> {
    let k = get_dist(m, u, v)?;
    let kuv = mk_proof_for_path(m, u, v)?;
    let eu = get_expr(m, u)?;
    let ev = get_expr(m, v)?;
    let h = crate::grind::order::proof::mk_propagate_eq_false_proof(m, eu, ev, &k, kuv, k2)?;
    let (t, h) = adjust_proof(m, &c, &e, h, EQ_TRANS_FALSE.get())?;
    crate::grind::goal_types::push_eq_false(m.inner_mut(), t, h)?;
    Ok(())
}

/// `propagateSelfEqFalse c e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.propagateSelfEqFalse", boxed)]
pub fn propagate_self_eq_false(m: &mut OrderM<'_>, c: Cnstr<Nat>, e: Expr) -> Res<()> {
    let u = get_expr(m, c.u())?;
    let h =
        crate::grind::order::proof::mk_propagate_self_eq_false_proof(m, u, &cnstr_get_weight(&c))?;
    let (t, h) = adjust_proof(m, &c, &e, h, EQ_TRANS_FALSE.get())?;
    crate::grind::goal_types::push_eq_false(m.inner_mut(), t, h)?;
    Ok(())
}

fn internalized_both(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<bool> {
    Ok(crate::grind::goal_types::already_internalized(g, a)? && already_internalized(g, b)?)
}

/// `propagatePending`: the queued truth values and equalities, in queue order.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.propagatePending",
    boxed
)]
pub fn propagate_pending(m: &mut OrderM<'_>) -> Res<()> {
    let todo: Vec<ToPropagate> = get_struct(m)?.propagate().iter().cloned().collect();
    modify_struct_with(m, |s: Struct| s.with_propagate(List::nil()));
    for p in todo {
        match p.view() {
            ToPropagateView::EqTrue {
                c,
                e,
                u,
                v,
                k_prime,
            } => {
                propagate_eq_true(m, c.clone(), e.clone(), u, v, k_prime)?;
            }
            ToPropagateView::EqFalse {
                c,
                e,
                u,
                v,
                k_prime,
            } => {
                propagate_eq_false(m, c.clone(), e.clone(), u, v, k_prime)?;
            }
            ToPropagateView::Eq { u, v } => {
                let (u, v) = (u.clone(), v.clone());
                let ue = get_expr(m, &u)?;
                let ve = get_expr(m, &v)?;
                if internalized_both(m.inner_mut(), &ue, &ve)?
                    && !crate::grind::goal_types::is_eqv(m.inner_mut(), &ue, &ve)?
                {
                    let huv = mk_proof_for_path(m, &u, &v)?;
                    let hvu = mk_proof_for_path(m, &v, &u)?;
                    let h = crate::grind::order::proof::mk_eq_proof_of_le_of_le(
                        m,
                        ue.clone(),
                        ve.clone(),
                        huv,
                        hvu,
                    )?;
                    crate::grind::goal_types::push_eq(m.inner_mut(), ue.clone(), ve.clone(), h)?;
                }
                let Some((ue2, h1)) = find_term_map_inv(m.inner_mut(), &ue)? else {
                    continue;
                };
                let Some((ve2, h2)) = find_term_map_inv(m.inner_mut(), &ve)? else {
                    continue;
                };
                if internalized_both(m.inner_mut(), &ue2, &ve2)?
                    && !crate::grind::goal_types::is_eqv(m.inner_mut(), &ue2, &ve2)?
                {
                    let huv = mk_proof_for_path(m, &u, &v)?;
                    let hvu = mk_proof_for_path(m, &v, &u)?;
                    let h = crate::grind::order::proof::mk_eq_proof_of_le_of_le(
                        m,
                        ue.clone(),
                        ve.clone(),
                        huv,
                        hvu,
                    )?;
                    let ty = infer_type(meta(m.inner_mut()), ue.clone())?;
                    if lean_glue::instances::lean_expr_eqv(ty.obj(), konst(INT.get()).obj()) {
                        let h = app_n(
                            konst(NAT_EQ.get()),
                            [ue2.clone(), ve2.clone(), ue, ve, h1, h2, h],
                        );
                        crate::grind::goal_types::push_eq(m.inner_mut(), ue2, ve2, h)?;
                    }
                }
            }
            ToPropagateView::_Phantom(..) => {}
        }
    }
    Ok(())
}

/// `isAlreadyTrue e` (through the term map's original term).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.isAlreadyTrue", boxed, red_arg(x0, x2 borrowed, x6 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn is_already_true(m: &mut OrderM<'_>, e: Expr) -> Res<bool> {
    let t = match find_term_map_inv(m.inner_mut(), &e)? {
        Some((e2, _)) => e2,
        None => e,
    };
    Ok(
        crate::grind::goal_types::already_internalized(m.inner_mut(), &t)?
            && crate::grind::goal_types::entry_is_eq_true(m.inner_mut(), t)?,
    )
}

/// `isAlreadyFalse e`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.isAlreadyFalse", boxed, red_arg(x0, x2 borrowed, x6 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn is_already_false(m: &mut OrderM<'_>, e: Expr) -> Res<bool> {
    let t = match find_term_map_inv(m.inner_mut(), &e)? {
        Some((e2, _)) => e2,
        None => e,
    };
    Ok(
        crate::grind::goal_types::already_internalized(m.inner_mut(), &t)?
            && crate::grind::goal_types::entry_is_eq_false(m.inner_mut(), t)?,
    )
}

/// `checkEqTrue u v k c e`: a path `u -(k)-> v` no longer than `c`'s weight makes `c` true.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.checkEqTrue",
    boxed
)]
pub fn check_eq_true(
    m: &mut OrderM<'_>,
    u: Nat,
    v: Nat,
    k: &Weight,
    c: Cnstr<Nat>,
    e: Expr,
) -> Res<()> {
    let k = k.clone();
    if is_already_true(m, e.clone())? {
        return Ok(());
    }
    let k2 = cnstr_get_weight(&c);
    let (u2, v2, ka, kb, c2) = (u.clone(), v.clone(), k.clone(), k2.clone(), c.clone());
    trace_order(m, CLS_CHECK_EQ_TRUE.get(), |m| {
        let eu = get_expr(m, &u2)?;
        let ev = get_expr(m, &v2)?;
        let cp = cnstr_pp(m, &c2)?;
        Ok(m!(
            eu,
            ", ",
            ev,
            ", ",
            weight_msg(&ka),
            ", ",
            weight_msg(&kb),
            ", ",
            cp
        ))
    })?;
    if weight_le(&k, &k2) {
        push_to_propagate(m, ToPropagate::eq_true(c, e, u, v, k2))?;
    }
    Ok(())
}

/// `checkEqFalse u v k c e`: a path `u -(k)-> v` with `k + c`'s weight negative makes `c` (on
/// `v`, `u`) false.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.checkEqFalse",
    boxed
)]
pub fn check_eq_false(
    m: &mut OrderM<'_>,
    u: Nat,
    v: Nat,
    k: &Weight,
    c: Cnstr<Nat>,
    e: Expr,
) -> Res<()> {
    let k = k.clone();
    if is_already_false(m, e.clone())? {
        return Ok(());
    }
    let k2 = cnstr_get_weight(&c);
    let (u2, v2, ka, kb, c2) = (u.clone(), v.clone(), k.clone(), k2.clone(), c.clone());
    trace_order(m, CLS_CHECK_EQ_FALSE.get(), |m| {
        let eu = get_expr(m, &u2)?;
        let ev = get_expr(m, &v2)?;
        let cp = cnstr_pp(m, &c2)?;
        Ok(m!(
            eu,
            ", ",
            ev,
            ", ",
            weight_msg(&ka),
            ", ",
            weight_msg(&kb),
            " ",
            cp
        ))
    })?;
    if weight_is_neg(&weight_add(&k, &k2)) {
        push_to_propagate(m, ToPropagate::eq_false(c, e, u, v, k2))?;
    }
    Ok(())
}

/// `forEachCnstrsOf u v f`'s constraints: those on `(u, v)` (`(← getStruct).cnstrsOf.find? (u, v)`),
/// read once.
fn cnstrs_of(m: &mut OrderM<'_>, u: &Nat, v: &Nat) -> Res<Vec<(Cnstr<Nat>, Expr)>> {
    let s = get_struct(m)?;
    let map =
        PersistentHashMap::<Prod<Nat, Nat>, List<Prod<Cnstr<Nat>, Expr>>>::cast_ref(s.cnstrs_of());
    Ok(map
        .find(&Prod::new(u.clone(), v.clone()))
        .map(|cs| {
            cs.iter()
                .map(|p| (p.fst().clone(), p.snd().clone()))
                .collect()
        })
        .unwrap_or_default())
}

/// `checkEqCore u v`: `u = v` queued for propagation when the core can represent it (directly or
/// through the auxiliary terms' originals) and does not know it yet.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.checkEqCore",
    boxed
)]
pub fn check_eq_core(m: &mut OrderM<'_>, u: Nat, v: Nat) -> Res<()> {
    let ue = get_expr(m, &u)?;
    let ve = get_expr(m, &v)?;
    if internalized_both(m.inner_mut(), &ue, &ve)? {
        if crate::grind::goal_types::is_eqv(m.inner_mut(), &ue, &ve)? {
            return Ok(());
        }
        return push_to_propagate(m, ToPropagate::eq(u, v));
    }
    // `checkEqCore.getOriginal?`: the auxiliary terms' originals.
    let Some((ue, _)) = find_term_map_inv(m.inner_mut(), &ue)? else {
        return Ok(());
    };
    let Some((ve, _)) = find_term_map_inv(m.inner_mut(), &ve)? else {
        return Ok(());
    };
    if internalized_both(m.inner_mut(), &ue, &ve)? {
        if crate::grind::goal_types::is_eqv(m.inner_mut(), &ue, &ve)? {
            return Ok(());
        }
        push_to_propagate(m, ToPropagate::eq(u, v))?;
    }
    Ok(())
}

/// `checkEq u v k`: in a partial order, zero-weight paths both ways make `u = v`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.checkEq",
    boxed
)]
pub fn check_eq(m: &mut OrderM<'_>, u: Nat, v: Nat, k: &Weight) -> Res<()> {
    if u == v {
        return Ok(());
    }
    if !is_partial_order(m)? {
        return Ok(());
    }
    if !weight_is_zero(k) {
        return Ok(());
    }
    let Some(k2) = get_dist_q(m, &v, &u)?.get().cloned() else {
        return Ok(());
    };
    if !weight_is_zero(&k2) {
        return Ok(());
    }
    check_eq_core(m, u, v)
}

/// `checkToPropagate u v k`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.checkToPropagate",
    boxed
)]
pub fn check_to_propagate(m: &mut OrderM<'_>, u: Nat, v: Nat, k: &Weight) -> Res<()> {
    let k = k.clone();
    for (c, e) in cnstrs_of(m, &u, &v)? {
        check_eq_true(m, u.clone(), v.clone(), &k, c, e)?;
    }
    for (c, e) in cnstrs_of(m, &v, &u)? {
        check_eq_false(m, u.clone(), v.clone(), &k, c, e)?;
    }
    check_eq(m, u, v, &k)
}

/// `checkFixed u z`: when `u = k` for a numeral `k` (the paths from `u` to `zero?` and back have
/// weights `k` and `-k`), `u = v` for every node `v` with `v = k`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.checkFixed",
    boxed
)]
pub fn check_fixed(m: &mut OrderM<'_>, u: Nat, z: &Nat) -> Res<()> {
    if !is_partial_order(m)? {
        return Ok(());
    }
    let Some(k1) = super::order_m::get_table_dist_q(m, &u, z)?.get().cloned() else {
        return Ok(());
    };
    let Some(k2) = super::order_m::get_table_dist_q(m, z, &u)?.get().cloned() else {
        return Ok(());
    };
    if !weight_is_zero(&weight_add(&k1, &k2)) {
        return Ok(());
    }
    let vs = super::order_m::fixed(&get_struct(m)?)
        .find(k1.k())
        .cloned()
        .unwrap_or_else(List::nil);
    for v in vs.iter() {
        check_eq_core(m, u.clone(), v.clone())?;
    }
    let k = k1.k().clone();
    modify_struct_with(m, move |s: Struct| {
        let fixed = super::order_m::fixed(&s)
            .clone()
            .insert(k, List::cons(u, vs));
        s.with_fixed(fixed.into_obj())
    });
    Ok(())
}

/// `checkToPropagateViaZero u v k`: given a new distance `k` from `u` to `v` in the tables where
/// one of them is `zero?`, the constraints and equalities to propagate through the paths via
/// `zero?` (which the tables do not store).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.checkToPropagateViaZero",
    boxed
)]
pub fn check_to_propagate_via_zero(m: &mut OrderM<'_>, u: Nat, v: Nat, k: Weight) -> Res<()> {
    let s = get_struct(m)?;
    let Some(z) = s.zero_q().get().cloned() else {
        return Ok(());
    };
    if u == v {
        return Ok(());
    }
    let peers = |n: &Nat| -> Res<List<Nat>> {
        match n
            .to_small()
            .and_then(|i| super::order_m::cnstr_peers(&s).get(i))
        {
            Some(ws) => Ok(ws.clone()),
            None => crate::grind::handles::panic_m(
                "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
            ),
        }
    };
    if v == z {
        for w in peers(&u)?.iter() {
            if *w != z
                && let Some(k2) = super::order_m::get_table_dist_q(m, &z, w)?.get().cloned()
            {
                check_to_propagate(m, u.clone(), w.clone(), &weight_add(&k, &k2))?;
            }
        }
        check_fixed(m, u, &z)?;
    } else if u == z {
        for w in peers(&v)?.iter() {
            if *w != z
                && let Some(k1) = super::order_m::get_table_dist_q(m, w, &z)?.get().cloned()
            {
                check_to_propagate(m, w.clone(), v.clone(), &weight_add(&k1, &k))?;
            }
        }
        check_fixed(m, v, &z)?;
    }
    Ok(())
}

/// `updateIfShorter u v k w`: records the path `u → … → w → v` of weight `k` when shorter.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.updateIfShorter",
    boxed
)]
pub fn update_if_shorter(m: &mut OrderM<'_>, u: Nat, v: Nat, k: Weight, w: &Nat) -> Res<()> {
    if is_shorter(m, &u, &v, &k)? {
        set_dist(m, u.clone(), v.clone(), k.clone())?;
        let p = get_proof(m, w, &v)?;
        set_proof(m, u.clone(), v.clone(), p)?;
        check_to_propagate(m, u.clone(), v.clone(), &k)?;
        check_to_propagate_via_zero(m, u, v, k)?;
    }
    Ok(())
}

/// `addEdge.update`: the paths through the new edge `u -(k)-> v`. A new edge shortening the path
/// from `i` to `j` also shortens the paths from `i` to `v` and from `u` to `j`, so only the sources
/// of `u` and the targets of `v` whose distance improves are combined. The tables hold only the
/// paths without `zero?` as an intermediate node: the new edge is not extended with the targets of
/// `v` when `v` is `zero?`, nor with the sources of `u` when `u` is.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.addEdge.update",
    boxed
)]
pub fn update(m: &mut OrderM<'_>, u: Nat, v: Nat, k: Weight) -> Res<()> {
    let zero = get_struct(m)?.zero_q().get().cloned();
    let mut ts = Vec::new();
    if zero.as_ref() != Some(&v) {
        for (j, k2) in targets_of(m, &v)? {
            if is_shorter(m, &u, &j, &weight_add(&k, &k2))? {
                ts.push((j, k2));
            }
        }
    }
    let mut ss = Vec::new();
    if zero.as_ref() != Some(&u) {
        for (i, k1) in sources_of(m, &u)? {
            if is_shorter(m, &i, &v, &weight_add(&k1, &k))? {
                ss.push((i, k1));
            }
        }
    }
    for (j, k2) in &ts {
        update_if_shorter(m, u.clone(), j.clone(), weight_add(&k, k2), &v)?;
    }
    for (i, k1) in &ss {
        update_if_shorter(m, i.clone(), v.clone(), weight_add(k1, &k), &u)?;
        for (j, k2) in &ts {
            update_if_shorter(
                m,
                i.clone(),
                j.clone(),
                weight_add(&weight_add(k1, &k), k2),
                &v,
            )?;
        }
    }
    Ok(())
}

/// `addEdge u v k h`: the edge `u -(k)-> v` justified by `h`.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.addEdge", boxed)]
pub fn add_edge(m: &mut OrderM<'_>, u: Nat, v: Nat, k: Weight, h: Expr) -> Res<()> {
    if crate::grind::goal_types::is_inconsistent(m.inner_mut())? {
        return Ok(());
    }
    if u == v {
        if weight_is_neg(&k) {
            let eu = get_expr(m, &u)?;
            let p = crate::grind::order::proof::mk_self_unsat_proof(m, eu, &k, h)?;
            crate::grind::types_misc::close_goal(m.inner_mut(), p)?;
        }
        return Ok(());
    }
    let (u2, v2, k2) = (u.clone(), v.clone(), k.clone());
    trace_order(m, CLS_ADD_EDGE.get(), |m| {
        let eu = get_expr(m, &u2)?;
        let ev = get_expr(m, &v2)?;
        Ok(m!(eu, ", ", ev, ", ", weight_msg(&k2)))
    })?;
    if let Some(kvu) = get_dist_q(m, &v, &u)?.get().cloned()
        && weight_is_neg(&weight_add(&k, &kvu))
    {
        return set_unsat(m, &u, &v, &k, h, &kvu);
    }
    if is_shorter(m, &u, &v, &k)? {
        set_dist(m, u.clone(), v.clone(), k.clone())?;
        set_proof(
            m,
            u.clone(),
            v.clone(),
            ProofInfo::mk(u.clone(), k.clone(), h),
        )?;
        check_to_propagate(m, u.clone(), v.clone(), &k)?;
        check_to_propagate_via_zero(m, u.clone(), v.clone(), k.clone())?;
        update(m, u, v, k)?;
        propagate_pending(m)?;
    }
    Ok(())
}

/// `assertIneqTrue c e he`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.assertIneqTrue",
    boxed
)]
pub fn assert_ineq_true(m: &mut OrderM<'_>, c: Cnstr<Nat>, e: Expr, he: Expr) -> Res<()> {
    let c2 = c.clone();
    trace_order(m, CLS_ASSERT.get(), |m| cnstr_pp(m, &c2))?;
    let h = match c.h_q().get() {
        Some(h) => app_n(
            konst(EQ_MP.get()),
            [
                e.clone(),
                c.e().clone(),
                h.clone(),
                crate::meta::app_builder::exports::mk_of_eq_true_core_e(e.clone(), he),
            ],
        ),
        None => crate::meta::app_builder::exports::mk_of_eq_true_core_e(e, he),
    };
    let k = Weight::mk(c.k().clone(), matches!(c.kind(), CnstrKind::Lt));
    add_edge(m, c.u().clone(), c.v().clone(), k, h)
}

/// `assertIneqFalse c e he`: `¬ (u ≤ v + k)` (resp. `<`) in a linear preorder, as the reverse edge.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.assertIneqFalse",
    boxed
)]
pub fn assert_ineq_false(m: &mut OrderM<'_>, c: Cnstr<Nat>, e: Expr, he: Expr) -> Res<()> {
    if !is_linear_preorder(m)? {
        return Ok(());
    }
    let c2 = c.clone();
    trace_order(m, CLS_ASSERT.get(), |m| {
        let p = cnstr_pp(m, &c2)?;
        Ok(m!("¬ ", p))
    })?;
    let h = match c.h_q().get() {
        Some(h) => app_n(
            konst(EQ_MP_NOT.get()),
            [
                e.clone(),
                c.e().clone(),
                h.clone(),
                crate::meta::app_builder::exports::mk_of_eq_false_core_e(e.clone(), he),
            ],
        ),
        None => crate::meta::app_builder::exports::mk_of_eq_false_core_e(e, he),
    };
    let is_lt = matches!(c.kind(), CnstrKind::Lt);
    if is_ring(m)? {
        let decl = if is_lt {
            LE_OF_NOT_LT_K.get()
        } else {
            LT_OF_NOT_LE_K.get()
        };
        let h2 = crate::grind::order::proof::mk_linear_ord_ring_prefix(m, decl.clone())?;
        let mut k2 = c.k().neg();
        let eu = get_expr(m, c.u())?;
        let ev = get_expr(m, c.v())?;
        let refl = crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
            .get()
            .clone();
        let mut h = app_n(
            h2,
            [
                eu,
                ev,
                int_to_expr(c.k()),
                int_to_expr(&k2),
                refl.clone(),
                h,
            ],
        );
        let mut strict = !is_lt;
        if is_int(m)? && strict {
            let ev = get_expr(m, c.v())?;
            let eu = get_expr(m, c.u())?;
            let k3 = k2.sub(&Int::from_i64(1));
            h = app_n(
                konst(INT_LT.get()),
                [ev, eu, int_to_expr(&k2), int_to_expr(&k3), refl, h],
            );
            k2 = k3;
            strict = !strict;
        }
        return add_edge(m, c.v().clone(), c.u().clone(), Weight::mk(k2, strict), h);
    }
    if is_lt {
        let h2 = crate::grind::order::proof::mk_le_lt_linear_prefix(m, LE_OF_NOT_LT.get().clone())?;
        let eu = get_expr(m, c.u())?;
        let ev = get_expr(m, c.v())?;
        let h = app_n(h2, [eu, ev, h]);
        return add_edge(
            m,
            c.v().clone(),
            c.u().clone(),
            Weight::mk(Int::from_i64(0), false),
            h,
        );
    }
    if has_lt(m)? {
        let h2 = crate::grind::order::proof::mk_le_lt_linear_prefix(m, LT_OF_NOT_LE.get().clone())?;
        let eu = get_expr(m, c.u())?;
        let ev = get_expr(m, c.v())?;
        let h = app_n(h2, [eu, ev, h]);
        return add_edge(
            m,
            c.v().clone(),
            c.u().clone(),
            Weight::mk(Int::from_i64(0), true),
            h,
        );
    }
    let h2 = crate::grind::order::proof::mk_le_linear_prefix(m, LE_OF_NOT_LE.get().clone())?;
    let eu = get_expr(m, c.u())?;
    let ev = get_expr(m, c.v())?;
    let h = app_n(h2, [eu, ev, h]);
    add_edge(
        m,
        c.v().clone(),
        c.u().clone(),
        Weight::mk(Int::from_i64(0), false),
        h,
    )
}

/// `toExpr (k : Int)`.
fn int_to_expr(k: &Int) -> Expr {
    crate::sym::arith::to_expr::int_to_expr(k)
}

/// `getStructIdOf? e`.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.getStructIdOf?", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_struct_id_of_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Nat>> {
    let s = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_struct_id());
    Ok(LOption::from_option(
        map.find(&ExprPtr::mk(e.clone())).cloned(),
    ))
}

/// `propagateIneq e`: a decided inequality (or the original of an auxiliary one) asserted.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.propagateIneq",
    boxed
)]
pub fn propagate_ineq(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    match term_map(g)?.find(&ExprPtr::mk(e.clone())).cloned() {
        Some(entry) => propagate_ineq_go(g, e, entry.e().clone(), LOption::some(entry.h().clone())),
        None => propagate_ineq_go(g, e.clone(), e, LOption::none()),
    }
}

/// `propagateIneq.go e' he?`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.propagateIneq.go",
    boxed
)]
pub fn propagate_ineq_go(g: &mut GoalM<'_>, e: Expr, e2: Expr, he: LOption<Expr>) -> Res<()> {
    let Some(struct_id) = get_struct_id_of_q(g, &e2)?.get().cloned() else {
        return Ok(());
    };
    run(g, struct_id, |m| {
        let Some(c) = super::order_m::get_cnstr_q(m, &e2)?.get().cloned() else {
            return Ok(());
        };
        if crate::grind::goal_types::entry_is_eq_true(m.inner_mut(), e.clone())? {
            let mut h = crate::grind::goal_types::mk_eq_true_proof(m.inner_mut(), e.clone())?;
            if let Some(he) = he.get() {
                h = app_n(
                    konst(EQ_TRANS_TRUE_P.get()),
                    [e.clone(), e2.clone(), he.clone(), h],
                );
            }
            assert_ineq_true(m, c, e2, h)
        } else if crate::grind::goal_types::entry_is_eq_false(m.inner_mut(), e.clone())? {
            let mut h = crate::grind::goal_types::mk_eq_false_proof(m.inner_mut(), e.clone())?;
            if let Some(he) = he.get() {
                h = app_n(
                    konst(EQ_TRANS_FALSE_P.get()),
                    [e.clone(), e2.clone(), he.clone(), h],
                );
            }
            assert_ineq_false(m, c, e2, h)
        } else {
            Ok(())
        }
    })
}

/// `processNewEq a b`: an equality between order terms (through their auxiliary terms), as two
/// zero-weight edges.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.processNewEq", boxed)]
pub fn process_new_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    if a.ptr_eq(&b) {
        return Ok(());
    }
    let h = crate::grind::proof::mk_eq_proof(g, a.clone(), b.clone())?;
    let tm = term_map(g)?;
    let Some(ea) = tm.find(&ExprPtr::mk(a.clone())).cloned() else {
        return process_new_eq_go(g, a, b, h);
    };
    let Some(eb) = term_map(g)?.find(&ExprPtr::mk(b.clone())).cloned() else {
        return Ok(());
    };
    let (a2, h1, alpha) = (ea.e().clone(), ea.h().clone(), ea.u3b1().clone());
    let (b2, h2) = (eb.e().clone(), eb.h().clone());
    if lean_glue::instances::lean_expr_eqv(alpha.obj(), konst(INT.get()).obj()) {
        let h = app_n(
            konst(OF_NAT_EQ.get()),
            [a, b, a2.clone(), b2.clone(), h1, h2, h],
        );
        return process_new_eq_go(g, a2, b2, h);
    }
    let u = crate::meta::dec_level::exports::get_dec_level(meta(g), alpha.clone())?;
    let cls = Expr::app(
        Expr::r#const(NAT_CAST.get().clone(), List::from_vec(vec![u.clone()])),
        alpha.clone(),
    );
    let inst = crate::sym::synth_instance::synth_instance(sym(g), cls)?;
    let h = app_n(
        Expr::r#const(OF_NAT_CAST_EQ.get().clone(), List::from_vec(vec![u])),
        [alpha, inst, a, b, a2.clone(), b2.clone(), h1, h2, h],
    );
    process_new_eq_go(g, a2, b2, h)
}

/// `processNewEq.go a b h`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.processNewEq.go",
    boxed
)]
pub fn process_new_eq_go(g: &mut GoalM<'_>, a: Expr, b: Expr, h: Expr) -> Res<()> {
    let Some(id1) = get_struct_id_of_q(g, &a)?.get().cloned() else {
        return Ok(());
    };
    let Some(id2) = get_struct_id_of_q(g, &b)?.get().cloned() else {
        return Ok(());
    };
    if id1 != id2 {
        return Ok(());
    }
    run(g, id1, |m| {
        let (a2, b2) = (a.clone(), b.clone());
        trace(m.inner_mut(), CLS_ASSERT.get(), |_| {
            Ok(m!(a2.clone(), " = ", b2.clone()))
        })?;
        let u = get_node_id(m, a.clone())?;
        let v = get_node_id(m, b.clone())?;
        let zero = Weight::mk(Int::from_i64(0), false);
        let (h1, h2) = if is_ring(m)? {
            let p1 = crate::grind::order::proof::mk_ord_ring_prefix(m, LE_OF_EQ_1_K.get().clone())?;
            let h1 = app_n(p1, [a.clone(), b.clone(), h.clone()]);
            let p2 = crate::grind::order::proof::mk_ord_ring_prefix(m, LE_OF_EQ_2_K.get().clone())?;
            (h1, app_n(p2, [a.clone(), b.clone(), h.clone()]))
        } else {
            let p1 =
                crate::grind::order::proof::mk_le_preorder_prefix(m, LE_OF_EQ_1.get().clone())?;
            let h1 = app_n(p1, [a.clone(), b.clone(), h.clone()]);
            let p2 =
                crate::grind::order::proof::mk_le_preorder_prefix(m, LE_OF_EQ_2.get().clone())?;
            (h1, app_n(p2, [a.clone(), b.clone(), h.clone()]))
        };
        add_edge(m, u.clone(), v.clone(), zero.clone(), h1)?;
        add_edge(m, v, u, zero, h2)
    })
}

#[allow(dead_code)]
fn _level(_: Level) {}

/// `propagateLE` (`↓LE.le`): `propagateIneq`.
#[lean_obj::builtin_grind_propagator(
    "LE.le",
    decl = "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.propagateLE",
    lean_src = "Lean/Meta/Tactic/Grind/Order/Assert.lean:375",
    down
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.propagateLE",
    boxed
)]
pub fn propagate_le(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    propagate_ineq(g, e)
}

/// `propagateLT` (`↓LT.lt`): `propagateIneq`.
#[lean_obj::builtin_grind_propagator(
    "LT.lt",
    decl = "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.propagateLT",
    lean_src = "Lean/Meta/Tactic/Grind/Order/Assert.lean:376",
    down
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Assert.0.Lean.Meta.Grind.Order.propagateLT",
    boxed
)]
pub fn propagate_lt(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    propagate_ineq(g, e)
}
