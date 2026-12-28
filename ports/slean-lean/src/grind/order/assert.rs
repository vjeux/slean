//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Order/Assert.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): the
//! order solver's graph of the shortest paths `u -(k)-> v` (`u ≤ v + k`, or `<`), which each new edge brings up to date, the cycles that
//! can't be, and the truth values and equalities that it tells the core. The paths stand in the goal's store as [`super::store`] says.

use super::order_m::{
    cnstr_pp, expr_of, get_expr, get_node_id, get_prime, has_lt, is_int, is_linear_preorder,
    is_partial_order, is_ring, no_proof, run, told_pp,
};
use super::proof::{self, LE_LINEAR, LE_LT_LINEAR, LINEAR_ORD_RING, prefix};
use super::store::{CnstrRef, Paths, change, lean_weight, read};
use crate::grind::ac::proof::{app_n, rfl_true};
use crate::grind::goal_types::{
    already_internalized, is_eq_false, is_eq_true, is_eqv, is_inconsistent, push_eq, push_eq_false,
    push_eq_true,
};
use crate::grind::handles::{self, Res, meta, sym};
use crate::grind::meta_calls::infer_type;
use crate::m;
use crate::meta::app_builder::exports::{mk_of_eq_false_core_e, mk_of_eq_true_core_e};
use crate::sym::arith::to_expr::int_to_expr;
use lean_obj::{Int, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::order::types::{
    ProofInfo, ProofInfoApi, StateApi, TermMapEntry, TermMapEntryApi,
};
use lean_types::monad::{GoalM, OrderM};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_base::number::Integer;
use slean_meta_arena::grind::order::{Node, Step, Told, Weight, beats};
use slean_meta_arena::grind::shared::shared;
use slean_rt::containers::PersistentHashMapExt;
use std::cmp::Ordering;

names! {
    EQ_TRANS_TRUE = "Lean.Grind.Order.eq_trans_true";
    EQ_TRANS_FALSE = "Lean.Grind.Order.eq_trans_false";
    EQ_TRANS_TRUE_P = "Lean.Grind.Order.eq_trans_true'";
    EQ_TRANS_FALSE_P = "Lean.Grind.Order.eq_trans_false'";
    NAT_EQ = "Lean.Grind.Order.nat_eq";
    EQ_MP = "Lean.Grind.Order.eq_mp";
    EQ_MP_NOT = "Lean.Grind.Order.eq_mp_not";
    LE_OF_NOT_LT_K = "Lean.Grind.Order.le_of_not_lt_k";
    LT_OF_NOT_LE_K = "Lean.Grind.Order.lt_of_not_le_k";
    INT_LT = "Lean.Grind.Order.int_lt";
    LE_OF_NOT_LT = "Lean.Grind.Order.le_of_not_lt";
    LT_OF_NOT_LE = "Lean.Grind.Order.lt_of_not_le";
    LE_OF_NOT_LE = "Lean.Grind.Order.le_of_not_le";
    OF_NAT_EQ = "Lean.Grind.Order.of_nat_eq";
    OF_NAT_CAST_EQ = "Lean.Grind.Order.of_natCast_eq";
    NAT_CAST = "NatCast";
    LE_OF_EQ_1_K = "Lean.Grind.Order.le_of_eq_1_k";
    LE_OF_EQ_2_K = "Lean.Grind.Order.le_of_eq_2_k";
    LE_OF_EQ_1 = "Lean.Grind.Order.le_of_eq_1";
    LE_OF_EQ_2 = "Lean.Grind.Order.le_of_eq_2";
    INT = "Int";
    CLS_PROPAGATE = "grind.debug.order.propagate";
    CLS_CHECK_EQ_TRUE = "grind.debug.order.check_eq_true";
    CLS_CHECK_EQ_FALSE = "grind.debug.order.check_eq_false";
    CLS_ADD_EDGE = "grind.debug.order.add_edge";
    CLS_ASSERT = "grind.order.assert";
}

/// What a step takes in Lean, `n` heartbeats.
fn charge(n: usize) {
    slean_leanobj::abi::add_heartbeats(slean_meta_arena::beats::charged(n as u64));
}

fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `toExpr (k : Int)`
fn of_integer(k: &Integer) -> Expr {
    int_to_expr(&Int::from(k))
}

/// `trace[cls] msg`, the message made only where it's shown.
fn trace_order(
    m: &mut OrderM<'_>,
    cls: &Name,
    msg: impl FnOnce(&mut OrderM<'_>) -> Res<MessageData>,
) -> Res<()> {
    if !handles::is_tracing_enabled(m.inner_mut(), cls) {
        return Ok(());
    }
    let msg = msg(m)?;
    handles::trace(m.inner_mut(), cls, |_| Ok(msg))
}

/// `(← get').termMapInv.find? { expr := e }`: the term that `e` was made for, and the proof of it.
fn original(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<(Expr, Expr)>> {
    let s = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, Prod<Expr, Expr>>::cast_ref(s.term_map_inv());
    let found = map.find(&ExprPtr::mk(e.clone()));
    Ok(found.map(|p| (p.fst().clone(), p.snd().clone())))
}

/// `(← get').termMap.find? { expr := e }`
fn term_map_entry(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<TermMapEntry>> {
    let s = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, TermMapEntry>::cast_ref(s.term_map());
    Ok(map.find(&ExprPtr::mk(e.clone())).cloned())
}

/// `getProof u v`
fn last_step(m: &mut OrderM<'_>, u: Node, v: Node) -> Res<ProofInfo> {
    let (p, u, v) = read(m, |p| (p.proof_info(u, v), p.number(u), p.number(v)))?;
    p.map_or_else(|| no_proof(m, &u, &v), Ok)
}

/// `mkProofForPath u v`: the proof of the path from `u` to `v`, put together from its end.
fn mk_proof_for_path(m: &mut OrderM<'_>, u: Node, v: Node) -> Res<Expr> {
    let (from, to) = read(m, |p| (p.number(u), p.number(v)))?;
    let mut p = last_step(m, u, v)?;
    while p.w() != &from {
        let w = super::store::node(m, p.w())?;
        let before = last_step(m, u, w)?;
        p = proof::mk_trans(m, before, p, &to)?;
    }
    Ok(p.proof().clone())
}

/// `propagateEqTrue c e u v k k'` where `holds`, else `propagateEqFalse`: `e`, or the term that it was made for, is `True` or `False`.
pub(super) fn propagate(
    m: &mut OrderM<'_>,
    holds: bool,
    c: &CnstrRef,
    e: &Expr,
    [u, v]: [Node; 2],
    [k, k2]: [&Weight; 2],
) -> Res<()> {
    let kuv = mk_proof_for_path(m, u, v)?;
    let [u, v] = [expr_of(m, u)?, expr_of(m, v)?];
    let (k, k2) = (lean_weight(k), lean_weight(k2));
    let h = match holds {
        true => proof::mk_propagate_eq_true_proof(m, u, v, &k, kuv, &k2)?,
        false => proof::mk_propagate_eq_false_proof(m, u, v, &k, kuv, &k2)?,
    };
    push(m, holds, c, e, h)
}

/// `propagateSelfEqTrue c e` where `holds`, else `propagateSelfEqFalse`, of a constraint between a node and itself.
pub(super) fn propagate_self(m: &mut OrderM<'_>, holds: bool, c: &CnstrRef, e: &Expr) -> Res<()> {
    let (u, k) = (expr_of(m, c.u)?, lean_weight(&c.weight));
    let h = match holds {
        true => proof::mk_propagate_self_eq_true_proof(m, u, &k)?,
        false => proof::mk_propagate_self_eq_false_proof(m, u, &k)?,
    };
    push(m, holds, c, e, h)
}

/// What the constraint `c` is by `h`, said of the term `e` that it's for.
fn push(m: &mut OrderM<'_>, holds: bool, c: &CnstrRef, e: &Expr, mut h: Expr) -> Res<()> {
    let trans = if holds {
        &EQ_TRANS_TRUE
    } else {
        &EQ_TRANS_FALSE
    };
    let trans = || konst(trans.get());
    if let Some(he) = &c.h {
        h = app_n(trans(), [e.clone(), c.e.clone(), he.clone(), h]);
    }
    let mut e = e.clone();
    if let Some((of, he)) = original(m.inner_mut(), &e)? {
        h = app_n(trans(), [of.clone(), e, he, h]);
        e = of;
    }
    match holds {
        true => push_eq_true(m.inner_mut(), e, h),
        false => push_eq_false(m.inner_mut(), e, h),
    }
}

/// Whether the core has both terms and they aren't one yet.
fn are_apart(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<Option<bool>> {
    if !(already_internalized(g, a)? && already_internalized(g, b)?) {
        return Ok(None);
    }
    Ok(Some(!is_eqv(g, a, b)?))
}

/// `propagatePending`
fn propagate_pending(m: &mut OrderM<'_>) -> Res<()> {
    let told = change(m, |_, p| Ok(p.take_told()))?;
    for p in told.iter().rev() {
        let (u, v) = match p {
            Told::Eq(u, v) => (*u, *v),
            Told::Cnstr {
                holds,
                c,
                e,
                u,
                v,
                k,
                k2,
            } => {
                propagate(m, *holds, c, e, [*u, *v], [k, k2])?;
                continue;
            }
        };
        let (a, b) = (expr_of(m, u)?, expr_of(m, v)?);
        let are_equal = |m: &mut OrderM<'_>| -> Res<Expr> {
            let huv = mk_proof_for_path(m, u, v)?;
            let hvu = mk_proof_for_path(m, v, u)?;
            proof::mk_eq_proof_of_le_of_le(m, a.clone(), b.clone(), huv, hvu)
        };
        if are_apart(m.inner_mut(), &a, &b)? == Some(true) {
            let h = are_equal(m)?;
            push_eq(m.inner_mut(), a.clone(), b.clone(), h)?;
        }
        // (are they made for others?)
        let Some((a2, h1)) = original(m.inner_mut(), &a)? else {
            continue;
        };
        let Some((b2, h2)) = original(m.inner_mut(), &b)? else {
            continue;
        };
        if are_apart(m.inner_mut(), &a2, &b2)? == Some(true) {
            let h = are_equal(m)?;
            let ty = infer_type(meta(m.inner_mut()), a.clone())?;
            if lean_glue::instances::lean_expr_eqv(ty.obj(), konst(INT.get()).obj()) {
                let args = [a2.clone(), b2.clone(), a.clone(), b.clone(), h1, h2, h];
                let h = app_n(konst(NAT_EQ.get()), args);
                push_eq(m.inner_mut(), a2, b2, h)?;
            }
        }
    }
    Ok(())
}

/// `isAlreadyTrue e` where `holds`, else `isAlreadyFalse e`: of the term that `e` was made for, if it was.
fn is_told(m: &mut OrderM<'_>, holds: bool, e: &Expr) -> Res<bool> {
    let g = m.inner_mut();
    let of = original(g, e)?.map(|(of, _)| of);
    let e = of.as_ref().unwrap_or(e);
    if !already_internalized(g, e)? {
        return Ok(false);
    }
    match holds {
        true => is_eq_true(g, e),
        false => is_eq_false(g, e),
    }
}

/// `checkEqTrue u v k c e` where `holds`, for a constraint `c` between `u` and `v`; else `checkEqFalse u v k c e`, for one between `v` and
/// `u`: what the path from `u` to `v` of weight `k` says of it.
fn check_cnstr(
    m: &mut OrderM<'_>,
    p: &mut Paths,
    holds: bool,
    [u, v]: [Node; 2],
    k: &Weight,
    (c, e): &(CnstrRef, Expr),
) -> Res<()> {
    if is_told(m, holds, e)? {
        return Ok(());
    }
    let k2 = &c.weight;
    let (cls, sep) = match holds {
        true => (&CLS_CHECK_EQ_TRUE, ", "),
        false => (&CLS_CHECK_EQ_FALSE, " "),
    };
    trace_order(m, cls.get(), |m| {
        let [u, v] = ends(m, p, u, v)?;
        let of = ends(m, p, c.u, c.v)?;
        let c = cnstr_pp(c, of);
        let (k, k2) = (k.to_string(), k2.to_string());
        Ok(m!(u, ", ", v, ", ", k, ", ", k2, sep, c))
    })?;
    let says = match holds {
        true => k.compare(k2) != Ordering::Greater,
        false => k.plus(k2).is_neg(),
    };
    if !says {
        return Ok(());
    }
    let (c, e) = (CnstrRef::clone(c), e.clone());
    let (k, k2) = (k.clone(), k2.clone());
    tell(
        m,
        p,
        Told::Cnstr {
            holds,
            c,
            e,
            u,
            v,
            k,
            k2,
        },
    )
}

/// `pushToPropagate p`
fn tell(m: &mut OrderM<'_>, paths: &mut Paths, p: Told<Expr>) -> Res<()> {
    trace_order(m, CLS_PROPAGATE.get(), |m| {
        let (Told::Eq(u, v) | Told::Cnstr { u, v, .. }) = &p;
        Ok(told_pp(&p, ends(m, paths, *u, *v)?))
    })?;
    paths.tell(p);
    Ok(())
}

/// The terms of two nodes, while the paths are out of the goal.
fn ends(m: &mut OrderM<'_>, p: &Paths, u: Node, v: Node) -> Res<[Expr; 2]> {
    let [u, v] = [p.number(u), p.number(v)];
    Ok([get_expr(m, &u)?, get_expr(m, &v)?])
}

/// `checkEq u v k`: in a partial order, paths of weight 0 both ways make two nodes equal.
fn check_eq(m: &mut OrderM<'_>, p: &mut Paths, [u, v]: [Node; 2], k: &Weight) -> Res<()> {
    if u == v || !is_partial_order(m)? || !k.is_zero() {
        return Ok(());
    }
    if !p.dist(v, u).is_some_and(|k| k.is_zero()) {
        return Ok(());
    }
    let [a, b] = ends(m, p, u, v)?;
    let g = m.inner_mut();
    let is_new = match are_apart(g, &a, &b)? {
        Some(is_new) => is_new,
        // (are they made for others?)
        None => {
            let Some((a, _)) = original(g, &a)? else {
                return Ok(());
            };
            let Some((b, _)) = original(g, &b)? else {
                return Ok(());
            };
            are_apart(g, &a, &b)? == Some(true)
        }
    };
    match is_new {
        true => tell(m, p, Told::Eq(u, v)),
        false => Ok(()),
    }
}

/// `checkToPropagate u v k`
fn check_to_propagate(m: &mut OrderM<'_>, p: &mut Paths, [u, v]: [Node; 2], k: &Weight) -> Res<()> {
    let (there, back) = (p.cnstrs_of(u, v), p.cnstrs_of(v, u));
    let n = [&there, &back].into_iter().flatten().map(|cs| cs.len());
    charge(beats::PATH + beats::CONSTRAINT * n.sum::<usize>());
    for of in there.iter().flat_map(|cs| cs.iter().rev()) {
        check_cnstr(m, p, true, [u, v], k, of)?;
    }
    for of in back.iter().flat_map(|cs| cs.iter().rev()) {
        check_cnstr(m, p, false, [u, v], k, of)?;
    }
    check_eq(m, p, [u, v], k)
}

/// `updateIfShorter u v k w`: the path from `u` over `w` to `v`, of weight `k`, where it's shorter than the one that's known. (Its last
/// step is that of the path from `w`.)
fn update_if_shorter(
    m: &mut OrderM<'_>,
    p: &mut Paths,
    [u, v]: [Node; 2],
    k: Weight,
    w: Node,
) -> Res<()> {
    if !p.is_shorter(u, v, &k) {
        return Ok(());
    }
    p.set_dist(u, v, k.clone());
    let Some(last) = p.proof(w, v) else {
        return no_proof(m, &p.number(w), &p.number(v));
    };
    p.set_proof(u, v, last);
    check_to_propagate(m, p, [u, v], &k)
}

/// `addEdge.update`: the paths over the new edge from `u` to `v`. One from `i` to `j` gets shorter only where those from `i` to `v` and from
/// `u` to `j` do, so only these nodes are combined.
fn update(m: &mut OrderM<'_>, p: &mut Paths, [u, v]: [Node; 2], k: &Weight) -> Res<()> {
    let (targets, sources) = (p.targets(v), p.sources(u));
    charge(beats::LOOKED_AT * (targets.len() + sources.len()));
    let targets: Vec<(Node, &Weight)> = (targets.iter())
        .filter(|(j, k2)| p.is_shorter(u, *j, &k.plus(k2)))
        .collect();
    let sources: Vec<(Node, &Weight)> = (sources.iter())
        .filter(|(i, k1)| p.is_shorter(*i, v, &k1.plus(k)))
        .collect();
    for &(j, k2) in &targets {
        update_if_shorter(m, p, [u, j], k.plus(k2), v)?;
    }
    for (i, k1) in sources {
        let k = k1.plus(k);
        update_if_shorter(m, p, [i, v], k.clone(), u)?;
        charge(beats::LOOKED_AT * (1 + targets.len()));
        for &(j, k2) in &targets {
            update_if_shorter(m, p, [i, j], k.plus(k2), v)?;
        }
    }
    Ok(())
}

/// `addEdge u v k h`: the edge from `u` to `v` of weight `k`, with its proof `h`.
pub(super) fn add_edge(m: &mut OrderM<'_>, u: Node, v: Node, k: &Weight, h: Expr) -> Res<()> {
    charge(beats::EDGE);
    if is_inconsistent(m.inner_mut())? {
        return Ok(());
    }
    if u == v {
        if k.is_neg() {
            let u = expr_of(m, u)?;
            let h = proof::mk_self_unsat_proof(m, u, &lean_weight(k), h)?;
            crate::grind::types_misc::close_goal(m.inner_mut(), h)?;
        }
        return Ok(());
    }
    trace_order(m, CLS_ADD_EDGE.get(), |m| {
        let [u, v] = [expr_of(m, u)?, expr_of(m, v)?];
        Ok(m!(u, ", ", v, ", ", k.to_string()))
    })?;
    if let Some(back) = read(m, |p| p.dist(v, u))?.filter(|back| k.plus(back).is_neg()) {
        // `setUnsat`
        let hvu = mk_proof_for_path(m, v, u)?;
        let [u, v] = [expr_of(m, u)?, expr_of(m, v)?];
        let h = proof::mk_unsat_proof(m, u, v, &lean_weight(k), h, &lean_weight(&back), hvu)?;
        return crate::grind::types_misc::close_goal(m.inner_mut(), h);
    }
    let is_new = change(m, |m, p| {
        if !p.is_shorter(u, v, k) {
            return Ok(false);
        }
        p.set_dist(u, v, k.clone());
        let step = Step {
            w: u,
            k: k.clone(),
            proof: h,
        };
        p.set_proof(u, v, shared(step));
        check_to_propagate(m, p, [u, v], k)?;
        update(m, p, [u, v], k)?;
        Ok(true)
    })?;
    match is_new {
        true => propagate_pending(m),
        false => Ok(()),
    }
}

/// `assertIneqTrue c e he` where `holds`, else `assertIneqFalse c e he`, which only a linear order goes by: there the constraint stands
/// turned round.
fn assert_ineq(m: &mut OrderM<'_>, holds: bool, c: &CnstrRef, e: Expr, he: Expr) -> Res<()> {
    if !holds && !is_linear_preorder(m)? {
        return Ok(());
    }
    trace_order(m, CLS_ASSERT.get(), |m| {
        let c = cnstr_pp(c, [expr_of(m, c.u)?, expr_of(m, c.v)?]);
        Ok(if holds { c } else { m!("¬ ", c) })
    })?;
    let mut h = match holds {
        true => mk_of_eq_true_core_e(e.clone(), he),
        false => mk_of_eq_false_core_e(e.clone(), he),
    };
    if let Some(he) = &c.h {
        let mp = if holds { &EQ_MP } else { &EQ_MP_NOT };
        h = app_n(konst(mp.get()), [e, c.e.clone(), he.clone(), h]);
    }
    if holds {
        return add_edge(m, c.u, c.v, &c.weight, h);
    }
    let is_lt = c.weight.strict();
    if !is_ring(m)? {
        let (name, with, strict) = match is_lt {
            true => (&LE_OF_NOT_LT, LE_LT_LINEAR, false),
            false if has_lt(m)? => (&LT_OF_NOT_LE, LE_LT_LINEAR, true),
            false => (&LE_OF_NOT_LE, LE_LINEAR, false),
        };
        let of = prefix(m, name.get(), with)?;
        let h = app_n(of, [expr_of(m, c.u)?, expr_of(m, c.v)?, h]);
        return add_edge(m, c.v, c.u, &Weight::new(Integer::ZERO, strict), h);
    }
    let name = if is_lt {
        &LE_OF_NOT_LT_K
    } else {
        &LT_OF_NOT_LE_K
    };
    let of = prefix(m, name.get(), LINEAR_ORD_RING)?;
    let (k, mut k2, mut strict) = (c.weight.k(), -c.weight.k(), !is_lt);
    let [u, v] = [expr_of(m, c.u)?, expr_of(m, c.v)?];
    let ks = [&k, &k2].map(of_integer);
    let mut h = app_n(of, [u, v].into_iter().chain(ks).chain([rfl_true(), h]));
    if is_int(m)? && strict {
        let k3 = &k2 - Integer::ONE;
        let [v, u] = [expr_of(m, c.v)?, expr_of(m, c.u)?];
        let ks = [&k2, &k3].map(of_integer);
        let args = [v, u].into_iter().chain(ks).chain([rfl_true(), h]);
        h = app_n(konst(INT_LT.get()), args);
        (k2, strict) = (k3, false);
    }
    add_edge(m, c.v, c.u, &Weight::new(k2, strict), h)
}

/// `getStructIdOf? e`
fn struct_id_of(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<Nat>> {
    let s = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_struct_id());
    Ok(map.find(&ExprPtr::mk(e.clone())).cloned())
}

/// `propagateIneq e`: what the core says of an inequality, or of the one that was made for it, goes into the graph.
fn propagate_ineq(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let made = term_map_entry(g, &e)?.map(|t| (t.e().clone(), t.h().clone()));
    let e2 = made.as_ref().map_or(&e, |(e2, _)| e2).clone();
    let Some(id) = struct_id_of(g, &e2)? else {
        return Ok(());
    };
    run(g, id, |m| {
        let Some(c) = read(m, |p| p.cnstr(&e2).cloned())? else {
            return Ok(());
        };
        let g = m.inner_mut();
        let (holds, mut h, trans) = if is_eq_true(g, &e)? {
            let h = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
            (true, h, &EQ_TRANS_TRUE_P)
        } else if is_eq_false(g, &e)? {
            let h = crate::grind::goal_types::mk_eq_false_proof(g, e.clone())?;
            (false, h, &EQ_TRANS_FALSE_P)
        } else {
            return Ok(());
        };
        if let Some((_, he)) = &made {
            h = app_n(konst(trans.get()), [e, e2.clone(), he.clone(), h]);
        }
        assert_ineq(m, holds, &c, e2, h)
    })
}

/// `processNewEq a b`: two terms of an order that are equal now, or the ones that were made for them, as two edges of weight 0.
#[lean_obj::lean_export("Lean.Meta.Grind.Order.processNewEq", boxed)]
pub fn process_new_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    if a.ptr_eq(&b) {
        return Ok(());
    }
    let h = crate::grind::proof::mk_eq_proof(g, a.clone(), b.clone())?;
    let Some(ea) = term_map_entry(g, &a)? else {
        return process_new_eq_go(g, a, b, h);
    };
    let Some(eb) = term_map_entry(g, &b)? else {
        return Ok(());
    };
    let (a2, h1, alpha) = (ea.e().clone(), ea.h().clone(), ea.u3b1().clone());
    let (b2, h2) = (eb.e().clone(), eb.h().clone());
    let args = [a, b, a2.clone(), b2.clone(), h1, h2, h];
    if lean_glue::instances::lean_expr_eqv(alpha.obj(), konst(INT.get()).obj()) {
        let h = app_n(konst(OF_NAT_EQ.get()), args);
        return process_new_eq_go(g, a2, b2, h);
    }
    let u = crate::meta::dec_level::get_dec_level(meta(g), &alpha)?;
    let us = List::from_vec(vec![u]);
    let cls = Expr::r#const(NAT_CAST.get().clone(), us.clone());
    let cls = Expr::app(cls, alpha.clone());
    let inst = crate::sym::synth_instance::synth_instance(sym(g), cls)?;
    let of = Expr::r#const(OF_NAT_CAST_EQ.get().clone(), us);
    let h = app_n(of, [alpha, inst].into_iter().chain(args));
    process_new_eq_go(g, a2, b2, h)
}

/// `processNewEq.go a b h`
fn process_new_eq_go(g: &mut GoalM<'_>, a: Expr, b: Expr, h: Expr) -> Res<()> {
    let Some(id) = struct_id_of(g, &a)? else {
        return Ok(());
    };
    if struct_id_of(g, &b)?.as_ref() != Some(&id) {
        return Ok(());
    }
    run(g, id, |m| {
        trace_order(m, CLS_ASSERT.get(), |_| Ok(m!(a.clone(), " = ", b.clone())))?;
        let u = get_node_id(m, a.clone())?;
        let v = get_node_id(m, b.clone())?;
        let (u, v) = (super::store::node(m, &u)?, super::store::node(m, &v)?);
        let (names, with) = match is_ring(m)? {
            true => ([&LE_OF_EQ_1_K, &LE_OF_EQ_2_K], proof::ORD_RING),
            false => ([&LE_OF_EQ_1, &LE_OF_EQ_2], proof::PREORDER),
        };
        let args = || [a.clone(), b.clone(), h.clone()];
        let h1 = app_n(prefix(m, names[0].get(), with)?, args());
        let h2 = app_n(prefix(m, names[1].get(), with)?, args());
        add_edge(m, u, v, &Weight::ZERO, h1)?;
        add_edge(m, v, u, &Weight::ZERO, h2)
    })
}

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
