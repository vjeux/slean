//! Ports of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/LinearM.lean` and
//! `src/Lean/Meta/Tactic/Grind/Arith/Linear/Util.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): linarith's state, its
//! per-structure records (`LinearM` reads the structure id), instance getters, the candidate
//! assignment's evaluation of polynomials, and the variable occurrence and elimination helpers.
//! The type-class instances (`MonadCanon`/`MonadRing`/`MonadGetVar` for `LinearM`) and the
//! generic getters (`getLtFn`, `getLeFn`) stay Lean's.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::core::rt::message::indent_expr;
use crate::grind::handles::{Res, panic_m, report_issue, throw_error};
use crate::m;
use lean_obj::closure::Closure;
use lean_obj::monad::MonadHandle;
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::init::data::rat::basic::Rat;
use lean_types::init::grind::ordered::linarith::{Poly, PolyView};
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::linear::linear_m::Context;
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstr, EqCnstr, IneqCnstr, State, Struct,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, LinearM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_init::arith::init::data::rat::basic as rat;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt, TreeSetExt};

const OUT_OF_BOUNDS: &str = "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds";

fn ext_id() -> usize {
    crate::lean_globals::lean::meta::tactic::grind::arith::linear::types::LINEAR_EXT
        .get()
        .id()
        .to_small()
        .unwrap_or(usize::MAX)
}

/// `get'`: linarith's state in the goal (`linearExt.getState`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.get'", boxed, red_arg(x0 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn get_prime(g: &mut GoalM<'_>) -> Res<State> {
    let id = ext_id();
    let s = g.with_state(|goal| goal.to_goal_state().sstates().get(id).cloned());
    match s {
        Some(s) => Ok(State::from_obj(s)),
        None => panic_m(OUT_OF_BOUNDS),
    }
}

/// `modify' f` (`linearExt.modifyState f`).
pub fn modify_with(g: &mut GoalM<'_>, f: impl FnOnce(State) -> State) {
    let id = ext_id();
    crate::grind::goal_types::modify_solver_state(g, id, |s| f(State::from_obj(s)).into_obj());
}

/// `modify' f` with a Lean closure `f`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.modify'", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn modify_prime(g: &mut GoalM<'_>, f: Obj) -> Res<()> {
    let f = Closure::from_obj(f);
    modify_with(g, |s| State::from_obj(f.apply1(s.into_obj())));
    Ok(())
}

/// `LinearM.run structId x`.
pub fn run<R>(
    g: &mut GoalM<'_>,
    struct_id: Nat,
    x: impl FnOnce(&mut LinearM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = Context::mk(struct_id);
    let mut m = LinearM::new(&ctx, g.reborrow());
    x(&mut m)
}

/// `getStructId`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getStructId", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_struct_id(m: &mut LinearM<'_>) -> Res<Nat> {
    Ok(m.ctx().struct_id().clone())
}

/// `LinearM.getStruct`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.LinearM.getStruct", boxed)]
pub fn get_struct(m: &mut LinearM<'_>) -> Res<Struct> {
    let s = get_prime(m.inner_mut())?;
    let i = m.ctx().struct_id().to_small().unwrap_or(usize::MAX);
    match s.structs().get(i) {
        Some(st) => Ok(st.clone()),
        None => throw_error(
            m.inner_mut(),
            m!("`grind` internal error, invalid structure id"),
        ),
    }
}

/// `modifyStruct f` (`structs.modify structId f`).
pub fn modify_struct_with(m: &mut LinearM<'_>, f: impl FnOnce(Struct) -> Struct) {
    let i = m.ctx().struct_id().to_small().unwrap_or(usize::MAX);
    modify_with(m.inner_mut(), move |s| {
        let mut structs: Vec<Struct> = s.structs().iter().cloned().collect();
        let s = s.with_structs(LArray::new());
        if i < structs.len() {
            let cur = structs[i].clone();
            structs[i] = f(cur);
        }
        s.with_structs(LArray::from_vec(structs))
    });
}

/// `modifyStruct f` with a Lean closure `f`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.modifyStruct", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn modify_struct(m: &mut LinearM<'_>, f: Obj) -> Res<()> {
    let f = Closure::from_obj(f);
    modify_struct_with(m, |s| Struct::from_obj(f.apply1(s.into_obj())));
    Ok(())
}

fn throw_not_ring<T>(m: &mut LinearM<'_>) -> Res<T> {
    throw_error(
        m.inner_mut(),
        m!("`grind linarith` internal error, structure is not a ring"),
    )
}

/// An optional instance of the structure, or the error naming what is missing.
fn inst(m: &mut LinearM<'_>, get: impl FnOnce(&Struct) -> LOption<Expr>, msg: &str) -> Res<Expr> {
    let s = get_struct(m)?;
    match get(&s).get() {
        Some(e) => Ok(e.clone()),
        None => throw_error(m.inner_mut(), m!(msg.to_string())),
    }
}

/// `getZero`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getZero", boxed)]
pub fn get_zero(m: &mut LinearM<'_>) -> Res<Expr> {
    Ok(get_struct(m)?.zero().clone())
}

/// `getOne`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getOne", boxed)]
pub fn get_one(m: &mut LinearM<'_>) -> Res<Expr> {
    let s = get_struct(m)?;
    match s.one_q().get() {
        Some(e) => Ok(e.clone()),
        None => throw_not_ring(m),
    }
}

/// `isCommRing`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isCommRing", boxed)]
pub fn is_comm_ring(m: &mut LinearM<'_>) -> Res<bool> {
    Ok(get_struct(m)?.ring_id_q().get().is_some())
}

/// `isOrderedCommRing`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isOrderedCommRing", boxed)]
pub fn is_ordered_comm_ring(m: &mut LinearM<'_>) -> Res<bool> {
    Ok(is_comm_ring(m)? && get_struct(m)?.ordered_ring_inst_q().get().is_some())
}

/// `isLinearOrder`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isLinearOrder", boxed)]
pub fn is_linear_order(m: &mut LinearM<'_>) -> Res<bool> {
    Ok(get_struct(m)?.is_linear_inst_q().get().is_some())
}

/// `hasNoNatZeroDivisors`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.hasNoNatZeroDivisors", boxed)]
pub fn has_no_nat_zero_divisors(m: &mut LinearM<'_>) -> Res<bool> {
    Ok(get_struct(m)?.no_nat_div_inst_q().get().is_some())
}

/// `getTermStructId? e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getTermStructId?", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn get_term_struct_id_q(g: &mut GoalM<'_>, e: &Expr) -> Res<LOption<Nat>> {
    let s = get_prime(g)?;
    let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_struct_id());
    Ok(LOption::from_option(
        map.find(&ExprPtr::mk(e.clone())).cloned(),
    ))
}

/// `setTermStructId e`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.setTermStructId", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn set_term_struct_id(m: &mut LinearM<'_>, e: Expr) -> Res<()> {
    let id = get_struct_id(m)?;
    if let Some(id2) = get_term_struct_id_q(m.inner_mut(), &e)?.get().cloned() {
        if id2 != id {
            report_issue(
                m.inner_mut(),
                m!(
                    "expression in two different structure in linarith module",
                    indent_expr(&e)
                ),
            )?;
        }
        return Ok(());
    }
    modify_with(m.inner_mut(), move |s| {
        let map = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.expr_to_struct_id())
            .clone()
            .insert(ExprPtr::mk(e.clone()), id.clone());
        let entries = PersistentArray::<Prod<Expr, Nat>>::cast_ref(s.expr_to_struct_id_entries())
            .clone()
            .push(Prod::new(e, id));
        s.with_expr_to_struct_id(map.into_obj())
            .with_expr_to_struct_id_entries(entries.into_obj())
    });
    Ok(())
}

/// `getNoNatDivInst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getNoNatDivInst", boxed)]
pub fn get_no_nat_div_inst(m: &mut LinearM<'_>) -> Res<Expr> {
    inst(
        m,
        |s| s.no_nat_div_inst_q().clone(),
        "`grind linarith` internal error, structure does not implement `NoNatZeroDivisors`",
    )
}

/// `getLEInst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getLEInst", boxed)]
pub fn get_le_inst(m: &mut LinearM<'_>) -> Res<Expr> {
    inst(
        m,
        |s| s.le_inst_q().clone(),
        "`grind linarith` internal error, structure does not support LE",
    )
}

/// `getLTInst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getLTInst", boxed)]
pub fn get_lt_inst(m: &mut LinearM<'_>) -> Res<Expr> {
    inst(
        m,
        |s| s.lt_inst_q().clone(),
        "`grind linarith` internal error, structure does not support LT",
    )
}

/// `getLawfulOrderLTInst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getLawfulOrderLTInst", boxed)]
pub fn get_lawful_order_lt_inst(m: &mut LinearM<'_>) -> Res<Expr> {
    inst(
        m,
        |s| s.lawful_order_lt_inst_q().clone(),
        "`grind linarith` internal error, structure does not have a lawful LT instance",
    )
}

/// `getIsPreorderInst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getIsPreorderInst", boxed)]
pub fn get_is_preorder_inst(m: &mut LinearM<'_>) -> Res<Expr> {
    inst(
        m,
        |s| s.is_preorder_inst_q().clone(),
        "`grind linarith` internal error, structure is not a preorder",
    )
}

/// `getOrderedAddInst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getOrderedAddInst", boxed)]
pub fn get_ordered_add_inst(m: &mut LinearM<'_>) -> Res<Expr> {
    inst(
        m,
        |s| s.ordered_add_inst_q().clone(),
        "`grind linarith` internal error, structure is not an ordered module",
    )
}

/// `isOrderedAdd`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.isOrderedAdd", boxed)]
pub fn is_ordered_add(m: &mut LinearM<'_>) -> Res<bool> {
    Ok(get_struct(m)?.ordered_add_inst_q().get().is_some())
}

/// `getIsLinearOrderInst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getIsLinearOrderInst", boxed)]
pub fn get_is_linear_order_inst(m: &mut LinearM<'_>) -> Res<Expr> {
    inst(
        m,
        |s| s.is_linear_inst_q().clone(),
        "`grind linarith` internal error, structure is not a linear order",
    )
}

/// `getRingInst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getRingInst", boxed)]
pub fn get_ring_inst(m: &mut LinearM<'_>) -> Res<Expr> {
    inst(
        m,
        |s| s.ring_inst_q().clone(),
        "`grind linarith` internal error, structure is not a ring",
    )
}

/// `getCommRingInst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getCommRingInst", boxed)]
pub fn get_comm_ring_inst(m: &mut LinearM<'_>) -> Res<Expr> {
    inst(
        m,
        |s| s.comm_ring_inst_q().clone(),
        "`grind linarith` internal error, structure is not a commutative ring",
    )
}

/// `getOrderedRingInst`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getOrderedRingInst", boxed)]
pub fn get_ordered_ring_inst(m: &mut LinearM<'_>) -> Res<Expr> {
    inst(
        m,
        |s| s.ordered_ring_inst_q().clone(),
        "`grind linarith` internal error, structure is not an ordered ring",
    )
}

fn assignment(s: &Struct) -> &PersistentArray<Rat> {
    PersistentArray::cast_ref(s.assignment())
}

/// `Poly.eval? p`: `p`'s value under the candidate assignment, `none` past its end.
pub fn poly_eval_q(m: &mut LinearM<'_>, p: &Poly) -> Res<LOption<Rat>> {
    let s = get_struct(m)?;
    let a = assignment(&s);
    let mut v = rat::of_int(Int::from_i64(0));
    let mut p = p;
    loop {
        match p.view() {
            PolyView::Nil => return Ok(LOption::some(v)),
            PolyView::Add { k, v: x, p: q } => {
                let Some(ax) = x.to_small().and_then(|i| a.get(i)) else {
                    return Ok(LOption::none());
                };
                let kx = rat::mul(&rat::of_int(k.clone()), ax.clone());
                v = rat::add(v, kx);
                p = q;
            }
            PolyView::_Phantom(..) => return Ok(LOption::none()),
        }
    }
}

fn to_lbool(b: bool) -> LBool {
    if b { LBool::True } else { LBool::False }
}

/// `IneqCnstr.satisfied c`.
pub fn ineq_cnstr_satisfied(m: &mut LinearM<'_>, c: &IneqCnstr) -> Res<LBool> {
    let Some(v) = poly_eval_q(m, c.p())?.get().cloned() else {
        return Ok(LBool::Undef);
    };
    let zero = rat::of_int(Int::from_i64(0));
    Ok(to_lbool(if c.strict() {
        rat::inst_decidable_lt(v, zero)
    } else {
        rat::inst_decidable_le(v, zero)
    }))
}

/// `DiseqCnstr.satisfied c`.
pub fn diseq_cnstr_satisfied(m: &mut LinearM<'_>, c: &DiseqCnstr) -> Res<LBool> {
    let Some(v) = poly_eval_q(m, c.p())?.get().cloned() else {
        return Ok(LBool::Undef);
    };
    Ok(to_lbool(
        !::lean_types::init::data::rat::basic::inst_decidable_eq_rat_dec_eq::<
            crate::data::derive_rt::Rt,
        >(&v, &rat::of_int(Int::from_i64(0))),
    ))
}

/// `resetAssignmentFrom x`: the assignment shrunk to its first `x` values.
pub fn reset_assignment_from(m: &mut LinearM<'_>, x: &Nat) -> Res<()> {
    let n = x.clone();
    modify_struct_with(m, move |s| {
        // `shrink` (Arith/Util.lean): popped down to `x` values.
        let a = crate::grind::arith::util::shrink(assignment(&s).clone().into_obj(), &n);
        s.with_assignment(a)
    });
    Ok(())
}

fn parr_at<T: Value>(a: &PersistentArray<T>, x: &Nat) -> Res<T> {
    match x.to_small().and_then(|i| a.get(i)) {
        Some(v) => Ok(v.clone()),
        None => panic_m(OUT_OF_BOUNDS),
    }
}

/// `getVar x`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getVar", boxed)]
pub fn get_var(m: &mut LinearM<'_>, x: &Nat) -> Res<Expr> {
    let s = get_struct(m)?;
    parr_at(PersistentArray::<Expr>::cast_ref(s.vars()), x)
}

/// `inconsistent`: the goal or the structure has a conflict.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.inconsistent", boxed)]
pub fn inconsistent(m: &mut LinearM<'_>) -> Res<bool> {
    if crate::grind::goal_types::is_inconsistent(m.inner_mut())? {
        return Ok(true);
    }
    Ok(get_struct(m)?.conflict_q().get().is_some())
}

/// `eliminated x`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.eliminated", boxed)]
pub fn eliminated(m: &mut LinearM<'_>, x: &Nat) -> Res<bool> {
    let s = get_struct(m)?;
    Ok(parr_at(
        PersistentArray::<LOption<EqCnstr>>::cast_ref(s.elim_eqs()),
        x,
    )?
    .get()
    .is_some())
}

/// `getOccursOf x`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getOccursOf", boxed)]
pub fn get_occurs_of(m: &mut LinearM<'_>, x: &Nat) -> Res<TreeSet<Nat>> {
    let s = get_struct(m)?;
    parr_at(PersistentArray::<TreeSet<Nat>>::cast_ref(s.occurs()), x)
}

fn nat_cmp(a: &Nat, b: &Nat) -> std::cmp::Ordering {
    a.cmp(b)
}

/// `addOcc x y`.
pub fn add_occ(m: &mut LinearM<'_>, x: &Nat, y: &Nat) -> Res<()> {
    if get_occurs_of(m, x)?.contains(nat_cmp, y) {
        return Ok(());
    }
    let (x, y) = (x.clone(), y.clone());
    modify_struct_with(m, move |s| {
        let occ = PersistentArray::<TreeSet<Nat>>::cast_ref(s.occurs()).clone();
        let occ = match x.to_small().and_then(|i| occ.get(i).cloned()) {
            Some(ys) => crate::data::data::persistent_array::set(occ, &x, ys.insert(nat_cmp, y)),
            None => occ,
        };
        s.with_occurs(occ.into_obj())
    });
    Ok(())
}

/// `Poly.updateOccs p`: every other variable of `p` records an occurrence of its leading one.
pub fn poly_update_occs(m: &mut LinearM<'_>, p: &Poly) -> Res<()> {
    let PolyView::Add { v: y, p: rest, .. } = p.view() else {
        return throw_error(
            m.inner_mut(),
            m!("`grind linarith` internal error, unexpected constant polynomial"),
        );
    };
    let y = y.clone();
    let mut p = rest.clone();
    while let PolyView::Add { v: x, p: q, .. } = p.view() {
        let (x, q) = (x.clone(), q.clone());
        add_occ(m, &x, &y)?;
        p = q;
    }
    Ok(())
}

/// `Poly.findVarToSubst p`: the first variable of `p` with an elimination equation.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.findVarToSubst", boxed)]
pub fn poly_find_var_to_subst(
    m: &mut LinearM<'_>,
    p: &Poly,
) -> Res<LOption<Prod<Int, Prod<Nat, EqCnstr>>>> {
    let s = get_struct(m)?;
    let elim = PersistentArray::<LOption<EqCnstr>>::cast_ref(s.elim_eqs());
    let mut p = p;
    loop {
        match p.view() {
            PolyView::Add { k, v: x, p: q } => {
                if let Some(c) = parr_at(elim, x)?.get() {
                    return Ok(LOption::some(Prod::new(
                        k.clone(),
                        Prod::new(x.clone(), c.clone()),
                    )));
                }
                p = q;
            }
            _ => return Ok(LOption::none()),
        }
    }
}

/// `Poly.gcdCoeffsAux p k`.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.gcdCoeffsAux", boxed)]
pub fn poly_gcd_coeffs_aux(p: &Poly, k: Nat) -> Nat {
    let mut k = k;
    let mut p = p;
    while let PolyView::Add { k: k2, p: q, .. } = p.view() {
        // `Int.gcd k' k` is `k'.natAbs.gcd k`.
        k = k2.gcd(&k.to_int());
        p = q;
    }
    k
}

/// `Poly.gcdCoeffs p`.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.gcdCoeffs", boxed)]
pub fn poly_gcd_coeffs(p: &Poly) -> Nat {
    match p.view() {
        PolyView::Add { k, p, .. } => poly_gcd_coeffs_aux(p, k.nat_abs()),
        _ => Nat::small(1),
    }
}

/// `Poly.div p k`: each coefficient divided by `k` (`Int.div`, rounding toward zero).
pub fn poly_div(p: &Poly, k: &Int) -> Poly {
    match p.view() {
        // `/` on `Int` is `Int.ediv`.
        PolyView::Add { k: a, v: x, p: q } => Poly::add(a.ediv(k), x.clone(), poly_div(q, k)),
        _ => Poly::nil(),
    }
}

/// `Poly.pickVarToElim? p`: a unit-coefficient variable, else one with the smallest coefficient.
pub fn poly_pick_var_to_elim_q(p: &Poly) -> LOption<Prod<Int, Nat>> {
    match p.view() {
        PolyView::Add { k, v: x, p: q } => {
            let r = pick_go(k.clone(), x.clone(), q);
            LOption::some(Prod::new(r.0, r.1))
        }
        _ => LOption::none(),
    }
}

/// `Poly.pickVarToElim?.go k x p`.
fn pick_go(k: Int, x: Nat, p: &Poly) -> (Int, Nat) {
    let (mut k, mut x, mut p) = (k, x, p);
    loop {
        if k == Int::from_i64(1) || k == Int::from_i64(-1) {
            return (k, x);
        }
        match p.view() {
            PolyView::Add { k: k2, v: x2, p: q } => {
                if k2.nat_abs() < k.nat_abs() {
                    k = k2.clone();
                    x = x2.clone();
                }
                p = q;
            }
            _ => return (k, x),
        }
    }
}

/// `IneqCnstr.satisfied`'s C entry signature (`c` owned).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.IneqCnstr.satisfied", boxed, ret_repr = u8)]
pub fn entry_ineq_cnstr_satisfied(m: &mut LinearM<'_>, c: IneqCnstr) -> Res<LBool> {
    ineq_cnstr_satisfied(m, &c)
}

/// `DiseqCnstr.satisfied`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.DiseqCnstr.satisfied", boxed, ret_repr = u8)]
pub fn entry_diseq_cnstr_satisfied(m: &mut LinearM<'_>, c: DiseqCnstr) -> Res<LBool> {
    diseq_cnstr_satisfied(m, &c)
}

/// `resetAssignmentFrom`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.resetAssignmentFrom", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_reset_assignment_from(m: &mut LinearM<'_>, x: Nat) -> Res<()> {
    reset_assignment_from(m, &x)
}

/// `addOcc`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.addOcc", boxed)]
pub fn entry_add_occ(m: &mut LinearM<'_>, x: Nat, y: Nat) -> Res<()> {
    add_occ(m, &x, &y)
}

/// `Poly.eval?`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.eval?", boxed)]
pub fn entry_poly_eval_q(m: &mut LinearM<'_>, p: Poly) -> Res<LOption<Rat>> {
    poly_eval_q(m, &p)
}

/// `Poly.updateOccs`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.updateOccs", boxed)]
pub fn entry_poly_update_occs(m: &mut LinearM<'_>, p: Poly) -> Res<()> {
    poly_update_occs(m, &p)
}

/// `Poly.div`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.div", boxed)]
pub fn entry_poly_div(p: Poly, k: &Int) -> Poly {
    poly_div(&p, k)
}

/// `Poly.pickVarToElim?`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.Linarith.Poly.pickVarToElim?")]
pub fn entry_poly_pick_var_to_elim_q(p: Poly) -> LOption<Prod<Int, Nat>> {
    poly_pick_var_to_elim_q(&p)
}

/// `getRingCore? ringId?`: the ring record of `ringId?` (`RingM.run ringId Sym.Arith.getRing`).
pub fn get_ring_core_q(
    g: &mut GoalM<'_>,
    ring_id: Option<Nat>,
) -> Res<Option<lean_types::lean::meta::tactic::grind::arith::comm_ring::types::Ring>> {
    use lean_obj::monad::MonadHandle;
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::CommRingApi;
    let Some(id) = ring_id else {
        return Ok(None);
    };
    let ctx =
        lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context::mk(id, false);
    let mut rm = lean_obj::monad::ReaderLayer::new(&ctx, g.reborrow());
    let cr = crate::grind::arith::comm_ring::ring_m::get_comm_ring(&mut rm)?;
    Ok(Some(cr.to_ring().clone()))
}

/// `getRing?`: the structure's ring record, when it is a ring.
pub fn get_ring_q(
    m: &mut LinearM<'_>,
) -> Res<Option<lean_types::lean::meta::tactic::grind::arith::comm_ring::types::Ring>> {
    let id = get_struct(m)?.ring_id_q().get().cloned();
    get_ring_core_q(m.inner_mut(), id)
}

/// `LinearM.getRing`: the structure's ring record (else the not-a-commutative-ring error).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.LinearM.getRing", boxed)]
pub fn linear_m_get_ring(
    m: &mut LinearM<'_>,
) -> Res<lean_types::lean::meta::tactic::grind::arith::comm_ring::types::Ring> {
    match get_ring_q(m)? {
        Some(r) => Ok(r),
        None => crate::grind::arith::linear::linear_m::entry_throw_not_comm_ring(m)
            .map(lean_types::lean::meta::tactic::grind::arith::comm_ring::types::Ring::from_obj),
    }
}

/// `getRingCore?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getRingCore?", boxed)]
pub fn entry_get_ring_core_q(
    g: &mut GoalM<'_>,
    ring_id: LOption<Nat>,
) -> Res<LOption<lean_types::lean::meta::tactic::grind::arith::comm_ring::types::Ring>> {
    Ok(LOption::from_option(get_ring_core_q(
        g,
        ring_id.get().cloned(),
    )?))
}

/// `getRing?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getRing?", boxed)]
pub fn entry_get_ring_q(
    m: &mut LinearM<'_>,
) -> Res<LOption<lean_types::lean::meta::tactic::grind::arith::comm_ring::types::Ring>> {
    Ok(LOption::from_option(get_ring_q(m)?))
}

/// `LinearM.run`'s C entry signature (`x` a Lean `LinearM α`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.LinearM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_run(g: &mut GoalM<'_>, struct_id: Nat, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
    run(g, struct_id, |m| {
        lean_obj::closure::Closure::cast_ref(&x)
            .call(m, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// `throwNotRing` (`LinearM.lean`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.throwNotRing", erased = [0], boxed, red_arg(x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_throw_not_ring(m: &mut LinearM<'_>) -> Res<Obj> {
    throw_not_ring(m)
}

/// `throwNotCommRing` (`LinearM.lean`).
pub fn throw_not_comm_ring<T>(m: &mut LinearM<'_>) -> Res<T> {
    throw_error(
        m.inner_mut(),
        m!("`grind linarith` internal error, structure is not a commutative ring"),
    )
}

/// `throwNotCommRing`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.throwNotCommRing", erased = [0], boxed, red_arg(x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_throw_not_comm_ring(m: &mut LinearM<'_>) -> Res<Obj> {
    throw_not_comm_ring(m)
}

/// `withRingM x` (`LinearM.lean`): `x` run in the structure's commutative ring.
pub fn with_ring_m<R>(
    m: &mut LinearM<'_>,
    x: impl FnOnce(&mut lean_types::monad::RingM<'_>) -> Res<R>,
) -> Res<R> {
    let Some(ring_id) = get_struct(m)?.ring_id_q().get().cloned() else {
        return throw_not_comm_ring(m);
    };
    crate::grind::arith::comm_ring::types::ring_m_run(m.inner_mut(), ring_id, x)
}

/// `withRingM`'s C entry signature (`x` a Lean `RingM α`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.withRingM", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_with_ring_m(m: &mut LinearM<'_>, x: Obj) -> Res<Obj> {
    with_ring_m(m, |r| {
        Closure::cast_ref(&x)
            .call(r, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}
