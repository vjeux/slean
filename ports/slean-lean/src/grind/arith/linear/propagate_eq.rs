//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/PropagateEq.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): linarith's equalities (as pairs of
//! inequalities in ordered modules, else as elimination equations substituted into every bound
//! and disequality mentioning the eliminated variable) and disequalities.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use super::ineq_cnstr::ineq_cnstr_assert;
use super::linear_m::{
    diseq_cnstr_satisfied, get_struct, get_term_struct_id_q, get_var, has_no_nat_zero_divisors,
    inconsistent, is_comm_ring, is_ordered_add, modify_struct_with, poly_find_var_to_subst,
    poly_gcd_coeffs, poly_pick_var_to_elim_q, poly_update_occs, reset_assignment_from, run,
};
use super::of_nat_module::norm_nat_module_diseq;
use super::reify::reify_q;
use super::var::poly_to_int_module_expr as to_int_module_expr;
use super::var::{
    diseq_cnstr_denote_expr, eq_cnstr_denote_expr, ineq_cnstr_denote_expr, poly_denote_expr,
};
use crate::core::rt::message::of_text;
use crate::grind::handles::{Res, panic_m, trace, with_inc_rec_depth};
use crate::m;
use crate::name;
use lean_obj::monad::MonadHandle;
use lean_obj::{Int, Nat, Value};
use lean_types::init::grind::ordered::linarith::{Expr as LinExpr, Poly, PolyView};
use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, Poly as RingPoly};
use lean_types::init::prelude::Name;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context as RingContext;
use lean_types::lean::meta::tactic::grind::arith::linear::of_nat_module::Context as NatContext;
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstr, DiseqCnstrProof, EqCnstr, EqCnstrProof, IneqCnstr, IneqCnstrProof, RingDiseqCnstr,
    RingDiseqCnstrProof, RingEqCnstr, RingEqCnstrProof, Struct, UnsatProof,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, LinearM, OfNatModuleM, RingM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_init::tactics::init::grind::ordered::linarith::{coeff, combine, expr_norm, mul};
use slean_init::tactics::init::grind::ring::comm_solver::to_poly;
use slean_rt::containers::PersistentArrayExt;

name! {
    CLS_DEBUG_SUBST = "grind.debug.linarith.subst",
    CLS_SUBST = "grind.linarith.subst",
    CLS_ASSERT = "grind.linarith.assert",
    CLS_UNSAT = "grind.linarith.unsat",
    CLS_STORE = "grind.linarith.assert.store",
    CLS_IGNORED = "grind.linarith.assert.ignored",
    CLS_TRIVIAL = "grind.linarith.trivial",
    CLS_META_DEBUG = "Meta.debug",
}

fn int(n: i64) -> Int {
    Int::from_i64(n)
}

fn int_msg(k: &Int) -> lean_types::lean::message::MessageData {
    of_text(&k.to_string())
}

fn poly_is_nil(p: &Poly) -> bool {
    matches!(p.view(), PolyView::Nil)
}

/// `withIncRecDepth` from `LinearM`.
fn with_inc_rec_depth_l<R>(
    m: &mut LinearM<'_>,
    x: impl FnOnce(&mut LinearM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = m.ctx().clone();
    with_inc_rec_depth(m.inner_mut(), |g| {
        let mut m2 = LinearM::new(&ctx, g.reborrow());
        x(&mut m2)
    })
}

fn enabled(m: &mut LinearM<'_>, cls: &Name) -> bool {
    crate::grind::handles::is_tracing_enabled(m.inner_mut(), cls)
}

fn emit(m: &mut LinearM<'_>, cls: &Name, msg: lean_types::lean::message::MessageData) -> Res<()> {
    trace(m.inner_mut(), cls, |_| Ok(msg))
}

/// `Poly.substVar p` (private): `p` with its first eliminated variable substituted.
fn poly_subst_var(m: &mut LinearM<'_>, p: &Poly) -> Res<Option<(Nat, EqCnstr, Poly)>> {
    let Some(r) = poly_find_var_to_subst(m, p)?.get().cloned() else {
        return Ok(None);
    };
    let (a, x, c) = (
        r.fst().clone(),
        r.snd().fst().clone(),
        r.snd().snd().clone(),
    );
    let b = coeff(c.p(), &x);
    let p2 = combine(mul(p.clone(), &b), mul(c.p().clone(), &a.neg()));
    if enabled(m, CLS_DEBUG_SUBST.get()) {
        let pe = poly_denote_expr(m, p)?;
        let xe = get_var(m, &x)?;
        let ce = eq_cnstr_denote_expr(m, &c)?;
        let p2e = poly_denote_expr(m, &p2)?;
        emit(
            m,
            CLS_DEBUG_SUBST.get(),
            m!(
                pe,
                ", ",
                int_msg(&a),
                ", ",
                xe,
                ", ",
                ce,
                ", ",
                int_msg(&b),
                ", ",
                p2e
            ),
        )?;
    }
    Ok(Some((x, c, p2)))
}

/// `DiseqCnstr.applyEq? a x c₁ b c₂` (private).
fn diseq_apply_eq_q(
    m: &mut LinearM<'_>,
    a: &Int,
    x: &Nat,
    c1: &EqCnstr,
    b: &Int,
    c2: &DiseqCnstr,
) -> Res<Option<DiseqCnstr>> {
    if enabled(m, CLS_SUBST.get()) {
        let xe = get_var(m, x)?;
        let c1e = eq_cnstr_denote_expr(m, c1)?;
        let c2e = diseq_cnstr_denote_expr(m, c2)?;
        emit(m, CLS_SUBST.get(), m!(xe, ", ", c1e, ", ", c2e))?;
    }
    let (p, q) = (c1.p().clone(), c2.p().clone());
    if b.emod(a) == int(0) {
        let k = b.neg().ediv(a);
        let p = combine(mul(p, &k), q);
        return Ok(Some(DiseqCnstr::mk(
            p,
            DiseqCnstrProof::subst1(k, c1.clone(), c2.clone()),
        )));
    }
    if has_no_nat_zero_divisors(m)? {
        let p = combine(mul(p, b), mul(q, &a.neg()));
        return Ok(Some(DiseqCnstr::mk(
            p,
            DiseqCnstrProof::subst(a.neg(), b.clone(), c1.clone(), c2.clone()),
        )));
    }
    Ok(None)
}

/// `inSameStruct? a b` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq.0.Lean.Meta.Grind.Arith.Linear.inSameStruct?", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn in_same_struct_q(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<LOption<Nat>> {
    let Some(s1) = get_term_struct_id_q(g, a)?.get().cloned() else {
        return Ok(LOption::none());
    };
    let Some(s2) = get_term_struct_id_q(g, b)?.get().cloned() else {
        return Ok(LOption::none());
    };
    if s1 != s2 {
        return Ok(LOption::none());
    }
    Ok(LOption::some(s1))
}

/// `withRingM <| CommRing.reify? e (skipVar := false)`.
fn ring_reify(m: &mut LinearM<'_>, e: Expr) -> Res<Option<RingExpr>> {
    let s = get_struct(m)?;
    let Some(ring_id) = s.ring_id_q().get().cloned() else {
        return crate::grind::arith::linear::linear_m::entry_throw_not_comm_ring(m).map(|_| None);
    };
    let ctx = RingContext::mk(ring_id, false);
    let mut r = RingM::new(&ctx, m.inner_mut().reborrow());
    Ok(
        crate::grind::arith::comm_ring::reify::reify_q(&mut r, e, false, Nat::small(0))?
            .get()
            .cloned(),
    )
}

/// `reify? e (skipVar := false) (← getGeneration of)`.
fn reify_at(m: &mut LinearM<'_>, e: Expr, of: &Expr) -> Res<Option<LinExpr>> {
    let generation = crate::grind::goal_types::get_generation(m.inner_mut(), of)?;
    Ok(reify_q(m, e, false, generation)?.get().cloned())
}

fn max_generation(m: &mut LinearM<'_>, a: &Expr, b: &Expr) -> Res<Nat> {
    let ga = crate::grind::goal_types::get_generation(m.inner_mut(), a)?;
    let gb = crate::grind::goal_types::get_generation(m.inner_mut(), b)?;
    Ok(if ga >= gb { ga } else { gb })
}

/// `processNewCommRingEq' a b` (private): `a = b` in an ordered commutative ring, as `a - b ≤ 0`
/// and `b - a ≤ 0`.
fn process_new_comm_ring_eq_prime(m: &mut LinearM<'_>, a: Expr, b: Expr) -> Res<()> {
    let Some(lhs) = ring_reify(m, a.clone())? else {
        return Ok(());
    };
    let Some(rhs) = ring_reify(m, b.clone())? else {
        return Ok(());
    };
    let generation = max_generation(m, &a, &b)?;
    let p = to_poly(RingExpr::sub(lhs.clone(), rhs.clone()));
    let c = RingEqCnstr::mk(p, RingEqCnstrProof::core(a, b, lhs, rhs));
    let c = crate::grind::arith::linear::den::ring_eq_cnstr_cleanup_denominators(m, c)?;
    let lhs = to_int_module_expr(m, c.p().clone(), generation.clone())?;
    let Some(lhs) = reify_q(m, lhs, false, generation.clone())?.get().cloned() else {
        return Ok(());
    };
    let p = expr_norm(lhs.clone());
    if poly_is_nil(&p) {
        return Ok(());
    }
    ineq_cnstr_assert(
        m,
        IneqCnstr::mk(p.clone(), false, IneqCnstrProof::ring_eq(c.clone(), lhs)),
    )?;
    let cp =
        slean_init::tactics::init::grind::ring::comm_solver::mul_const(&int(-1), c.p().clone());
    let c = RingEqCnstr::mk(cp, RingEqCnstrProof::symm(c));
    let p = mul(p, &int(-1));
    let lhs = to_int_module_expr(m, c.p().clone(), generation.clone())?;
    let Some(lhs) = reify_q(m, lhs, false, generation)?.get().cloned() else {
        return Ok(());
    };
    ineq_cnstr_assert(m, IneqCnstr::mk(p, false, IneqCnstrProof::ring_eq(c, lhs)))
}

/// `processNewIntModuleEq' a b` (private).
fn process_new_int_module_eq_prime(m: &mut LinearM<'_>, a: Expr, b: Expr) -> Res<()> {
    let Some(lhs) = reify_at(m, a.clone(), &a)? else {
        return Ok(());
    };
    let Some(rhs) = reify_at(m, b.clone(), &b)? else {
        return Ok(());
    };
    let p = expr_norm(LinExpr::sub(lhs.clone(), rhs.clone()));
    if poly_is_nil(&p) {
        return Ok(());
    }
    ineq_cnstr_assert(
        m,
        IneqCnstr::mk(
            p.clone(),
            false,
            IneqCnstrProof::of_eq(a.clone(), b.clone(), lhs.clone(), rhs.clone()),
        ),
    )?;
    let p = mul(p, &int(-1));
    ineq_cnstr_assert(
        m,
        IneqCnstr::mk(p, false, IneqCnstrProof::of_eq(b, a, rhs, lhs)),
    )
}

/// `EqCnstr.norm c` (private): divided by its coefficients' gcd (no zero divisors), oriented so
/// that the variable to eliminate has a positive coefficient.
fn eq_cnstr_norm(m: &mut LinearM<'_>, c: EqCnstr) -> Res<(Nat, Nat, EqCnstr)> {
    let mut c = c;
    if has_no_nat_zero_divisors(m)? {
        let k = poly_gcd_coeffs(c.p());
        if k != Nat::small(1) {
            let p = super::linear_m::poly_div(c.p(), &k.to_int());
            c = EqCnstr::mk(p, EqCnstrProof::coeff(k, c));
        }
    }
    let Some(r) = poly_pick_var_to_elim_q(c.p()).get().cloned() else {
        return panic_m(
            "PANIC at _private.Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq.0.Lean.Meta.Grind.Arith.Linear.EqCnstr.norm Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq:87:42: unreachable code has been reached",
        );
    };
    let (k, x) = (r.fst().clone(), r.snd().clone());
    if k < int(0) {
        c = EqCnstr::mk(mul(c.p().clone(), &int(-1)), EqCnstrProof::neg(c));
    }
    Ok((k.nat_abs(), x, c))
}

/// `EqCnstr.applySubsts c` (private): every eliminated variable substituted.
fn eq_cnstr_apply_substs(m: &mut LinearM<'_>, c: EqCnstr) -> Res<EqCnstr> {
    with_inc_rec_depth_l(m, |m| {
        let Some((x, c1, p)) = poly_subst_var(m, c.p())? else {
            return Ok(c);
        };
        if enabled(m, CLS_DEBUG_SUBST.get()) {
            let xe = get_var(m, &x)?;
            let ce = eq_cnstr_denote_expr(m, &c)?;
            let c1e = eq_cnstr_denote_expr(m, &c1)?;
            emit(m, CLS_DEBUG_SUBST.get(), m!(xe, ", ", ce, ", ", c1e))?;
        }
        eq_cnstr_apply_substs(m, EqCnstr::mk(p, EqCnstrProof::subst(x, c1, c)))
    })
}

/// `IneqCnstr.applyEq a x c₁ b c₂` (private).
fn ineq_apply_eq(
    m: &mut LinearM<'_>,
    a: &Nat,
    x: &Nat,
    c1: &EqCnstr,
    b: &Int,
    c2: &IneqCnstr,
) -> Res<IneqCnstr> {
    let p = combine(
        mul(c2.p().clone(), &a.to_int()),
        mul(c1.p().clone(), &b.neg()),
    );
    if enabled(m, CLS_SUBST.get()) {
        let xe = get_var(m, x)?;
        let c1e = eq_cnstr_denote_expr(m, c1)?;
        let c2e = ineq_cnstr_denote_expr(m, c2)?;
        emit(m, CLS_SUBST.get(), m!(xe, ", ", c1e, ", ", c2e))?;
    }
    Ok(IneqCnstr::mk(
        p,
        c2.strict(),
        IneqCnstrProof::subst(x.clone(), c1.clone(), c2.clone()),
    ))
}

/// `updateLeCnstrs a x c₁ todo` (private).
fn update_le_cnstrs(
    m: &mut LinearM<'_>,
    a: &Nat,
    x: &Nat,
    c1: &EqCnstr,
    todo: Vec<(Int, IneqCnstr)>,
) -> Res<()> {
    for (b, c2) in todo {
        let c2 = ineq_apply_eq(m, a, x, c1, &b, &c2)?;
        ineq_cnstr_assert(m, c2)?;
        if inconsistent(m)? {
            return Ok(());
        }
    }
    Ok(())
}

/// `split cs getCoeff` (Arith/Util.lean): the constraints without `x`, and the others with
/// their coefficient of `x`.
fn split_by<T: Value>(
    cs: &PersistentArray<T>,
    get_coeff: impl Fn(&T) -> Int,
) -> (PersistentArray<T>, Vec<(Int, T)>) {
    let mut kept: PersistentArray<T> = PersistentArrayExt::empty();
    let mut todo = Vec::new();
    let all: Vec<T> = cs.foldl(Vec::new(), |mut v, c| {
        v.push(c.clone());
        v
    });
    for c in all {
        let b = get_coeff(&c);
        if b == int(0) {
            kept = kept.push(c);
        } else {
            todo.push((b, c));
        }
    }
    (kept, todo)
}

fn parr_at<T: Value>(a: &PersistentArray<T>, x: &Nat) -> Res<T> {
    match x.to_small().and_then(|i| a.get(i)) {
        Some(v) => Ok(v.clone()),
        None => panic_m("PANIC at outOfBounds Init.GetElem:18:2: index out of bounds"),
    }
}

/// `updateLowers`/`updateUppers a x c y` (private): `y`'s bounds mentioning `x` rewritten with
/// `c`.
fn update_bounds(
    m: &mut LinearM<'_>,
    a: &Nat,
    x: &Nat,
    c: &EqCnstr,
    y: &Nat,
    lowers: bool,
) -> Res<()> {
    if inconsistent(m)? {
        return Ok(());
    }
    let s = get_struct(m)?;
    let arr = PersistentArray::<PersistentArray<IneqCnstr>>::cast_ref(if lowers {
        s.lowers()
    } else {
        s.uppers()
    });
    let cs = parr_at(arr, y)?;
    let x2 = x.clone();
    let (kept, todo) = split_by(&cs, |c: &IneqCnstr| coeff(c.p(), &x2));
    let y2 = y.clone();
    modify_struct_with(m, move |s: Struct| {
        let arr = PersistentArray::<PersistentArray<IneqCnstr>>::cast_ref(if lowers {
            s.lowers()
        } else {
            s.uppers()
        })
        .clone();
        let arr = crate::data::data::persistent_array::set(arr, &y2, kept);
        if lowers {
            s.with_lowers(arr.into_obj())
        } else {
            s.with_uppers(arr.into_obj())
        }
    });
    update_le_cnstrs(m, a, x, c, todo)
}

/// `DiseqCnstr.ignore c` (private).
fn diseq_ignore(m: &mut LinearM<'_>, c: &DiseqCnstr) -> Res<()> {
    if enabled(m, CLS_IGNORED.get()) {
        let ce = diseq_cnstr_denote_expr(m, c)?;
        emit(m, CLS_IGNORED.get(), m!(ce))?;
    }
    let d = diseq_cnstr_denote_expr(m, c)?;
    modify_struct_with(m, move |s: Struct| {
        let ig = PersistentArray::<Expr>::cast_ref(s.ignored())
            .clone()
            .push(d);
        s.with_ignored(ig.into_obj())
    });
    Ok(())
}

/// `DiseqCnstr.applySubsts? c₂`: every eliminated variable substituted, `none` (and the
/// disequality ignored) when a substitution is impossible.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.DiseqCnstr.applySubsts?", owned_slots = [9], boxed)]
pub fn diseq_apply_substs_q(m: &mut LinearM<'_>, c2: DiseqCnstr) -> Res<LOption<DiseqCnstr>> {
    with_inc_rec_depth_l(m, |m| {
        let Some(r) = poly_find_var_to_subst(m, c2.p())?.get().cloned() else {
            return Ok(LOption::some(c2));
        };
        let (b, x, c1) = (
            r.fst().clone(),
            r.snd().fst().clone(),
            r.snd().snd().clone(),
        );
        let a = coeff(c1.p(), &x);
        if let Some(c3) = diseq_apply_eq_q(m, &a, &x, &c1, &b, &c2)? {
            return diseq_apply_substs_q(m, c3);
        }
        diseq_ignore(m, &c2)?;
        Ok(LOption::none())
    })
}

fn trace_diseq(m: &mut LinearM<'_>, cls: &Name, c: &DiseqCnstr) -> Res<()> {
    if enabled(m, cls) {
        let ce = diseq_cnstr_denote_expr(m, c)?;
        emit(m, cls, m!(ce))?;
    }
    Ok(())
}

fn trace_eq(m: &mut LinearM<'_>, cls: &Name, c: &EqCnstr) -> Res<()> {
    if enabled(m, cls) {
        let ce = eq_cnstr_denote_expr(m, c)?;
        emit(m, cls, m!(ce))?;
    }
    Ok(())
}

/// `DiseqCnstr.assert c` (private).
fn diseq_assert(m: &mut LinearM<'_>, c: DiseqCnstr) -> Res<()> {
    trace_diseq(m, CLS_ASSERT.get(), &c)?;
    let Some(c) = diseq_apply_substs_q(m, c)?.get().cloned() else {
        return Ok(());
    };
    let PolyView::Add { v: x, .. } = c.p().view() else {
        trace_diseq(m, CLS_UNSAT.get(), &c)?;
        crate::grind::arith::linear::proof::set_inconsistent(m, UnsatProof::diseq(c))?;
        return Ok(());
    };
    let x = x.clone();
    trace_diseq(m, CLS_STORE.get(), &c)?;
    poly_update_occs(m, c.p())?;
    let (x2, c2) = (x.clone(), c.clone());
    modify_struct_with(m, move |s: Struct| {
        let arr = PersistentArray::<PersistentArray<DiseqCnstr>>::cast_ref(s.diseqs()).clone();
        let arr = match x2.to_small().and_then(|i| arr.get(i).cloned()) {
            Some(cs) => crate::data::data::persistent_array::set(arr, &x2, cs.push(c2)),
            None => arr,
        };
        s.with_diseqs(arr.into_obj())
    });
    if diseq_cnstr_satisfied(m, &c)? == LBool::False {
        reset_assignment_from(m, &x)?;
    }
    Ok(())
}

/// `updateDiseqs a x c y` (private).
fn update_diseqs(m: &mut LinearM<'_>, a: &Int, x: &Nat, c: &EqCnstr, y: &Nat) -> Res<()> {
    if inconsistent(m)? {
        return Ok(());
    }
    let s = get_struct(m)?;
    let cs = parr_at(
        PersistentArray::<PersistentArray<DiseqCnstr>>::cast_ref(s.diseqs()),
        y,
    )?;
    let x2 = x.clone();
    let (kept, todo) = split_by(&cs, |d: &DiseqCnstr| coeff(d.p(), &x2));
    let y2 = y.clone();
    modify_struct_with(m, move |s: Struct| {
        let arr = PersistentArray::<PersistentArray<DiseqCnstr>>::cast_ref(s.diseqs()).clone();
        let arr = crate::data::data::persistent_array::set(arr, &y2, kept);
        s.with_diseqs(arr.into_obj())
    });
    for (b, c2) in todo {
        if let Some(c3) = diseq_apply_eq_q(m, a, x, c, &b, &c2)? {
            diseq_assert(m, c3)?;
            if inconsistent(m)? {
                return Ok(());
            }
        } else {
            diseq_ignore(m, &c2)?;
        }
    }
    Ok(())
}

/// `updateOccsAt a x c y` (private).
fn update_occs_at(m: &mut LinearM<'_>, a: &Nat, x: &Nat, c: &EqCnstr, y: &Nat) -> Res<()> {
    update_bounds(m, a, x, c, y, true)?;
    update_bounds(m, a, x, c, y, false)?;
    update_diseqs(m, &a.to_int(), x, c, y)
}

/// `updateOccs a x c` (private): `x`'s occurrences rewritten with its elimination equation.
fn update_occs(m: &mut LinearM<'_>, a: &Nat, x: &Nat, c: &EqCnstr) -> Res<()> {
    let s = get_struct(m)?;
    let ys = parr_at(PersistentArray::<TreeSet<Nat>>::cast_ref(s.occurs()), x)?;
    let x2 = x.clone();
    modify_struct_with(m, move |s: Struct| {
        let occ = PersistentArray::<TreeSet<Nat>>::cast_ref(s.occurs()).clone();
        let occ = crate::data::data::persistent_array::set(
            occ,
            &x2,
            slean_rt::containers::TreeSetExt::empty(),
        );
        s.with_occurs(occ.into_obj())
    });
    update_occs_at(m, a, x, c, x)?;
    let ys: Vec<Nat> =
        slean_rt::containers::TreeSetExt::foldl(&ys, Vec::new(), |mut v, y: &Nat| {
            v.push(y.clone());
            v
        });
    for y in ys {
        update_occs_at(m, a, x, c, &y)?;
    }
    Ok(())
}

/// `isImpliedEq c` (private): `x - y = 0` (or `y - x = 0`) between terms not yet equal.
fn is_implied_eq(m: &mut LinearM<'_>, c: &EqCnstr) -> Res<bool> {
    let PolyView::Add {
        k: k1,
        v: x,
        p: rest,
    } = c.p().view()
    else {
        return Ok(false);
    };
    let PolyView::Add {
        k: k2,
        v: y,
        p: tail,
    } = rest.view()
    else {
        return Ok(false);
    };
    if !poly_is_nil(tail) {
        return Ok(false);
    }
    let shape = (*k1 == int(-1) && *k2 == int(1)) || (*k1 == int(1) && *k2 == int(-1));
    if !shape {
        return Ok(false);
    }
    let (x, y) = (x.clone(), y.clone());
    let xe = get_var(m, &x)?;
    let ye = get_var(m, &y)?;
    Ok(!crate::grind::goal_types::is_eqv(m.inner_mut(), &xe, &ye)?)
}

/// `ensureLeadCoeffPos c` (private).
fn ensure_lead_coeff_pos(c: EqCnstr) -> EqCnstr {
    match c.p().view() {
        PolyView::Add { k, .. } if *k < int(0) => {
            EqCnstr::mk(mul(c.p().clone(), &int(-1)), EqCnstrProof::neg(c))
        }
        _ => c,
    }
}

/// `EqCnstr.assert c` (private): an elimination equation for its chosen variable, substituted
/// everywhere that variable occurs.
fn eq_cnstr_assert(m: &mut LinearM<'_>, c: EqCnstr) -> Res<()> {
    trace_eq(m, CLS_ASSERT.get(), &c)?;
    let c = eq_cnstr_apply_substs(m, c)?;
    if poly_is_nil(c.p()) {
        trace_eq(m, CLS_TRIVIAL.get(), &c)?;
        return Ok(());
    }
    let (a, x, c) = eq_cnstr_norm(m, c)?;
    if enabled(m, CLS_DEBUG_SUBST.get()) {
        let xe = get_var(m, &x)?;
        let ce = eq_cnstr_denote_expr(m, &c)?;
        emit(m, CLS_DEBUG_SUBST.get(), m!(">> ", xe, ", ", ce))?;
    }
    trace_eq(m, CLS_STORE.get(), &c)?;
    if !get_struct(m)?.case_splits() && is_implied_eq(m, &c)? {
        crate::grind::arith::linear::proof::propagate_imp_eq(m, ensure_lead_coeff_pos(c.clone()))?;
    }
    let (x2, c2) = (x.clone(), c.clone());
    modify_struct_with(m, move |s: Struct| {
        let elim = PersistentArray::<LOption<EqCnstr>>::cast_ref(s.elim_eqs()).clone();
        let elim = crate::data::data::persistent_array::set(elim, &x2, LOption::some(c2));
        let stack = List::cons(x2, s.elim_stack().clone());
        s.with_elim_eqs(elim.into_obj()).with_elim_stack(stack)
    });
    update_occs(m, &a, &x, &c)
}

/// `processNewCommRingEq a b` (private): only traced (a non-ordered commutative ring's equalities
/// are the ring module's).
fn process_new_comm_ring_eq(m: &mut LinearM<'_>, a: Expr, b: Expr) -> Res<()> {
    trace(m.inner_mut(), CLS_META_DEBUG.get(), |_| {
        Ok(m!(a.clone(), ", ", b.clone()))
    })
}

/// `processNewIntModuleEq a b` (private).
fn process_new_int_module_eq(m: &mut LinearM<'_>, a: Expr, b: Expr) -> Res<()> {
    let Some(lhs) = reify_at(m, a.clone(), &a)? else {
        return Ok(());
    };
    let Some(rhs) = reify_at(m, b.clone(), &b)? else {
        return Ok(());
    };
    let p = expr_norm(LinExpr::sub(lhs.clone(), rhs.clone()));
    if poly_is_nil(&p) {
        return Ok(());
    }
    eq_cnstr_assert(m, EqCnstr::mk(p, EqCnstrProof::core(a, b, lhs, rhs)))
}

/// The `Nat` module's int-module images of `a` and `b`, reified in its structure.
fn nat_module_reify(
    m: &mut OfNatModuleM<'_>,
    a: &Expr,
    b: &Expr,
    k: impl FnOnce(&mut LinearM<'_>, Nat, LinExpr, LinExpr) -> Res<()>,
) -> Res<()> {
    let ns = crate::grind::arith::linear::of_nat_module::get_nat_struct(m)?;
    let a2 = crate::grind::arith::linear::of_nat_module::of_nat_module(m, a.clone())?
        .fst()
        .clone();
    let b2 = crate::grind::arith::linear::of_nat_module::of_nat_module(m, b.clone())?
        .fst()
        .clone();
    let (sid, nid) = (ns.struct_id().clone(), ns.id().clone());
    run(m.inner_mut(), sid, |m| {
        let Some(lhs) = reify_at(m, a2, a)? else {
            return Ok(());
        };
        let Some(rhs) = reify_at(m, b2, b)? else {
            return Ok(());
        };
        k(m, nid, lhs, rhs)
    })
}

/// `processNewNatModuleEq' a b` (private).
fn process_new_nat_module_eq_prime(m: &mut OfNatModuleM<'_>, a: Expr, b: Expr) -> Res<()> {
    let (a2, b2) = (a.clone(), b.clone());
    nat_module_reify(m, &a, &b, move |m, nid, lhs, rhs| {
        let p = expr_norm(LinExpr::sub(lhs.clone(), rhs.clone()));
        if poly_is_nil(&p) {
            return Ok(());
        }
        let h1 = IneqCnstrProof::of_eq_of_nat(
            a2.clone(),
            b2.clone(),
            nid.clone(),
            lhs.clone(),
            rhs.clone(),
        );
        ineq_cnstr_assert(m, IneqCnstr::mk(p.clone(), false, h1))?;
        let p = mul(p, &int(-1));
        ineq_cnstr_assert(
            m,
            IneqCnstr::mk(
                p,
                false,
                IneqCnstrProof::of_eq_of_nat(b2, a2, nid, rhs, lhs),
            ),
        )
    })
}

/// `processNewNatModuleEq a b` (private).
fn process_new_nat_module_eq(m: &mut OfNatModuleM<'_>, a: Expr, b: Expr) -> Res<()> {
    let (a2, b2) = (a.clone(), b.clone());
    nat_module_reify(m, &a, &b, move |m, nid, lhs, rhs| {
        let p = expr_norm(LinExpr::sub(lhs.clone(), rhs.clone()));
        if poly_is_nil(&p) {
            return Ok(());
        }
        eq_cnstr_assert(
            m,
            EqCnstr::mk(p, EqCnstrProof::core_of_nat(a2, b2, nid, lhs, rhs)),
        )
    })
}

/// `processNewEq a b`: an equality between linarith terms of the same structure or `Nat` module.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.processNewEq", boxed)]
pub fn process_new_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    if a.ptr_eq(&b) {
        return Ok(());
    }
    if let Some(sid) = in_same_struct_q(g, &a, &b)?.get().cloned() {
        return run(g, sid, |m| {
            if is_ordered_add(m)? {
                if is_comm_ring(m)? {
                    process_new_comm_ring_eq_prime(m, a.clone(), b.clone())
                } else {
                    process_new_int_module_eq_prime(m, a.clone(), b.clone())
                }
            } else if is_comm_ring(m)? {
                process_new_comm_ring_eq(m, a.clone(), b.clone())
            } else {
                process_new_int_module_eq(m, a.clone(), b.clone())
            }
        });
    }
    let Some(nid) = crate::grind::arith::linear::of_nat_module::in_same_nat_struct_q(g, &a, &b)?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let ctx = NatContext::mk(nid);
    let mut m = OfNatModuleM::new(&ctx, g.reborrow());
    let ns = crate::grind::arith::linear::of_nat_module::get_nat_struct(&mut m)?;
    if ns.ordered_add_inst_q().get().is_some() {
        process_new_nat_module_eq_prime(&mut m, a, b)
    } else {
        process_new_nat_module_eq(&mut m, a, b)
    }
}

/// `processNewCommRingDiseq a b` (private).
fn process_new_comm_ring_diseq(m: &mut LinearM<'_>, a: Expr, b: Expr) -> Res<()> {
    let Some(lhs) = ring_reify(m, a.clone())? else {
        return Ok(());
    };
    let Some(rhs) = ring_reify(m, b.clone())? else {
        return Ok(());
    };
    let p: RingPoly = to_poly(RingExpr::sub(lhs.clone(), rhs.clone()));
    let c = RingDiseqCnstr::mk(p, RingDiseqCnstrProof::core(a.clone(), b.clone(), lhs, rhs));
    let c = crate::grind::arith::linear::den::ring_diseq_cnstr_cleanup_denominators(m, c)?;
    let generation = max_generation(m, &a, &b)?;
    let lhs = to_int_module_expr(m, c.p().clone(), generation.clone())?;
    let Some(lhs) = reify_q(m, lhs, false, generation)?.get().cloned() else {
        return Ok(());
    };
    let p = expr_norm(lhs.clone());
    diseq_assert(m, DiseqCnstr::mk(p, DiseqCnstrProof::ring(c, lhs)))
}

/// `processNewIntModuleDiseq a b` (private).
fn process_new_int_module_diseq(m: &mut LinearM<'_>, a: Expr, b: Expr) -> Res<()> {
    let Some(lhs) = reify_at(m, a.clone(), &a)? else {
        return Ok(());
    };
    let Some(rhs) = reify_at(m, b.clone(), &b)? else {
        return Ok(());
    };
    let p = expr_norm(LinExpr::sub(lhs.clone(), rhs.clone()));
    diseq_assert(m, DiseqCnstr::mk(p, DiseqCnstrProof::core(a, b, lhs, rhs)))
}

/// `processNewNatModuleDiseq a b` (private).
fn process_new_nat_module_diseq(m: &mut OfNatModuleM<'_>, a: Expr, b: Expr) -> Res<()> {
    let ns = crate::grind::arith::linear::of_nat_module::get_nat_struct(m)?;
    if ns.add_right_cancel_inst_q().get().is_some() {
        let (a2, b2) = (a.clone(), b.clone());
        return nat_module_reify(m, &a, &b, move |m, nid, lhs, rhs| {
            let p = expr_norm(LinExpr::sub(lhs.clone(), rhs.clone()));
            diseq_assert(
                m,
                DiseqCnstr::mk(p, DiseqCnstrProof::core_of_nat(a2, b2, nid, lhs, rhs)),
            )
        });
    }
    norm_nat_module_diseq(m, a, b)?;
    Ok(())
}

/// `processNewDiseq a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.processNewDiseq", boxed)]
pub fn process_new_diseq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    if let Some(sid) = in_same_struct_q(g, &a, &b)?.get().cloned() {
        return run(g, sid, |m| {
            if is_comm_ring(m)? {
                process_new_comm_ring_diseq(m, a.clone(), b.clone())
            } else {
                process_new_int_module_diseq(m, a.clone(), b.clone())
            }
        });
    }
    let Some(nid) = crate::grind::arith::linear::of_nat_module::in_same_nat_struct_q(g, &a, &b)?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let ctx = NatContext::mk(nid);
    let mut m = OfNatModuleM::new(&ctx, g.reborrow());
    process_new_nat_module_diseq(&mut m, a, b)
}

#[allow(dead_code)]
fn _beq(a: &Poly, b: &Poly) -> bool {
    ::lean_types::init::grind::ordered::linarith::lean_grind_linarith_inst_beq_poly_beq::<
        crate::data::derive_rt::Rt,
    >(a, b)
}

fn split_result<T: Value>(
    r: (PersistentArray<T>, Vec<(Int, T)>),
) -> lean_types::Prod<lean_obj::Obj, lean_obj::LArray<lean_types::Prod<Int, T>>> {
    use lean_types::ProdApi;
    let todo = lean_obj::LArray::from_vec(
        r.1.into_iter()
            .map(|(b, c)| lean_types::Prod::new(b, c))
            .collect(),
    );
    lean_types::Prod::new(r.0.into_obj(), todo)
}

/// `splitIneqCnstrs x cs` (private): `split cs (·.p.coeff x)`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq.0.Lean.Meta.Grind.Arith.Linear.splitIneqCnstrs",
    boxed
)]
pub fn entry_split_ineq_cnstrs(
    x: &Nat,
    cs: &lean_obj::Obj,
) -> lean_types::Prod<lean_obj::Obj, lean_obj::LArray<lean_types::Prod<Int, IneqCnstr>>> {
    split_result(split_by(
        PersistentArray::<IneqCnstr>::cast_ref(cs),
        |c: &IneqCnstr| coeff(c.p(), x),
    ))
}

/// `splitDiseqs x cs` (private): `split cs (·.p.coeff x)`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.PropagateEq.0.Lean.Meta.Grind.Arith.Linear.splitDiseqs",
    boxed
)]
pub fn entry_split_diseqs(
    x: &Nat,
    cs: &lean_obj::Obj,
) -> lean_types::Prod<lean_obj::Obj, lean_obj::LArray<lean_types::Prod<Int, DiseqCnstr>>> {
    split_result(split_by(
        PersistentArray::<DiseqCnstr>::cast_ref(cs),
        |d: &DiseqCnstr| coeff(d.p(), x),
    ))
}
