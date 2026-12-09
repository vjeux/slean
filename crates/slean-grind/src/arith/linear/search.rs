//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Search.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0), in part: the bounds of a variable under the
//! candidate assignment, the values its disequalities exclude, the choice of an integer or a
//! rational between its bounds, and the resolution of a lower/upper bound conflict.
//! `processVar`, the decision stack (`findCase`, `resolveConflict`, …) and `check` stay Lean's.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use super::ineq_cnstr::ineq_cnstr_assert;
use super::linear_m::{get_struct, get_var, modify_struct_with, poly_eval_q};
use super::var::{diseq_cnstr_denote_expr, eq_cnstr_denote_expr, ineq_cnstr_denote_expr};
use crate::handles::{Res, panic_m, throw_error, trace};
use lean_calls::init::data::rat::basic as rat;
use lean_calls::init::grind::ordered::linarith::{combine, mul};
use lean_calls::lean::meta::tactic::grind::arith::util::quote_if_arith_term;
use lean_containers::PersistentArrayExt;
use lean_obj::{Int, LArray, Nat, Value};
use lean_types::init::data::rat::basic::Rat;
use lean_types::init::grind::ordered::linarith::PolyView;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstr, EqCnstr, IneqCnstr, IneqCnstrProof, Struct,
};
use lean_types::monad::LinearM;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_core::m;
use slean_core::rt::message::of_text;
use slean_sym::name;

name! {
    CLS_ASSIGN = "grind.debug.linarith.search.assign",
    CLS_CONFLICT = "grind.debug.linarith.search.conflict",
}

fn zero() -> Rat {
    rat::of_int(Int::from_i64(0))
}

fn of_int(k: &Int) -> Rat {
    rat::of_int(k.clone())
}

fn rat_lt(a: &Rat, b: &Rat) -> bool {
    rat::inst_decidable_lt(a.clone(), b.clone())
}

fn rat_eq(a: &Rat, b: &Rat) -> bool {
    rat::dec_eq(a, b)
}

/// `toString (v : Rat)`: `num` when integral, else `num/den`.
fn rat_to_string(v: &Rat) -> String {
    if *v.den() == Nat::small(1) {
        format!("{}", v.num())
    } else {
        format!("{}/{}", v.num(), v.den())
    }
}

/// `throwError "… unexpected{indentD (← c.denoteExpr)}"` (`IneqCnstr.throwUnexpected`).
fn throw_unexpected_ineq<T>(m: &mut LinearM<'_>, c: &IneqCnstr) -> Res<T> {
    let e = ineq_cnstr_denote_expr(m, c)?;
    throw_error(
        m.inner_mut(),
        m!(
            "`grind linarith` internal error, unexpected",
            slean_core::rt::message::indent_d(m!(e))
        ),
    )
}

/// `DiseqCnstr.throwUnexpected`.
fn throw_unexpected_diseq<T>(m: &mut LinearM<'_>, c: &DiseqCnstr) -> Res<T> {
    let e = diseq_cnstr_denote_expr(m, c)?;
    throw_error(
        m.inner_mut(),
        m!(
            "`grind linarith` internal error, unexpected",
            slean_core::rt::message::indent_d(m!(e))
        ),
    )
}

/// `EqCnstr.throwUnexpected`.
pub fn throw_unexpected_eq<T>(m: &mut LinearM<'_>, c: &EqCnstr) -> Res<T> {
    let e = eq_cnstr_denote_expr(m, c)?;
    throw_error(
        m.inner_mut(),
        m!(
            "`grind linarith` internal error, unexpected",
            slean_core::rt::message::indent_d(m!(e))
        ),
    )
}

fn assignment_size(s: &Struct) -> usize {
    PersistentArrayExt::size(PersistentArray::<Rat>::cast_ref(s.assignment()))
}

/// `checkIsNextVar x` (private).
fn check_is_next_var(m: &mut LinearM<'_>, x: &Nat) -> Res<()> {
    if *x != Nat::small(assignment_size(&get_struct(m)?)) {
        return throw_error(
            m.inner_mut(),
            m!("`grind linarith` internal error, assigning variable out of order"),
        );
    }
    Ok(())
}

/// `traceAssignment x v` (private).
fn trace_assignment(m: &mut LinearM<'_>, x: &Nat, v: &Rat) -> Res<()> {
    if !crate::handles::is_tracing_enabled(m.inner_mut(), CLS_ASSIGN.get()) {
        return Ok(());
    }
    let xe = get_var(m, x)?;
    let q = quote_if_arith_term(xe);
    let vs = rat_to_string(v);
    trace(m.inner_mut(), CLS_ASSIGN.get(), |_| {
        Ok(m!(q, " := ", of_text(&vs)))
    })
}

/// `setAssignment x v` (private).
pub fn set_assignment(m: &mut LinearM<'_>, x: &Nat, v: Rat) -> Res<()> {
    check_is_next_var(m, x)?;
    trace_assignment(m, x, &v)?;
    modify_struct_with(m, move |s: Struct| {
        let a = PersistentArray::<Rat>::cast_ref(s.assignment())
            .clone()
            .push(v);
        s.with_assignment(a.into_obj())
    });
    Ok(())
}

fn cnstrs_at<T: Value>(arr: &lean_obj::Obj, x: &Nat) -> Res<Vec<T>> {
    let a = PersistentArray::<PersistentArray<T>>::cast_ref(arr);
    match x.to_small().and_then(|i| a.get(i)) {
        Some(cs) => Ok(cs.foldl(Vec::new(), |mut v, c| {
            v.push(c.clone());
            v
        })),
        None => panic_m("PANIC at outOfBounds Init.GetElem:18:2: index out of bounds"),
    }
}

/// `getBestLower? x`: the largest lower bound of `x` (strict preferred on ties) and its
/// constraint.
pub fn get_best_lower_q(m: &mut LinearM<'_>, x: &Nat) -> Res<LOption<Prod<Rat, IneqCnstr>>> {
    let s = get_struct(m)?;
    let mut best: Option<(Rat, IneqCnstr)> = None;
    for c2 in cnstrs_at::<IneqCnstr>(s.lowers(), x)? {
        let PolyView::Add { k, p, .. } = c2.p().view() else {
            return throw_unexpected_ineq(m, &c2);
        };
        let (k, p) = (k.clone(), p.clone());
        let Some(v) = poly_eval_q(m, &p)?.get().cloned() else {
            return throw_unexpected_ineq(m, &c2);
        };
        let lower2 = rat::div(&v, of_int(&k.neg()));
        match &best {
            Some((lower, c)) => {
                if rat_lt(lower, &lower2) || (rat_eq(&lower2, lower) && c2.strict() && !c.strict())
                {
                    best = Some((lower2, c2));
                }
            }
            None => best = Some((lower2, c2)),
        }
    }
    Ok(LOption::from_option(best.map(|(r, c)| Prod::new(r, c))))
}

/// `getBestUpper? x`: the smallest upper bound of `x` (strict preferred on ties).
pub fn get_best_upper_q(m: &mut LinearM<'_>, x: &Nat) -> Res<LOption<Prod<Rat, IneqCnstr>>> {
    let s = get_struct(m)?;
    let mut best: Option<(Rat, IneqCnstr)> = None;
    for c2 in cnstrs_at::<IneqCnstr>(s.uppers(), x)? {
        let PolyView::Add { k, p, .. } = c2.p().view() else {
            return throw_unexpected_ineq(m, &c2);
        };
        let (k, p) = (k.clone(), p.clone());
        let Some(v) = poly_eval_q(m, &p)?.get().cloned() else {
            return throw_unexpected_ineq(m, &c2);
        };
        let upper2 = rat::div(&rat::neg(v), of_int(&k));
        match &best {
            Some((upper, c)) => {
                if rat_lt(&upper2, upper) || (rat_eq(&upper2, upper) && c2.strict() && !c.strict())
                {
                    best = Some((upper2, c2));
                }
            }
            None => best = Some((upper2, c2)),
        }
    }
    Ok(LOption::from_option(best.map(|(r, c)| Prod::new(r, c))))
}

/// `getDiseqValues x`: the values of `x` its disequalities exclude.
pub fn get_diseq_values(m: &mut LinearM<'_>, x: &Nat) -> Res<LArray<Prod<Rat, DiseqCnstr>>> {
    let s = get_struct(m)?;
    let mut r = Vec::new();
    for c in cnstrs_at::<DiseqCnstr>(s.diseqs(), x)? {
        let PolyView::Add { k, p, .. } = c.p().view() else {
            return throw_unexpected_diseq(m, &c);
        };
        let (k, p) = (k.clone(), p.clone());
        let Some(v) = poly_eval_q(m, &p)?.get().cloned() else {
            return throw_unexpected_diseq(m, &c);
        };
        r.push(Prod::new(rat::div(&rat::neg(v), of_int(&k)), c));
    }
    Ok(LArray::from_vec(r))
}

/// `findDiseq? v dvals`.
pub fn find_diseq_q(v: &Rat, dvals: &LArray<Prod<Rat, DiseqCnstr>>) -> LOption<DiseqCnstr> {
    LOption::from_option(
        dvals
            .iter()
            .find(|p| rat_eq(p.fst(), v))
            .map(|p| p.snd().clone()),
    )
}

/// `inDiseqValues v dvals`.
pub fn in_diseq_values(v: &Rat, dvals: &LArray<Prod<Rat, DiseqCnstr>>) -> bool {
    dvals.iter().any(|p| rat_eq(p.fst(), v))
}

/// `geAvoiding v dvals`: the first of `v, v+1, …` not excluded.
pub fn ge_avoiding(v: Rat, dvals: &LArray<Prod<Rat, DiseqCnstr>>) -> Rat {
    let mut v = v;
    while in_diseq_values(&v, dvals) {
        v = rat::add(v, of_int(&Int::from_i64(1)));
    }
    v
}

/// `leAvoiding v dvals`: the first of `v, v-1, …` not excluded.
pub fn le_avoiding(v: Rat, dvals: &LArray<Prod<Rat, DiseqCnstr>>) -> Rat {
    let mut v = v;
    while in_diseq_values(&v, dvals) {
        v = rat::sub(v, of_int(&Int::from_i64(1)));
    }
    v
}

/// `resolveLowerUpperConflict c₁ c₂`: the combination of conflicting bounds asserted.
pub fn resolve_lower_upper_conflict(m: &mut LinearM<'_>, c1: IneqCnstr, c2: IneqCnstr) -> Res<()> {
    if crate::handles::is_tracing_enabled(m.inner_mut(), CLS_CONFLICT.get()) {
        let e1 = ineq_cnstr_denote_expr(m, &c1)?;
        let e2 = ineq_cnstr_denote_expr(m, &c2)?;
        trace(m.inner_mut(), CLS_CONFLICT.get(), |_| Ok(m!(e1, ", ", e2)))?;
    }
    let PolyView::Add { k: a1, p: p1, .. } = c1.p().view() else {
        return throw_unexpected_ineq(m, &c1);
    };
    let PolyView::Add { k: a2, p: p2, .. } = c2.p().view() else {
        return throw_unexpected_ineq(m, &c2);
    };
    let p = combine(
        mul(p1.clone(), &a2.nat_abs().to_int()),
        mul(p2.clone(), &a1.nat_abs().to_int()),
    );
    let strict = c1.strict() || c2.strict();
    let c = IneqCnstr::mk(p, strict, IneqCnstrProof::combine(c1.clone(), c2.clone()));
    ineq_cnstr_assert(m, c)
}

/// `findInt? lower lowerStrict upper upperStrict dvals`: the first integer strictly/weakly between
/// the bounds that no disequality excludes.
pub fn find_int_q(
    lower: &Rat,
    lower_strict: bool,
    upper: &Rat,
    upper_strict: bool,
    dvals: &LArray<Prod<Rat, DiseqCnstr>>,
) -> LOption<Rat> {
    let one = Int::from_i64(1);
    let start = rat::ceil(lower.clone());
    let start = if rat_eq(&of_int(&start), lower) && lower_strict {
        start.add(&one)
    } else {
        start
    };
    let stop = rat::floor(upper.clone());
    let stop = if rat_eq(&of_int(&stop), upper) && upper_strict {
        stop.sub(&one)
    } else {
        stop
    };
    let mut v = start;
    loop {
        if v > stop {
            return LOption::none();
        }
        if in_diseq_values(&of_int(&v), dvals) {
            v = v.add(&one);
            continue;
        }
        return LOption::some(of_int(&v));
    }
}

/// `findRat lower upper dvals`: the midpoint, moved toward `upper` while excluded.
pub fn find_rat(lower: Rat, upper: Rat, dvals: &LArray<Prod<Rat, DiseqCnstr>>) -> Rat {
    let mut lower = lower;
    loop {
        let mid = rat::div(
            &rat::add(lower.clone(), upper.clone()),
            of_int(&Int::from_i64(2)),
        );
        if in_diseq_values(&mid, dvals) {
            lower = mid;
            continue;
        }
        return mid;
    }
}

/// `hasAssignment`: every variable has a value.
pub fn has_assignment(m: &mut LinearM<'_>) -> Res<bool> {
    let s = get_struct(m)?;
    Ok(
        PersistentArrayExt::size(PersistentArray::<lean_types::lean::expr::Expr>::cast_ref(
            s.vars(),
        )) == assignment_size(&s),
    )
}

#[allow(dead_code)]
fn _z() -> Rat {
    zero()
}

/// `findInt?`'s C entry signature (the bounds owned).
pub fn entry_find_int_q(
    lower: Rat,
    lower_strict: bool,
    upper: Rat,
    upper_strict: bool,
    dvals: &LArray<Prod<Rat, DiseqCnstr>>,
) -> LOption<Rat> {
    find_int_q(&lower, lower_strict, &upper, upper_strict, dvals)
}
