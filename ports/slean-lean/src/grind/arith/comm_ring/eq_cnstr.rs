//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/EqCnstr.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache
//! 2.0): the ring solver's Gröbner basis procedure: equations and disequalities, their simplification by the basis, superposition, the
//! basis and the queue, implied equalities, the Rabinowitsch transformation of field disequalities, and the solver's `check`. The
//! constraints and the rules that make one of another are the engine's ([`slean_meta_arena::grind::comm_ring`]); they stand in the goal's
//! store as [`super::store`] says.
//!
//! The generic `toRingExpr?` and `toSemiringExpr?` are written at the monads they are used at. A `(← …)` in a `trace[…]` or `trace_goal[…]`
//! message runs only when the class is enabled (after `updateLastTag` for `trace_goal`): both are `doElem` macros, expanded before the
//! do-notation lifts nested actions, so the actions land inside their `if (← isTracingEnabledFor cls)` branch.

use super::arith_insts::RingArith;
use super::non_comm::{
    get_term_non_comm_ring_id_q, get_term_non_comm_semiring_id_q, nc_get_ring, nc_get_ring_state,
    nc_get_semiring, nc_get_semiring_state,
};
use super::proof::{
    propagate_eq, set_char_one_diseq_unsat, set_diseq_unsat, set_eq_unsat,
    set_non_comm_ring_diseq_unsat, set_non_comm_semiring_diseq_unsat, set_semiring_diseq_unsat,
};
use super::reify::reify_q;
use super::ring_m::{
    char_one_inst_q, check_coeff_dvd, check_max_degree, check_max_steps, get_comm_ring,
    get_comm_ring_state, get_prime, get_term_ring_id_q, has_char, inc_steps, is_field,
    no_zero_divisors,
};
use super::safe_poly::{nonzero_char_q, poly_config, rewrite_m, spol_m, to_poly_q};
use super::semiring_m::expr_denote_as_ring_expr as denote_as_ring_expr;
use super::semiring_m::{get_comm_semiring, get_semiring_state, get_term_semiring_id_q};
use super::store::{Derived, Diseqn, Eqn, Given, change, read};
use super::types::{
    modify_comm_ring_state, non_comm_ring_m_run, non_comm_semiring_m_run, ring_m_run,
    semiring_m_run, with_check_coeff_dvd,
};
use crate::core::rt::core_m::CoreOps;
use crate::core::rt::message::{indent_d, indent_expr, of_expr, of_text};
use crate::grind::arith::comm_ring::types::{
    CompatRingState as RingState, CompatSemiringState as SemiringState,
};
use crate::grind::check_result::join;
use crate::grind::handles::{Res, core, meta, panic_goal, report_issue, sym, trace, trace_goal};
use crate::grind::meta_calls::mk_eq;
use crate::m;
use lean_obj::{Nat, Value};
use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, ExprView as RingExprView};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::check_result::CheckResult;
use lean_types::monad::{GoalM, NonCommRingM, NonCommSemiringM, RingM, SemiringM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_base::hash::table::FxHashMap;
use slean_base::heartbeats::{as_int, int, nat_abs};
use slean_base::linear::gcd_ext;
use slean_base::number::{Integer, Natural};
use slean_base::ring::{Modulo, Poly, Rewritten};
use slean_base::sync::Arc;
use slean_init::tactics::init::grind::ring::comm_solver as cs;
use slean_meta_arena::grind::comm_ring::cnstr::{DiseqCnstr, EqCnstr, EqWhy};
use slean_meta_arena::grind::comm_ring::{beats, cnstr};
use slean_meta_arena::grind::shared::shared;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt, PersistentHashSetExt};

/// `trace_goal[cls] msg` at a handle over `GoalM`: `msg` (and the actions it runs) evaluated only
/// when `cls` is enabled, after `updateLastTag`, as the macro's expansion runs them.
macro_rules! trace_goal_lazy {
    ($g:expr, $cls:expr, $msg:expr) => {
        if crate::grind::handles::is_tracing_enabled($g, $cls) {
            crate::grind::goal_limits::update_last_tag($g)?;
            let msg: lean_types::lean::message::MessageData = $msg;
            crate::core::rt::trace::add_trace(crate::grind::handles::meta($g), $cls, msg)?;
        }
    };
}

/// `trace[cls] msg` at a handle over `GoalM`: `msg` evaluated only when `cls` is enabled.
macro_rules! trace_lazy {
    ($g:expr, $cls:expr, $msg:expr) => {
        if crate::grind::handles::is_tracing_enabled($g, $cls) {
            let msg: lean_types::lean::message::MessageData = $msg;
            crate::core::rt::trace::add_trace(crate::grind::handles::meta($g), $cls, msg)?;
        }
    };
}

names! {
    CLS_SIMP = "grind.ring.simp";
    CLS_DEBUG_SIMP = "grind.debug.ring.simp";
    CLS_TRIVIAL = "grind.ring.assert.trivial";
    CLS_STORE = "grind.ring.assert.store";
    CLS_QUEUE = "grind.ring.assert.queue";
    CLS_SUPERPOSE = "grind.ring.superpose";
    CLS_DEBUG_BASIS = "grind.debug.ring.basis";
    CLS_DEBUG_SIMP_BASIS = "grind.debug.ring.simpBasis";
    CLS_BASIS = "grind.ring.assert.basis";
    CLS_ASSERT = "grind.ring.assert";
    CLS_RABINOWITSCH = "grind.debug.ring.rabinowitsch";
    CLS_DEBUG_IMP_EQ = "grind.debug.ring.impEq";
    CLS_IMP_EQ = "grind.ring.impEq";
    CLS_DEBUG_CHECK = "grind.debug.ring.check";
    DISEQ_TO_EQ = "Lean.Grind.CommRing.diseq_to_eq";
    DISEQ0_TO_EQ = "Lean.Grind.CommRing.diseq0_to_eq";
    INST_IS_CHAR_P_Q = "Lean.Grind.Ring.OfSemiring.instIsCharPQOfAddRightCancel";
}

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr";

/// `unreachable!` at `decl` (line and 0-based column of the macro in the Lean file) in `RingM`: [`panic_goal`].
pub(crate) fn unreachable_at<T>(
    g: &mut GoalM<'_>,
    module: &str,
    decl: &str,
    line: u32,
    col: u32,
) -> Res<T> {
    panic_goal(
        g,
        &format!("PANIC at {decl} {module}:{line}:{col}: unreachable code has been reached"),
    )
}

fn goal<'b, 'a>(m: &'b mut RingM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut()
}

/// What a step takes in Lean, `n` heartbeats.
fn charge(n: usize) {
    slean_leanobj::abi::add_heartbeats(slean_meta_arena::beats::charged(n as u64));
}

/// `Expr.sub a b` of the ring solver.
fn ring_sub(a: RingExpr, b: RingExpr) -> RingExpr {
    RingExpr::sub(a, b)
}

/// Whether `a` and `b` have the same normal form: `toPoly`, in a structure where multiplication doesn't commute `toPoly_nc`, with a
/// characteristic `toPolyC_nc`.
fn same_poly(a: &RingExpr, b: &RingExpr, commutative: bool, char: Option<&Nat>) -> bool {
    let char = char.map(Natural::from);
    let poly = |e| cs::poly_of(e, commutative, Modulo(char.as_ref()));
    poly(a) == poly(b)
}

/// `c.denoteExpr` at `RingM`.
fn eq_denote(m: &mut RingM<'_>, c: &Eqn) -> Res<Expr> {
    super::denote_expr::denote_eq(&mut super::arith_insts::RingArith(m), &c.p)
}

/// `p.denoteExpr` at `RingM`.
fn poly_denote(m: &mut RingM<'_>, p: &Poly) -> Res<Expr> {
    crate::sym::arith::denote_expr::denote_poly(&mut super::arith_insts::RingArith(m), p)
}

/// `c.denoteExpr` of a disequality at `RingM`.
fn diseq_denote(m: &mut RingM<'_>, c: &Diseqn) -> Res<Expr> {
    super::denote_expr::denote_diseq(&mut super::arith_insts::RingArith(m), &c.d.p)
}

/// `inSameRing? a b` (private): the ring of both terms.
pub fn in_same_ring_q(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<LOption<Nat>> {
    let Some(id) = get_term_ring_id_q(g, a)?.get().cloned() else {
        return Ok(LOption::none());
    };
    let Some(id2) = get_term_ring_id_q(g, b)?.get().cloned() else {
        return Ok(LOption::none());
    };
    if id != id2 {
        return Ok(LOption::none());
    }
    Ok(LOption::some(id))
}

/// `inSameSemiring? a b` (private).
pub fn in_same_semiring_q(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<LOption<Nat>> {
    let Some(id) = get_term_semiring_id_q(g, a)?.get().cloned() else {
        return Ok(LOption::none());
    };
    let Some(id2) = get_term_semiring_id_q(g, b)?.get().cloned() else {
        return Ok(LOption::none());
    };
    if id != id2 {
        return Ok(LOption::none());
    }
    Ok(LOption::some(id))
}

/// `inSameNonCommRing? a b` (private).
pub fn in_same_non_comm_ring_q(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<LOption<Nat>> {
    let Some(id) = get_term_non_comm_ring_id_q(g, a)?.get().cloned() else {
        return Ok(LOption::none());
    };
    let Some(id2) = get_term_non_comm_ring_id_q(g, b)?.get().cloned() else {
        return Ok(LOption::none());
    };
    if id != id2 {
        return Ok(LOption::none());
    }
    Ok(LOption::some(id))
}

/// `inSameNonCommSemiring? a b` (private).
pub fn in_same_non_comm_semiring_q(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<LOption<Nat>> {
    let Some(id) = get_term_non_comm_semiring_id_q(g, a)?.get().cloned() else {
        return Ok(LOption::none());
    };
    let Some(id2) = get_term_non_comm_semiring_id_q(g, b)?.get().cloned() else {
        return Ok(LOption::none());
    };
    if id != id2 {
        return Ok(LOption::none());
    }
    Ok(LOption::some(id))
}

/// `mkEqCnstr p h`: a new equation with the next id, its sugar the polynomial's degree.
fn mk_eq_cnstr(m: &mut RingM<'_>, p: Poly, why: EqWhy<Given>) -> Res<Eqn> {
    let id = Natural::from(get_comm_ring_state(m)?.next_id());
    let sugar = p.degree();
    modify_comm_ring_state(m, |s| {
        let n = s.next_id().add(&Nat::small(1));
        s.with_next_id(n)
    });
    charge(beats::EQ_CNSTR);
    Ok(shared(EqCnstr { p, why, sugar, id }))
}

/// `toRingExpr? e` (private, generic) given the current `RingState`: the reified term or variable
/// of `e`.
fn to_ring_expr_q(g: &mut GoalM<'_>, ring: &RingState, e: &Expr) -> Res<Option<RingExpr>> {
    let key = ExprPtr::mk(e.clone());
    if let Some(re) = PersistentHashMap::<ExprPtr, RingExpr>::cast_ref(ring.denote()).find(&key) {
        return Ok(Some(re.clone()));
    }
    if let Some(x) = PersistentHashMap::<ExprPtr, Nat>::cast_ref(ring.var_map()).find(&key) {
        return Ok(Some(RingExpr::var(x.clone())));
    }
    report_issue(
        g,
        m!("failed to convert to ring expression", indent_expr(e)),
    )?;
    Ok(None)
}

/// `toRingExpr? e` at `RingM`.
fn ring_to_ring_expr_q(m: &mut RingM<'_>, e: &Expr) -> Res<Option<RingExpr>> {
    let ring =
        crate::grind::arith::comm_ring::types::comm_ring_state_to_ring(&get_comm_ring_state(m)?)
            .clone();
    to_ring_expr_q(goal(m), &ring, e)
}

/// `toSemiringExpr? e` (private, generic) given the current `SemiringState`.
fn to_semiring_expr_q(
    g: &mut GoalM<'_>,
    semiring: &SemiringState,
    e: &Expr,
) -> Res<Option<RingExpr>> {
    let key = ExprPtr::mk(e.clone());
    if let Some(re) = PersistentHashMap::<ExprPtr, RingExpr>::cast_ref(semiring.denote()).find(&key)
    {
        return Ok(Some(re.clone()));
    }
    if let Some(x) = PersistentHashMap::<ExprPtr, Nat>::cast_ref(semiring.var_map()).find(&key) {
        return Ok(Some(RingExpr::var(x.clone())));
    }
    report_issue(
        g,
        m!("failed to convert to semiring expression", indent_expr(e)),
    )?;
    Ok(None)
}

/// `p.findSimp?`: for the first term of `p` for which the basis has one, the best of the equations whose leading monomial divides that
/// term's: one whose leading coefficient divides the term's before one whose doesn't, then one with fewer terms. With `checkCoeffDvd`, in a
/// ring with zero divisors, its leading coefficient isn't larger than the term's.
fn find_simp(m: &mut RingM<'_>, p: &Poly) -> Res<Option<Eqn>> {
    // (Lean asks for both at each term, before it looks at the basis)
    let whole = p.length() != 0 && check_coeff_dvd(m)? && !no_zero_divisors(m)?;
    let found = read(m, |s| {
        cnstr::find_in(s.basis(), p, whole).map(|(i, c)| (i, Arc::clone(c)))
    })?;
    charge(match &found {
        Some((i, _)) => beats::find(*i, true),
        None => beats::find(p.length(), false),
    });
    Ok(found.map(|(_, c)| c))
}

/// The constant equation `numEq0?`.
fn zero(m: &mut RingM<'_>) -> Res<Option<Eqn>> {
    read(m, |s| s.zero().cloned())
}

/// `p.simpM? c.p`: `p` rewritten by `c`, if `c` applies, and a step for each term of what comes out.
fn rewrite(m: &mut RingM<'_>, p: &Poly, c: &Eqn) -> Res<Option<Rewritten>> {
    let Some(r) = rewrite_m(m, p, &c.p)? else {
        charge(beats::NOT_REWRITTEN);
        return Ok(None);
    };
    let has_char = nonzero_char_q(m)?.get().is_some();
    charge(beats::rewritten(&r, has_char));
    inc_steps(goal(m), Nat::small(r.p.length()))?;
    trace_goal_lazy!(goal(m), CLS_SIMP.get(), m!(poly_denote(m, &r.p)?));
    Ok(Some(r))
}

/// `d.simplifyWith c`: `d.p` rewritten by `c`, if `c` applies.
fn simplify_derivation_with(m: &mut RingM<'_>, d: Derived, c: &Eqn) -> Res<Derived> {
    Ok(match rewrite(m, &d.p, c)? {
        Some(r) => cnstr::derived(d, c, r),
        None => d,
    })
}

/// `d.simplify`: `d.p` simplified by the constant equation and the basis until nothing applies.
fn simplify_derivation(m: &mut RingM<'_>, mut d: Derived) -> Res<Derived> {
    loop {
        // `d.simplifyNumEq0`
        charge(beats::LOOK);
        if let Some(zero) = zero(m)? {
            d = cnstr::derived_mod(d, &zero);
        }
        if check_max_steps(goal(m))? {
            return Ok(d);
        }
        let Some(c) = find_simp(m, &d.p)? else {
            trace_goal_lazy!(
                goal(m),
                CLS_DEBUG_SIMP.get(),
                m!("simplified", indent_d(of_expr(&poly_denote(m, &d.p)?)))
            );
            return Ok(d);
        };
        d = simplify_derivation_with(m, d, &c)?;
    }
}

/// `c₁.simplifyWithCore c₂`: `c₁` rewritten by `c₂`, if `c₂` applies.
fn simplify_with_core(m: &mut RingM<'_>, c1: &Eqn, c2: &Eqn) -> Res<Option<Eqn>> {
    Ok(rewrite(m, &c1.p, c2)?.map(|r| cnstr::rewritten(c1, c2, r)))
}

/// `c₁.simplifyWithExhaustively c₂`: `c₁` rewritten by `c₂` while it applies.
fn simplify_with_exhaustively(m: &mut RingM<'_>, mut c1: Eqn, c2: &Eqn) -> Res<Eqn> {
    while let Some(c) = simplify_with_core(m, &c1, c2)? {
        c1 = c;
    }
    Ok(c1)
}

/// `c.simplify`: `c` simplified by the constant equation and the basis, with `checkCoeffDvd` set (see Lean's note: replacing an equation
/// by a non-monic rewrite would lose information).
fn simplify(m: &mut RingM<'_>, c: Eqn) -> Res<Eqn> {
    with_check_coeff_dvd(m, |m| {
        let (mut c, mut steps) = (c, 0);
        let r = loop {
            // `simplifyUsingNumEq0`
            charge(beats::LOOK);
            if let Some(zero) = zero(m)? {
                c = cnstr::normalized(&c, &zero);
            }
            if check_max_steps(goal(m))? {
                break c;
            }
            let Some(by) = find_simp(m, &c.p)? else {
                trace_goal_lazy!(
                    goal(m),
                    CLS_DEBUG_SIMP.get(),
                    m!("simplified", indent_d(of_expr(&eq_denote(m, &c)?)))
                );
                break c;
            };
            // `simplifyWith`
            if let Some(now) = simplify_with_core(m, &c, &by)? {
                c = now;
            }
            steps += 1;
        };
        charge(beats::simplify(steps));
        Ok(r)
    })
}

/// `EqCnstr.checkConstant`, for a program's own object.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.checkConstant", boxed)]
pub fn entry_check_constant(
    m: &mut RingM<'_>,
    c: lean_types::lean::meta::tactic::grind::arith::comm_ring::types::EqCnstr,
) -> Res<bool> {
    let c = super::store::of_object(m, &c);
    check_constant(m, &c)
}

/// `c.checkConstant`: `true` when `c.p` is a constant, which is then trivial, a contradiction, or the new constant equation `numEq0?`.
fn check_constant(m: &mut RingM<'_>, c: &Eqn) -> Res<bool> {
    charge(beats::LOOK);
    let Some(n) = c.p.as_num() else {
        return Ok(false);
    };
    if n.is_zero() {
        trace_goal_lazy!(goal(m), CLS_TRIVIAL.get(), m!(eq_denote(m, c)?));
        return Ok(true);
    }
    if has_char(m)? || (*nat_abs(n) == Natural::ONE && is_field(m)?) {
        set_eq_unsat(m, c)?;
        return Ok(true);
    }
    let mut c = Arc::clone(c);
    let mut n = n.clone();
    if n.is_below_zero() {
        n = int(-n);
        c = cnstr::multiplied(&c, Integer::from(-1), Poly::num(n.clone()));
    }
    if let Some(zero) = zero(m)? {
        let Some(k) = zero.p.as_num() else {
            return unreachable_at(
                goal(m),
                MODULE,
                "Lean.Meta.Grind.Arith.CommRing.EqCnstr.checkConstant",
                224,
                27,
            );
        };
        let (g, a, b) = gcd_ext(&n, k);
        if g == *k {
            trace_goal_lazy!(goal(m), CLS_TRIVIAL.get(), m!(eq_denote(m, &c)?));
            return Ok(true);
        }
        c = cnstr::common(&c, &zero, [g, a, b]);
    }
    change(m, |s| s.set_zero(Arc::clone(&c)))?;
    modify_comm_ring_state(m, |s| s.with_num_eq0_updated(true));
    trace_goal_lazy!(goal(m), CLS_STORE.get(), m!(eq_denote(m, &c)?));
    Ok(true)
}

/// `c.simplifyAndCheck`: the simplified equation, or `None` when it's a constant.
fn simplify_and_check(m: &mut RingM<'_>, c: Eqn) -> Res<Option<Eqn>> {
    let c = simplify(m, c)?;
    Ok((!check_constant(m, &c)?).then_some(c))
}

/// `c.addToBasisCore`, with `addSorted`.
fn add_to_basis_core(m: &mut RingM<'_>, c: Eqn) -> Res<()> {
    trace_lazy!(goal(m), CLS_DEBUG_BASIS.get(), m!(eq_denote(m, &c)?));
    change(m, |s| {
        let unit = slean_base::ring::Mon::unit();
        let at = cnstr::place(s.basis(), c.p.leading_monomial().unwrap_or(&unit));
        charge(beats::based(at));
        let mut basis = s.basis().to_vec();
        basis.insert(at, c);
        s.set_basis(basis);
    })?;
    modify_comm_ring_state(m, |s| s.with_recheck(true));
    Ok(())
}

/// `c.addToQueue`: queues an equation of acceptable degree that's no constant.
fn add_to_queue(m: &mut RingM<'_>, c: Eqn) -> Res<()> {
    if check_max_steps(goal(m))? || check_constant(m, &c)? {
        return Ok(());
    }
    trace_goal_lazy!(goal(m), CLS_QUEUE.get(), m!(eq_denote(m, &c)?));
    if check_max_degree(goal(m), &c.p)? {
        return Ok(());
    }
    charge(beats::QUEUED);
    change(m, |s| s.enqueue(c))
}

/// `c.superposeWith`: the S-polynomials of `c` with the equations of the basis whose leading monomials share a variable with `c`'s,
/// queued.
fn superpose_with(m: &mut RingM<'_>, c: &Eqn) -> Res<()> {
    if check_max_steps(goal(m))? {
        return Ok(());
    }
    charge(beats::SUPERPOSE);
    let Some(mon) = c.p.leading_monomial() else {
        return Ok(());
    };
    for c2 in read(m, |s| Arc::clone(s.basis()))?.iter() {
        let shares = |m2| mon.shares_var(m2);
        if !c2.p.leading_monomial().is_some_and(shares) {
            continue;
        }
        let s = spol_m(m, &c.p, &c2.p)?.expect("two that have a leading term");
        let has_char = nonzero_char_q(m)?.get().is_some();
        charge(beats::superposed(&s, has_char));
        trace_goal_lazy!(
            goal(m),
            CLS_SUPERPOSE.get(),
            m!(
                eq_denote(m, c)?,
                "\nwith: ",
                eq_denote(m, c2)?,
                "\nresult: ",
                poly_denote(m, &s.p)?,
                " = 0"
            )
        );
        let (p, why) = cnstr::superposed(c, c2, s);
        let e = mk_eq_cnstr(m, p, why)?;
        add_to_queue(m, e)?;
    }
    Ok(())
}

/// `c.toMonic`: the leading coefficient made `1` when invertible (modulo a nonzero characteristic), the coefficients divided by their gcd
/// without zero divisors, or the sign made positive.
fn to_monic(m: &mut RingM<'_>, c: Eqn) -> Res<Eqn> {
    let k = c.p.leading_coefficient();
    if *k == Integer::ONE {
        charge(1);
        return Ok(c);
    }
    let cfg = poly_config(m)?;
    let r = 'made: {
        if let Some(char) = cfg.modulo().0 {
            let char = Integer::from(as_int(char).clone());
            let (g, alpha, _) = gcd_ext(k, &char);
            if g == Integer::ONE {
                let alpha = match alpha.is_below_zero() {
                    true => int(alpha.ediv_emod(&char).1),
                    false => alpha,
                };
                let p = c.p.mul_const(&alpha, cfg.modulo());
                break 'made Some(cnstr::multiplied(&c, alpha, p));
            }
        }
        if no_zero_divisors(m)? {
            let g = Integer::from(as_int(&c.p.gcd_coeffs()).clone());
            if g != Integer::ONE {
                let g = if k.is_below_zero() { int(-g) } else { g };
                break 'made Some(cnstr::divided(&c, g));
            }
        }
        k.is_below_zero().then(|| {
            let whole = Modulo(None);
            let p = c.p.mul_const(&Integer::from(-1), whole);
            cnstr::multiplied(&c, Integer::from(-1), p)
        })
    };
    charge(beats::MONIC);
    Ok(r.unwrap_or(c))
}

/// `c.simplifyBasis`: every equation of the basis that `c` rewrites is taken out, and queued in its rewritten form (with `checkCoeffDvd`
/// set).
fn simplify_basis(m: &mut RingM<'_>, c: &Eqn) -> Res<()> {
    with_check_coeff_dvd(m, |m| {
        trace_lazy!(
            goal(m),
            CLS_DEBUG_SIMP_BASIS.get(),
            m!("using: ", eq_denote(m, c)?)
        );
        let Some(mon) = c.p.leading_monomial() else {
            return Ok(());
        };
        let mut kept = Vec::new();
        for c1 in read(m, |s| Arc::clone(s.basis()))?.iter() {
            let divides = c1.p.leading_monomial().is_some_and(|m1| mon.divides(m1));
            // (only the first step says whether it stays: one that `checkCoeffDvd` doesn't allow leaves it as it is)
            let first = match divides {
                true => simplify_with_core(m, c1, c)?,
                false => None,
            };
            let Some(first) = first else {
                kept.push(Arc::clone(c1));
                continue;
            };
            let now = simplify_with_exhaustively(m, first, c)?;
            trace_lazy!(
                goal(m),
                CLS_DEBUG_SIMP_BASIS.get(),
                m!("simplified: ", eq_denote(m, &now)?)
            );
            if !check_constant(m, &now)? {
                add_to_queue(m, now)?;
            }
        }
        change(m, |s| s.set_basis(kept))
    })
}

/// `c.addToBasisAfterSimp`.
fn add_to_basis_after_simp(m: &mut RingM<'_>, c: Eqn) -> Res<()> {
    let c = to_monic(m, c)?;
    simplify_basis(m, &c)?;
    superpose_with(m, &c)?;
    trace_goal_lazy!(goal(m), CLS_BASIS.get(), m!(eq_denote(m, &c)?));
    add_to_basis_core(m, c)
}

/// `checkNumEq0Updated` (private): after `numEq0?` changed, the basis goes back to the queue.
fn check_num_eq0_updated(m: &mut RingM<'_>) -> Res<()> {
    if get_comm_ring_state(m)?.num_eq0_updated() {
        modify_comm_ring_state(m, |s| s.with_num_eq0_updated(false));
        let basis = change(m, |s| {
            let basis = Arc::clone(s.basis());
            s.set_basis(Vec::new());
            basis
        })?;
        for c in basis.iter() {
            add_to_queue(m, Arc::clone(c))?;
        }
    }
    Ok(())
}

/// `withCheckingNumEq0 k`: `try k finally checkNumEq0Updated`.
fn with_checking_num_eq0(m: &mut RingM<'_>, k: impl FnOnce(&mut RingM<'_>) -> Res<()>) -> Res<()> {
    lean_obj::except::try_finally(m, k, check_num_eq0_updated)
}

/// `c.addToBasis`.
fn add_to_basis(m: &mut RingM<'_>, c: Eqn) -> Res<()> {
    if check_max_degree(goal(m), &c.p)? {
        return Ok(());
    }
    with_checking_num_eq0(m, |m| match simplify_and_check(m, c)? {
        Some(c) => add_to_basis_after_simp(m, c),
        None => Ok(()),
    })
}

/// `addNewEq c`: linear equations go to the basis at once, the others to the queue.
fn add_new_eq(m: &mut RingM<'_>, c: Eqn) -> Res<()> {
    with_checking_num_eq0(m, |m| match simplify_and_check(m, c)? {
        Some(c) if c.p.degree() == Natural::ONE => add_to_basis_after_simp(m, c),
        Some(c) => add_to_queue(m, c),
        None => Ok(()),
    })
}

/// `addNewDiseq c`: `c` simplified with `checkCoeffDvd` set, and stored unless its polynomial is a constant (a contradiction when `0`).
fn add_new_diseq(m: &mut RingM<'_>, c: &Diseqn) -> Res<()> {
    let d = with_check_coeff_dvd(m, |m| simplify_derivation(m, Arc::clone(&c.d)))?;
    let given = Arc::clone(&c.given);
    let c = shared(DiseqCnstr { given, d });
    if let Some(k) = c.d.p.as_num() {
        if k.is_zero() {
            set_diseq_unsat(m, &c)?;
        } else if has_char(m)? {
            trace_goal_lazy!(goal(m), CLS_TRIVIAL.get(), m!(diseq_denote(m, &c)?));
        }
        return Ok(());
    }
    trace_lazy!(goal(m), CLS_STORE.get(), m!(diseq_denote(m, &c)?));
    // `saveDiseq`
    trace_goal_lazy!(goal(m), CLS_STORE.get(), m!(diseq_denote(m, &c)?));
    change(m, |s| s.add_diseq(c))
}

/// `a - b` as a polynomial.
fn difference(m: &mut RingM<'_>, ra: &RingExpr, rb: &RingExpr) -> Res<Option<Poly>> {
    to_poly_q(m, &ring_sub(ra.clone(), rb.clone()))
}

/// `processNewEq a b`: the equation `a = b` of the core, asserted in the ring or semiring of
/// both sides.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.processNewEq", boxed)]
pub fn process_new_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    if a.ptr_eq(&b) {
        return Ok(());
    }
    if let Some(ring_id) = in_same_ring_q(g, &a, &b)?.get().cloned() {
        ring_m_run(g, ring_id, |m| {
            // Equations carry no information in a ring of characteristic `1`.
            if char_one_inst_q(&mut RingArith(m))?.is_some() {
                return Ok(());
            }
            trace_goal_lazy!(
                goal(m),
                CLS_ASSERT.get(),
                m!(mk_eq(meta(goal(m)), a.clone(), b.clone())?)
            );
            let Some(ra) = ring_to_ring_expr_q(m, &a)? else {
                return Ok(());
            };
            let Some(rb) = ring_to_ring_expr_q(m, &b)? else {
                return Ok(());
            };
            let Some(p) = difference(m, &ra, &rb)? else {
                return Ok(());
            };
            let given = Given {
                a,
                b,
                ra,
                rb,
                semiring: None,
            };
            let c = mk_eq_cnstr(m, p, EqWhy::Given(given))?;
            add_new_eq(m, c)
        })
    } else if let Some(semiring_id) = in_same_semiring_q(g, &a, &b)?.get().cloned() {
        semiring_m_run(g, semiring_id, |s| {
            trace_goal_lazy!(
                s.inner_mut(),
                CLS_ASSERT.get(),
                m!(mk_eq(meta(s.inner_mut()), a.clone(), b.clone())?)
            );
            let st = get_semiring_state(s)?;
            let Some(sa) = to_semiring_expr_q(
                s.inner_mut(),
                crate::grind::arith::comm_ring::types::comm_semiring_state_to_semiring(&st),
                &a,
            )?
            else {
                return Ok(());
            };
            let st = get_semiring_state(s)?;
            let Some(sb) = to_semiring_expr_q(
                s.inner_mut(),
                crate::grind::arith::comm_ring::types::comm_semiring_state_to_semiring(&st),
                &b,
            )?
            else {
                return Ok(());
            };
            let ga = crate::grind::goal_types::get_generation(s.inner_mut(), &a)?;
            let lhs = denote_as_ring_expr(s, sa.clone(), ga)?;
            let gb = crate::grind::goal_types::get_generation(s.inner_mut(), &b)?;
            let rhs = denote_as_ring_expr(s, sb.clone(), gb)?;
            let ring_id = get_comm_semiring(s)?.ring_id().clone();
            ring_m_run(s.inner_mut(), ring_id, |m| {
                if char_one_inst_q(&mut RingArith(m))?.is_some() {
                    return Ok(());
                }
                let Some(ra) = reify_q(m, lhs, false)?.get().cloned() else {
                    return Ok(());
                };
                let Some(rb) = reify_q(m, rhs, false)?.get().cloned() else {
                    return Ok(());
                };
                let Some(p) = difference(m, &ra, &rb)? else {
                    return Ok(());
                };
                let given = Given {
                    a,
                    b,
                    ra,
                    rb,
                    semiring: Some([sa, sb]),
                };
                let c = mk_eq_cnstr(m, p, EqWhy::Given(given))?;
                add_new_eq(m, c)
            })
        })
    } else {
        Ok(())
    }
}

/// `pre e` (private): `shareCommon (← canon e)`, since the terms built here may not use the
/// instances the canonicalizer picks.
pub fn pre(g: &mut GoalM<'_>, e: Expr) -> Res<Expr> {
    let e = crate::sym::canon::sym_canon(sym(g), e)?;
    crate::sym::sym_m::share_common(sym(g), e)
}

/// `diseqToEq a b` (private): the Rabinowitsch transformation of `a ≠ b` in a field,
/// `(a - b) * (a - b)⁻¹ = 1`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.diseqToEq",
    boxed
)]
pub fn diseq_to_eq(m: &mut RingM<'_>, a: Expr, b: Expr) -> Res<()> {
    let ga = crate::grind::goal_types::get_generation(goal(m), &a)?;
    let gb = crate::grind::goal_types::get_generation(goal(m), &b)?;
    let generation = std::cmp::max(ga, gb);
    let ring = get_comm_ring(m)?;
    let Some(field_inst) = ring.field_inst_q().get().cloned() else {
        return unreachable_at(
            goal(m),
            MODULE,
            "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.diseqToEq",
            449,
            42,
        );
    };
    let sub_fn = crate::sym::arith::functions::get_sub_fn(&mut super::arith_insts::RingArith(m))?;
    let e = pre(goal(m), Expr::app(Expr::app(sub_fn, a.clone()), b.clone()))?;
    let e2 = e.clone();
    modify_comm_ring_state(m, move |s| {
        let set = PersistentHashSet::<Expr>::cast_ref(s.inv_set())
            .clone()
            .insert(e2);
        s.with_inv_set(set.into_obj())
    });
    let inv_fn = crate::sym::arith::functions::get_inv_fn(&mut super::arith_insts::RingArith(m))?;
    let e_inv = pre(goal(m), Expr::app(inv_fn, e.clone()))?;
    let mul_fn = crate::sym::arith::functions::get_mul_fn(&mut super::arith_insts::RingArith(m))?;
    let lhs = pre(goal(m), Expr::app(Expr::app(mul_fn, e), e_inv))?;
    crate::grind::internalize::internalize_impl(goal(m), lhs.clone(), generation, LOption::none())?;
    trace(goal(m), CLS_RABINOWITSCH.get(), |_| Ok(m!(lhs)))?;
    let one = crate::grind::arith::comm_ring::ring_m::get_one(m)?;
    let h = crate::grind::diseq::mk_diseq_proof(goal(m), a.clone(), b.clone())?;
    let ring = ring.to_ring().clone();
    let proof = [ring.r#type().clone(), field_inst, a, b, h]
        .into_iter()
        .fold(
            Expr::r#const(
                DISEQ_TO_EQ.get().clone(),
                List::from_vec(vec![ring.u().clone()]),
            ),
            Expr::app,
        );
    crate::grind::goal_types::push_eq(goal(m), lhs, one, proof).map(|_| ())
}

/// `diseqZeroToEq a b` (private): the Rabinowitsch transformation of `a ≠ 0`, `a * a⁻¹ = 1`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.diseqZeroToEq",
    boxed
)]
pub fn diseq_zero_to_eq(m: &mut RingM<'_>, a: Expr, b: Expr) -> Res<()> {
    let generation = crate::grind::goal_types::get_generation(goal(m), &a)?;
    let ring = get_comm_ring(m)?;
    let Some(field_inst) = ring.field_inst_q().get().cloned() else {
        return unreachable_at(
            goal(m),
            MODULE,
            "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.diseqZeroToEq",
            462,
            42,
        );
    };
    let a2 = a.clone();
    modify_comm_ring_state(m, move |s| {
        let set = PersistentHashSet::<Expr>::cast_ref(s.inv_set())
            .clone()
            .insert(a2);
        s.with_inv_set(set.into_obj())
    });
    let inv_fn = crate::sym::arith::functions::get_inv_fn(&mut super::arith_insts::RingArith(m))?;
    let a_inv = pre(goal(m), Expr::app(inv_fn, a.clone()))?;
    let mul_fn = crate::sym::arith::functions::get_mul_fn(&mut super::arith_insts::RingArith(m))?;
    let lhs = pre(goal(m), Expr::app(Expr::app(mul_fn, a.clone()), a_inv))?;
    crate::grind::internalize::internalize_impl(goal(m), lhs.clone(), generation, LOption::none())?;
    trace(goal(m), CLS_RABINOWITSCH.get(), |_| Ok(m!(lhs)))?;
    let one = crate::grind::arith::comm_ring::ring_m::get_one(m)?;
    let h = crate::grind::diseq::mk_diseq_proof(goal(m), a.clone(), b)?;
    let ring = ring.to_ring().clone();
    let proof = [ring.r#type().clone(), field_inst, a, h].into_iter().fold(
        Expr::r#const(
            DISEQ0_TO_EQ.get().clone(),
            List::from_vec(vec![ring.u().clone()]),
        ),
        Expr::app,
    );
    crate::grind::goal_types::push_eq(goal(m), lhs, one, proof).map(|_| ())
}

/// `mkNot (← mkEq a b)` for the assertion traces.
fn mk_not_eq(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<Expr> {
    let e = mk_eq(meta(g), a.clone(), b.clone())?;
    Ok(crate::data::vocab::expr3::mk_not(e))
}

/// `processNewDiseqCommRing a b` (private).
pub fn process_new_diseq_comm_ring(m: &mut RingM<'_>, a: Expr, b: Expr) -> Res<()> {
    trace_goal_lazy!(goal(m), CLS_ASSERT.get(), m!(mk_not_eq(goal(m), &a, &b)?));
    if let Some(char_inst) = char_one_inst_q(&mut RingArith(m))? {
        let ring = get_comm_ring(m)?.to_ring().clone();
        return set_char_one_diseq_unsat(
            goal(m),
            ring.u().clone(),
            ring.r#type().clone(),
            ring.semiring_inst().clone(),
            char_inst,
            a,
            b,
        );
    }
    let Some(ra) = ring_to_ring_expr_q(m, &a)? else {
        return Ok(());
    };
    let Some(rb) = ring_to_ring_expr_q(m, &b)? else {
        return Ok(());
    };
    let Some(p) = difference(m, &ra, &rb)? else {
        return Ok(());
    };
    if is_field(m)? {
        let char = has_char(m)?;
        if p.as_num().is_none() || !char {
            if matches!(rb.view(), RingExprView::Num { k } if Integer::from(k).is_zero()) {
                diseq_zero_to_eq(m, a, b)?;
            } else {
                diseq_to_eq(m, a, b)?;
            }
            return Ok(());
        }
    }
    let given = Given {
        a,
        b,
        ra,
        rb,
        semiring: None,
    };
    let (given, d) = (shared(given), cnstr::input(p));
    add_new_diseq(m, &shared(DiseqCnstr { given, d }))
}

/// `processNewDiseqCommSemiring a b` (private): through the envelope ring when the semiring
/// cancels additions, otherwise only a check of the normal forms.
pub fn process_new_diseq_comm_semiring(s: &mut SemiringM<'_>, a: Expr, b: Expr) -> Res<()> {
    let semiring = get_comm_semiring(s)?;
    let ring_id = semiring.ring_id().clone();
    if let Some(q_char_inst) = ring_m_run(s.inner_mut(), ring_id, |m| {
        char_one_inst_q(&mut RingArith(m))
    })? {
        // `let_expr Grind.Ring.OfSemiring.instIsCharPQOfAddRightCancel _ _ semiringInst _ charInst`
        let Some(args) =
            crate::sym::expr_match::safe::app_args(&q_char_inst, INST_IS_CHAR_P_Q.get(), 5)
        else {
            return crate::grind::handles::throw_error(
                s.inner_mut(),
                m!(
                    "`grind` internal error, unexpected `IsCharP` instance",
                    indent_expr(&q_char_inst)
                ),
            );
        };
        let sr = semiring.to_semiring();
        return set_char_one_diseq_unsat(
            s.inner_mut(),
            sr.u().clone(),
            sr.r#type().clone(),
            args[2].clone(),
            args[4].clone(),
            a,
            b,
        );
    }
    if crate::sym::arith::functions::get_add_right_cancel_inst_q(
        &mut super::arith_insts::SemiringArith(s),
    )?
    .is_some()
    {
        trace_goal_lazy!(
            s.inner_mut(),
            CLS_ASSERT.get(),
            m!(mk_not_eq(s.inner_mut(), &a, &b)?)
        );
        let st = get_semiring_state(s)?;
        let Some(sa) = to_semiring_expr_q(
            s.inner_mut(),
            crate::grind::arith::comm_ring::types::comm_semiring_state_to_semiring(&st),
            &a,
        )?
        else {
            return Ok(());
        };
        let st = get_semiring_state(s)?;
        let Some(sb) = to_semiring_expr_q(
            s.inner_mut(),
            crate::grind::arith::comm_ring::types::comm_semiring_state_to_semiring(&st),
            &b,
        )?
        else {
            return Ok(());
        };
        let ga = crate::grind::goal_types::get_generation(s.inner_mut(), &a)?;
        let lhs = denote_as_ring_expr(s, sa.clone(), ga)?;
        let gb = crate::grind::goal_types::get_generation(s.inner_mut(), &b)?;
        let rhs = denote_as_ring_expr(s, sb.clone(), gb)?;
        let ring_id = get_comm_semiring(s)?.ring_id().clone();
        ring_m_run(s.inner_mut(), ring_id, |m| {
            let Some(ra) = reify_q(m, lhs, false)?.get().cloned() else {
                return Ok(());
            };
            let Some(rb) = reify_q(m, rhs, false)?.get().cloned() else {
                return Ok(());
            };
            let Some(p) = difference(m, &ra, &rb)? else {
                return Ok(());
            };
            let given = Given {
                a,
                b,
                ra,
                rb,
                semiring: Some([sa, sb]),
            };
            let (given, d) = (shared(given), cnstr::input(p));
            add_new_diseq(m, &shared(DiseqCnstr { given, d }))
        })
    } else {
        let st = get_semiring_state(s)?;
        let Some(sa) = to_semiring_expr_q(
            s.inner_mut(),
            crate::grind::arith::comm_ring::types::comm_semiring_state_to_semiring(&st),
            &a,
        )?
        else {
            return Ok(());
        };
        let st = get_semiring_state(s)?;
        let Some(sb) = to_semiring_expr_q(
            s.inner_mut(),
            crate::grind::arith::comm_ring::types::comm_semiring_state_to_semiring(&st),
            &b,
        )?
        else {
            return Ok(());
        };
        if same_poly(&sa, &sb, true, None) {
            set_semiring_diseq_unsat(s, a, b, sa, sb)?;
        }
        Ok(())
    }
}

/// `processNewDiseqNonCommRing a b` (private): a contradiction when both sides normalize alike.
pub fn process_new_diseq_non_comm_ring(n: &mut NonCommRingM<'_>, a: Expr, b: Expr) -> Res<()> {
    if let Some(char_inst) = char_one_inst_q(&mut super::arith_insts::NcRingArith(n))? {
        let ring = nc_get_ring(n)?;
        return set_char_one_diseq_unsat(
            n.inner_mut(),
            ring.u().clone(),
            ring.r#type().clone(),
            ring.semiring_inst().clone(),
            char_inst,
            a,
            b,
        );
    }
    let st = nc_get_ring_state(n)?;
    let Some(ra) = to_ring_expr_q(n.inner_mut(), &st, &a)? else {
        return Ok(());
    };
    let st = nc_get_ring_state(n)?;
    let Some(rb) = to_ring_expr_q(n.inner_mut(), &st, &b)? else {
        return Ok(());
    };
    let ring = nc_get_ring(n)?;
    let char = ring.char_inst_q().get().map(|c| c.snd());
    if same_poly(&ra, &rb, false, char) {
        set_non_comm_ring_diseq_unsat(n, a, b, ra, rb)?;
    }
    Ok(())
}

/// `processNewDiseqNonCommSemiring a b` (private).
pub fn process_new_diseq_non_comm_semiring(
    n: &mut NonCommSemiringM<'_>,
    a: Expr,
    b: Expr,
) -> Res<()> {
    let semiring = nc_get_semiring(n)?;
    if let Some(ci) = semiring.char_inst_q().get()
        && *ci.snd() == Nat::small(1)
    {
        return set_char_one_diseq_unsat(
            n.inner_mut(),
            semiring.u().clone(),
            semiring.r#type().clone(),
            semiring.semiring_inst().clone(),
            ci.fst().clone(),
            a,
            b,
        );
    }
    let st = nc_get_semiring_state(n)?;
    let Some(sa) = to_semiring_expr_q(n.inner_mut(), &st, &a)? else {
        return Ok(());
    };
    let st = nc_get_semiring_state(n)?;
    let Some(sb) = to_semiring_expr_q(n.inner_mut(), &st, &b)? else {
        return Ok(());
    };
    if cs::poly_of_semiring(&sa, false) == cs::poly_of_semiring(&sb, false) {
        set_non_comm_semiring_diseq_unsat(n, a, b, sa, sb)?;
    }
    Ok(())
}

/// `processNewDiseq a b`: the disequality `a ≠ b` of the core, in the structure of both sides.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.processNewDiseq", boxed)]
pub fn process_new_diseq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    if let Some(ring_id) = in_same_ring_q(g, &a, &b)?.get().cloned() {
        ring_m_run(g, ring_id, |m| process_new_diseq_comm_ring(m, a, b))
    } else if let Some(id) = in_same_semiring_q(g, &a, &b)?.get().cloned() {
        semiring_m_run(g, id, |s| process_new_diseq_comm_semiring(s, a, b))
    } else if let Some(id) = in_same_non_comm_ring_q(g, &a, &b)?.get().cloned() {
        non_comm_ring_m_run(g, id, |n| process_new_diseq_non_comm_ring(n, a, b))
    } else if let Some(id) = in_same_non_comm_semiring_q(g, &a, &b)?.get().cloned() {
        non_comm_semiring_m_run(g, id, |n| process_new_diseq_non_comm_semiring(n, a, b))
    } else {
        Ok(())
    }
}

/// `needCheck` (private): the queue is not empty or the basis changed since the last check.
fn need_check(m: &mut RingM<'_>) -> Res<bool> {
    Ok(read(m, |s| s.queue_len() != 0)? || get_comm_ring_state(m)?.recheck())
}

/// `checkDiseqs` (private): the stored disequalities simplified again by the new basis.
fn check_diseqs(m: &mut RingM<'_>) -> Res<()> {
    for d in change(m, |s| s.take_diseqs())?.iter() {
        add_new_diseq(m, d)?;
        if crate::grind::goal_types::is_inconsistent(goal(m))? {
            return Ok(());
        }
    }
    Ok(())
}

/// `propagateEqs`'s state: whether an equality was propagated, and which term came to each polynomial, with its multiplier
/// (`PropagateEqMap`, read and written by key alone).
#[derive(Default)]
struct PropState {
    propagated: bool,
    map: FxHashMap<(Integer, Poly), (Expr, RingExpr)>,
}

/// `propagateEqs` (private): equalities between terms (variables and reified terms) whose
/// polynomials simplify to the same normal form.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.propagateEqs",
    boxed
)]
pub fn propagate_eqs(m: &mut RingM<'_>) -> Res<bool> {
    if crate::grind::goal_types::is_inconsistent(goal(m))? {
        return Ok(false);
    }
    let mut st = PropState::default();
    propagate_eqs_go(m, &mut st)?;
    Ok(st.propagated)
}

/// The `go` loop of `propagateEqs`: variables first, then the reified terms; it stops at the
/// step limit.
fn propagate_eqs_go(m: &mut RingM<'_>, st: &mut PropState) -> Res<()> {
    let vars = PersistentArray::<Expr>::cast_ref(
        crate::grind::arith::comm_ring::types::comm_ring_state_vars(&get_comm_ring_state(m)?),
    )
    .elems();
    for a in vars {
        if check_max_steps(goal(m))? {
            return Ok(());
        }
        let Some(ra) = ring_to_ring_expr_q(m, &a)? else {
            // (`go` has a state over `RingM`: the loop goes on)
            crate::grind::handles::report_panic(&format!(
                "PANIC at _private.{MODULE}.0.Lean.Meta.Grind.Arith.CommRing.propagateEqs {MODULE}:589:36: unreachable code has been reached"
            ));
            continue;
        };
        propagate_eqs_process(m, st, a, ra)?;
    }
    let entries =
        PersistentArray::<Prod<Expr, RingExpr>>::cast_ref(get_comm_ring_state(m)?.denote_entries())
            .elems();
    for e in entries {
        if check_max_steps(goal(m))? {
            return Ok(());
        }
        propagate_eqs_process(m, st, e.fst().clone(), e.snd().clone())?;
    }
    Ok(())
}

/// `propagateEqs.process a ra`.
fn propagate_eqs_process(m: &mut RingM<'_>, st: &mut PropState, a: Expr, ra: RingExpr) -> Res<()> {
    let Some(p) = to_poly_q(m, &ra)? else {
        return Ok(());
    };
    let d = simplify_derivation(m, cnstr::input(p))?;
    let k = cnstr::multiplier(&d);
    let ks = k.to_string();
    trace_goal_lazy!(
        goal(m),
        CLS_DEBUG_IMP_EQ.get(),
        m!(a, ", ", of_text(&ks), ", ", poly_denote(m, &d.p)?)
    );
    let key = (k, d.p.clone());
    let Some((b, rb)) = st.map.get(&key).cloned() else {
        st.map.insert(key, (a, ra));
        return Ok(());
    };
    if crate::grind::goal_types::is_eqv(goal(m), &a, &b)? {
        return Ok(());
    }
    let Some(p) = difference(m, &ra, &rb)? else {
        return Ok(());
    };
    let d = simplify_derivation(m, cnstr::input(p))?;
    if !d.p.is_zero() {
        trace_goal_lazy!(
            goal(m),
            CLS_IMP_EQ.get(),
            m!(
                "skip: ",
                mk_eq(meta(goal(m)), a.clone(), b.clone())?,
                ", k: ",
                of_text(&ks),
                ", not zero: ",
                poly_denote(m, &d.p)?
            )
        );
        return Ok(());
    }
    if cnstr::multiplier(&d) != Integer::ONE && !no_zero_divisors(m)? {
        trace_goal_lazy!(
            goal(m),
            CLS_IMP_EQ.get(),
            m!(
                "skip: ",
                mk_eq(meta(goal(m)), a.clone(), b.clone())?,
                ", k: ",
                of_text(&ks),
                ", noZeroDivisors: false"
            )
        );
        // (under the new `d`'s polynomial, as Lean has it)
        st.map.insert((key.0, d.p.clone()), (a, ra));
        return Ok(());
    }
    trace_goal_lazy!(
        goal(m),
        CLS_IMP_EQ.get(),
        m!(
            mk_eq(meta(goal(m)), a.clone(), b.clone())?,
            ", ",
            of_text(&ks),
            ", ",
            poly_denote(m, &d.p)?
        )
    );
    if check_max_steps(goal(m))? {
        return Ok(());
    }
    propagate_eq(m, a, b, ra, rb, &d)?;
    st.propagated = true;
    Ok(())
}

/// `checkRing`: the queue processed into the basis, then the disequalities and the implied
/// equalities.
pub fn check_ring(m: &mut RingM<'_>) -> Res<CheckResult> {
    if !need_check(m)? {
        return Ok(CheckResult::None);
    }
    let ty = get_comm_ring(m)?.to_ring().r#type().clone();
    trace_goal(goal(m), CLS_DEBUG_CHECK.get(), |_| Ok(m!(ty)))?;
    loop {
        core(goal(m)).check_system("ring")?;
        // `getNext?`
        let next = change(m, |s| s.next().map(|c| (c, s.queue_len())))?;
        let Some((c, left)) = next else {
            break;
        };
        charge(beats::next(left));
        inc_steps(goal(m), Nat::small(1))?;
        trace_goal_lazy!(goal(m), CLS_DEBUG_CHECK.get(), m!(eq_denote(m, &c)?));
        add_to_basis(m, c)?;
        if crate::grind::goal_types::is_inconsistent(goal(m))? {
            return Ok(CheckResult::Closed);
        }
        if check_max_steps(goal(m))? {
            return Ok(CheckResult::Progress);
        }
    }
    check_diseqs(m)?;
    if propagate_eqs(m)? {
        return Ok(CheckResult::Propagated);
    }
    modify_comm_ring_state(m, |s| s.with_recheck(false));
    Ok(CheckResult::Progress)
}

/// `check`'s body: every ring of the goal checked, the invariants checked before and after.
fn check_body(g: &mut GoalM<'_>) -> Res<CheckResult> {
    if check_max_steps(g)? {
        return Ok(CheckResult::None);
    }
    super::inv::check_invariants(g)?;
    lean_obj::except::try_finally(
        g,
        |g| {
            let mut result = CheckResult::None;
            let n = get_prime(g)?.rings().len();
            for ring_id in 0..n {
                let r = ring_m_run(g, Nat::small(ring_id), check_ring)?;
                result = join(result, r);
                if crate::grind::goal_types::is_inconsistent(g)? {
                    return Ok(CheckResult::Closed);
                }
            }
            Ok(result)
        },
        super::inv::check_invariants,
    )
}

/// `check`: the ring solver's satisfiability check (`profileitM` "grind ring").
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.check", boxed, ret_repr = u8)]
pub fn check(g: &mut GoalM<'_>) -> Res<CheckResult> {
    let opts = core(g).ctx().to_cold().options().clone();
    if crate::meta::imports::get_profiler(&opts) {
        profileit_goal(g, "grind ring", &opts, check_body)
    } else {
        check_body(g)
    }
}

/// `check'`: whether the check did anything.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.check'", boxed)]
pub fn check_prime(g: &mut GoalM<'_>) -> Res<bool> {
    Ok(check(g)? != CheckResult::None)
}

/// `profileitM Exception category opts x` in `GoalM`: `x` timed under the profiler's `category`
/// (only called when the profiler is on).
fn profileit_goal(
    g: &mut GoalM<'_>,
    category: &str,
    opts: &lean_types::lean::data::options::Options,
    x: fn(&mut GoalM<'_>) -> Res<CheckResult>,
) -> Res<CheckResult> {
    use lean_obj::closure::Closure;
    use lean_types::monad::GoalFamily;
    let action = Closure::from_monadic_fn::<GoalFamily>(0, move |g, _| match x(g) {
        Ok(v) => Ok(lean_obj::Obj::boxed(check_result_index(v))),
        Err(e) => Err(e.into_obj()),
    });
    let n = <GoalM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn_with(
        vec![lean_obj::Value::into_obj(action)],
        n + 1,
        |caps, mut args| {
            args.pop();
            lean_obj::closure::est_out(Ok(
                <Closure as lean_obj::Value>::from_obj(caps[0].take()).into_apply(args)
            ))
        },
    );
    let eio = bind
        .call(g, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r: Res<lean_obj::Obj> =
        ::lean_obj::retype_result(crate::data::util::profile::profileit_io_unsafe(
            &lean_obj::LString::new(category),
            opts,
            eio,
            Name::anonymous(),
        ));
    r.map(|o| match o.unbox() {
        Some(0) => CheckResult::None,
        Some(1) => CheckResult::Progress,
        Some(2) => CheckResult::Propagated,
        _ => CheckResult::Closed,
    })
}

fn check_result_index(r: CheckResult) -> usize {
    match r {
        CheckResult::None => 0,
        CheckResult::Progress => 1,
        CheckResult::Propagated => 2,
        CheckResult::Closed => 3,
    }
}
