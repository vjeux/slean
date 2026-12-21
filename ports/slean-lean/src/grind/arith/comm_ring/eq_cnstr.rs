//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/EqCnstr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ring solver's Gröbner basis procedure —
//! equations and disequalities, their simplification by the basis, superposition, the basis and
//! queue, implied equalities, the Rabinowitsch transformation of field disequalities, and the
//! solver's `check`.
//!
//! The generic `toRingExpr?`/`toSemiringExpr?` are written at the monads they are used at.
//! `Sym.Arith`'s denotations and operator getters are generic and stay Lean's: the ports call the
//! compiled module's specializations at `RingM`/`SemiringM` (calls-aux.txt). A `(← …)` in a
//! `trace[…]`/`trace_goal[…]` message runs only when the class is enabled (after `updateLastTag`
//! for `trace_goal`): both are `doElem` macros, expanded before the do-notation lifts nested
//! actions, so the actions land inside their `if (← isTracingEnabledFor cls)` branch.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use super::arith_insts::RingArith;
use super::non_comm::{
    get_term_non_comm_ring_id_q, get_term_non_comm_semiring_id_q, nc_get_ring, nc_get_ring_state,
    nc_get_semiring, nc_get_semiring_state,
};
use super::proof::{
    diseq_cnstr_set_unsat, eq_cnstr_set_unsat, get_multiplier, propagate_eq,
    set_char_one_diseq_unsat, set_non_comm_ring_diseq_unsat, set_non_comm_semiring_diseq_unsat,
    set_semiring_diseq_unsat,
};
use super::reify::reify_q;
use super::ring_m::{
    char_one_inst_q, check_coeff_dvd, check_max_degree, check_max_steps, get_comm_ring,
    get_comm_ring_state, get_prime, get_term_ring_id_q, has_char, inc_steps, is_field,
    is_queue_empty, no_zero_divisors,
};
use super::semiring_m::expr_denote_as_ring_expr as denote_as_ring_expr;
use super::semiring_m::{get_comm_semiring, get_semiring_state, get_term_semiring_id_q};
use super::types::{
    modify_comm_ring_state, non_comm_ring_m_run, non_comm_semiring_m_run, poly_derivation_p,
    ring_m_run, semiring_m_run, with_check_coeff_dvd,
};
use crate::core::rt::core_m::CoreOps;
use crate::core::rt::message::{indent_d, indent_expr, of_expr, of_text};
use crate::grind::arith::comm_ring::types::{
    CompatRingState as RingState, CompatSemiringState as SemiringState,
};
use crate::grind::arith::util::gcd_ext;
use crate::grind::check_result::join;
use crate::grind::handles::{Res, core, meta, panic_m, report_issue, sym, trace, trace_goal};
use crate::grind::meta_calls::mk_eq;
use crate::m;
use crate::name;
use crate::sym::arith::poly::{
    mon_divides, mon_shares_var, poly_degree, poly_divides, poly_lc, poly_lm, poly_num_terms,
};
use lean_obj::{Int, Nat, Value};
use lean_types::containers::ListView;
use lean_types::init::grind::ring::comm_solver::{
    Expr as RingExpr, ExprView as RingExprView, Mon, Poly, PolyView,
};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    DiseqCnstr, EqCnstr, EqCnstrProof, PolyDerivation,
};
use lean_types::lean::meta::tactic::grind::check_result::CheckResult;
use lean_types::monad::{GoalM, NonCommRingM, NonCommSemiringM, RingM, SemiringM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_init::tactics::init::grind::ring::comm_solver as cs;
use slean_rt::containers::{
    PersistentArrayExt, PersistentHashMapExt, PersistentHashSetExt, TreeSetExt,
};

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

name! {
    CLS_SIMP = "grind.ring.simp",
    CLS_DEBUG_SIMP = "grind.debug.ring.simp",
    CLS_TRIVIAL = "grind.ring.assert.trivial",
    CLS_STORE = "grind.ring.assert.store",
    CLS_QUEUE = "grind.ring.assert.queue",
    CLS_SUPERPOSE = "grind.ring.superpose",
    CLS_DEBUG_BASIS = "grind.debug.ring.basis",
    CLS_DEBUG_SIMP_BASIS = "grind.debug.ring.simpBasis",
    CLS_BASIS = "grind.ring.assert.basis",
    CLS_ASSERT = "grind.ring.assert",
    CLS_RABINOWITSCH = "grind.debug.ring.rabinowitsch",
    CLS_DEBUG_IMP_EQ = "grind.debug.ring.impEq",
    CLS_IMP_EQ = "grind.ring.impEq",
    CLS_DEBUG_CHECK = "grind.debug.ring.check",
    DISEQ_TO_EQ = "Lean.Grind.CommRing.diseq_to_eq",
    DISEQ0_TO_EQ = "Lean.Grind.CommRing.diseq0_to_eq",
    INST_IS_CHAR_P_Q = "Lean.Grind.Ring.OfSemiring.instIsCharPQOfAddRightCancel",
}

const MODULE: &str = "Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr";

/// `unreachable!` at `decl` (line and 0-based column of the macro in the Lean file): Lean's panic
/// message, then `GoalM`'s `default` (`throwError "<GoalM action default value>"`, the instance
/// in Grind/Types.lean that `RingM`'s reader layer lifts).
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

/// `panic! msg` in a monad over `GoalM`: the message, then `GoalM`'s `default`.
pub(crate) fn panic_goal<T>(g: &mut GoalM<'_>, msg: &str) -> Res<T> {
    let _ = panic_m::<()>(msg); // not a Lean exception: `panic_m`'s default, after its message
    crate::grind::handles::throw_error(g, m!("<GoalM action default value>"))
}

fn goal<'b, 'a>(m: &'b mut RingM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut()
}

fn zero() -> Int {
    Int::from_i64(0)
}

fn int(k: i64) -> Int {
    Int::from_i64(k)
}

fn is_num(p: &Poly) -> bool {
    matches!(p.view(), PolyView::Num { .. })
}

fn is_num_zero(p: &Poly) -> bool {
    matches!(p.view(), PolyView::Num { k } if *k == zero())
}

/// `Expr.sub a b` of the ring solver.
fn ring_sub(a: RingExpr, b: RingExpr) -> RingExpr {
    RingExpr::sub(a, b)
}

/// `p == q` (`instBEqPoly`).
fn poly_beq(p: &Poly, q: &Poly) -> bool {
    ::lean_types::init::grind::ring::comm_solver::lean_grind_comm_ring_inst_beq_poly_beq::<
        crate::data::derive_rt::Rt,
    >(p, q)
}

/// `c.denoteExpr` at `RingM`.
fn eq_denote(m: &mut RingM<'_>, c: &EqCnstr) -> Res<Expr> {
    super::denote_expr::eq_cnstr_denote_expr(&mut super::arith_insts::RingArith(m), c)
}

/// `p.denoteExpr` at `RingM`.
fn poly_denote(m: &mut RingM<'_>, p: &Poly) -> Res<Expr> {
    crate::sym::arith::denote_expr::denote_poly(&mut super::arith_insts::RingArith(m), p)
}

/// `d.denoteExpr` at `RingM`.
fn deriv_denote(m: &mut RingM<'_>, d: &PolyDerivation) -> Res<Expr> {
    super::denote_expr::poly_derivation_denote_expr(&mut super::arith_insts::RingArith(m), d)
}

/// `c.denoteExpr` of a disequality at `RingM`.
fn diseq_denote(m: &mut RingM<'_>, c: &DiseqCnstr) -> Res<Expr> {
    super::denote_expr::diseq_cnstr_denote_expr(&mut super::arith_insts::RingArith(m), c)
}

/// `inSameRing? a b` (private): the ring of both terms.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.inSameRing?", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.inSameSemiring?", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.inSameNonCommRing?", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.inSameNonCommSemiring?", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.mkEqCnstr", boxed, red_arg(x0, x1, x2 borrowed, x3 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn mk_eq_cnstr(m: &mut RingM<'_>, p: Poly, h: EqCnstrProof) -> Res<EqCnstr> {
    let id = get_comm_ring_state(m)?.next_id().clone();
    let sugar = poly_degree(&p);
    modify_comm_ring_state(m, |s| {
        let n = s.next_id().add(&Nat::small(1));
        s.with_next_id(n)
    });
    Ok(EqCnstr::mk(p, h, sugar, id))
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

/// `Mon.findSimp? k m`: an equation of the basis whose leading monomial divides `m` (and, with
/// `checkCoeffDvd` in a ring with zero divisors, whose leading coefficient is at most `|k|` in
/// absolute value). Among them, the first of those whose leading coefficient divides `k`, then
/// of those with the fewest terms.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.findSimp?", boxed)]
pub fn mon_find_simp_q(m: &mut RingM<'_>, k: &Int, mon: &Mon) -> Res<LOption<EqCnstr>> {
    let check_coeff = check_coeff_dvd(m)?;
    let no_zero_div = no_zero_divisors(m)?;
    let mut best: Option<(EqCnstr, bool)> = None;
    let basis = get_comm_ring_state(m)?.basis().clone();
    for c in basis.iter() {
        let lc = poly_lc(c.p());
        // `c.p.lc ∣ k` (`Int.decidableDvd`: `k % c.p.lc = 0`).
        let dvd = k.emod(&lc) == zero();
        if (!check_coeff || no_zero_div || lc.nat_abs() <= k.nat_abs()) && poly_divides(c.p(), mon)
        {
            let better = match &best {
                None => true,
                Some((b, b_dvd)) => {
                    (dvd && !b_dvd)
                        || (dvd == *b_dvd && poly_num_terms(c.p()) < poly_num_terms(b.p()))
                }
            };
            if better {
                best = Some((c.clone(), dvd));
            }
        }
    }
    Ok(LOption::from_option(best.map(|(c, _)| c)))
}

/// `Poly.findSimp? p`: an equation of the basis whose leading monomial divides a monomial of `p`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.findSimp?", boxed)]
pub fn poly_find_simp_q(m: &mut RingM<'_>, p: Poly) -> Res<LOption<EqCnstr>> {
    let mut p = p;
    loop {
        let rest = match p.view() {
            PolyView::Num { .. } => return Ok(LOption::none()),
            PolyView::Add { k, v, p: rest } => {
                if let Some(c) = mon_find_simp_q(m, k, v)?.get() {
                    return Ok(LOption::some(c.clone()));
                }
                rest.clone()
            }
            _ => unreachable!(),
        };
        p = rest;
    }
}

/// `PolyDerivation.simplifyWith d c`: `d.p` simplified by `c`, the derivation extended.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.PolyDerivation.simplifyWith", boxed)]
pub fn poly_derivation_simplify_with(
    m: &mut RingM<'_>,
    d: PolyDerivation,
    c: EqCnstr,
) -> Res<PolyDerivation> {
    let Some(r) = crate::grind::arith::comm_ring::safe_poly::entry_poly_simp_m_q(
        m,
        poly_derivation_p(&d),
        c.p().clone(),
    )?
    .get()
    .cloned() else {
        return Ok(d);
    };
    inc_steps(goal(m), poly_num_terms(r.p()))?;
    trace_goal_lazy!(goal(m), CLS_SIMP.get(), m!(poly_denote(m, r.p())?));
    Ok(PolyDerivation::step(
        r.p().clone(),
        r.k1().clone(),
        d,
        r.k2().clone(),
        r.m2().clone(),
        c,
    ))
}

/// `PolyDerivation.simplifyNumEq0 d`: `d.p` normalized by the constant equation `numEq0?`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.PolyDerivation.simplifyNumEq0", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn poly_derivation_simplify_num_eq0(
    m: &mut RingM<'_>,
    d: PolyDerivation,
) -> Res<PolyDerivation> {
    let Some(num_eq0) = get_comm_ring_state(m)?.num_eq0_q().get().cloned() else {
        return Ok(d);
    };
    let k = match num_eq0.p().view() {
        PolyView::Num { k } => k.nat_abs(),
        _ => return Ok(d),
    };
    let p = cs::norm_eq0(poly_derivation_p(&d), k);
    Ok(PolyDerivation::norm_eq0(p, d, num_eq0))
}

/// `PolyDerivation.simplify d`: `d.p` simplified by the basis until no equation applies.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.PolyDerivation.simplify", boxed)]
pub fn poly_derivation_simplify(m: &mut RingM<'_>, d: PolyDerivation) -> Res<PolyDerivation> {
    let mut d = d;
    loop {
        d = poly_derivation_simplify_num_eq0(m, d)?;
        if check_max_steps(goal(m))? {
            return Ok(d);
        }
        let Some(c) = poly_find_simp_q(m, poly_derivation_p(&d))?.get().cloned() else {
            trace_goal_lazy!(
                goal(m),
                CLS_DEBUG_SIMP.get(),
                m!("simplified", indent_d(of_expr(&deriv_denote(m, &d)?)))
            );
            return Ok(d);
        };
        d = poly_derivation_simplify_with(m, d, c)?;
    }
}

/// `EqCnstr.simplifyWithCore c₁ c₂`: `c₁` simplified by `c₂`, if `c₂` applies.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.simplifyWithCore", boxed)]
pub fn simplify_with_core(m: &mut RingM<'_>, c1: EqCnstr, c2: EqCnstr) -> Res<LOption<EqCnstr>> {
    let Some(r) = crate::grind::arith::comm_ring::safe_poly::entry_poly_simp_m_q(
        m,
        c1.p().clone(),
        c2.p().clone(),
    )?
    .get()
    .cloned() else {
        return Ok(LOption::none());
    };
    let h = EqCnstrProof::simp(
        r.k1().clone(),
        c1.clone(),
        r.k2().clone(),
        r.m2().clone(),
        c2,
    );
    let c = c1.with_p(r.p().clone()).with_h(h);
    inc_steps(goal(m), poly_num_terms(r.p()))?;
    trace_goal_lazy!(goal(m), CLS_SIMP.get(), m!(poly_denote(m, c.p())?));
    Ok(LOption::some(c))
}

/// `EqCnstr.simplifyWith c₁ c₂`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.simplifyWith", boxed)]
pub fn eq_cnstr_simplify_with(m: &mut RingM<'_>, c1: EqCnstr, c2: EqCnstr) -> Res<EqCnstr> {
    match simplify_with_core(m, c1.clone(), c2)?.get() {
        Some(c) => Ok(c.clone()),
        None => Ok(c1),
    }
}

/// `EqCnstr.simplifyWithExhaustively c₁ c₂`: `c₁` simplified by `c₂` while it applies.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.CommRing.EqCnstr.simplifyWithExhaustively",
    boxed
)]
pub fn simplify_with_exhaustively(m: &mut RingM<'_>, c1: EqCnstr, c2: EqCnstr) -> Res<EqCnstr> {
    let mut c1 = c1;
    loop {
        match simplify_with_core(m, c1.clone(), c2.clone())?.get() {
            Some(c) => c1 = c.clone(),
            None => return Ok(c1),
        }
    }
}

/// `EqCnstr.simplifyUsingNumEq0 c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.simplifyUsingNumEq0", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn simplify_using_num_eq0(m: &mut RingM<'_>, c: EqCnstr) -> Res<EqCnstr> {
    let Some(c2) = get_comm_ring_state(m)?.num_eq0_q().get().cloned() else {
        return Ok(c);
    };
    let k = match c2.p().view() {
        PolyView::Num { k } => k.nat_abs(),
        _ => return Ok(c),
    };
    let p = cs::norm_eq0(c.p().clone(), k.clone());
    let h = EqCnstrProof::num_eq0(k, c2, c.clone());
    Ok(c.with_p(p).with_h(h))
}

/// `EqCnstr.simplify c`: `c` simplified by the basis, with `checkCoeffDvd` set (see Lean's note:
/// replacing an equation by a non-monic rewrite would lose information).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.simplify", boxed)]
pub fn eq_cnstr_simplify(m: &mut RingM<'_>, c: EqCnstr) -> Res<EqCnstr> {
    with_check_coeff_dvd(m, |m| {
        let mut c = c;
        loop {
            c = simplify_using_num_eq0(m, c)?;
            if check_max_steps(goal(m))? {
                return Ok(c);
            }
            let Some(c2) = poly_find_simp_q(m, c.p().clone())?.get().cloned() else {
                trace_goal_lazy!(
                    goal(m),
                    CLS_DEBUG_SIMP.get(),
                    m!("simplified", indent_d(of_expr(&eq_denote(m, &c)?)))
                );
                return Ok(c);
            };
            c = eq_cnstr_simplify_with(m, c, c2)?;
        }
    })
}

/// `EqCnstr.checkConstant c`: `true` when `c.p` is a constant, which is then trivial, a
/// contradiction, or the new constant equation `numEq0?`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.checkConstant", boxed)]
pub fn eq_cnstr_check_constant(m: &mut RingM<'_>, c: EqCnstr) -> Res<bool> {
    let n = match c.p().view() {
        PolyView::Num { k } => k.clone(),
        _ => return Ok(false),
    };
    if n == zero() {
        trace_goal_lazy!(goal(m), CLS_TRIVIAL.get(), m!(eq_denote(m, &c)?));
    } else if has_char(m)? {
        eq_cnstr_set_unsat(m, c)?;
    } else if n.nat_abs() == Nat::small(1) && is_field(m)? {
        eq_cnstr_set_unsat(m, c)?;
    } else {
        let mut c = c;
        let mut n = n;
        if n < zero() {
            n = n.neg();
            let h = EqCnstrProof::mul(int(-1), c.clone());
            c = c.with_p(Poly::num(n.clone())).with_h(h);
        }
        if let Some(c2) = get_comm_ring_state(m)?.num_eq0_q().get().cloned() {
            let mm = match c2.p().view() {
                PolyView::Num { k } => k.clone(),
                _ => {
                    return unreachable_at(
                        goal(m),
                        MODULE,
                        "Lean.Meta.Grind.Arith.CommRing.EqCnstr.checkConstant",
                        224,
                        27,
                    );
                }
            };
            let r = gcd_ext(&n, &mm);
            let (g, a, b) = (
                r.fst().clone(),
                r.snd().fst().clone(),
                r.snd().snd().clone(),
            );
            if g == mm {
                trace_goal_lazy!(goal(m), CLS_TRIVIAL.get(), m!(eq_denote(m, &c)?));
                return Ok(true);
            }
            let h = EqCnstrProof::gcd(a, b, c.clone(), c2);
            c = c.with_p(Poly::num(g)).with_h(h);
        }
        let c3 = c.clone();
        modify_comm_ring_state(m, move |s| {
            s.with_num_eq0_q(LOption::some(c3))
                .with_num_eq0_updated(true)
        });
        trace_goal_lazy!(goal(m), CLS_STORE.get(), m!(eq_denote(m, &c)?));
    }
    Ok(true)
}

/// `EqCnstr.simplifyAndCheck c`: the simplified equation, or `none` when it is a constant.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.simplifyAndCheck", boxed)]
pub fn simplify_and_check(m: &mut RingM<'_>, c: EqCnstr) -> Res<LOption<EqCnstr>> {
    let c = eq_cnstr_simplify(m, c)?;
    if eq_cnstr_check_constant(m, c.clone())? {
        Ok(LOption::none())
    } else {
        Ok(LOption::some(c))
    }
}

/// `addSorted c cs` (private): `c` inserted before the first equation whose leading monomial is
/// not smaller (`grevlex`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.addSorted"
)]
pub fn add_sorted(c: EqCnstr, cs: List<EqCnstr>) -> List<EqCnstr> {
    let lm = poly_lm(c.p());
    let mut prefix: Vec<EqCnstr> = Vec::new();
    let mut rest = cs;
    let tail = loop {
        let next = match uncons(&rest) {
            None => break List::cons(c, List::nil()),
            Some((c2, tl)) => {
                if cs::grevlex(&lm, &poly_lm(c2.p())) == 2 {
                    break List::cons(c, rest);
                }
                prefix.push(c2);
                tl
            }
        };
        rest = next;
    };
    prefix
        .into_iter()
        .rev()
        .fold(tail, |acc, x| List::cons(x, acc))
}

/// `addToBasisCore c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.addToBasisCore", boxed)]
pub fn add_to_basis_core(m: &mut RingM<'_>, c: EqCnstr) -> Res<()> {
    trace_lazy!(goal(m), CLS_DEBUG_BASIS.get(), m!(eq_denote(m, &c)?));
    modify_comm_ring_state(m, move |s| {
        let basis = add_sorted(c, s.basis().clone());
        s.with_basis(basis).with_recheck(true)
    });
    Ok(())
}

/// `EqCnstr.addToQueue c`: queues a non-constant equation of acceptable degree.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.addToQueue", boxed)]
pub fn add_to_queue(m: &mut RingM<'_>, c: EqCnstr) -> Res<()> {
    if check_max_steps(goal(m))? {
        return Ok(());
    }
    if eq_cnstr_check_constant(m, c.clone())? {
        return Ok(());
    }
    trace_goal_lazy!(goal(m), CLS_QUEUE.get(), m!(eq_denote(m, &c)?));
    if check_max_degree(goal(m), c.p())? {
        return Ok(());
    }
    // In place: the queue (field 4 of `CommRingState`).
    modify_comm_ring_state(m, move |s| {
        crate::core::rt::fields::modify_field(
            s,
            4,
            |s| lean_obj::Value::as_obj(s.queue()),
            |q| {
                let q = <lean_types::lean_std::data::tree_set::basic::TreeSet<EqCnstr> as lean_obj::Value>::from_obj(q);
                lean_obj::Value::into_obj(q.insert(super::types::eq_cnstr_compare, c))
            },
        )
    });
    Ok(())
}

/// `EqCnstr.superposeWith c`: the S-polynomials of `c` with the equations of the basis whose
/// leading monomials share a variable with `c`'s, queued.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.superposeWith", boxed)]
pub fn superpose_with(m: &mut RingM<'_>, c: EqCnstr) -> Res<()> {
    if check_max_steps(goal(m))? {
        return Ok(());
    }
    let mon = match c.p().view() {
        PolyView::Add { v, .. } => v.clone(),
        _ => return Ok(()),
    };
    let basis = get_comm_ring_state(m)?.basis().clone();
    for c2 in basis.iter() {
        let shares = match c2.p().view() {
            PolyView::Add { v, .. } => mon_shares_var(&mon, v),
            _ => continue,
        };
        if shares {
            let r = crate::grind::arith::comm_ring::safe_poly::entry_poly_spol_m(
                m,
                c.p().clone(),
                c2.p().clone(),
            )?;
            trace_goal_lazy!(
                goal(m),
                CLS_SUPERPOSE.get(),
                m!(
                    eq_denote(m, &c)?,
                    "\nwith: ",
                    eq_denote(m, c2)?,
                    "\nresult: ",
                    poly_denote(m, r.spol())?,
                    " = 0"
                )
            );
            let h = EqCnstrProof::superpose(
                r.k1().clone(),
                r.m1().clone(),
                c.clone(),
                r.k2().clone(),
                r.m2().clone(),
                c2.clone(),
            );
            let e = mk_eq_cnstr(m, r.spol().clone(), h)?;
            add_to_queue(m, e)?;
        }
    }
    Ok(())
}

/// `nonzeroChar?` at `RingM`: the ring's characteristic when it is nonzero.
fn nonzero_char_q(m: &mut RingM<'_>) -> Res<Option<Nat>> {
    let ring = get_comm_ring(m)?;
    if let Some(ci) = ring.to_ring().char_inst_q().get()
        && !ci.snd().is_zero()
    {
        return Ok(Some(ci.snd().clone()));
    }
    Ok(None)
}

/// `EqCnstr.toMonic c`: the leading coefficient made `1` when invertible (modulo a nonzero
/// characteristic), the coefficients divided by their gcd without zero divisors, or the sign
/// made positive.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.toMonic", boxed)]
pub fn to_monic(m: &mut RingM<'_>, c: EqCnstr) -> Res<EqCnstr> {
    let k = poly_lc(c.p());
    if k == int(1) {
        return Ok(c);
    }
    if let Some(p) = nonzero_char_q(m)? {
        let pi = Int::of_nat(&p);
        let r = gcd_ext(&k, &pi);
        let (g, alpha) = (r.fst().clone(), r.snd().fst().clone());
        if g == int(1) {
            let alpha = if alpha < zero() {
                alpha.emod(&pi)
            } else {
                alpha
            };
            let poly = cs::mul_const_c(&alpha, c.p().clone(), p);
            let h = EqCnstrProof::mul(alpha, c.clone());
            return Ok(c.with_p(poly).with_h(h));
        }
    }

    if no_zero_divisors(m)? {
        let g = Int::of_nat(&cs::gcd_coeffs(c.p()));
        if g != int(1) {
            let g = if k < zero() { g.neg() } else { g };
            let poly = cs::div_const(c.p().clone(), &g);
            let h = EqCnstrProof::div(g, c.clone());
            return Ok(c.with_p(poly).with_h(h));
        }
    }

    if k < zero() {
        let poly = cs::mul_const(&int(-1), c.p().clone());
        let h = EqCnstrProof::mul(int(-1), c.clone());
        return Ok(c.with_p(poly).with_h(h));
    }
    Ok(c)
}

/// `EqCnstr.simplifyBasis c`: every equation of the basis that `c` rewrites is removed and
/// queued in its rewritten form (with `checkCoeffDvd` set).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.simplifyBasis", boxed)]
pub fn simplify_basis(m: &mut RingM<'_>, c: EqCnstr) -> Res<()> {
    with_check_coeff_dvd(m, |m| {
        trace_lazy!(
            goal(m),
            CLS_DEBUG_SIMP_BASIS.get(),
            m!("using: ", eq_denote(m, &c)?)
        );
        let mon = match c.p().view() {
            PolyView::Add { v, .. } => v.clone(),
            _ => return Ok(()),
        };
        let basis = get_comm_ring_state(m)?.basis().clone();
        let basis = simplify_basis_go(m, c, &mon, basis, List::nil())?;
        modify_comm_ring_state(m, move |s| s.with_basis(basis));
        Ok(())
    })
}

/// `EqCnstr.simplifyBasis.go c m basis acc`: the equations `m` does not rewrite, in order.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.EqCnstr.simplifyBasis.go",
    boxed
)]
pub fn simplify_basis_go(
    m: &mut RingM<'_>,
    c: EqCnstr,
    mon: &Mon,
    basis: List<EqCnstr>,
    acc: List<EqCnstr>,
) -> Res<List<EqCnstr>> {
    let mut basis = basis;
    let mut acc = acc;
    loop {
        let Some((c2, rest)) = uncons(&basis) else {
            return Ok(list_reverse(acc));
        };
        basis = rest;
        let divides = match c2.p().view() {
            PolyView::Add { v, .. } => mon_divides(mon, v),
            _ => false,
        };
        if divides {
            if let Some(c3) = simplify_with_core(m, c2.clone(), c.clone())?.get().cloned() {
                let c3 = simplify_with_exhaustively(m, c3, c.clone())?;
                trace_lazy!(
                    goal(m),
                    CLS_DEBUG_SIMP_BASIS.get(),
                    m!("simplified: ", eq_denote(m, &c3)?)
                );
                if !eq_cnstr_check_constant(m, c3.clone())? {
                    add_to_queue(m, c3)?;
                }
                continue;
            }
        }
        acc = List::cons(c2, acc);
    }
}

/// The head and tail of a list.
fn uncons<T: Value>(l: &List<T>) -> Option<(T, List<T>)> {
    match l.view() {
        ListView::Nil => None,
        ListView::Cons { head, tail } => Some((head.clone(), tail.clone())),
    }
}

/// `List.reverse`.
fn list_reverse<T: Value>(l: List<T>) -> List<T> {
    l.iter()
        .fold(List::nil(), |acc, x| List::cons(x.clone(), acc))
}

/// `EqCnstr.addToBasisAfterSimp c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.addToBasisAfterSimp", boxed)]
pub fn add_to_basis_after_simp(m: &mut RingM<'_>, c: EqCnstr) -> Res<()> {
    let c = to_monic(m, c)?;
    simplify_basis(m, c.clone())?;
    superpose_with(m, c.clone())?;
    trace_goal_lazy!(goal(m), CLS_BASIS.get(), m!(eq_denote(m, &c)?));
    add_to_basis_core(m, c)
}

/// `checkNumEq0Updated` (private): after `numEq0?` changed, the basis goes back to the queue.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.checkNumEq0Updated",
    boxed
)]
pub fn check_num_eq0_updated(m: &mut RingM<'_>) -> Res<()> {
    if get_comm_ring_state(m)?.num_eq0_updated() {
        let basis = get_comm_ring_state(m)?.basis().clone();
        modify_comm_ring_state(m, |s| s.with_num_eq0_updated(false).with_basis(List::nil()));
        for c in basis.iter() {
            add_to_queue(m, c.clone())?;
        }
    }
    Ok(())
}

/// `withCheckingNumEq0 k`: `try k finally checkNumEq0Updated`.
fn with_checking_num_eq0(m: &mut RingM<'_>, k: impl FnOnce(&mut RingM<'_>) -> Res<()>) -> Res<()> {
    lean_obj::except::try_finally(m, k, check_num_eq0_updated)
}

/// `EqCnstr.addToBasis c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.EqCnstr.addToBasis", boxed)]
pub fn add_to_basis(m: &mut RingM<'_>, c: EqCnstr) -> Res<()> {
    if check_max_degree(goal(m), c.p())? {
        return Ok(());
    }
    with_checking_num_eq0(m, |m| {
        let Some(c) = simplify_and_check(m, c)?.get().cloned() else {
            return Ok(());
        };
        add_to_basis_after_simp(m, c)
    })
}

/// `addNewEq c`: linear equations go to the basis at once, the others to the queue.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.addNewEq", boxed)]
pub fn add_new_eq(m: &mut RingM<'_>, c: EqCnstr) -> Res<()> {
    with_checking_num_eq0(m, |m| {
        let Some(c) = simplify_and_check(m, c)?.get().cloned() else {
            return Ok(());
        };
        if poly_degree(c.p()) == Nat::small(1) {
            add_to_basis_after_simp(m, c)
        } else {
            add_to_queue(m, c)
        }
    })
}

/// `DiseqCnstr.checkConstant c`: `true` when `c.d.p` is a constant (a contradiction when `0`).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.DiseqCnstr.checkConstant", boxed)]
pub fn diseq_cnstr_check_constant(m: &mut RingM<'_>, c: DiseqCnstr) -> Res<bool> {
    let k = match poly_derivation_p(c.d()).view() {
        PolyView::Num { k } => k.clone(),
        _ => return Ok(false),
    };
    if k == zero() {
        diseq_cnstr_set_unsat(m, c)?;
    } else if has_char(m)? {
        trace_goal_lazy!(goal(m), CLS_TRIVIAL.get(), m!(diseq_denote(m, &c)?));
    }
    Ok(true)
}

/// `DiseqCnstr.simplify c`: `lhs - rhs` simplified by the basis with `checkCoeffDvd` set.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.DiseqCnstr.simplify", boxed)]
pub fn diseq_cnstr_simplify(m: &mut RingM<'_>, c: DiseqCnstr) -> Res<DiseqCnstr> {
    with_check_coeff_dvd(m, |m| {
        let d = poly_derivation_simplify(m, c.d().clone())?;
        Ok(c.with_d(d))
    })
}

/// `saveDiseq c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.saveDiseq", boxed)]
pub fn save_diseq(m: &mut RingM<'_>, c: DiseqCnstr) -> Res<()> {
    trace_goal_lazy!(goal(m), CLS_STORE.get(), m!(diseq_denote(m, &c)?));
    modify_comm_ring_state(m, move |s| {
        let ds = PersistentArray::<DiseqCnstr>::cast_ref(s.diseqs())
            .clone()
            .push(c);
        s.with_diseqs(ds.into_obj())
    });
    Ok(())
}

/// `addNewDiseq c`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.addNewDiseq", boxed)]
pub fn add_new_diseq(m: &mut RingM<'_>, c: DiseqCnstr) -> Res<()> {
    let c = diseq_cnstr_simplify(m, c)?;
    if diseq_cnstr_check_constant(m, c.clone())? {
        return Ok(());
    }
    trace_lazy!(goal(m), CLS_STORE.get(), m!(diseq_denote(m, &c)?));
    save_diseq(m, c)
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
            let Some(p) = crate::grind::arith::comm_ring::safe_poly::expr_to_poly_m_q(
                m,
                ring_sub(ra.clone(), rb.clone()),
            )?
            .get()
            .cloned() else {
                return Ok(());
            };
            let c = mk_eq_cnstr(m, p, EqCnstrProof::core(a, b, ra, rb))?;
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
                let Some(p) = crate::grind::arith::comm_ring::safe_poly::expr_to_poly_m_q(
                    m,
                    ring_sub(ra.clone(), rb.clone()),
                )?
                .get()
                .cloned() else {
                    return Ok(());
                };
                let c = mk_eq_cnstr(m, p, EqCnstrProof::core_s(a, b, sa, sb, ra, rb))?;
                add_new_eq(m, c)
            })
        })
    } else {
        Ok(())
    }
}

/// `pre e` (private): `shareCommon (← canon e)`, since the terms built here may not use the
/// instances the canonicalizer picks.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.pre", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.processNewDiseqCommRing",
    boxed
)]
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
    let Some(p) = crate::grind::arith::comm_ring::safe_poly::expr_to_poly_m_q(
        m,
        ring_sub(ra.clone(), rb.clone()),
    )?
    .get()
    .cloned() else {
        return Ok(());
    };
    if is_field(m)? {
        let char = has_char(m)?;
        if !is_num(&p) || !char {
            if matches!(rb.view(), RingExprView::Num { k } if *k == zero()) {
                diseq_zero_to_eq(m, a, b)?;
            } else {
                diseq_to_eq(m, a, b)?;
            }
            return Ok(());
        }
    }
    add_new_diseq(
        m,
        DiseqCnstr::mk(a, b, ra, rb, PolyDerivation::input(p), LOption::none()),
    )
}

/// `processNewDiseqCommSemiring a b` (private): through the envelope ring when the semiring
/// cancels additions, otherwise only a check of the normal forms.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.processNewDiseqCommSemiring",
    boxed
)]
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
            let Some(p) = crate::grind::arith::comm_ring::safe_poly::expr_to_poly_m_q(
                m,
                ring_sub(ra.clone(), rb.clone()),
            )?
            .get()
            .cloned() else {
                return Ok(());
            };
            add_new_diseq(
                m,
                DiseqCnstr::mk(
                    a,
                    b,
                    ra,
                    rb,
                    PolyDerivation::input(p),
                    LOption::some(Prod::new(sa, sb)),
                ),
            )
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
        if poly_beq(&cs::to_poly(sa.clone()), &cs::to_poly(sb.clone())) {
            set_semiring_diseq_unsat(s, a, b, sa, sb)?;
        }
        Ok(())
    }
}

/// `processNewDiseqNonCommRing a b` (private): a contradiction when both sides normalize alike.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.processNewDiseqNonCommRing",
    boxed
)]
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
    if let Some(ci) = nc_get_ring(n)?.char_inst_q().get().cloned() {
        let c = ci.snd().clone();
        if poly_beq(
            &cs::to_poly_c_nc(ra.clone(), c.clone()),
            &cs::to_poly_c_nc(rb.clone(), c),
        ) {
            set_non_comm_ring_diseq_unsat(n, a, b, ra, rb)?;
        }
    } else if poly_beq(&cs::to_poly_nc(ra.clone()), &cs::to_poly_nc(rb.clone())) {
        set_non_comm_ring_diseq_unsat(n, a, b, ra, rb)?;
    }
    Ok(())
}

/// `processNewDiseqNonCommSemiring a b` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.processNewDiseqNonCommSemiring",
    boxed
)]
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
    if poly_beq(
        &slean_init::tactics::init::grind::ring::comm_semiring_adapter::to_poly_s_nc(sa.clone()),
        &slean_init::tactics::init::grind::ring::comm_semiring_adapter::to_poly_s_nc(sb.clone()),
    ) {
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
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.needCheck", boxed, red_arg(x0 borrowed, x1 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn need_check(m: &mut RingM<'_>) -> Res<bool> {
    if !is_queue_empty(m)? {
        return Ok(true);
    }
    Ok(get_comm_ring_state(m)?.recheck())
}

/// `checkDiseqs` (private): the stored disequalities simplified again by the new basis.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.checkDiseqs",
    boxed
)]
pub fn check_diseqs(m: &mut RingM<'_>) -> Res<()> {
    let diseqs = PersistentArray::<DiseqCnstr>::cast_ref(get_comm_ring_state(m)?.diseqs()).clone();
    modify_comm_ring_state(m, |s| {
        s.with_diseqs(PersistentArray::<DiseqCnstr>::empty().into_obj())
    });
    for i in 0..PersistentArrayExt::size(&diseqs) {
        let Some(d) = diseqs.get(i).cloned() else {
            break;
        };
        add_new_diseq(m, d)?;
        if crate::grind::goal_types::is_inconsistent(goal(m))? {
            return Ok(());
        }
    }
    Ok(())
}

/// The key of `PropagateEqMap` (`Std.HashMap (Int × Poly) (Expr × RingExpr)`): a local map of
/// `propagateEqs`, read and written by key only, so a Rust map with Lean's `BEq` and `Hashable`
/// of the key gives the same answers.
struct PropKey {
    k: Int,
    p: Poly,
    hash: u64,
}

impl PropKey {
    fn new(k: Int, p: Poly) -> Self {
        let hash = slean_rt::containers::Key::key_hash(&k)
            ^ ::lean_types::init::grind::ring::comm_solver::lean_grind_comm_ring_inst_hashable_poly_hash::<crate::data::derive_rt::Rt>(&p).rotate_left(1);
        PropKey { k, p, hash }
    }
}

impl PartialEq for PropKey {
    fn eq(&self, o: &Self) -> bool {
        self.k == o.k && poly_beq(&self.p, &o.p)
    }
}
impl Eq for PropKey {}
impl std::hash::Hash for PropKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(self.hash);
    }
}

/// `propagateEqs`'s state: whether an equality was propagated, and the map.
struct PropState {
    propagated: bool,
    map: std::collections::HashMap<PropKey, (Expr, RingExpr)>,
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
    let mut st = PropState {
        propagated: false,
        map: std::collections::HashMap::new(),
    };
    propagate_eqs_go(m, &mut st)?;
    Ok(st.propagated)
}

/// The `go` loop of `propagateEqs`: variables first, then the reified terms; it stops at the
/// step limit.
fn propagate_eqs_go(m: &mut RingM<'_>, st: &mut PropState) -> Res<()> {
    let vars = PersistentArray::<Expr>::cast_ref(
        crate::grind::arith::comm_ring::types::comm_ring_state_vars(&get_comm_ring_state(m)?),
    )
    .clone();
    for i in 0..PersistentArrayExt::size(&vars) {
        let Some(a) = vars.get(i).cloned() else {
            break;
        };
        if check_max_steps(goal(m))? {
            return Ok(());
        }
        let Some(ra) = ring_to_ring_expr_q(m, &a)? else {
            return unreachable_at(
                goal(m),
                MODULE,
                "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr.0.Lean.Meta.Grind.Arith.CommRing.propagateEqs",
                589,
                36,
            );
        };
        propagate_eqs_process(m, st, a, ra)?;
    }
    let entries =
        PersistentArray::<Prod<Expr, RingExpr>>::cast_ref(get_comm_ring_state(m)?.denote_entries())
            .clone();
    for i in 0..PersistentArrayExt::size(&entries) {
        let Some(e) = entries.get(i).cloned() else {
            break;
        };
        if check_max_steps(goal(m))? {
            return Ok(());
        }
        propagate_eqs_process(m, st, e.fst().clone(), e.snd().clone())?;
    }
    Ok(())
}

/// `propagateEqs.process a ra`.
fn propagate_eqs_process(m: &mut RingM<'_>, st: &mut PropState, a: Expr, ra: RingExpr) -> Res<()> {
    let Some(p) = crate::grind::arith::comm_ring::safe_poly::expr_to_poly_m_q(m, ra.clone())?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    let d = poly_derivation_simplify(m, PolyDerivation::input(p))?;
    let k = get_multiplier(&d);
    let dp = poly_derivation_p(&d);
    let ks = k.to_string();
    trace_goal_lazy!(
        goal(m),
        CLS_DEBUG_IMP_EQ.get(),
        m!(a, ", ", of_text(&ks), ", ", poly_denote(m, &dp)?)
    );
    // The key is only used to find candidates: `k*a = d.p` and `3*k*a = 3*d.p` must collide.
    // Soundness is ensured by checking that `a - b` simplifies to `0` below.
    let g = Int::of_nat(&k.nat_abs().gcd(&cs::gcd_coeffs(&dp)));
    let key = if g > int(1) {
        PropKey::new(k.ediv(&g), cs::div_const(dp, &g))
    } else {
        PropKey::new(k.clone(), dp)
    };
    if let Some((b, rb)) = st.map.get(&key).cloned() {
        if !crate::grind::goal_types::is_eqv(goal(m), &a, &b)? {
            let Some(p) = crate::grind::arith::comm_ring::safe_poly::expr_to_poly_m_q(
                m,
                ring_sub(ra.clone(), rb.clone()),
            )?
            .get()
            .cloned() else {
                return Ok(());
            };
            let d = poly_derivation_simplify(m, PolyDerivation::input(p))?;
            let dp = poly_derivation_p(&d);
            if !is_num_zero(&dp) {
                trace_goal_lazy!(
                    goal(m),
                    CLS_IMP_EQ.get(),
                    m!(
                        "skip: ",
                        mk_eq(meta(goal(m)), a.clone(), b.clone())?,
                        ", k: ",
                        of_text(&ks),
                        ", not zero: ",
                        poly_denote(m, &dp)?
                    )
                );
                return Ok(());
            }
            if get_multiplier(&d) != int(1) && !no_zero_divisors(m)? {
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
                st.map.insert(key, (a, ra));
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
                    poly_denote(m, &dp)?
                )
            );
            if check_max_steps(goal(m))? {
                return Ok(());
            }
            propagate_eq(m, a, b, ra, rb, d)?;
            st.propagated = true;
        }
    } else {
        st.map.insert(key, (a, ra));
    }
    Ok(())
}

/// `checkRing`: the queue processed into the basis, then the disequalities and the implied
/// equalities.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.checkRing", boxed, ret_repr = u8)]
pub fn check_ring(m: &mut RingM<'_>) -> Res<CheckResult> {
    if !need_check(m)? {
        return Ok(CheckResult::None);
    }
    let ty = get_comm_ring(m)?.to_ring().r#type().clone();
    trace_goal(goal(m), CLS_DEBUG_CHECK.get(), |_| Ok(m!(ty)))?;
    loop {
        core(goal(m)).check_system("ring")?;
        let Some(c) = crate::grind::arith::comm_ring::ring_m::entry_get_next_q(m)?
            .get()
            .cloned()
        else {
            break;
        };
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
                <Closure as lean_obj::Value>::cast_ref(&caps[0]).apply(args)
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
