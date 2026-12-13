//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Den.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): clearing the inverses of numerals from ring
//! constraints of fields of characteristic zero before they become linarith constraints.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use super::linear_m::get_struct;
use crate::handles::Res;
use lean_calls::init::grind::ring::comm_solver::{cancel_var_prime, mul_const};
slean_version::if_ge_4_36! {
    use lean_calls::init::grind::ring::comm_solver::max_degree_of;
}
slean_version::if_lt_4_36! {
    fn max_degree_of(p: &RingPoly, x: &Nat) -> Nat {
        use lean_types::init::grind::ring::comm_solver::{Mon, MonView, PolyView, PowerApi as _};
        fn mon_deg(m: &Mon, x: &Nat) -> Nat {
            match m.view() {
                MonView::Unit => Nat::small(0),
                MonView::Mult { p: pw, m } => {
                    if pw.x() == x {
                        pw.k().clone()
                    } else {
                        mon_deg(m, x)
                    }
                }
                MonView::_Phantom(..) => unreachable!(),
            }
        }
        fn go(p: &RingPoly, x: &Nat, best: Nat) -> Nat {
            match p.view() {
                PolyView::Num { .. } => best,
                PolyView::Add { v: m, p, .. } => {
                    let d = mon_deg(m, x);
                    let best = if d > best { d } else { best };
                    go(p, x, best)
                }
                PolyView::_Phantom(..) => unreachable!(),
            }
        }
        go(p, x, Nat::small(0))
    }
}
use lean_calls::lean::meta::tactic::grind::arith::comm_ring::safe_poly::poly_find_inv_numeral_var_q;
use lean_calls::lean::meta::tactic::grind::arith::linear::linear_m::throw_not_comm_ring;
use lean_obj::monad::MonadHandle;
use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver::Poly as RingPoly;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::ring_m::Context as RingContext;
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    RingDiseqCnstr, RingDiseqCnstrProof, RingEqCnstr, RingEqCnstrProof, RingIneqCnstr,
    RingIneqCnstrProof,
};
use lean_types::monad::{LinearM, RingM};
use lean_types::prelude::*;

/// `cleanupDenominators' c getPoly updateCnstr`: in a field of characteristic zero, each variable
/// with an inverted numeral is cancelled by multiplying through by the numeral's power.
fn cleanup<A: Clone>(
    m: &mut LinearM<'_>,
    c: A,
    get_poly: impl Fn(&A) -> RingPoly,
    update: impl Fn(A, RingPoly, Int, Nat, Nat) -> A,
) -> Res<A> {
    let s = get_struct(m)?;
    if s.field_inst_q().get().is_none() {
        return Ok(c);
    }
    let Some(ch) = s.char_inst_q().get() else {
        return Ok(c);
    };
    if *ch.snd() != Nat::small(0) {
        return Ok(c);
    }
    let Some(ring_id) = s.ring_id_q().get().cloned() else {
        return throw_not_comm_ring::<lean_obj::Obj>(m).map(|_| c);
    };
    let ctx = RingContext::mk(ring_id, false);
    let mut r = RingM::new(&ctx, m.inner_mut().reborrow());
    let mut c = c;
    loop {
        let p = get_poly(&c);
        let Some(vx) = poly_find_inv_numeral_var_q(&mut r, p.clone())?
            .get()
            .cloned()
        else {
            return Ok(c);
        };
        let (val, x) = (vx.fst().clone(), vx.snd().clone());
        let n = max_degree_of(&p, &x);
        let p = mul_const(&lean_calls::init::prelude::pow(&val, &n).to_int(), p);
        let val = val.to_int();
        // `Poly.cancelVar c x p` is `cancelVar' c x p (.num 0)`.
        let p = cancel_var_prime(&val, &x, p, RingPoly::num(Int::from_i64(0)));
        c = update(c, p, val, x, n);
    }
}

/// `RingIneqCnstr.cleanupDenominators c`.
pub fn ring_ineq_cnstr_cleanup_denominators(
    m: &mut LinearM<'_>,
    c: RingIneqCnstr,
) -> Res<RingIneqCnstr> {
    cleanup(
        m,
        c,
        |c| c.p().clone(),
        |c, p, val, x, n| {
            let h = RingIneqCnstrProof::cancel_den(c.clone(), val, x, n);
            RingIneqCnstr::mk(p, c.strict(), h)
        },
    )
}

/// `RingEqCnstr.cleanupDenominators c`.
pub fn ring_eq_cnstr_cleanup_denominators(m: &mut LinearM<'_>, c: RingEqCnstr) -> Res<RingEqCnstr> {
    cleanup(
        m,
        c,
        |c| c.p().clone(),
        |c, p, val, x, n| RingEqCnstr::mk(p, RingEqCnstrProof::cancel_den(c, val, x, n)),
    )
}

/// `RingDiseqCnstr.cleanupDenominators c` (only without nat zero divisors).
pub fn ring_diseq_cnstr_cleanup_denominators(
    m: &mut LinearM<'_>,
    c: RingDiseqCnstr,
) -> Res<RingDiseqCnstr> {
    if get_struct(m)?.no_nat_div_inst_q().get().is_none() {
        return Ok(c);
    }
    cleanup(
        m,
        c,
        |c| c.p().clone(),
        |c, p, val, x, n| RingDiseqCnstr::mk(p, RingDiseqCnstrProof::cancel_den(c, val, x, n)),
    )
}
