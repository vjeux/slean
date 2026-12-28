//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/SafePoly.lean`: the
//! ring's polynomial operations in `RingM`, run through `Sym.Arith`'s `PolyM` (slean-sym's port)
//! under the ring's nonzero characteristic: `toPolyM?`, `mulConstM`, `mulMonM`, `mulM`,
//! `combineM`, S-polynomials (`spolM`), simplification by a polynomial (`simpM?`), and the
//! inverse-numeral variables (`findInvNumeralVar?`). Also `src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingM.lean`'s `nonzeroChar?`.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::arith::comm_ring::ring_m::{check_coeff_dvd, get_comm_ring, no_zero_divisors};
use crate::grind::handles::Res;
use crate::sym::arith::safe_poly as sym_poly;
use crate::sym::arith::safe_poly::Config;
use crate::sym::arith::var_rename::vars_of_poly;
use lean_obj::Nat;
use lean_types::Option as LOption;
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::lean::meta::sym::arith::types::{CommRingApi, RingApi};
use lean_types::monad::{GoalM, RingM};
use lean_types::prelude::*;
use slean_base::heartbeats::as_int;
use slean_base::number::{Cut, Integer, Natural};
use slean_base::ring::{Poly, Rewritten, Spol};

names! {
    INV_INV = "Inv.inv";
    OF_NAT_OF_NAT = "OfNat.ofNat";
}

fn goal<'b, 'a>(m: &'b mut RingM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut()
}

/// `nonzeroChar?` (RingM.lean): the ring's characteristic when it is nonzero.
pub fn nonzero_char_q(m: &mut RingM<'_>) -> Res<LOption<Nat>> {
    let ring = get_comm_ring(m)?;
    if let Some(ci) = ring.to_ring().char_inst_q().get() {
        let c = ci.snd();
        if !c.is_zero() {
            return Ok(LOption::some(c.clone()));
        }
    }
    Ok(LOption::none())
}

/// `runPoly`'s configuration: `{ char? := (← nonzeroChar?) }`.
pub(super) fn poly_config(m: &mut RingM<'_>) -> Res<Config> {
    let c = nonzero_char_q(m)?;
    Ok(Config::of_char(c.get().map(Natural::from)))
}

/// `e.toPolyM?`
pub fn to_poly_q(m: &mut RingM<'_>, e: &RingExpr) -> Res<Option<Poly>> {
    let cfg = poly_config(m)?;
    sym_poly::to_poly_q(crate::grind::handles::sym(goal(m)), &cfg, e)
}

/// `p₁.spolM p₂`: the S-polynomial of two that have a leading term, `None` where one has none (Lean asks for nothing then).
pub(super) fn spol_m(m: &mut RingM<'_>, p1: &Poly, p2: &Poly) -> Res<Option<Spol>> {
    if p1.as_num().is_some() || p2.as_num().is_some() {
        return Ok(None);
    }
    let cfg = poly_config(m)?;
    let spol = p1.spol(p2, cfg.modulo(), Cut::new(None));
    // (`combineM` recurses with each step)
    if let Some(s) = &spol {
        sym_poly::check_depth(crate::grind::handles::sym(goal(m)), s.steps)?;
    }
    Ok(spol)
}

fn ring_var(m: &mut RingM<'_>, x: &Nat) -> Res<lean_types::lean::expr::Expr> {
    use lean_obj::Value;
    let st = crate::grind::arith::comm_ring::ring_m::get_comm_ring_state(m)?;
    let vars = lean_types::lean::data::persistent_array::PersistentArray::<
        lean_types::lean::expr::Expr,
    >::cast_ref(crate::grind::arith::comm_ring::types::comm_ring_state_vars(
        &st,
    ))
    .clone();
    Ok(crate::data::panic::persistent_expr(&vars, x))
}

/// The first of `xs`, in their order, that is the inverse of a numeral, and that numeral.
fn inv_numeral_var(
    m: &mut RingM<'_>,
    xs: impl Iterator<Item = Natural>,
) -> Res<Option<(Integer, Natural)>> {
    for x in xs {
        let e = ring_var(m, &Nat::from(&x))?;
        let (h, a) = crate::sym::expr_match::safe::spine(&e);
        if let Some([_, _, inner]) = crate::sym::expr_match::safe::app_of(&h, &a, INV_INV.get(), 3)
        {
            let (h2, a2) = crate::sym::expr_match::safe::spine(inner);
            if let Some([_, n, _]) =
                crate::sym::expr_match::safe::app_of(&h2, &a2, OF_NAT_OF_NAT.get(), 3)
            {
                let n = n.clone();
                if let Some(v) = crate::meta::lit_values::exports::get_nat_value_q(
                    crate::grind::handles::meta(goal(m)),
                    &n,
                )?
                .get()
                .cloned()
                {
                    let v = Natural::from(&v);
                    return Ok(Some((as_int(&v).clone().into(), x)));
                }
            }
        }
    }
    Ok(None)
}

/// `p.findInvNumeralVar?`
pub(crate) fn find_inv_numeral_var(m: &mut RingM<'_>, p: &Poly) -> Res<Option<(Integer, Natural)>> {
    inv_numeral_var(m, vars_of_poly(p))
}

/// `p₁.simpM? p₂`: `p₁` rewritten by `p₂ = 0` at its first monomial that `p₂`'s leading one divides.
pub(super) fn rewrite_m(m: &mut RingM<'_>, p1: &Poly, p2: &Poly) -> Res<Option<Rewritten>> {
    if p2.as_num().is_some() {
        return Ok(None);
    }
    // (Lean asks for both before it looks at either)
    let has_no_zero_divisors = no_zero_divisors(m)?;
    let whole = check_coeff_dvd(m)? && !has_no_zero_divisors;
    let cfg = poly_config(m)?;
    let r = p1.rewrite(p2, whole, cfg.modulo());
    if let Some(r) = &r {
        sym_poly::check_depth(crate::grind::handles::sym(goal(m)), r.steps)?;
    }
    Ok(r)
}
