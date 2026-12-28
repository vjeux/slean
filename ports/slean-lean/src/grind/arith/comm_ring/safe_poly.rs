//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/SafePoly.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0):
//! the ring's polynomial operations under its nonzero characteristic, which can be stopped and end at the recursion limit: the polynomial of
//! a ring expression (`toPolyM?`), S-polynomials (`spolM`), simplification by a polynomial (`simpM?`), and the inverse-numeral variables
//! (`findInvNumeralVar?`). The operations are [`slean_base::ring`]'s. A program that calls Lean's functions runs Lean's own code.

use crate::core::rt::core_m::{Depth, max_rec_depth_error};
use crate::grind::arith::comm_ring::ring_m::{check_coeff_dvd, get_comm_ring, no_zero_divisors};
use crate::grind::arith::eval_num::check_exp;
use crate::grind::handles::{Res, called, core, grind, with_inc_rec_depth};
use crate::sym::arith::var_rename::vars_of_poly;
use lean_obj::{Int, LString, Nat, Value};
use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, ExprView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRingApi as _, RingApi as _,
};
use lean_types::monad::{GoalM, RingM};
use lean_types::prelude::*;
use slean_base::heartbeats::{as_int, in_place};
use slean_base::number::{Cut, Integer, Natural};
use slean_base::ring::{BOTH_NEW, Modulo, Poly, Rewritten, Spol, Term};
use slean_init::tactics::init::grind::ring::comm_solver::power_of_int;
use slean_meta_arena::grind::comm_ring::beats;

names! {
    INV_INV = "Inv.inv";
    OF_NAT_OF_NAT = "OfNat.ofNat";
}

fn goal<'b, 'a>(m: &'b mut RingM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut()
}

/// `nonzeroChar?` (RingM.lean): the ring's characteristic when it is nonzero.
pub(super) fn nonzero_char(m: &mut RingM<'_>) -> Res<Option<Natural>> {
    let ring = get_comm_ring(m)?;
    let char = ring.to_ring().char_inst_q().get().map(|c| c.snd());
    Ok(char.map(Natural::from).filter(|c| !c.is_zero()))
}

/// `?` for `OptionT`: the value, or `failure`.
macro_rules! some {
    ($e:expr) => {
        match $e? {
            Some(v) => v,
            None => return Ok(None),
        }
    };
}

/// `withIncRecDepth`'s exception, if a recursion of `steps` steps and the last one gets to the limit from here.
fn check_depth(g: &mut GoalM<'_>, steps: usize) -> Res<()> {
    let ctx = core(g).ctx();
    let depth = Depth::of_recursion(ctx);
    if depth.limit != u32::MAX && (depth.limit - depth.here) as usize <= steps {
        return Err(max_rec_depth_error(ctx.r#ref().clone()));
    }
    Ok(())
}

/// `combine p₁ p₂` (private): the sum.
fn combine(g: &mut GoalM<'_>, modulo: Modulo<'_>, p1: &Poly, p2: &Poly) -> Res<Poly> {
    // (most sums are of polynomials that were made for them)
    let (p, steps) = p1.combine_fuel(p2, modulo, Cut::new(None), BOTH_NEW);
    called(beats::sum(steps));
    check_depth(g, steps)?;
    Ok(p)
}

/// `mul p₁ p₂` (private): `mul.go`, `p₁` the terms `ts` and the constant `last`.
fn mul_go(
    g: &mut GoalM<'_>,
    modulo: Modulo<'_>,
    p2: &Poly,
    (ts, last): (&[Term], &Integer),
    acc: Poly,
) -> Res<Poly> {
    with_inc_rec_depth(g, |g| {
        let Some(((k, m), ts)) = ts.split_first() else {
            called(beats::SAFE);
            let last = in_place(|| p2.mul_const(last, modulo));
            return combine(g, modulo, &acc, &last);
        };
        crate::env::core_m_ops::check_system(core(g), LString::new("grind ring"))?;
        called(beats::times(modulo.0.is_some()));
        let acc = combine(g, modulo, &acc, &p2.mul_mon(k, m, modulo))?;
        mul_go(g, modulo, p2, (ts, last), acc)
    })
}

/// `mul p₁ p₂` (private): the product.
fn mul(g: &mut GoalM<'_>, modulo: Modulo<'_>, p1: &Poly, p2: &Poly) -> Res<Poly> {
    let zero = Poly::num(Integer::ZERO);
    mul_go(g, modulo, p2, (p1.terms(), p1.constant()), zero)
}

/// `pow p k` (private).
fn pow(g: &mut GoalM<'_>, modulo: Modulo<'_>, p: &Poly, k: &Nat) -> Res<Poly> {
    with_inc_rec_depth(g, |g| match k.to_u64() {
        Some(0) => Ok(Poly::num(Integer::ONE)),
        Some(1) => Ok(p.clone()),
        Some(2) => mul(g, modulo, p, p),
        _ => {
            let q = pow(g, modulo, p, &k.sub(&Nat::small(1)))?;
            mul(g, modulo, p, &q)
        }
    })
}

/// `toPoly e` (private): the polynomial of `e`; none where the exponent of a number's power is above `grind`'s threshold.
fn to_poly(g: &mut GoalM<'_>, modulo: Modulo<'_>, e: &RingExpr) -> Res<Option<Poly>> {
    let number = |k: Integer| {
        called(beats::SAFE);
        Poly::new_num(modulo.of(k))
    };
    let negated = |p: Poly| {
        called(beats::SAFE);
        in_place(|| p.mul_const(&Integer::from(-1), modulo))
    };
    let power = |x: &Nat, k: &Nat| {
        called(beats::SAFE);
        Poly::power(x.into(), k.into())
    };
    Ok(Some(match e.view() {
        ExprView::IntCast { k } | ExprView::Num { k } => number(k.into()),
        ExprView::NatCast { k } => number(Integer::from(&Int::of_nat(k))),
        ExprView::Var { i } => power(i, &Nat::small(1)),
        ExprView::Add { a, b } => {
            let a = some!(to_poly(g, modulo, a));
            let b = some!(to_poly(g, modulo, b));
            combine(g, modulo, &a, &b)?
        }
        ExprView::Mul { a, b } => {
            let a = some!(to_poly(g, modulo, a));
            let b = some!(to_poly(g, modulo, b));
            mul(g, modulo, &a, &b)?
        }
        ExprView::Neg { a } => negated(some!(to_poly(g, modulo, a))),
        ExprView::Sub { a, b } => {
            let a = some!(to_poly(g, modulo, a));
            let b = some!(to_poly(g, modulo, b));
            combine(g, modulo, &a, &negated(b))?
        }
        ExprView::Pow { k, .. } if k.is_zero() => Poly::num(Integer::ONE),
        ExprView::Pow { a, k } => match a.view() {
            ExprView::Num { k: n } => {
                some!(check_exp(grind(g), k));
                Poly::num(modulo.of(power_of_int(&n.into(), k)))
            }
            ExprView::Var { i } => power(i, k),
            _ => {
                let a = some!(to_poly(g, modulo, a));
                pow(g, modulo, &a, k)?
            }
        },
        ExprView::_Phantom(..) => unreachable!(),
    }))
}

/// `e.toPolyM?`
pub fn to_poly_q(m: &mut RingM<'_>, e: &RingExpr) -> Res<Option<Poly>> {
    let char = nonzero_char(m)?;
    to_poly(goal(m), Modulo(char.as_ref()), e)
}

/// `p₁.spolM p₂`: the S-polynomial of two that have a leading term, `None` where one has none (Lean asks for nothing then).
pub(super) fn spol_m(m: &mut RingM<'_>, p1: &Poly, p2: &Poly) -> Res<Option<Spol>> {
    if p1.as_num().is_some() || p2.as_num().is_some() {
        return Ok(None);
    }
    let char = nonzero_char(m)?;
    let spol = p1.spol(p2, Modulo(char.as_ref()), Cut::new(None));
    // (`combine` recurses with each step)
    if let Some(s) = &spol {
        check_depth(goal(m), s.steps)?;
    }
    Ok(spol)
}

/// `(← getRing).vars[x]!`
fn ring_var(m: &mut RingM<'_>, x: &Nat) -> Res<Expr> {
    let ring = get_comm_ring(m)?;
    let vars = PersistentArray::<Expr>::cast_ref(ring.to_ring().vars());
    Ok(crate::data::panic::persistent_expr(vars, x))
}

/// The first of `xs`, in their order, that is the inverse of a numeral, and that numeral.
fn inv_numeral_var(
    m: &mut RingM<'_>,
    xs: impl Iterator<Item = Natural>,
) -> Res<Option<(Integer, Natural)>> {
    for x in xs {
        let e = ring_var(m, &Nat::from(&x))?;
        let e = crate::data::vocab::expr2::cleanup_annotations(&e);
        let (h, a) = crate::sym::expr_match::safe::spine(&e);
        if let Some([_, _, inner]) = crate::sym::expr_match::safe::app_of(&h, &a, INV_INV.get(), 3)
        {
            let inner = crate::data::vocab::expr2::cleanup_annotations(inner);
            let (h2, a2) = crate::sym::expr_match::safe::spine(&inner);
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
    let char = nonzero_char(m)?;
    let r = p1.rewrite(p2, whole, Modulo(char.as_ref()));
    if let Some(r) = &r {
        check_depth(goal(m), r.steps)?;
    }
    Ok(r)
}
