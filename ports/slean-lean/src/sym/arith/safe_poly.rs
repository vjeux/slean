//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/SafePoly.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): building polynomials from ring expressions under a budget
//! (`toPoly?`), failing (with an issue) when a polynomial gets too many monomials or too high a
//! degree.
//!
//! `PolyM` (`ReaderT PolyConfig (OptionT SymM)`) is a `PolyConfig` argument and an `Option`
//! result here. A program that calls Lean's functions runs Lean's own code.

use crate::core::rt::core_m::{Depth, max_rec_depth_error};
use crate::grind::handles::called;
use crate::sym::arith::eval_num::check_exp;
use crate::sym::pattern::with_inc_rec_depth_sym;
use crate::sym::sym_m::report_issue_if_verbose;
use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, ExprView};
use lean_types::lean::exception::Exception;
use slean_base::heartbeats::{as_int, in_place, nat_abs};
use slean_base::number::{Cut, Integer, Natural};
use slean_base::ring::{BOTH_NEW, Modulo, Mon, Poly, Term};
use slean_init::arith::init::data::int::basic::pow as int_pow;
use slean_meta_arena::grind::comm_ring::beats;

pub use lean_types::lean::meta::sym::arith::safe_poly::{PolyConfig, PolyConfigApi};
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// A `PolyM` result: `None` is `failure`.
type PolyRes<T> = Res<Option<T>>;

/// `?` on a `PolyM` result: the error or the failure returned.
macro_rules! tryp {
    ($e:expr) => {
        match $e? {
            Some(v) => v,
            None => return Ok(None),
        }
    };
}

/// `PolyConfig`
#[derive(Clone, Debug)]
pub struct Config {
    /// `char?`
    pub char: Option<Natural>,
    /// `semiring`
    pub semiring: bool,
    /// `commutative`
    pub commutative: bool,
    /// `maxTerms?`
    pub max_terms: Option<Natural>,
    /// `maxDegree?`
    pub max_degree: Option<Natural>,
}

impl Config {
    /// `{ char? }`
    pub fn of_char(char: Option<Natural>) -> Config {
        Config {
            char,
            semiring: false,
            commutative: true,
            max_terms: None,
            max_degree: None,
        }
    }

    pub fn of(cfg: &PolyConfig) -> Config {
        let number = |n: &lean_types::Option<Nat>| n.get().map(Natural::from);
        Config {
            char: number(cfg.char_q()),
            semiring: cfg.semiring(),
            commutative: cfg.commutative(),
            max_terms: number(cfg.max_terms_q()),
            max_degree: number(cfg.max_degree_q()),
        }
    }

    /// The characteristic, by which each operation goes.
    pub fn modulo(&self) -> Modulo<'_> {
        Modulo(self.char.as_ref())
    }
}

/// `checkBudget p` (private): a failure, with an issue, when `p` exceeds the budget.
fn check_budget(s: &mut SymM<'_>, cfg: &Config, p: &Poly) -> PolyRes<()> {
    if let Some(max_terms) = &cfg.max_terms {
        let n = Natural::from(p.length());
        if n > *max_terms {
            let msg = crate::m!(format!(
                "polynomial with {n} monomials exceeds threshold `(sym.arith.maxTerms := {max_terms})`"
            ));
            report_issue_if_verbose(s, msg)?;
            return Ok(None);
        }
    }
    check_degree(s, cfg, &p.degree())
}

/// The second half of `checkBudget`, and `mkPowVar`'s test.
fn check_degree(s: &mut SymM<'_>, cfg: &Config, d: &Natural) -> PolyRes<()> {
    let Some(max_degree) = cfg.max_degree.as_ref().filter(|max| d > max) else {
        return Ok(Some(()));
    };
    let msg = crate::m!(format!(
        "polynomial of degree {d} exceeds threshold `(sym.arith.maxDegree := {max_degree})`"
    ));
    report_issue_if_verbose(s, msg)?;
    Ok(None)
}

/// `mulMon k m p`.
fn mul_mon(cfg: &Config, k: &Integer, m: &Mon, p: &Poly) -> Poly {
    if cfg.commutative {
        p.mul_mon(k, m, cfg.modulo())
    } else {
        p.mul_mon_nc(k, m, cfg.modulo())
    }
}

/// `withIncRecDepth`'s exception, if a recursion of `steps` steps and the last one gets to the limit from here.
pub fn check_depth(s: &mut SymM<'_>, steps: usize) -> Res<()> {
    let ctx = s.inner().inner().ctx();
    let depth = Depth::of_recursion(ctx);
    if depth.limit != u32::MAX && (depth.limit - depth.here) as usize <= steps {
        return Err(max_rec_depth_error(ctx.r#ref().clone()));
    }
    Ok(())
}

/// `combineCore p₁ p₂` (private): the sum of two polynomials.
fn combine_core(s: &mut SymM<'_>, cfg: &Config, p1: &Poly, p2: &Poly) -> Res<(Poly, usize)> {
    // (most sums are of polynomials that were made for them)
    let (p, steps) = p1.combine_fuel(p2, cfg.modulo(), Cut::new(None), BOTH_NEW);
    called(beats::sum(steps));
    check_depth(s, steps)?;
    Ok((p, steps))
}

/// `combine p₁ p₂`: the sum, within the budget.
pub fn combine(s: &mut SymM<'_>, cfg: &Config, p1: &Poly, p2: &Poly) -> PolyRes<Poly> {
    let (p, _) = combine_core(s, cfg, p1, p2)?;
    tryp!(check_budget(s, cfg, &p));
    Ok(Some(p))
}

/// `mul p₁ p₂`: the product, within the budget.
pub fn mul(s: &mut SymM<'_>, cfg: &Config, p1: &Poly, p2: &Poly) -> PolyRes<Poly> {
    mul_go(
        s,
        cfg,
        p2,
        p1.terms(),
        p1.constant(),
        Poly::num(Integer::ZERO),
    )
}

/// `mul.go p₁ acc`, `p₁` the terms `ts` and the constant `last`.
fn mul_go(
    s: &mut SymM<'_>,
    cfg: &Config,
    p2: &Poly,
    ts: &[Term],
    last: &Integer,
    acc: Poly,
) -> PolyRes<Poly> {
    with_inc_rec_depth_sym(s, |s| {
        let Some(((k, m), ts)) = ts.split_first() else {
            called(beats::SAFE);
            let last = in_place(|| p2.mul_const(last, cfg.modulo()));
            return combine(s, cfg, &acc, &last);
        };
        crate::env::core_m_ops::check_system(
            s.inner_mut().inner_mut(),
            lean_obj::LString::new("sym arith poly"),
        )?;
        called(beats::times(cfg.char.is_some()));
        let acc = tryp!(combine(s, cfg, &acc, &mul_mon(cfg, k, m, p2)));
        mul_go(s, cfg, p2, ts, last, acc)
    })
}

/// `powComm p k` (private).
fn pow_comm(s: &mut SymM<'_>, cfg: &Config, p: &Poly, k: &Nat) -> PolyRes<Poly> {
    with_inc_rec_depth_sym(s, |s| match k.to_u64() {
        Some(0) => Ok(Some(Poly::num(Integer::ONE))),
        Some(1) => Ok(Some(p.clone())),
        Some(2) => mul(s, cfg, p, p),
        _ => {
            let q = tryp!(pow_comm(s, cfg, p, &k.sub(&Nat::small(1))));
            mul(s, cfg, p, &q)
        }
    })
}

/// `powNC p k` (private).
fn pow_nc(s: &mut SymM<'_>, cfg: &Config, p: &Poly, k: &Nat) -> PolyRes<Poly> {
    with_inc_rec_depth_sym(s, |s| match k.to_u64() {
        Some(0) => Ok(Some(Poly::num(Integer::ONE))),
        Some(1) => Ok(Some(p.clone())),
        _ => {
            let q = tryp!(pow_nc(s, cfg, p, &k.sub(&Nat::small(1))));
            mul(s, cfg, &q, p)
        }
    })
}

/// `pow p k`.
pub fn pow(s: &mut SymM<'_>, cfg: &Config, p: &Poly, k: &Nat) -> PolyRes<Poly> {
    if cfg.commutative {
        pow_comm(s, cfg, p, k)
    } else {
        pow_nc(s, cfg, p, k)
    }
}

/// `x ^ k`
fn power_of_var(x: &Nat, k: &Nat) -> Poly {
    called(beats::SAFE);
    Poly::power(x.into(), k.into())
}

/// `ofVar x`
pub fn poly_of_var(x: &Nat) -> Poly {
    power_of_var(x, &Nat::small(1))
}

/// `mkPowVar x k` (private): `x^k`, within the degree budget.
fn mk_pow_var(s: &mut SymM<'_>, cfg: &Config, x: &Nat, k: &Nat) -> PolyRes<Poly> {
    tryp!(check_degree(s, cfg, &k.into()));
    Ok(Some(power_of_var(x, k)))
}

/// `numNode n`.
pub fn num_node(cfg: &Config, n: &Int) -> Poly {
    let n = Integer::from(n);
    called(beats::SAFE);
    Poly::new_num(if cfg.semiring {
        as_int(nat_abs(&n)).clone().into()
    } else {
        cfg.modulo().of(n)
    })
}

/// `checkExp' k`: `checkExp k` in `PolyM` (its reader unused).
fn check_exp_prime(
    s: &mut SymM<'_>,
    k: &Nat,
) -> Result<Option<()>, lean_types::lean::exception::Exception> {
    check_exp(s, k)
}

/// `powNode.numPow n`.
fn num_pow(s: &mut SymM<'_>, cfg: &Config, n: &Int, k: &Nat) -> PolyRes<Poly> {
    tryp!(check_exp_prime(s, k));
    if cfg.semiring {
        let power = slean_rt::nat::pow(&n.nat_abs(), k);
        Ok(Some(Poly::num(Natural::from(&power).into())))
    } else {
        let power = Integer::from(&int_pow(n, k));
        Ok(Some(Poly::num(cfg.modulo().of(power))))
    }
}

/// `powNode a pa k`: the polynomial of `a^k`, `pa` being `a`'s.
pub fn pow_node(s: &mut SymM<'_>, cfg: &Config, a: &RingExpr, pa: &Poly, k: &Nat) -> PolyRes<Poly> {
    if k.is_zero() {
        return Ok(Some(Poly::num(Integer::ONE)));
    }
    match a.view() {
        ExprView::Num { k: n } | ExprView::IntCast { k: n } => num_pow(s, cfg, n, k),
        ExprView::NatCast { k: n } => num_pow(s, cfg, &Int::of_nat(n), k),
        ExprView::Var { i: x } => mk_pow_var(s, cfg, x, k),
        _ => pow(s, cfg, pa, k),
    }
}

/// `toPoly? e`: the polynomial of `e`, within the budget (`toPolyRing` and `toPolySemiring`, private).
pub fn to_poly_q(s: &mut SymM<'_>, cfg: &Config, e: &RingExpr) -> PolyRes<Poly> {
    let negated = |p: Poly| {
        called(beats::SAFE);
        in_place(|| p.mul_const(&Integer::from(-1), cfg.modulo()))
    };
    Ok(Some(match e.view() {
        // (a semiring has none of these)
        ExprView::Sub { .. } | ExprView::Neg { .. } | ExprView::IntCast { .. } if cfg.semiring => {
            Poly::num(Integer::ZERO)
        }
        ExprView::IntCast { k: n } | ExprView::Num { k: n } => num_node(cfg, n),
        ExprView::NatCast { k: n } => num_node(cfg, &Int::of_nat(n)),
        ExprView::Var { i: x } => poly_of_var(x),
        ExprView::Add { a, b } => {
            let pa = tryp!(to_poly_q(s, cfg, a));
            let pb = tryp!(to_poly_q(s, cfg, b));
            return combine(s, cfg, &pa, &pb);
        }
        ExprView::Mul { a, b } => {
            let pa = tryp!(to_poly_q(s, cfg, a));
            let pb = tryp!(to_poly_q(s, cfg, b));
            return mul(s, cfg, &pa, &pb);
        }
        ExprView::Neg { a } => negated(tryp!(to_poly_q(s, cfg, a))),
        ExprView::Sub { a, b } => {
            let pa = tryp!(to_poly_q(s, cfg, a));
            let pb = tryp!(to_poly_q(s, cfg, b));
            return combine(s, cfg, &pa, &negated(pb));
        }
        ExprView::Pow { k, .. } if k.is_zero() => Poly::num(Integer::ONE),
        ExprView::Pow { a, k } => match a.view() {
            ExprView::Num { k: n } => return num_pow(s, cfg, n, k),
            ExprView::Var { i: x } => return mk_pow_var(s, cfg, x, k),
            _ => {
                let pa = tryp!(to_poly_q(s, cfg, a));
                return pow(s, cfg, &pa, k);
            }
        },
        ExprView::_Phantom(..) => unreachable!(),
    }))
}
