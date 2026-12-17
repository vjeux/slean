//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/SafePoly.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): building polynomials from ring expressions under a budget
//! (`toPoly?`), failing (with an issue) when a polynomial gets too many monomials or too high a
//! degree.
//!
//! `PolyM` (`ReaderT PolyConfig (OptionT SymM)`) is a `PolyConfig` argument and an `Option`
//! result here. Safe code over lean-types handles, calling compiled Lean through lean-calls;
//! its C entries are generated (`ports.txt`, `gen/exports.rs`).

use crate::sym::arith::eval_num::check_exp;
use crate::sym::arith::poly::{poly_degree, poly_num_terms};
use crate::sym::pattern::with_inc_rec_depth_sym;
use crate::sym::sym_m::report_issue_if_verbose;
use lean_obj::{Int, Nat};
use lean_types::Option as LOption;
use lean_types::init::grind::ring::comm_solver::{
    Expr as RingExpr, ExprView, Mon, Poly, PolyView, Power,
};
use lean_types::lean::exception::Exception;

pub use lean_types::lean::meta::sym::arith::safe_poly::{PolyConfig, PolyConfigApi};
use lean_types::monad::PolyM;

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

/// `applyChar a` (private): `a` modulo the characteristic, if any.
fn apply_char(cfg: &PolyConfig, a: Int) -> Int {
    match cfg.char_q().get() {
        Some(c) => a.emod(&Int::of_nat(&c.clone())),
        None => a,
    }
}

/// `checkBudget p` (private): a failure, with an issue, when `p` exceeds the budget.
fn check_budget(s: &mut SymM<'_>, cfg: &PolyConfig, p: &Poly) -> PolyRes<()> {
    if let Some(max_terms) = cfg.max_terms_q().get() {
        let n = poly_num_terms(p);
        if &n > max_terms {
            let msg = crate::m!(format!(
                "polynomial with {n} monomials exceeds threshold `(sym.arith.maxTerms := {max_terms})`"
            ));
            report_issue_if_verbose(s, msg)?;
            return Ok(None);
        }
    }
    if let Some(max_degree) = cfg.max_degree_q().get() {
        let d = poly_degree(p);
        if &d > max_degree {
            let msg = crate::m!(format!(
                "polynomial of degree {d} exceeds threshold `(sym.arith.maxDegree := {max_degree})`"
            ));
            report_issue_if_verbose(s, msg)?;
            return Ok(None);
        }
    }
    Ok(Some(()))
}

/// `addConst p k`.
pub fn add_const(cfg: &PolyConfig, p: Poly, k: &Int) -> Poly {
    match cfg.char_q().get() {
        Some(c) => {
            slean_init::tactics::init::grind::ring::comm_solver::add_const_c(p, k, c.clone())
        }
        None => slean_init::tactics::init::grind::ring::comm_solver::add_const(p, k),
    }
}

/// `mulConst k p`.
pub fn mul_const(cfg: &PolyConfig, k: &Int, p: Poly) -> Poly {
    match cfg.char_q().get() {
        Some(c) => {
            slean_init::tactics::init::grind::ring::comm_solver::mul_const_c(k, p, c.clone())
        }
        None => slean_init::tactics::init::grind::ring::comm_solver::mul_const(k, p),
    }
}

/// `mulMon k m p`.
pub fn mul_mon(cfg: &PolyConfig, k: &Int, m: Mon, p: Poly) -> Poly {
    match (cfg.commutative(), cfg.char_q().get()) {
        (true, None) => slean_init::tactics::init::grind::ring::comm_solver::mul_mon(k, m, p),
        (true, Some(c)) => {
            slean_init::tactics::init::grind::ring::comm_solver::mul_mon_c(k, m, p, c.clone())
        }
        (false, None) => slean_init::tactics::init::grind::ring::comm_solver::mul_mon_nc(k, m, p),
        (false, Some(c)) => {
            slean_init::tactics::init::grind::ring::comm_solver::mul_mon_c_nc(k, m, p, c.clone())
        }
    }
}

/// `combineCore p₁ p₂` (private): the sum of two polynomials.
fn combine_core(s: &mut SymM<'_>, cfg: &PolyConfig, p1: &Poly, p2: &Poly) -> Res<Poly> {
    with_inc_rec_depth_sym(s, |s| match (p1.view(), p2.view()) {
        (PolyView::Num { k: k1 }, PolyView::Num { k: k2 }) => {
            Ok(Poly::num(apply_char(cfg, k1.add(k2))))
        }
        (PolyView::Num { k: k1 }, PolyView::Add { .. }) => Ok(add_const(cfg, p2.clone(), k1)),
        (PolyView::Add { .. }, PolyView::Num { k: k2 }) => Ok(add_const(cfg, p1.clone(), k2)),
        (
            PolyView::Add {
                k: k1,
                v: m1,
                p: q1,
            },
            PolyView::Add {
                k: k2,
                v: m2,
                p: q2,
            },
        ) => match slean_init::tactics::init::grind::ring::comm_solver::grevlex(m1, m2) {
            1 => {
                let k = apply_char(cfg, k1.add(k2));
                if k == Int::from_i64(0) {
                    combine_core(s, cfg, q1, q2)
                } else {
                    let r = combine_core(s, cfg, q1, q2)?;
                    Ok(Poly::add(k, m1.clone(), r))
                }
            }
            2 => {
                let r = combine_core(s, cfg, q1, p2)?;
                Ok(Poly::add(k1.clone(), m1.clone(), r))
            }
            _ => {
                let r = combine_core(s, cfg, p1, q2)?;
                Ok(Poly::add(k2.clone(), m2.clone(), r))
            }
        },
        _ => unreachable!(),
    })
}

/// `combine p₁ p₂`: the sum, within the budget.
pub fn combine(s: &mut SymM<'_>, cfg: &PolyConfig, p1: &Poly, p2: &Poly) -> PolyRes<Poly> {
    let p = combine_core(s, cfg, p1, p2)?;
    tryp!(check_budget(s, cfg, &p));
    Ok(Some(p))
}

/// `mul p₁ p₂`: the product, within the budget.
pub fn mul(s: &mut SymM<'_>, cfg: &PolyConfig, p1: &Poly, p2: &Poly) -> PolyRes<Poly> {
    mul_go(s, cfg, p2, p1, Poly::num(Int::from_i64(0)))
}

/// `mul.go p₁ acc`.
fn mul_go(s: &mut SymM<'_>, cfg: &PolyConfig, p2: &Poly, p1: &Poly, acc: Poly) -> PolyRes<Poly> {
    with_inc_rec_depth_sym(s, |s| match p1.view() {
        PolyView::Num { k } => {
            let q = mul_const(cfg, k, p2.clone());
            combine(s, cfg, &acc, &q)
        }
        PolyView::Add { k, v: m, p: q1 } => {
            crate::env::core_m_ops::check_system(
                s.inner_mut().inner_mut(),
                lean_obj::LString::new("sym arith poly"),
            )?;
            let q = mul_mon(cfg, k, m.clone(), p2.clone());
            let acc = tryp!(combine(s, cfg, &acc, &q));
            mul_go(s, cfg, p2, q1, acc)
        }
        PolyView::_Phantom(..) => unreachable!(),
    })
}

/// `powComm p k` (private).
fn pow_comm(s: &mut SymM<'_>, cfg: &PolyConfig, p: &Poly, k: &Nat) -> PolyRes<Poly> {
    with_inc_rec_depth_sym(s, |s| match k.to_u64() {
        Some(0) => Ok(Some(Poly::num(Int::from_i64(1)))),
        Some(1) => Ok(Some(p.clone())),
        Some(2) => mul(s, cfg, p, p),
        _ => {
            let q = tryp!(pow_comm(s, cfg, p, &k.sub(&Nat::small(1))));
            mul(s, cfg, p, &q)
        }
    })
}

/// `powNC p k` (private).
fn pow_nc(s: &mut SymM<'_>, cfg: &PolyConfig, p: &Poly, k: &Nat) -> PolyRes<Poly> {
    with_inc_rec_depth_sym(s, |s| match k.to_u64() {
        Some(0) => Ok(Some(Poly::num(Int::from_i64(1)))),
        Some(1) => Ok(Some(p.clone())),
        _ => {
            let q = tryp!(pow_nc(s, cfg, p, &k.sub(&Nat::small(1))));
            mul(s, cfg, &q, p)
        }
    })
}

/// `pow p k`.
pub fn pow(s: &mut SymM<'_>, cfg: &PolyConfig, p: &Poly, k: &Nat) -> PolyRes<Poly> {
    if cfg.commutative() {
        pow_comm(s, cfg, p, k)
    } else {
        pow_nc(s, cfg, p, k)
    }
}

/// `mkPowVar x k` (private): `x^k`, within the degree budget.
fn mk_pow_var(s: &mut SymM<'_>, cfg: &PolyConfig, x: &Nat, k: &Nat) -> PolyRes<Poly> {
    if let Some(max_degree) = cfg.max_degree_q().get()
        && k > max_degree
    {
        let msg = crate::m!(format!(
            "polynomial of degree {k} exceeds threshold `(sym.arith.maxDegree := {max_degree})`"
        ));
        report_issue_if_verbose(s, msg)?;
        return Ok(None);
    }
    Ok(Some(
        slean_init::tactics::init::grind::ring::comm_solver::of_mon(Mon::mult(
            Power::mk(x.clone(), k.clone()),
            Mon::unit(),
        )),
    ))
}

/// `n ^ k` on integers.
fn int_pow(n: &Int, k: &Nat) -> Int {
    let a = slean_rt_std::nat::pow(&n.nat_abs(), k);
    let r = Int::of_nat(&a);
    let odd = k.modulo(&Nat::small(2)) == Nat::small(1);
    if n < &Int::from_i64(0) && odd {
        r.neg()
    } else {
        r
    }
}

/// `numNode n`.
pub fn num_node(cfg: &PolyConfig, n: &Int) -> Poly {
    if cfg.semiring() {
        Poly::num(Int::of_nat(&n.nat_abs()))
    } else {
        Poly::num(apply_char(cfg, n.clone()))
    }
}

/// `checkExp' k`: `checkExp k` in `PolyM` (its reader unused).
fn check_exp_prime(
    s: &mut SymM<'_>,
    k: &Nat,
) -> Result<Option<()>, lean_types::lean::exception::Exception> {
    check_exp(s, k)
}

/// `powNode.numPow n`.
fn num_pow(s: &mut SymM<'_>, cfg: &PolyConfig, n: &Int, k: &Nat) -> PolyRes<Poly> {
    tryp!(check_exp_prime(s, k));
    if cfg.semiring() {
        Ok(Some(Poly::num(Int::of_nat(&slean_rt_std::nat::pow(
            &n.nat_abs(),
            k,
        )))))
    } else {
        Ok(Some(Poly::num(apply_char(cfg, int_pow(n, k)))))
    }
}

/// `powNode a pa k`: the polynomial of `a^k`, `pa` being `a`'s.
pub fn pow_node(
    s: &mut SymM<'_>,
    cfg: &PolyConfig,
    a: &RingExpr,
    pa: &Poly,
    k: &Nat,
) -> PolyRes<Poly> {
    if k.is_zero() {
        return Ok(Some(Poly::num(Int::from_i64(1))));
    }
    match a.view() {
        ExprView::Num { k: n } | ExprView::IntCast { k: n } => num_pow(s, cfg, n, k),
        ExprView::NatCast { k: n } => num_pow(s, cfg, &Int::of_nat(&n.clone()), k),
        ExprView::Var { i: x } => mk_pow_var(s, cfg, x, k),
        _ => pow(s, cfg, pa, k),
    }
}

/// `toPolyRing e` (private).
fn to_poly_ring(s: &mut SymM<'_>, cfg: &PolyConfig, e: &RingExpr) -> PolyRes<Poly> {
    match e.view() {
        ExprView::IntCast { k: n } | ExprView::Num { k: n } => {
            Ok(Some(Poly::num(apply_char(cfg, n.clone()))))
        }
        ExprView::NatCast { k: n } => Ok(Some(Poly::num(apply_char(cfg, Int::of_nat(&n.clone()))))),
        ExprView::Var { i: x } => Ok(Some(
            slean_init::tactics::init::grind::ring::comm_solver::poly_of_var(x.clone()),
        )),
        ExprView::Add { a, b } => {
            let pa = tryp!(to_poly_ring(s, cfg, a));
            let pb = tryp!(to_poly_ring(s, cfg, b));
            combine(s, cfg, &pa, &pb)
        }
        ExprView::Mul { a, b } => {
            let pa = tryp!(to_poly_ring(s, cfg, a));
            let pb = tryp!(to_poly_ring(s, cfg, b));
            mul(s, cfg, &pa, &pb)
        }
        ExprView::Neg { a } => {
            let pa = tryp!(to_poly_ring(s, cfg, a));
            Ok(Some(mul_const(cfg, &Int::from_i64(-1), pa)))
        }
        ExprView::Sub { a, b } => {
            let pa = tryp!(to_poly_ring(s, cfg, a));
            let pb = tryp!(to_poly_ring(s, cfg, b));
            let nb = mul_const(cfg, &Int::from_i64(-1), pb);
            combine(s, cfg, &pa, &nb)
        }
        ExprView::Pow { a, k } => {
            if k.is_zero() {
                return Ok(Some(Poly::num(Int::from_i64(1))));
            }
            match a.view() {
                ExprView::Num { k: n } => {
                    tryp!(check_exp_prime(s, k));
                    Ok(Some(Poly::num(apply_char(cfg, int_pow(n, k)))))
                }
                ExprView::Var { i: x } => mk_pow_var(s, cfg, x, k),
                _ => {
                    let pa = tryp!(to_poly_ring(s, cfg, a));
                    pow(s, cfg, &pa, k)
                }
            }
        }
        ExprView::_Phantom(..) => unreachable!(),
    }
}

/// `toPolySemiring e` (private).
fn to_poly_semiring(s: &mut SymM<'_>, cfg: &PolyConfig, e: &RingExpr) -> PolyRes<Poly> {
    match e.view() {
        ExprView::Num { k: n } => Ok(Some(Poly::num(Int::of_nat(&n.nat_abs())))),
        ExprView::NatCast { k: n } => Ok(Some(Poly::num(Int::of_nat(&n.clone())))),
        ExprView::Var { i: x } => Ok(Some(
            slean_init::tactics::init::grind::ring::comm_solver::poly_of_var(x.clone()),
        )),
        ExprView::Add { a, b } => {
            let pa = tryp!(to_poly_semiring(s, cfg, a));
            let pb = tryp!(to_poly_semiring(s, cfg, b));
            combine(s, cfg, &pa, &pb)
        }
        ExprView::Mul { a, b } => {
            let pa = tryp!(to_poly_semiring(s, cfg, a));
            let pb = tryp!(to_poly_semiring(s, cfg, b));
            mul(s, cfg, &pa, &pb)
        }
        ExprView::Pow { a, k } => {
            if k.is_zero() {
                return Ok(Some(Poly::num(Int::from_i64(1))));
            }
            match a.view() {
                ExprView::Num { k: n } => {
                    tryp!(check_exp_prime(s, k));
                    Ok(Some(Poly::num(Int::of_nat(&slean_rt_std::nat::pow(
                        &n.nat_abs(),
                        k,
                    )))))
                }
                ExprView::Var { i: x } => mk_pow_var(s, cfg, x, k),
                _ => {
                    let pa = tryp!(to_poly_semiring(s, cfg, a));
                    pow(s, cfg, &pa, k)
                }
            }
        }
        ExprView::Sub { .. } | ExprView::Neg { .. } | ExprView::IntCast { .. } => {
            Ok(Some(Poly::num(Int::from_i64(0))))
        }
        ExprView::_Phantom(..) => unreachable!(),
    }
}

/// `toPoly? e`: the polynomial of `e`, within the budget.
pub fn to_poly_q(s: &mut SymM<'_>, cfg: &PolyConfig, e: &RingExpr) -> PolyRes<Poly> {
    if cfg.semiring() {
        to_poly_semiring(s, cfg, e)
    } else {
        to_poly_ring(s, cfg, e)
    }
}

// ----- C entries (the compiled signatures' argument forms, in `PolyM`)

/// The configuration and the `SymM` layer of a `PolyM` handle.
fn split<'b, 'a>(m: &'b mut PolyM<'a>) -> (PolyConfig, &'b mut SymM<'a>) {
    let cfg = m.ctx().clone();
    (cfg, m.inner_mut())
}

/// `addConst p k`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.SafePoly.addConst", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_add_const(m: &mut PolyM<'_>, p: Poly, k: &Int) -> Res<LOption<Poly>> {
    let (cfg, _) = split(m);
    Ok(LOption::some(add_const(&cfg, p, k)))
}

/// `mulConst k p`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.SafePoly.mulConst", boxed, red_arg(x0 borrowed, x1, x2 borrowed, void), red_arg_boxed)]
pub fn entry_mul_const(m: &mut PolyM<'_>, k: &Int, p: Poly) -> Res<LOption<Poly>> {
    let (cfg, _) = split(m);
    Ok(LOption::some(mul_const(&cfg, k, p)))
}

/// `mulMon k m p`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.SafePoly.mulMon", boxed, red_arg(x0 borrowed, x1, x2, x3 borrowed, void), red_arg_boxed)]
pub fn entry_mul_mon(m: &mut PolyM<'_>, k: &Int, mon: Mon, p: Poly) -> Res<LOption<Poly>> {
    let (cfg, _) = split(m);
    Ok(LOption::some(mul_mon(&cfg, k, mon, p)))
}

/// `combine p₁ p₂`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.SafePoly.combine", boxed)]
pub fn entry_combine(m: &mut PolyM<'_>, p1: Poly, p2: Poly) -> Res<LOption<Poly>> {
    let (cfg, s) = split(m);
    Ok(LOption::from_option(combine(s, &cfg, &p1, &p2)?))
}

/// `mul p₁ p₂`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.SafePoly.mul", boxed)]
pub fn entry_mul(m: &mut PolyM<'_>, p1: Poly, p2: Poly) -> Res<LOption<Poly>> {
    let (cfg, s) = split(m);
    Ok(LOption::from_option(mul(s, &cfg, &p1, &p2)?))
}

/// `pow p k`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.SafePoly.pow", boxed)]
pub fn entry_pow(m: &mut PolyM<'_>, p: Poly, k: &Nat) -> Res<LOption<Poly>> {
    let (cfg, s) = split(m);
    Ok(LOption::from_option(pow(s, &cfg, &p, k)?))
}

/// `numNode n`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.SafePoly.numNode", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn entry_num_node(m: &mut PolyM<'_>, n: Int) -> Res<LOption<Poly>> {
    let (cfg, _) = split(m);
    Ok(LOption::some(num_node(&cfg, &n)))
}

/// `powNode a pa k`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.SafePoly.powNode", boxed)]
pub fn entry_pow_node(m: &mut PolyM<'_>, a: RingExpr, pa: Poly, k: Nat) -> Res<LOption<Poly>> {
    let (cfg, s) = split(m);
    Ok(LOption::from_option(pow_node(s, &cfg, &a, &pa, &k)?))
}

/// `toPoly? e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.toPoly?", boxed)]
pub fn entry_to_poly_q(m: &mut PolyM<'_>, e: RingExpr) -> Res<LOption<Poly>> {
    let (cfg, s) = split(m);
    Ok(LOption::from_option(to_poly_q(s, &cfg, &e)?))
}

/// `PolyM.run x cfg`: the `PolyM` action `x` (a compiled closure) run with the configuration
/// `cfg`, `none` when it fails.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.PolyM.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn entry_poly_m_run(
    s: &mut SymM<'_>,
    x: lean_obj::Obj,
    cfg: PolyConfig,
) -> Res<LOption<lean_obj::Obj>> {
    <lean_obj::closure::Closure as lean_obj::Value>::from_obj(x)
        .call(s, vec![cfg.into_obj()])
        .map(LOption::from_obj)
        .map_err(Exception::from_obj)
}
