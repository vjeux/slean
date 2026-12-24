//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/DenoteExpr.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the terms of numerals, monomials, polynomials and
//! ring and semiring expressions over the structure's canonical functions.
//!
//! Generic, as Lean's are, over the monad's classes ([`crate::sym::arith::monad::ArithM`]): the
//! normalizer calls them at `NormM`, grind's ring solver at its own monads. Safe code over
//! lean-types handles.
use crate::sym::arith::functions::{
    app, cl, get_add_fn, get_add_fn_p, get_int_cast_fn, get_mul_fn, get_mul_fn_p, get_nat_cast_fn,
    get_nat_cast_fn_p, get_neg_fn, get_pow_fn, get_pow_fn_p, get_sub_fn,
};
use crate::sym::arith::monad::ArithM;
use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver::{
    Expr as RingExpr, ExprView, Mon, MonView, Poly, PolyView, Power,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

names! {
    OF_NAT = "OfNat";
    OF_NAT_OF_NAT = "OfNat.ofNat";
    SEMIRING_OF_NAT = "Lean.Grind.Semiring.ofNat";
}

/// The `OfNat type n` instance, or the semiring's `ofNat` field.
fn of_nat_lit<'a, A: ArithM<'a>>(
    d: &mut A,
    u: &lean_types::lean::level::Level,
    ty: &Expr,
    semiring_inst: &Expr,
    n: &Nat,
) -> Res<Expr> {
    let n = crate::data::vocab::expr::mk_raw_nat_lit(n.clone());
    let inst = match d.synth_instance_q(app(cl(OF_NAT.get(), &[u]), &[ty, &n]))? {
        Some(i) => i,
        None => app(cl(SEMIRING_OF_NAT.get(), &[u]), &[ty, semiring_inst, &n]),
    };
    Ok(app(cl(OF_NAT_OF_NAT.get(), &[u]), &[ty, &n, &inst]))
}

/// `denoteNum k` (a ring numeral, negated through `Neg`).
pub fn denote_num<'a, A: ArithM<'a>>(d: &mut A, k: &Int) -> Res<Expr> {
    let ring = d.get_ring()?;
    let e = of_nat_lit(
        d,
        ring.u(),
        ring.r#type(),
        ring.semiring_inst(),
        &k.nat_abs(),
    )?;
    if k < &Int::from_i64(0) {
        Ok(Expr::app(get_neg_fn(d)?, e))
    } else {
        Ok(e)
    }
}

/// `denotePower pw`.
pub fn denote_power<'a, A: ArithM<'a>>(d: &mut A, pw: &Power) -> Res<Expr> {
    let x = d.get_var(pw.x())?;
    if pw.k() == &Nat::small(1) {
        return Ok(x);
    }
    Ok(app(
        get_pow_fn(d)?,
        &[&x, &crate::data::vocab::expr::mk_nat_lit(pw.k().clone())],
    ))
}

/// `denoteMon mn`.
pub fn denote_mon<'a, A: ArithM<'a>>(d: &mut A, mn: &Mon) -> Res<Expr> {
    match mn.view() {
        MonView::Unit => denote_num(d, &Int::from_i64(1)),
        MonView::Mult { p, m } => {
            let mut acc = denote_power(d, p)?;
            let mut cur = m.clone();
            loop {
                let next = match cur.view() {
                    MonView::Unit => return Ok(acc),
                    MonView::Mult { p, m } => {
                        let f = get_mul_fn(d)?;
                        let pe = denote_power(d, p)?;
                        acc = app(f, &[&acc, &pe]);
                        m.clone()
                    }
                    MonView::_Phantom(..) => unreachable!(),
                };
                cur = next;
            }
        }
        MonView::_Phantom(..) => unreachable!(),
    }
}

/// `denotePoly.denoteTerm k mn`.
fn denote_term<'a, A: ArithM<'a>>(d: &mut A, k: &Int, mn: &Mon) -> Res<Expr> {
    if k == &Int::from_i64(1) {
        return denote_mon(d, mn);
    }
    let f = get_mul_fn(d)?;
    let ke = denote_num(d, k)?;
    let me = denote_mon(d, mn)?;
    Ok(app(f, &[&ke, &me]))
}

/// `denotePoly p`.
pub fn denote_poly<'a, A: ArithM<'a>>(d: &mut A, p: &Poly) -> Res<Expr> {
    match p.view() {
        PolyView::Num { k } => denote_num(d, k),
        PolyView::Add { k, v, p } => {
            let mut acc = denote_term(d, k, v)?;
            let mut cur = p.clone();
            loop {
                let next = match cur.view() {
                    PolyView::Num { k } => {
                        if k == &Int::from_i64(0) {
                            return Ok(acc);
                        }
                        let f = get_add_fn(d)?;
                        let ke = denote_num(d, k)?;
                        return Ok(app(f, &[&acc, &ke]));
                    }
                    PolyView::Add { k, v, p } => {
                        let f = get_add_fn(d)?;
                        let t = denote_term(d, k, v)?;
                        acc = app(f, &[&acc, &t]);
                        p.clone()
                    }
                    PolyView::_Phantom(..) => unreachable!(),
                };
                cur = next;
            }
        }
        PolyView::_Phantom(..) => unreachable!(),
    }
}

/// `denoteRingExprCore getVarExpr e` (private), the variables given by `var`.
fn denote_ring_expr_core<'a, A: ArithM<'a>>(
    d: &mut A,
    var: &mut dyn FnMut(&mut A, &Nat) -> Res<Expr>,
    e: &RingExpr,
) -> Res<Expr> {
    Ok(match e.view() {
        ExprView::Num { k } => denote_num(d, k)?,
        ExprView::NatCast { k } => Expr::app(
            get_nat_cast_fn(d)?,
            crate::data::vocab::expr::mk_nat_lit(k.clone()),
        ),
        ExprView::IntCast { k } => Expr::app(
            get_int_cast_fn(d)?,
            crate::data::vocab::expr3::mk_int_lit(k),
        ),
        ExprView::Var { i } => var(d, i)?,
        ExprView::Add { a, b } => {
            let f = get_add_fn(d)?;
            let (x, y) = (
                denote_ring_expr_core(d, var, a)?,
                denote_ring_expr_core(d, var, b)?,
            );
            app(f, &[&x, &y])
        }
        ExprView::Sub { a, b } => {
            let f = get_sub_fn(d)?;
            let (x, y) = (
                denote_ring_expr_core(d, var, a)?,
                denote_ring_expr_core(d, var, b)?,
            );
            app(f, &[&x, &y])
        }
        ExprView::Mul { a, b } => {
            let f = get_mul_fn(d)?;
            let (x, y) = (
                denote_ring_expr_core(d, var, a)?,
                denote_ring_expr_core(d, var, b)?,
            );
            app(f, &[&x, &y])
        }
        ExprView::Pow { a, k } => {
            let f = get_pow_fn(d)?;
            let x = denote_ring_expr_core(d, var, a)?;
            app(f, &[&x, &crate::data::vocab::expr::mk_nat_lit(k.clone())])
        }
        ExprView::Neg { a } => {
            let f = get_neg_fn(d)?;
            let x = denote_ring_expr_core(d, var, a)?;
            Expr::app(f, x)
        }
        ExprView::_Phantom(..) => unreachable!(),
    })
}

/// `denoteRingExpr e`, the variables of the run.
pub fn denote_ring_expr<'a, A: ArithM<'a>>(d: &mut A, e: &RingExpr) -> Res<Expr> {
    denote_ring_expr_core(d, &mut |d, x| d.get_var(x), e)
}

/// `denoteRingExpr' vars e`.
pub fn denote_ring_expr_prime<'a, A: ArithM<'a>>(
    d: &mut A,
    vars: &[Expr],
    e: &RingExpr,
) -> Res<Expr> {
    denote_ring_expr_core(
        d,
        &mut |_, x| {
            let i = x.to_u64().map_or(usize::MAX, |v| v as usize);
            Ok(match vars.get(i) {
                Some(v) => v.clone(),
                None => {
                    crate::sym::sym_m::lean_panic("Error: index out of bounds");
                    crate::data::vocab::expr_consts::inst_inhabited_expr()
                }
            })
        },
        e,
    )
}

/// `denoteNatNum k` (a semiring numeral).
pub fn denote_nat_num<'a, A: ArithM<'a>>(d: &mut A, k: &Nat) -> Res<Expr> {
    let sr = d.get_semiring()?;
    of_nat_lit(d, sr.u(), sr.r#type(), sr.semiring_inst(), k)
}

/// `denoteSemiringExpr' vars e`.
pub fn denote_semiring_expr_prime<'a, A: ArithM<'a>>(
    d: &mut A,
    vars: &[Expr],
    e: &RingExpr,
) -> Res<Expr> {
    Ok(match e.view() {
        ExprView::Num { k } => {
            if k < &Int::from_i64(0) {
                let msg = crate::m!("internal error: negative numeral in semiring expression");
                return crate::meta::imports::throw_error_meta(d.meta(), msg);
            }
            denote_nat_num(d, &k.nat_abs())?
        }
        ExprView::NatCast { k } => Expr::app(
            get_nat_cast_fn_p(d)?,
            crate::data::vocab::expr::mk_nat_lit(k.clone()),
        ),
        ExprView::Var { i } => {
            let i = i.to_u64().map_or(usize::MAX, |v| v as usize);
            match vars.get(i) {
                Some(v) => v.clone(),
                None => {
                    crate::sym::sym_m::lean_panic("Error: index out of bounds");
                    crate::data::vocab::expr_consts::inst_inhabited_expr()
                }
            }
        }
        ExprView::Add { a, b } => {
            let f = get_add_fn_p(d)?;
            let (x, y) = (
                denote_semiring_expr_prime(d, vars, a)?,
                denote_semiring_expr_prime(d, vars, b)?,
            );
            app(f, &[&x, &y])
        }
        ExprView::Mul { a, b } => {
            let f = get_mul_fn_p(d)?;
            let (x, y) = (
                denote_semiring_expr_prime(d, vars, a)?,
                denote_semiring_expr_prime(d, vars, b)?,
            );
            app(f, &[&x, &y])
        }
        ExprView::Pow { a, k } => {
            let f = get_pow_fn_p(d)?;
            let x = denote_semiring_expr_prime(d, vars, a)?;
            app(f, &[&x, &crate::data::vocab::expr::mk_nat_lit(k.clone())])
        }
        ExprView::Sub { .. } | ExprView::Neg { .. } | ExprView::IntCast { .. } => {
            let msg = crate::m!("internal error: ring operation in semiring expression");
            return crate::meta::imports::throw_error_meta(d.meta(), msg);
        }
        ExprView::_Phantom(..) => unreachable!(),
    })
}

/// The denotations as monad-generic entries (spec 002 DEC-4), over the dictionaries compiled
/// callers pass (`Monad m`, `MonadError m`, `MonadLiftT MetaM m`, `MonadCanon m`, `MonadRing m`,
/// and `MonadGetVar m` for the current ring's variables): CPS through the `Monad` dictionary as
/// the compiled code runs, the operators from [`crate::sym::arith::functions::dict`]'s getters.
pub mod dict {
    use super::*;
    use crate::sym::arith::functions::dict::{D, F, Kind, getter};
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Obj, Value};
    use lean_types::lean::meta::sym::arith::types::Ring;

    fn int_of(o: &Obj) -> Int {
        Int::cast_ref(o).clone()
    }

    /// `denoteNum k`.
    pub(crate) fn num(d: &D, k: Int) -> Obj {
        let x = d.get_struct(Kind::Ring);
        d.bind(x, vec![k.into_obj()], |d, c, ring| {
            use lean_types::lean::meta::sym::arith::types::RingApi as _;
            let r = Ring::cast_ref(&ring);
            let k = int_of(&c[0]);
            let n = crate::data::vocab::expr::mk_raw_nat_lit(k.nat_abs());
            let (u, ty, sr) = (r.u().clone(), r.r#type().clone(), r.semiring_inst().clone());
            let q = d.synth_instance_q(app(cl(OF_NAT.get(), &[&u]), &[&ty, &n]));
            d.bind(
                q,
                vec![
                    c[0].clone(),
                    u.into_obj(),
                    ty.into_obj(),
                    sr.into_obj(),
                    n.into_obj(),
                ],
                |d, c, o| {
                    use lean_types::lean::level::Level;
                    let (u, ty, sr, n) = (
                        Level::cast_ref(&c[1]),
                        Expr::cast_ref(&c[2]),
                        Expr::cast_ref(&c[3]),
                        Expr::cast_ref(&c[4]),
                    );
                    let inst = match lean_types::Option::<Expr>::from_obj(o).get().cloned() {
                        Some(i) => i,
                        None => app(cl(SEMIRING_OF_NAT.get(), &[u]), &[ty, sr, n]),
                    };
                    // `let ofNatInst ← .. pure inst ..`
                    d.bind(d.pure(inst.into_obj()), c.to_vec(), |d, c, inst| {
                        let (u, ty, n) = (
                            Level::cast_ref(&c[1]),
                            Expr::cast_ref(&c[2]),
                            Expr::cast_ref(&c[4]),
                        );
                        let e = app(
                            cl(OF_NAT_OF_NAT.get(), &[u]),
                            &[ty, n, Expr::cast_ref(&inst)],
                        );
                        if int_of(&c[0]) >= Int::from_i64(0) {
                            return d.pure(e.into_obj());
                        }
                        let f = getter(d, Kind::Ring, F::Neg);
                        d.bind(f, vec![e.into_obj()], |d, c, f| {
                            let e = Expr::cast_ref(&c[0]).clone();
                            d.pure(Expr::app(Expr::from_obj(f), e).into_obj())
                        })
                    })
                },
            )
        })
    }

    /// `denotePower pw`.
    pub(crate) fn power(d: &D, pw: &Power) -> Obj {
        let x = d.get_var(pw.x().clone());
        d.bind(x, vec![pw.k().clone().into_obj()], |d, c, x| {
            let k = Nat::cast_ref(&c[0]);
            if k == &Nat::small(1) {
                return d.pure(x);
            }
            let f = getter(d, Kind::Ring, F::Pow);
            d.bind(f, vec![x, c[0].clone()], |d, c, f| {
                let e = app(
                    Expr::from_obj(f),
                    &[
                        Expr::cast_ref(&c[0]),
                        &crate::data::vocab::expr::mk_nat_lit(Nat::cast_ref(&c[1]).clone()),
                    ],
                );
                d.pure(e.into_obj())
            })
        })
    }

    /// `denoteMon mn`.
    pub(crate) fn mon(d: &D, mn: &Mon) -> Obj {
        match mn.view() {
            MonView::Unit => num(d, Int::from_i64(1)),
            MonView::Mult { p, m } => {
                let x = power(d, p);
                d.bind(x, vec![m.clone().into_obj()], |d, c, acc| {
                    mon_go(d, Mon::cast_ref(&c[0]), Expr::from_obj(acc))
                })
            }
            MonView::_Phantom(..) => unreachable!(),
        }
    }

    /// `denoteMon.go mn acc`.
    fn mon_go(d: &D, mn: &Mon, acc: Expr) -> Obj {
        match mn.view() {
            MonView::Unit => d.pure(acc.into_obj()),
            MonView::Mult { p, m } => {
                let f = getter(d, Kind::Ring, F::Mul);
                d.bind(
                    f,
                    vec![acc.into_obj(), p.clone().into_obj(), m.clone().into_obj()],
                    |d, c, f| {
                        let x = power(d, Power::cast_ref(&c[1]));
                        d.bind(x, vec![f, c[0].clone(), c[2].clone()], |d, c, pe| {
                            let acc = app(
                                Expr::cast_ref(&c[0]).clone(),
                                &[Expr::cast_ref(&c[1]), Expr::cast_ref(&pe)],
                            );
                            mon_go(d, Mon::cast_ref(&c[2]), acc)
                        })
                    },
                )
            }
            MonView::_Phantom(..) => unreachable!(),
        }
    }

    /// `denotePoly.denoteTerm k mn`.
    fn term(d: &D, k: &Int, mn: &Mon) -> Obj {
        if k == &Int::from_i64(1) {
            return mon(d, mn);
        }
        let f = getter(d, Kind::Ring, F::Mul);
        d.bind(
            f,
            vec![k.clone().into_obj(), mn.clone().into_obj()],
            |d, c, f| {
                let x = num(d, int_of(&c[0]));
                d.bind(x, vec![f, c[1].clone()], |d, c, ke| {
                    let x = mon(d, Mon::cast_ref(&c[1]));
                    d.bind(x, vec![c[0].clone(), ke], |d, c, me| {
                        let e = app(
                            Expr::cast_ref(&c[0]).clone(),
                            &[Expr::cast_ref(&c[1]), Expr::cast_ref(&me)],
                        );
                        d.pure(e.into_obj())
                    })
                })
            },
        )
    }

    /// `denotePoly p`.
    pub(crate) fn poly(d: &D, p: &Poly) -> Obj {
        match p.view() {
            PolyView::Num { k } => num(d, k.clone()),
            PolyView::Add { k, v, p } => {
                let x = term(d, k, v);
                d.bind(x, vec![p.clone().into_obj()], |d, c, acc| {
                    poly_go(d, Poly::cast_ref(&c[0]), Expr::from_obj(acc))
                })
            }
            PolyView::_Phantom(..) => unreachable!(),
        }
    }

    /// `denotePoly.go p acc`.
    fn poly_go(d: &D, p: &Poly, acc: Expr) -> Obj {
        match p.view() {
            PolyView::Num { k } if k == &Int::from_i64(0) => d.pure(acc.into_obj()),
            PolyView::Num { k } => {
                let f = getter(d, Kind::Ring, F::Add);
                d.bind(f, vec![acc.into_obj(), k.clone().into_obj()], |d, c, f| {
                    let x = num(d, int_of(&c[1]));
                    d.bind(x, vec![f, c[0].clone()], |d, c, ke| {
                        let e = app(
                            Expr::cast_ref(&c[0]).clone(),
                            &[Expr::cast_ref(&c[1]), Expr::cast_ref(&ke)],
                        );
                        d.pure(e.into_obj())
                    })
                })
            }
            PolyView::Add { k, v, p } => {
                let f = getter(d, Kind::Ring, F::Add);
                d.bind(
                    f,
                    vec![
                        acc.into_obj(),
                        k.clone().into_obj(),
                        v.clone().into_obj(),
                        p.clone().into_obj(),
                    ],
                    |d, c, f| {
                        let x = term(d, Int::cast_ref(&c[1]), Mon::cast_ref(&c[2]));
                        d.bind(x, vec![f, c[0].clone(), c[3].clone()], |d, c, t| {
                            let acc = app(
                                Expr::cast_ref(&c[0]).clone(),
                                &[Expr::cast_ref(&c[1]), Expr::cast_ref(&t)],
                            );
                            poly_go(d, Poly::cast_ref(&c[2]), acc)
                        })
                    },
                )
            }
            PolyView::_Phantom(..) => unreachable!(),
        }
    }

    /// `vars[x]!`.
    fn var_of(vars: &LArray<Expr>, x: &Nat) -> Expr {
        let i = x.to_u64().map_or(usize::MAX, |v| v as usize);
        match vars.iter().nth(i) {
            Some(v) => v.clone(),
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                crate::data::vocab::expr_consts::inst_inhabited_expr()
            }
        }
    }

    /// `x >>= fun f => go a >>= fun ea => go b >>= fun eb => pure (mkApp2 f ea eb)`.
    fn binop(d: &D, f: F, a: &RingExpr, b: &RingExpr, vars: &Obj) -> Obj {
        let x = getter(d, Kind::Ring, f);
        d.bind(
            x,
            vec![a.clone().into_obj(), b.clone().into_obj(), vars.clone()],
            |d, c, f| {
                let x = ring_go(d, RingExpr::cast_ref(&c[0]), &c[2]);
                d.bind(x, vec![f, c[1].clone(), c[2].clone()], |d, c, ea| {
                    let x = ring_go(d, RingExpr::cast_ref(&c[1]), &c[2]);
                    d.bind(x, vec![c[0].clone(), ea], |d, c, eb| {
                        let e = app(
                            Expr::cast_ref(&c[0]).clone(),
                            &[Expr::cast_ref(&c[1]), Expr::cast_ref(&eb)],
                        );
                        d.pure(e.into_obj())
                    })
                })
            },
        )
    }

    /// `denoteRingExprCore getVarExpr e`'s `go` (`vars` an array: `getVarExpr := fun x => pure
    /// vars[x]!`; otherwise the `getVarExpr` closure itself).
    fn ring_go(d: &D, e: &RingExpr, vars: &Obj) -> Obj {
        match e.view() {
            ExprView::Num { k } => num(d, k.clone()),
            ExprView::NatCast { k } => {
                let x = getter(d, Kind::Ring, F::NatCast);
                d.bind(x, vec![k.clone().into_obj()], |d, c, f| {
                    let e = Expr::app(
                        Expr::from_obj(f),
                        crate::data::vocab::expr::mk_nat_lit(Nat::cast_ref(&c[0]).clone()),
                    );
                    d.pure(e.into_obj())
                })
            }
            ExprView::IntCast { k } => {
                let x = getter(d, Kind::Ring, F::IntCast);
                d.bind(x, vec![k.clone().into_obj()], |d, c, f| {
                    let e = Expr::app(
                        Expr::from_obj(f),
                        crate::data::vocab::expr3::mk_int_lit(Int::cast_ref(&c[0])),
                    );
                    d.pure(e.into_obj())
                })
            }
            // `vars` is `denoteRingExpr'`'s array (`fun x => pure vars[x]!`), or the
            // `getVarExpr : Nat → m Expr` that `denoteRingExprCore` receives.
            ExprView::Var { i } if vars.is_array() => {
                d.pure(var_of(LArray::<Expr>::cast_ref(vars), i).into_obj())
            }
            ExprView::Var { i } => Closure::cast_ref(vars).apply1(i.clone().into_obj()),
            ExprView::Add { a, b } => binop(d, F::Add, a, b, vars),
            ExprView::Sub { a, b } => binop(d, F::Sub, a, b, vars),
            ExprView::Mul { a, b } => binop(d, F::Mul, a, b, vars),
            ExprView::Pow { a, k } => {
                let x = getter(d, Kind::Ring, F::Pow);
                d.bind(
                    x,
                    vec![a.clone().into_obj(), k.clone().into_obj(), vars.clone()],
                    |d, c, f| {
                        let x = ring_go(d, RingExpr::cast_ref(&c[0]), &c[2]);
                        d.bind(x, vec![f, c[1].clone()], |d, c, ea| {
                            let e = app(
                                Expr::cast_ref(&c[0]).clone(),
                                &[
                                    Expr::cast_ref(&ea),
                                    &crate::data::vocab::expr::mk_nat_lit(
                                        Nat::cast_ref(&c[1]).clone(),
                                    ),
                                ],
                            );
                            d.pure(e.into_obj())
                        })
                    },
                )
            }
            ExprView::Neg { a } => {
                let x = getter(d, Kind::Ring, F::Neg);
                d.bind(x, vec![a.clone().into_obj(), vars.clone()], |d, c, f| {
                    let x = ring_go(d, RingExpr::cast_ref(&c[0]), &c[1]);
                    d.bind(x, vec![f], |d, c, ea| {
                        let e = Expr::app(Expr::cast_ref(&c[0]).clone(), Expr::from_obj(ea));
                        d.pure(e.into_obj())
                    })
                })
            }
            ExprView::_Phantom(..) => unreachable!(),
        }
    }

    type MonadD = lean_types::init::prelude::Monad<Obj>;
    type ErrD = lean_types::lean::exception::MonadError<Obj>;
    type LiftD = lean_types::init::prelude::MonadLiftT<Obj, Obj>;
    type CanonD = lean_types::lean::meta::sym::arith::monad_canon::MonadCanon<Obj>;
    type RingD = lean_types::lean::meta::sym::arith::monad_ring::MonadRing<Obj>;
    type GetVarD = lean_types::lean::meta::sym::arith::monad_var::MonadGetVar<Obj>;

    fn dicts(monad: Obj, err: Obj, lift: Obj, canon: Obj, ring: Obj, get_var: Obj) -> D {
        D::with_get_var(lift, err, monad, canon, ring, get_var)
    }

    /// The `denoteNum` entry.
    #[lean_obj::lean_export("Lean.Meta.Sym.Arith.denoteNum", erased = [0])]
    pub fn denote_num(
        monad: MonadD,
        err: ErrD,
        lift: LiftD,
        canon: CanonD,
        ring: RingD,
        k: Int,
    ) -> Obj {
        let d = dicts(
            monad.into_obj(),
            err.into_obj(),
            lift.into_obj(),
            canon.into_obj(),
            ring.into_obj(),
            Obj::boxed(0),
        );
        num(&d, k)
    }
    /// The `denoteNum._redArg` entry.
    #[lean_obj::lean_export("Lean.Meta.Sym.Arith.denoteNum._redArg")]
    pub fn denote_num_red(monad: Obj, err: Obj, lift: Obj, canon: Obj, ring: Obj, k: Obj) -> Obj {
        num(
            &dicts(monad, err, lift, canon, ring, Obj::boxed(0)),
            Int::from_obj(k),
        )
    }
    /// The `denotePower` entry.
    #[lean_obj::lean_export("Lean.Meta.Sym.Arith.denotePower", erased = [0])]
    pub fn denote_power(
        monad: MonadD,
        err: ErrD,
        lift: LiftD,
        canon: CanonD,
        ring: RingD,
        get_var: GetVarD,
        pw: Power,
    ) -> Obj {
        let d = dicts(
            monad.into_obj(),
            err.into_obj(),
            lift.into_obj(),
            canon.into_obj(),
            ring.into_obj(),
            get_var.into_obj(),
        );
        power(&d, &pw)
    }
    /// The `denotePower._redArg` entry.
    #[lean_obj::lean_export("Lean.Meta.Sym.Arith.denotePower._redArg")]
    pub fn denote_power_red(
        monad: Obj,
        err: Obj,
        lift: Obj,
        canon: Obj,
        ring: Obj,
        get_var: Obj,
        pw: Obj,
    ) -> Obj {
        power(
            &dicts(monad, err, lift, canon, ring, get_var),
            Power::cast_ref(&pw),
        )
    }
    /// The `denoteMon` entry.
    #[lean_obj::lean_export("Lean.Meta.Sym.Arith.denoteMon", erased = [0])]
    pub fn denote_mon(
        monad: MonadD,
        err: ErrD,
        lift: LiftD,
        canon: CanonD,
        ring: RingD,
        get_var: GetVarD,
        mn: Mon,
    ) -> Obj {
        let d = dicts(
            monad.into_obj(),
            err.into_obj(),
            lift.into_obj(),
            canon.into_obj(),
            ring.into_obj(),
            get_var.into_obj(),
        );
        mon(&d, &mn)
    }
    /// The `denoteMon._redArg` entry.
    #[lean_obj::lean_export("Lean.Meta.Sym.Arith.denoteMon._redArg")]
    pub fn denote_mon_red(
        monad: Obj,
        err: Obj,
        lift: Obj,
        canon: Obj,
        ring: Obj,
        get_var: Obj,
        mn: Obj,
    ) -> Obj {
        mon(
            &dicts(monad, err, lift, canon, ring, get_var),
            Mon::cast_ref(&mn),
        )
    }
    /// The `denotePoly` entry.
    #[lean_obj::lean_export("Lean.Meta.Sym.Arith.denotePoly", erased = [0])]
    pub fn denote_poly(
        monad: MonadD,
        err: ErrD,
        lift: LiftD,
        canon: CanonD,
        ring: RingD,
        get_var: GetVarD,
        p: Poly,
    ) -> Obj {
        let d = dicts(
            monad.into_obj(),
            err.into_obj(),
            lift.into_obj(),
            canon.into_obj(),
            ring.into_obj(),
            get_var.into_obj(),
        );
        poly(&d, &p)
    }
    /// The `denotePoly._redArg` entry.
    #[lean_obj::lean_export("Lean.Meta.Sym.Arith.denotePoly._redArg")]
    pub fn denote_poly_red(
        monad: Obj,
        err: Obj,
        lift: Obj,
        canon: Obj,
        ring: Obj,
        get_var: Obj,
        p: Obj,
    ) -> Obj {
        poly(
            &dicts(monad, err, lift, canon, ring, get_var),
            Poly::cast_ref(&p),
        )
    }
    /// The `denoteRingExprCore.go._redArg getVarExpr e` entry (private; code that does not
    /// specialize `denoteRingExprCore` calls it with the dictionaries).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Sym.Arith.DenoteExpr.0.Lean.Meta.Sym.Arith.denoteRingExprCore.go._redArg"
    )]
    pub fn denote_ring_expr_core_go_red(
        monad: Obj,
        err: Obj,
        lift: Obj,
        canon: Obj,
        ring: Obj,
        get_var_expr: Obj,
        e: Obj,
    ) -> Obj {
        ring_go(
            &dicts(monad, err, lift, canon, ring, Obj::boxed(0)),
            RingExpr::cast_ref(&e),
            &get_var_expr,
        )
    }
    /// The `denoteRingExpr'` entry.
    #[lean_obj::lean_export("Lean.Meta.Sym.Arith.denoteRingExpr'", erased = [0])]
    pub fn denote_ring_expr_prime(
        monad: MonadD,
        err: ErrD,
        lift: LiftD,
        canon: CanonD,
        ring: RingD,
        vars: LArray<Expr>,
        e: RingExpr,
    ) -> Obj {
        let d = dicts(
            monad.into_obj(),
            err.into_obj(),
            lift.into_obj(),
            canon.into_obj(),
            ring.into_obj(),
            Obj::boxed(0),
        );
        ring_go(&d, &e, &vars.into_obj())
    }
    /// The `denoteRingExpr'._redArg` entry.
    #[lean_obj::lean_export("Lean.Meta.Sym.Arith.denoteRingExpr'._redArg")]
    pub fn denote_ring_expr_prime_red(
        monad: Obj,
        err: Obj,
        lift: Obj,
        canon: Obj,
        ring: Obj,
        vars: Obj,
        e: Obj,
    ) -> Obj {
        ring_go(
            &dicts(monad, err, lift, canon, ring, Obj::boxed(0)),
            RingExpr::cast_ref(&e),
            &vars,
        )
    }
}
