//! The constraints of `grind`'s linear solver as Lean has them, and how one becomes the other (spec 027 FR81; [`crate::grind::known`]).

use super::ring_poly::RingPoly;
use super::store::Linear;
use crate::grind::known::{self, Forms, kinds};
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::init::grind::ordered::linarith::Expr as LinExpr;
use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, Poly as LRingPoly};
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstr as LDiseq, DiseqCnstrProof, DiseqCnstrProofView, EqCnstr as LEq, EqCnstrProof,
    EqCnstrProofApi, EqCnstrProofView, IneqCnstr as LIneq, IneqCnstrProof, IneqCnstrProofView,
    RingDiseqCnstr as LRingDiseq, RingDiseqCnstrApi, RingDiseqCnstrProof, RingDiseqCnstrProofApi,
    RingDiseqCnstrProofView, RingEqCnstr as LRingEq, RingEqCnstrApi, RingEqCnstrProof,
    RingEqCnstrProofApi, RingEqCnstrProofView, RingIneqCnstr as LRingIneq, RingIneqCnstrApi,
    RingIneqCnstrProof, RingIneqCnstrProofApi, RingIneqCnstrProofView, UnsatProof, UnsatProofApi,
    UnsatProofView,
};
use lean_types::prelude::*;
use slean_base::number::{Integer, Natural};
use slean_base::sync::Arc;
use slean_init::tactics::init::grind::ordered::linarith::{block, lean_poly};
use slean_meta_arena::grind::linear::cnstr::{
    self, DiseqCnstr, DiseqRef, DiseqWhy, EqCnstr, EqRef, EqWhy, Givens, IneqCnstr, IneqRef,
    IneqWhy, RingDiseqCnstr, RingDiseqRef, RingEqCnstr, RingEqRef, RingIneqCnstr, RingIneqRef,
    RingWhy,
};
use slean_meta_arena::grind::shared::shared;

/// What a proof says of terms, and of what the solver reads them as.
pub(crate) enum Given {
    /// `IneqCnstrProof.core e lhs rhs`
    Core { e: Expr, lhs: LinExpr, rhs: LinExpr },
    /// `IneqCnstrProof.notCore e lhs rhs`
    NotCore { e: Expr, lhs: LinExpr, rhs: LinExpr },
    /// `IneqCnstrProof.coreOfNat e natStructId lhs rhs`
    CoreOfNat {
        e: Expr,
        id: Nat,
        lhs: LinExpr,
        rhs: LinExpr,
    },
    /// `IneqCnstrProof.notCoreOfNat e natStructId lhs rhs`
    NotCoreOfNat {
        e: Expr,
        id: Nat,
        lhs: LinExpr,
        rhs: LinExpr,
    },
    /// `IneqCnstrProof.dec h`
    Dec(FVarId),
    /// The `lhs` of `ring c lhs` and of `ringEq c lhs`.
    Lhs(LinExpr),
    /// `decVar` and `decVars` of `ofDiseqSplit`.
    Split {
        dec_var: FVarId,
        dec_vars: LArray<FVarId>,
    },
    /// `a b lhs rhs` of an equation's or a disequality's `core`, and of an inequality's `ofEq`.
    Two {
        a: Expr,
        b: Expr,
        lhs: LinExpr,
        rhs: LinExpr,
    },
    /// `a b natStructId lhs rhs` of an equation's or a disequality's `coreOfNat`, and of an inequality's `ofEqOfNat`.
    TwoOfNat {
        a: Expr,
        b: Expr,
        id: Nat,
        lhs: LinExpr,
        rhs: LinExpr,
    },
    /// `EqCnstrProof.coreCommRing a b ra rb p lhs'`
    CommRing {
        a: Expr,
        b: Expr,
        ra: RingExpr,
        rb: RingExpr,
        p: LRingPoly,
        lhs: LinExpr,
    },
    /// `RingIneqCnstrProof.core e lhs rhs`, or `notCore` where `not`.
    RingOne {
        e: Expr,
        lhs: RingExpr,
        rhs: RingExpr,
        not: bool,
    },
    /// `RingEqCnstrProof.core a b ra rb`, `RingDiseqCnstrProof.core a b ra rb`
    RingTwo {
        a: Expr,
        b: Expr,
        ra: RingExpr,
        rb: RingExpr,
    },
}

impl Givens for Given {
    type RingPoly = RingPoly;
}

impl Given {
    pub(crate) fn two(a: &Expr, b: &Expr, lhs: &LinExpr, rhs: &LinExpr) -> Given {
        let (a, b, lhs, rhs) = (a.clone(), b.clone(), lhs.clone(), rhs.clone());
        Given::Two { a, b, lhs, rhs }
    }

    pub(crate) fn two_of_nat(a: &Expr, b: &Expr, id: &Nat, lhs: &LinExpr, rhs: &LinExpr) -> Given {
        let (a, b, id) = (a.clone(), b.clone(), id.clone());
        let (lhs, rhs) = (lhs.clone(), rhs.clone());
        Given::TwoOfNat { a, b, id, lhs, rhs }
    }

    pub(crate) fn ring_two(a: &Expr, b: &Expr, ra: &RingExpr, rb: &RingExpr) -> Given {
        let (a, b, ra, rb) = (a.clone(), b.clone(), ra.clone(), rb.clone());
        Given::RingTwo { a, b, ra, rb }
    }

    /// Lean's objects that it holds.
    pub(crate) fn objs(&self, f: &mut dyn FnMut(&Obj)) {
        match self {
            Given::Core { e, lhs, rhs } | Given::NotCore { e, lhs, rhs } => {
                [e.as_obj(), lhs.obj(), rhs.obj()].into_iter().for_each(f)
            }
            Given::CoreOfNat { e, id, lhs, rhs } | Given::NotCoreOfNat { e, id, lhs, rhs } => {
                [e.as_obj(), id.as_obj(), lhs.obj(), rhs.obj()]
                    .into_iter()
                    .for_each(f)
            }
            Given::Dec(h) => f(h.obj()),
            Given::Lhs(l) => f(l.obj()),
            Given::Split { dec_var, dec_vars } => {
                [dec_var.obj(), dec_vars.as_obj()].into_iter().for_each(f)
            }
            Given::Two { a, b, lhs, rhs } => [a.as_obj(), b.as_obj(), lhs.obj(), rhs.obj()]
                .into_iter()
                .for_each(f),
            Given::TwoOfNat { a, b, id, lhs, rhs } => {
                [a.as_obj(), b.as_obj(), id.as_obj(), lhs.obj(), rhs.obj()]
                    .into_iter()
                    .for_each(f)
            }
            Given::CommRing {
                a,
                b,
                ra,
                rb,
                p,
                lhs,
            } => [
                a.as_obj(),
                b.as_obj(),
                ra.obj(),
                rb.obj(),
                p.obj(),
                lhs.obj(),
            ]
            .into_iter()
            .for_each(f),
            Given::RingOne { e, lhs, rhs, .. } => {
                [e.as_obj(), lhs.obj(), rhs.obj()].into_iter().for_each(f)
            }
            Given::RingTwo { a, b, ra, rb } => [a.as_obj(), b.as_obj(), ra.obj(), rb.obj()]
                .into_iter()
                .for_each(f),
        }
    }
}

pub(crate) type Ineq = IneqRef<Given>;
pub(crate) type Eqn = EqRef<Given>;
pub(crate) type Diseq = DiseqRef<Given>;
pub(crate) type RingIneq = RingIneqRef<Given>;
pub(crate) type RingEqn = RingEqRef<Given>;
pub(crate) type RingDiseq = RingDiseqRef<Given>;
pub(crate) type Unsat = cnstr::Unsat<Given>;
pub(crate) type Cnstr = cnstr::Cnstr<Given>;

/// A constraint of any of the six kinds, as Lean has it.
#[derive(Clone)]
pub(crate) enum Lean {
    Ineq(LIneq),
    Eq(LEq),
    Diseq(LDiseq),
    RingIneq(LRingIneq),
    RingEq(LRingEq),
    RingDiseq(LRingDiseq),
}

impl Lean {
    fn obj(&self) -> &Obj {
        match self {
            Lean::Ineq(c) => c.obj(),
            Lean::Eq(c) => c.obj(),
            Lean::Diseq(c) => c.obj(),
            Lean::RingIneq(c) => c.obj(),
            Lean::RingEq(c) => c.obj(),
            Lean::RingDiseq(c) => c.obj(),
        }
    }

    /// The constraints that its proof names.
    fn named(&self) -> [Option<Lean>; 2] {
        use {DiseqCnstrProofView as D, EqCnstrProofView as E, IneqCnstrProofView as I};
        let ineq = |c: &LIneq| Some(Lean::Ineq(c.clone()));
        let eq = |c: &LEq| Some(Lean::Eq(c.clone()));
        let diseq = |c: &LDiseq| Some(Lean::Diseq(c.clone()));
        match self {
            Lean::Ineq(c) => match c.h().view() {
                I::Ring { c, .. } => [Some(Lean::RingIneq(c.clone())), None],
                I::RingEq { c, .. } => [Some(Lean::RingEq(c.clone())), None],
                I::Combine { c1, c2 } => [ineq(c1), ineq(c2)],
                I::Norm { c1, .. } => [ineq(c1), None],
                I::OfDiseqSplit { c1, h, .. } => {
                    let of = match h.view() {
                        UnsatProofView::Diseq { c } => diseq(c),
                        UnsatProofView::Lt { c } => ineq(c),
                    };
                    [diseq(c1), of]
                }
                I::Subst { c1, c2, .. } => [eq(c1), ineq(c2)],
                _ => [None, None],
            },
            Lean::Eq(c) => match c.h().view() {
                E::Neg { c } | E::Coeff { c, .. } => [eq(c), None],
                E::Subst { c1, c2, .. } => [eq(c1), eq(c2)],
                _ => [None, None],
            },
            Lean::Diseq(c) => match c.h().view() {
                D::Ring { c, .. } => [Some(Lean::RingDiseq(c.clone())), None],
                D::Neg { c } => [diseq(c), None],
                D::Subst { c1, c2, .. } | D::Subst1 { c1, c2, .. } => [eq(c1), diseq(c2)],
                _ => [None, None],
            },
            Lean::RingIneq(c) => match c.h().view() {
                RingIneqCnstrProofView::CancelDen { c, .. } => {
                    [Some(Lean::RingIneq(c.clone())), None]
                }
                _ => [None, None],
            },
            Lean::RingEq(c) => match c.h().view() {
                RingEqCnstrProofView::Symm { c } | RingEqCnstrProofView::CancelDen { c, .. } => {
                    [Some(Lean::RingEq(c.clone())), None]
                }
                _ => [None, None],
            },
            Lean::RingDiseq(c) => match c.h().view() {
                RingDiseqCnstrProofView::CancelDen { c, .. } => {
                    [Some(Lean::RingDiseq(c.clone())), None]
                }
                _ => [None, None],
            },
        }
    }
}

/// Which object each constraint is that Lean's code has met.
pub(crate) type Known = known::Known<Linear>;

impl Forms for Linear {
    type Cnstr = Cnstr;
    type Lean = Lean;

    fn obj(of: &Lean) -> &Obj {
        of.obj()
    }
    fn named(of: &Lean) -> Vec<Lean> {
        of.named().into_iter().flatten().collect()
    }
    fn made_of(known: &Known, of: &Lean) -> Cnstr {
        known.made_of(of)
    }
    fn object_of(known: &Known, of: &Cnstr) -> Obj {
        known.object_of(of)
    }
}

kinds! {
    Ineq: LIneq, Ineq, ineq_at ineq_obj, ineq_of lean_ineq;
    Eq: LEq, Eqn, eq_at eq_obj, eq_of lean_eq;
    Diseq: LDiseq, Diseq, diseq_at diseq_obj, diseq_of lean_diseq;
    RingIneq: LRingIneq, RingIneq, ring_ineq_at ring_ineq_obj, ring_ineq_of lean_ring_ineq;
    RingEq: LRingEq, RingEqn, ring_eq_at ring_eq_obj, ring_eq_of lean_ring_eq;
    RingDiseq: LRingDiseq, RingDiseq, ring_diseq_at ring_diseq_obj, ring_diseq_of lean_ring_diseq;
}

fn nat(n: &Natural) -> Nat {
    Nat::from(n)
}

fn int(k: &Integer) -> Int {
    Int::from(k)
}

fn natural(n: &Nat) -> Natural {
    Natural::from(n)
}

fn integer(k: &Int) -> Integer {
    Integer::from(k)
}

impl Known {
    /// The constraint that `h` is.
    pub(crate) fn unsat_of(&mut self, h: &UnsatProof) -> Unsat {
        match h.view() {
            UnsatProofView::Diseq { c } => Unsat::Diseq(self.diseq_of(c)),
            UnsatProofView::Lt { c } => Unsat::Lt(self.ineq_of(c)),
        }
    }

    /// The object of `h`.
    pub(crate) fn lean_unsat(&mut self, h: &Unsat) -> UnsatProof {
        match h {
            Unsat::Diseq(c) => UnsatProof::diseq(self.lean_diseq(c)),
            Unsat::Lt(c) => UnsatProof::lt(self.lean_ineq(c)),
        }
    }

    /// The constraint of `o`, whose named ones were made.
    fn made_of(&self, o: &Lean) -> Cnstr {
        match o {
            Lean::Ineq(o) => {
                let (p, strict, why) = (block(o.p()), o.strict(), self.ineq_why(o.h()));
                Cnstr::Ineq(shared(IneqCnstr { p, strict, why }))
            }
            Lean::Eq(o) => {
                let (p, why) = (block(o.p()), self.eq_why(o.h()));
                Cnstr::Eq(shared(EqCnstr { p, why }))
            }
            Lean::Diseq(o) => {
                let (p, why) = (block(o.p()), self.diseq_why(o.h()));
                Cnstr::Diseq(shared(DiseqCnstr { p, why }))
            }
            Lean::RingIneq(o) => {
                use RingIneqCnstrProofView as V;
                let given = |e: &Expr, lhs: &RingExpr, rhs: &RingExpr, not| {
                    let (e, lhs, rhs) = (e.clone(), lhs.clone(), rhs.clone());
                    RingWhy::Given(Given::RingOne { e, lhs, rhs, not })
                };
                let why = match o.h().view() {
                    V::Core { e, lhs, rhs } => given(e, lhs, rhs, false),
                    V::NotCore { e, lhs, rhs } => given(e, lhs, rhs, true),
                    V::CancelDen { c, val, x, n } => RingWhy::CancelDen(
                        self.ring_ineq_at(c),
                        integer(val),
                        natural(x),
                        natural(n),
                    ),
                };
                let (p, strict) = (RingPoly(o.p().clone()), o.strict());
                Cnstr::RingIneq(shared(RingIneqCnstr { p, strict, why }))
            }
            Lean::RingEq(o) => {
                use RingEqCnstrProofView as V;
                let why = match o.h().view() {
                    V::Core { a, b, ra, rb } => RingWhy::Given(Given::ring_two(a, b, ra, rb)),
                    V::Symm { c } => RingWhy::Symm(self.ring_eq_at(c)),
                    V::CancelDen { c, val, x, n } => {
                        RingWhy::CancelDen(self.ring_eq_at(c), integer(val), natural(x), natural(n))
                    }
                };
                let p = RingPoly(o.p().clone());
                Cnstr::RingEq(shared(RingEqCnstr { p, why }))
            }
            Lean::RingDiseq(o) => {
                use RingDiseqCnstrProofView as V;
                let why = match o.h().view() {
                    V::Core { a, b, ra, rb } => RingWhy::Given(Given::ring_two(a, b, ra, rb)),
                    V::CancelDen { c, val, x, n } => RingWhy::CancelDen(
                        self.ring_diseq_at(c),
                        integer(val),
                        natural(x),
                        natural(n),
                    ),
                };
                let p = RingPoly(o.p().clone());
                Cnstr::RingDiseq(shared(RingDiseqCnstr { p, why }))
            }
        }
    }

    fn ineq_why(&self, h: &IneqCnstrProof) -> IneqWhy<Given> {
        use IneqCnstrProofView as V;
        let lhs_ = |lhs: &LinExpr| Given::Lhs(lhs.clone());
        match h.view() {
            V::Core { e, lhs, rhs } => {
                let (e, lhs, rhs) = (e.clone(), lhs.clone(), rhs.clone());
                IneqWhy::Given(Given::Core { e, lhs, rhs })
            }
            V::NotCore { e, lhs, rhs } => {
                let (e, lhs, rhs) = (e.clone(), lhs.clone(), rhs.clone());
                IneqWhy::Given(Given::NotCore { e, lhs, rhs })
            }
            V::CoreOfNat {
                e,
                nat_struct_id,
                lhs,
                rhs,
            } => {
                let (e, id, lhs, rhs) =
                    (e.clone(), nat_struct_id.clone(), lhs.clone(), rhs.clone());
                IneqWhy::Given(Given::CoreOfNat { e, id, lhs, rhs })
            }
            V::NotCoreOfNat {
                e,
                nat_struct_id,
                lhs,
                rhs,
            } => {
                let (e, id, lhs, rhs) =
                    (e.clone(), nat_struct_id.clone(), lhs.clone(), rhs.clone());
                IneqWhy::Given(Given::NotCoreOfNat { e, id, lhs, rhs })
            }
            V::Dec { h } => IneqWhy::Given(Given::Dec(h.clone())),
            V::OfEq { a, b, la, lb } => IneqWhy::Given(Given::two(a, b, la, lb)),
            V::OfEqOfNat {
                a,
                b,
                nat_struct_id,
                la,
                lb,
            } => IneqWhy::Given(Given::two_of_nat(a, b, nat_struct_id, la, lb)),
            V::Ring { c, lhs } => IneqWhy::Ring(self.ring_ineq_at(c), lhs_(lhs)),
            V::RingEq { c, lhs } => IneqWhy::RingEq(self.ring_eq_at(c), lhs_(lhs)),
            V::Combine { c1, c2 } => IneqWhy::Combine(self.ineq_at(c1), self.ineq_at(c2)),
            V::Norm { c1, k } => IneqWhy::Norm(self.ineq_at(c1), natural(k)),
            V::OfDiseqSplit {
                c1,
                dec_var,
                h,
                dec_vars,
            } => {
                let of = match h.view() {
                    UnsatProofView::Diseq { c } => Unsat::Diseq(self.diseq_at(c)),
                    UnsatProofView::Lt { c } => Unsat::Lt(self.ineq_at(c)),
                };
                let (dec_var, dec_vars) = (dec_var.clone(), dec_vars.clone());
                IneqWhy::OfDiseqSplit(self.diseq_at(c1), of, Given::Split { dec_var, dec_vars })
            }
            V::OneGtZero => IneqWhy::OneGtZero,
            V::Subst { x, c1, c2 } => IneqWhy::Subst(natural(x), self.eq_at(c1), self.ineq_at(c2)),
        }
    }

    fn eq_why(&self, h: &EqCnstrProof) -> EqWhy<Given> {
        use EqCnstrProofView as V;
        match h.view() {
            V::Core { a, b, lhs, rhs } => EqWhy::Given(Given::two(a, b, lhs, rhs)),
            V::CoreCommRing {
                a,
                b,
                ra,
                rb,
                p,
                lhs_prime,
            } => EqWhy::Given(Given::CommRing {
                a: a.clone(),
                b: b.clone(),
                ra: ra.clone(),
                rb: rb.clone(),
                p: p.clone(),
                lhs: lhs_prime.clone(),
            }),
            V::CoreOfNat {
                a,
                b,
                nat_struct_id,
                lhs,
                rhs,
            } => EqWhy::Given(Given::two_of_nat(a, b, nat_struct_id, lhs, rhs)),
            V::Neg { c } => EqWhy::Neg(self.eq_at(c)),
            V::Coeff { k, c } => EqWhy::Coeff(natural(k), self.eq_at(c)),
            V::Subst { x, c1, c2 } => EqWhy::Subst(natural(x), self.eq_at(c1), self.eq_at(c2)),
        }
    }

    fn diseq_why(&self, h: &DiseqCnstrProof) -> DiseqWhy<Given> {
        use DiseqCnstrProofView as V;
        match h.view() {
            V::Core { a, b, lhs, rhs } => DiseqWhy::Given(Given::two(a, b, lhs, rhs)),
            V::CoreOfNat {
                a,
                b,
                nat_struct_id,
                lhs,
                rhs,
            } => DiseqWhy::Given(Given::two_of_nat(a, b, nat_struct_id, lhs, rhs)),
            V::Ring { c, lhs } => DiseqWhy::Ring(self.ring_diseq_at(c), Given::Lhs(lhs.clone())),
            V::Neg { c } => DiseqWhy::Neg(self.diseq_at(c)),
            V::Subst { k1, k2, c1, c2 } => {
                DiseqWhy::Subst(integer(k1), integer(k2), self.eq_at(c1), self.diseq_at(c2))
            }
            V::Subst1 { k, c1, c2 } => {
                DiseqWhy::Subst1(integer(k), self.eq_at(c1), self.diseq_at(c2))
            }
            V::OneNeZero => DiseqWhy::OneNeZero,
        }
    }

    /// The object of `c`, those of whose named ones were made.
    fn object_of(&self, c: &Cnstr) -> Obj {
        const GONE: &str = "one that's in use, with a proof of its kind";
        match c {
            Cnstr::Ineq(c) => {
                LIneq::mk(lean_poly(&c.p), c.strict, self.ineq_proof(&c.why)).into_obj()
            }
            Cnstr::Eq(c) => LEq::mk(lean_poly(&c.p), self.eq_proof(&c.why)).into_obj(),
            Cnstr::Diseq(c) => LDiseq::mk(lean_poly(&c.p), self.diseq_proof(&c.why)).into_obj(),
            Cnstr::RingIneq(c) => {
                type P = RingIneqCnstrProof;
                let h = match &c.why {
                    RingWhy::Given(Given::RingOne { e, lhs, rhs, not }) => match not {
                        false => P::core(e.clone(), lhs.clone(), rhs.clone()),
                        true => P::not_core(e.clone(), lhs.clone(), rhs.clone()),
                    },
                    RingWhy::CancelDen(c, val, x, n) => {
                        P::cancel_den(self.ring_ineq_obj(c), int(val), nat(x), nat(n))
                    }
                    _ => unreachable!("{GONE}"),
                };
                LRingIneq::mk(c.p.0.clone(), c.strict, h).into_obj()
            }
            Cnstr::RingEq(c) => {
                type P = RingEqCnstrProof;
                let h = match &c.why {
                    RingWhy::Given(Given::RingTwo { a, b, ra, rb }) => {
                        P::core(a.clone(), b.clone(), ra.clone(), rb.clone())
                    }
                    RingWhy::Symm(c) => P::symm(self.ring_eq_obj(c)),
                    RingWhy::CancelDen(c, val, x, n) => {
                        P::cancel_den(self.ring_eq_obj(c), int(val), nat(x), nat(n))
                    }
                    _ => unreachable!("{GONE}"),
                };
                LRingEq::mk(c.p.0.clone(), h).into_obj()
            }
            Cnstr::RingDiseq(c) => {
                type P = RingDiseqCnstrProof;
                let h = match &c.why {
                    RingWhy::Given(Given::RingTwo { a, b, ra, rb }) => {
                        P::core(a.clone(), b.clone(), ra.clone(), rb.clone())
                    }
                    RingWhy::CancelDen(c, val, x, n) => {
                        P::cancel_den(self.ring_diseq_obj(c), int(val), nat(x), nat(n))
                    }
                    _ => unreachable!("{GONE}"),
                };
                LRingDiseq::mk(c.p.0.clone(), h).into_obj()
            }
        }
    }

    fn ineq_proof(&self, why: &IneqWhy<Given>) -> IneqCnstrProof {
        type P = IneqCnstrProof;
        match why {
            IneqWhy::Given(g) => match g {
                Given::Core { e, lhs, rhs } => P::core(e.clone(), lhs.clone(), rhs.clone()),
                Given::NotCore { e, lhs, rhs } => P::not_core(e.clone(), lhs.clone(), rhs.clone()),
                Given::CoreOfNat { e, id, lhs, rhs } => {
                    P::core_of_nat(e.clone(), id.clone(), lhs.clone(), rhs.clone())
                }
                Given::NotCoreOfNat { e, id, lhs, rhs } => {
                    P::not_core_of_nat(e.clone(), id.clone(), lhs.clone(), rhs.clone())
                }
                Given::Dec(h) => P::dec(h.clone()),
                Given::Two { a, b, lhs, rhs } => {
                    P::of_eq(a.clone(), b.clone(), lhs.clone(), rhs.clone())
                }
                Given::TwoOfNat { a, b, id, lhs, rhs } => {
                    P::of_eq_of_nat(a.clone(), b.clone(), id.clone(), lhs.clone(), rhs.clone())
                }
                _ => unreachable!("an inequality's proof"),
            },
            IneqWhy::Ring(c, Given::Lhs(lhs)) => P::ring(self.ring_ineq_obj(c), lhs.clone()),
            IneqWhy::RingEq(c, Given::Lhs(lhs)) => P::ring_eq(self.ring_eq_obj(c), lhs.clone()),
            IneqWhy::Combine(c1, c2) => P::combine(self.ineq_obj(c1), self.ineq_obj(c2)),
            IneqWhy::Norm(c, k) => P::norm(self.ineq_obj(c), nat(k)),
            IneqWhy::OfDiseqSplit(c, h, Given::Split { dec_var, dec_vars }) => {
                let h = match h {
                    Unsat::Diseq(c) => UnsatProof::diseq(self.diseq_obj(c)),
                    Unsat::Lt(c) => UnsatProof::lt(self.ineq_obj(c)),
                };
                P::of_diseq_split(self.diseq_obj(c), dec_var.clone(), h, dec_vars.clone())
            }
            IneqWhy::OneGtZero => P::one_gt_zero(),
            IneqWhy::Subst(x, c1, c2) => P::subst(nat(x), self.eq_obj(c1), self.ineq_obj(c2)),
            _ => unreachable!("one that's in use, with what its proof needs"),
        }
    }

    fn eq_proof(&self, why: &EqWhy<Given>) -> EqCnstrProof {
        type P = EqCnstrProof;
        match why {
            EqWhy::Given(g) => match g {
                Given::Two { a, b, lhs, rhs } => {
                    P::core(a.clone(), b.clone(), lhs.clone(), rhs.clone())
                }
                Given::CommRing {
                    a,
                    b,
                    ra,
                    rb,
                    p,
                    lhs,
                } => {
                    let (a, b, ra, rb) = (a.clone(), b.clone(), ra.clone(), rb.clone());
                    P::core_comm_ring(a, b, ra, rb, p.clone(), lhs.clone())
                }
                Given::TwoOfNat { a, b, id, lhs, rhs } => {
                    P::core_of_nat(a.clone(), b.clone(), id.clone(), lhs.clone(), rhs.clone())
                }
                _ => unreachable!("an equation's proof"),
            },
            EqWhy::Neg(c) => P::neg(self.eq_obj(c)),
            EqWhy::Coeff(k, c) => P::coeff(nat(k), self.eq_obj(c)),
            EqWhy::Subst(x, c1, c2) => P::subst(nat(x), self.eq_obj(c1), self.eq_obj(c2)),
            EqWhy::Gone => unreachable!("one that's in use"),
        }
    }

    fn diseq_proof(&self, why: &DiseqWhy<Given>) -> DiseqCnstrProof {
        type P = DiseqCnstrProof;
        match why {
            DiseqWhy::Given(g) => match g {
                Given::Two { a, b, lhs, rhs } => {
                    P::core(a.clone(), b.clone(), lhs.clone(), rhs.clone())
                }
                Given::TwoOfNat { a, b, id, lhs, rhs } => {
                    P::core_of_nat(a.clone(), b.clone(), id.clone(), lhs.clone(), rhs.clone())
                }
                _ => unreachable!("a disequality's proof"),
            },
            DiseqWhy::Ring(c, Given::Lhs(lhs)) => P::ring(self.ring_diseq_obj(c), lhs.clone()),
            DiseqWhy::Neg(c) => P::neg(self.diseq_obj(c)),
            DiseqWhy::Subst(k1, k2, c1, c2) => {
                P::subst(int(k1), int(k2), self.eq_obj(c1), self.diseq_obj(c2))
            }
            DiseqWhy::Subst1(k, c1, c2) => P::subst1(int(k), self.eq_obj(c1), self.diseq_obj(c2)),
            DiseqWhy::OneNeZero => P::one_ne_zero(),
            _ => unreachable!("one that's in use, with what its proof needs"),
        }
    }
}
