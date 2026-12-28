//! The constraints of `cutsat` as Lean has them, and how one becomes the other (spec 027 FR81; [`crate::grind::known`]).

use super::store::Cutsat;
use crate::grind::handles::called;
use crate::grind::known::{self, Forms, kinds};
use crate::meta::arena::OffTheCount;
use lean_obj::{Int, LArray, Nat, Obj, Value};
use lean_types::init::data::int::linear::Expr as LinExpr;
use lean_types::init::grind::ring::comm_solver::Expr as RingExpr;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::meta::tactic::grind::arith::cutsat::types::{
    CooperSplit as LSplit, CooperSplitApi, CooperSplitPred as LPred, CooperSplitProof,
    CooperSplitProofApi, CooperSplitProofView, DiseqCnstr as LDiseq, DiseqCnstrProof,
    DiseqCnstrProofApi, DiseqCnstrProofView, DvdCnstr as LDvd, DvdCnstrProof, DvdCnstrProofView,
    EqCnstr as LEq, EqCnstrProof, EqCnstrProofView, LeCnstr as LLe, LeCnstrProof, LeCnstrProofView,
    OrHullAlt, UnsatProof, UnsatProofView,
};
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_base::linear::Poly;
use slean_base::number::{Integer, Natural};
use slean_base::ring::Poly as RingPoly;
use slean_base::sync::Arc;
use slean_init::arith::init::data::int::linear::{block, lean_poly};
use slean_init::tactics::init::grind::ring::comm_solver::{lean_poly as lean_ring_poly, terms_of};
use slean_meta_arena::grind::cutsat::beats;
use slean_meta_arena::grind::cutsat::cnstr::{
    self, CooperPred, CooperSplit, DiseqCnstr, DiseqRef, DiseqWhy, DvdCnstr, DvdRef, DvdWhy,
    EqCnstr, EqRef, EqWhy, Kind as Constraint, LeCnstr, LeRef, LeWhy, PredRef, SplitRef, SplitWhy,
    Why,
};
pub(super) use slean_meta_arena::grind::cutsat::cnstr::{diseq, dvd, eqn, le};
use slean_meta_arena::grind::shared::shared;

/// What a proof says of terms, of what the solver reads them as, and of decisions.
#[derive(Clone)]
pub(crate) enum Given {
    /// `a = 0` and `a ≠ 0`: `core0 a zero`
    Zero { a: Expr, zero: Expr },
    /// `a = b` and `a ≠ b`: `core a b p₁ p₂`
    Two { a: Expr, b: Expr, p: [Poly; 2] },
    /// The same of terms of another type: `coreToInt a b toIntThm lhs rhs`
    ToInt {
        a: Expr,
        b: Expr,
        thm: Expr,
        sides: [LinExpr; 2],
    },
    /// `lhs = rhs` and `lhs ≤ rhs` with their proof: `hyp h lhs rhs`
    Hyp { h: Expr, sides: [LinExpr; 2] },
    /// `defn e p`
    Defn { e: Expr, p: Poly },
    /// `defnExpr h x e'`
    DefnExpr { h: Expr, x: Natural, is: LinExpr },
    /// `defnCommRing e p re rp p'`
    DefnCommRing {
        e: Expr,
        p: [Poly; 2],
        ring: (RingExpr, RingPoly),
    },
    /// `defnExprCommRing h x e' p re rp p'`
    DefnExprCommRing {
        h: Expr,
        x: Natural,
        is: LinExpr,
        p: [Poly; 2],
        ring: (RingExpr, RingPoly),
    },
    /// The `e` and `t` of `ofDvdDiv c e x t`.
    DvdDiv { e: LinExpr, t: Expr },
    /// The `e` and `p` of `commRingNorm c e p`.
    Ring(RingExpr, RingPoly),
    /// The terms of `mul a? cs`.
    Mul { a: Option<Expr>, known: Vec<Expr> },
    /// `core e` of a bound and of a divisibility.
    Core(Expr),
    /// A bound's `coreNeg e p`
    CoreNeg { e: Expr, p: Poly },
    /// A bound's `coreToInt e pos toIntThm lhs rhs`
    LeToInt {
        e: Expr,
        pos: bool,
        thm: Expr,
        sides: [LinExpr; 2],
    },
    /// A bound's `coreExpr e pos lhs rhs`
    LeExpr {
        e: Expr,
        pos: bool,
        sides: [LinExpr; 2],
    },
    /// A bound's `orHull e alts`
    OrHull { e: Expr, alts: LArray<OrHullAlt> },
    /// A divisibility's `coreOfNat e thm d a`
    DvdOfNat {
        e: Expr,
        thm: Expr,
        d: Natural,
        a: LinExpr,
    },
    /// `ofNatNonneg a`
    OfNatNonneg(Expr),
    /// `bound h`
    Bound(Expr),
    /// A decision: a bound's `dec h`, and a split's.
    Decided(FVarId),
    /// `decVar` and `decVars` of `ofDiseqSplit`.
    DiseqSplit {
        dec_var: FVarId,
        dec_vars: LArray<FVarId>,
    },
    /// The decisions of a split's `last hs decVars`.
    Last {
        refuted: Vec<FVarId>,
        dec_vars: LArray<FVarId>,
    },
}

impl Given {
    /// Lean's objects that it holds.
    pub(crate) fn objs(&self, f: &mut dyn FnMut(&Obj)) {
        match self {
            Given::Zero { a, zero } => [a.as_obj(), zero.as_obj()].into_iter().for_each(f),
            Given::Two { a, b, .. } => [a.as_obj(), b.as_obj()].into_iter().for_each(f),
            Given::ToInt {
                a,
                b,
                thm,
                sides: [l, r],
            } => [a.as_obj(), b.as_obj(), thm.as_obj(), l.obj(), r.obj()]
                .into_iter()
                .for_each(f),
            Given::Hyp {
                h: e,
                sides: [l, r],
            }
            | Given::LeExpr {
                e, sides: [l, r], ..
            } => [e.as_obj(), l.obj(), r.obj()].into_iter().for_each(f),
            Given::DefnExpr { h: e, is, .. } | Given::DvdDiv { e: is, t: e } => {
                [e.as_obj(), is.obj()].into_iter().for_each(f)
            }
            Given::DefnCommRing {
                e, ring: (re, _), ..
            } => [e.as_obj(), re.obj()].into_iter().for_each(f),
            Given::DefnExprCommRing {
                h,
                is,
                ring: (re, _),
                ..
            } => [h.as_obj(), is.obj(), re.obj()].into_iter().for_each(f),
            Given::OrHull { e, alts } => [e.as_obj(), alts.as_obj()].into_iter().for_each(f),
            Given::Ring(re, _) => f(re.obj()),
            Given::Mul { a, known } => a.iter().chain(known).map(Value::as_obj).for_each(f),
            Given::Core(e)
            | Given::CoreNeg { e, .. }
            | Given::Defn { e, .. }
            | Given::OfNatNonneg(e)
            | Given::Bound(e) => f(e.as_obj()),
            Given::LeToInt {
                e,
                thm,
                sides: [l, r],
                ..
            } => [e.as_obj(), thm.as_obj(), l.obj(), r.obj()]
                .into_iter()
                .for_each(f),
            Given::DvdOfNat { e, thm, a, .. } => {
                [e.as_obj(), thm.as_obj(), a.obj()].into_iter().for_each(f)
            }
            Given::Decided(h) => f(h.as_obj()),
            Given::DiseqSplit { dec_var, dec_vars } => [dec_var.as_obj(), dec_vars.as_obj()]
                .into_iter()
                .for_each(f),
            Given::Last { refuted, dec_vars } => {
                refuted.iter().map(Value::as_obj).for_each(&mut *f);
                f(dec_vars.as_obj());
            }
        }
    }
}

pub(crate) type Eqn = EqRef<Given>;
pub(crate) type Dvd = DvdRef<Given>;
pub(crate) type Le = LeRef<Given>;
pub(crate) type Diseq = DiseqRef<Given>;
pub(crate) type Pred = PredRef<Given>;
pub(crate) type Split = SplitRef<Given>;
pub(crate) type Unsat = cnstr::Unsat<Given>;
pub(crate) type Cnstr = cnstr::Cnstr<Given>;

/// A constraint of any kind, as Lean has it.
#[derive(Clone)]
pub(crate) enum Lean {
    Eq(LEq),
    Dvd(LDvd),
    Le(LLe),
    Diseq(LDiseq),
    Pred(LPred),
    Split(LSplit),
}

impl Lean {
    fn obj(&self) -> &Obj {
        match self {
            Lean::Eq(c) => c.obj(),
            Lean::Dvd(c) => c.obj(),
            Lean::Le(c) => c.obj(),
            Lean::Diseq(c) => c.obj(),
            Lean::Pred(c) => c.obj(),
            Lean::Split(c) => c.obj(),
        }
    }

    /// What its proof names.
    fn named(&self) -> Vec<Lean> {
        use {
            DiseqCnstrProofView as N, DvdCnstrProofView as D, EqCnstrProofView as E,
            LeCnstrProofView as L,
        };
        let eq = |c: &LEq| Lean::Eq(c.clone());
        let dvd = |c: &LDvd| Lean::Dvd(c.clone());
        let le = |c: &LLe| Lean::Le(c.clone());
        let diseq = |c: &LDiseq| Lean::Diseq(c.clone());
        let split = |c: &LSplit| Lean::Split(c.clone());
        match self {
            Lean::Eq(c) => match c.h().view() {
                E::Core0 { .. }
                | E::Core { .. }
                | E::CoreToInt { .. }
                | E::Hyp { .. }
                | E::Defn { .. }
                | E::DefnExpr { .. }
                | E::DefnCommRing { .. }
                | E::DefnExprCommRing { .. } => vec![],
                E::Norm { c }
                | E::DivCoeffs { c }
                | E::Reorder { c }
                | E::CommRingNorm { c, .. }
                | E::Div { c, .. }
                | E::Mod { c, .. } => vec![eq(c)],
                E::Subst { c1, c2, .. } => vec![eq(c1), eq(c2)],
                E::OfLeGe { c1, c2 } => vec![le(c1), le(c2)],
                E::OfZeroDvd { c } | E::OfDvdDiv { c, .. } => vec![dvd(c)],
                E::Mul { cs, .. } => cs.iter().map(|t| eq(t.snd().snd())).collect(),
                E::Pow { ca_q, cb_q, .. } => {
                    ca_q.get().into_iter().chain(cb_q.get()).map(eq).collect()
                }
            },
            Lean::Dvd(c) => match c.h().view() {
                D::Core { .. } | D::CoreOfNat { .. } => vec![],
                D::Norm { c }
                | D::DivCoeffs { c }
                | D::Elim { c }
                | D::BmodCoeffs { c, .. }
                | D::Reorder { c }
                | D::CommRingNorm { c, .. } => vec![dvd(c)],
                D::SolveCombine { c1, c2 } | D::SolveElim { c1, c2 } => vec![dvd(c1), dvd(c2)],
                D::OfEqZero { c } => vec![eq(c)],
                D::Subst { c1, c2, .. } => vec![eq(c1), dvd(c2)],
                D::Cooper1 { c } | D::Cooper2 { c } => vec![split(c)],
            },
            Lean::Le(c) => match c.h().view() {
                L::Core { .. }
                | L::CoreNeg { .. }
                | L::CoreToInt { .. }
                | L::CoreExpr { .. }
                | L::Hyp { .. }
                | L::OrHull { .. }
                | L::OfNatNonneg { .. }
                | L::Bound { .. }
                | L::Dec { .. } => vec![],
                L::Norm { c }
                | L::DivCoeffs { c }
                | L::Reorder { c }
                | L::CommRingNorm { c, .. } => vec![le(c)],
                L::Combine { c1, c2 } | L::CombineDivCoeffs { c1, c2, .. } => vec![le(c1), le(c2)],
                L::Subst { c1, c2, .. } => vec![eq(c1), le(c2)],
                L::OfLeDiseq { c1, c2 } => vec![le(c1), diseq(c2)],
                L::OfDiseqSplit { c1, h, .. } => {
                    let mut named = vec![diseq(c1)];
                    named.extend(named_by(h));
                    named
                }
                L::Cooper { c } => vec![split(c)],
                L::DvdTightMod { c1, c2, .. } => vec![dvd(c1), le(c2)],
            },
            Lean::Diseq(c) => match c.h().view() {
                N::Core0 { .. } | N::Core { .. } | N::CoreToInt { .. } => vec![],
                N::Norm { c }
                | N::DivCoeffs { c }
                | N::Neg { c }
                | N::Reorder { c }
                | N::CommRingNorm { c, .. } => vec![diseq(c)],
                N::Subst { c1, c2, .. } => vec![eq(c1), diseq(c2)],
            },
            Lean::Pred(c) => {
                let mut named = vec![le(c.c1()), le(c.c2())];
                named.extend(c.c3_q().get().map(dvd));
                named
            }
            Lean::Split(c) => {
                let mut named = vec![Lean::Pred(c.pred().clone())];
                if let CooperSplitProofView::Last { hs, .. } = c.h().view() {
                    named.extend(hs.iter().flat_map(|p| named_by(p.snd())));
                }
                named
            }
        }
    }
}

/// What `h` names.
fn named_by(h: &UnsatProof) -> Vec<Lean> {
    match h.view() {
        UnsatProofView::Dvd { c } => vec![Lean::Dvd(c.clone())],
        UnsatProofView::Le { c } => vec![Lean::Le(c.clone())],
        UnsatProofView::Eq { c } => vec![Lean::Eq(c.clone())],
        UnsatProofView::Diseq { c } => vec![Lean::Diseq(c.clone())],
        UnsatProofView::Cooper { c1, c2, c3 } => {
            vec![
                Lean::Le(c1.clone()),
                Lean::Le(c2.clone()),
                Lean::Dvd(c3.clone()),
            ]
        }
    }
}

const GONE: &str = "one that's in use, with what its proof needs";

/// Which object each constraint is that Lean's code has met.
pub(crate) type Known = known::Known<Cutsat>;

impl Forms for Cutsat {
    type Cnstr = Cnstr;
    type Lean = Lean;

    fn obj(of: &Lean) -> &Obj {
        of.obj()
    }
    fn named(of: &Lean) -> Vec<Lean> {
        of.named()
    }
    fn made_of(known: &Known, of: &Lean) -> Cnstr {
        known.made_of(of)
    }
    fn object_of(known: &Known, of: &Cnstr) -> Obj {
        known.object_of(of)
    }
}

kinds! {
    Eq: LEq, Eqn, eq_at eq_obj, eq_of lean_eq;
    Dvd: LDvd, Dvd, dvd_at dvd_obj, dvd_of lean_dvd;
    Le: LLe, Le, le_at le_obj, le_of lean_le;
    Diseq: LDiseq, Diseq, diseq_at diseq_obj, diseq_of lean_diseq;
    Pred: LPred, Pred, pred_at pred_obj;
    Split: LSplit, Split, split_at split_obj;
}

/// What `norm` makes of `c`, which counts as heartbeats where it's another one.
pub(super) fn normal<C: Constraint<Given>>(
    c: Arc<C>,
    norm: impl FnOnce(Arc<C>) -> Arc<C>,
) -> Arc<C> {
    let at = Arc::as_ptr(&c);
    let new = norm(c);
    if Arc::as_ptr(&new) != at {
        called(beats::made(new.p().terms().len()));
    }
    new
}

/// For each kind what `f` makes of the constraint that an object is, as an object, for the functions that a program calls without a goal: `f`
/// doesn't ask for that constraint's proof, and its own names the object. (What counts as heartbeats is what Lean's function makes: that has the
/// numbers from the object that it's given, and here each is made again.)
macro_rules! on_objects {
    ($($name:ident: $lean:ty, $cnstr:ty, $lean_of:ident, |$o:ident| $bare:expr;)*) => {
        impl Known { $(
            #[doc = concat!("What `f` makes of the constraint that `o` is.")]
            pub(crate) fn $name($o: &$lean, f: impl FnOnce($cnstr) -> $cnstr) -> $lean {
                let (mut known, bare) = (Known::default(), $bare);
                known.note((&bare).into(), $o.obj().clone());
                let c = normal(bare, f);
                let _off = OffTheCount::from_here();
                known.$lean_of(&c)
            }
        )* }
    };
}

on_objects! {
    on_eq: LEq, Eqn, lean_eq, |o| eqn(block(o.p()), EqWhy::Common(Why::Gone));
    on_dvd: LDvd, Dvd, lean_dvd, |o| dvd(o.d().into(), block(o.p()), DvdWhy::Common(Why::Gone));
    on_le: LLe, Le, lean_le, |o| le(block(o.p()), LeWhy::Common(Why::Gone));
    on_diseq: LDiseq, Diseq, lean_diseq, |o| diseq(block(o.p()), DiseqWhy::Common(Why::Gone));
}

fn nat(n: &Natural) -> Nat {
    Nat::from(n)
}

fn int(k: &Integer) -> Int {
    Int::from(k)
}

/// `depth?`
fn depth_of(depth: &LOption<Nat>) -> Option<Natural> {
    depth.get().map(Natural::from)
}

/// `depth?` as Lean has it.
fn lean_depth(depth: &Option<Natural>) -> LOption<Nat> {
    LOption::from_option(depth.as_ref().map(nat))
}

fn two<T: Clone>(a: &T, b: &T) -> [T; 2] {
    [a.clone(), b.clone()]
}

impl Known {
    /// What `h` is.
    pub(crate) fn unsat_of(&mut self, h: &UnsatProof) -> Unsat {
        for c in named_by(h) {
            self.cnstr(c);
        }
        self.unsat_at(h)
    }

    /// The object of `h`.
    pub(crate) fn lean_unsat(&mut self, h: &Unsat) -> UnsatProof {
        for c in h.named() {
            self.object(c);
        }
        self.unsat_obj(h)
    }

    fn unsat_at(&self, h: &UnsatProof) -> Unsat {
        match h.view() {
            UnsatProofView::Dvd { c } => Unsat::Dvd(self.dvd_at(c)),
            UnsatProofView::Le { c } => Unsat::Le(self.le_at(c)),
            UnsatProofView::Eq { c } => Unsat::Eq(self.eq_at(c)),
            UnsatProofView::Diseq { c } => Unsat::Diseq(self.diseq_at(c)),
            UnsatProofView::Cooper { c1, c2, c3 } => {
                Unsat::Cooper(self.le_at(c1), self.le_at(c2), self.dvd_at(c3))
            }
        }
    }

    fn unsat_obj(&self, h: &Unsat) -> UnsatProof {
        match h {
            Unsat::Dvd(c) => UnsatProof::dvd(self.dvd_obj(c)),
            Unsat::Le(c) => UnsatProof::le(self.le_obj(c)),
            Unsat::Eq(c) => UnsatProof::eq(self.eq_obj(c)),
            Unsat::Diseq(c) => UnsatProof::diseq(self.diseq_obj(c)),
            Unsat::Cooper(a, b, c) => {
                UnsatProof::cooper(self.le_obj(a), self.le_obj(b), self.dvd_obj(c))
            }
        }
    }

    /// The constraint of `o`, whose named ones were made.
    fn made_of(&self, o: &Lean) -> Cnstr {
        match o {
            Lean::Eq(o) => {
                let (p, why, depth) = (block(o.p()), self.eq_why(o.h()), depth_of(o.depth_q()));
                Cnstr::Eq(shared(EqCnstr { p, why, depth }))
            }
            Lean::Dvd(o) => {
                let (d, p) = (Integer::from(o.d()), block(o.p()));
                let (why, depth) = (self.dvd_why(o.h()), depth_of(o.depth_q()));
                Cnstr::Dvd(shared(DvdCnstr { d, p, why, depth }))
            }
            Lean::Le(o) => {
                let (p, why, depth) = (block(o.p()), self.le_why(o.h()), depth_of(o.depth_q()));
                Cnstr::Le(shared(LeCnstr { p, why, depth }))
            }
            Lean::Diseq(o) => {
                let (p, why) = (block(o.p()), self.diseq_why(o.h()));
                let depth = depth_of(o.depth_q());
                Cnstr::Diseq(shared(DiseqCnstr { p, why, depth }))
            }
            Lean::Pred(o) => Cnstr::Pred(shared(CooperPred {
                left: o.left(),
                lower: self.le_at(o.c1()),
                upper: self.le_at(o.c2()),
                dvd: o.c3_q().get().map(|c| self.dvd_at(c)),
            })),
            Lean::Split(o) => {
                let why = match o.h().view() {
                    CooperSplitProofView::Dec { h } => SplitWhy::Decided(Given::Decided(h.clone())),
                    CooperSplitProofView::Last { hs, dec_vars } => {
                        let refuted = hs.iter().map(|p| p.fst().clone()).collect();
                        let dec_vars = dec_vars.clone();
                        let hs = hs.iter().map(|p| self.unsat_at(p.snd())).collect();
                        SplitWhy::Last(hs, Given::Last { refuted, dec_vars })
                    }
                };
                let (pred, k) = (self.pred_at(o.pred()), Natural::from(o.k()));
                Cnstr::Split(shared(CooperSplit { pred, k, why }))
            }
        }
    }

    fn eq_why(&self, h: &EqCnstrProof) -> EqWhy<Given> {
        use EqCnstrProofView as V;
        let given = |g| EqWhy::Common(Why::Given(g));
        match h.view() {
            V::Core0 { a, zero } => given(Given::Zero {
                a: a.clone(),
                zero: zero.clone(),
            }),
            V::Core { a, b, p1, p2 } => {
                let p = [block(p1), block(p2)];
                given(Given::Two {
                    a: a.clone(),
                    b: b.clone(),
                    p,
                })
            }
            V::CoreToInt {
                a,
                b,
                to_int_thm,
                lhs,
                rhs,
            } => given(Given::ToInt {
                a: a.clone(),
                b: b.clone(),
                thm: to_int_thm.clone(),
                sides: two(lhs, rhs),
            }),
            V::Hyp { h, lhs, rhs } => given(Given::Hyp {
                h: h.clone(),
                sides: two(lhs, rhs),
            }),
            V::Defn { e, p } => given(Given::Defn {
                e: e.clone(),
                p: block(p),
            }),
            V::DefnExpr { h, x, e_prime } => {
                let (h, x, is) = (h.clone(), Natural::from(x), e_prime.clone());
                given(Given::DefnExpr { h, x, is })
            }
            V::DefnCommRing {
                e,
                p,
                re,
                rp,
                p_prime,
            } => given(Given::DefnCommRing {
                e: e.clone(),
                p: [block(p), block(p_prime)],
                ring: (re.clone(), terms_of(rp)),
            }),
            V::DefnExprCommRing {
                h,
                x,
                e_prime,
                p,
                re,
                rp,
                p_prime,
            } => given(Given::DefnExprCommRing {
                h: h.clone(),
                x: Natural::from(x),
                is: e_prime.clone(),
                p: [block(p), block(p_prime)],
                ring: (re.clone(), terms_of(rp)),
            }),
            V::Norm { c } => EqWhy::Common(Why::Norm(self.eq_at(c))),
            V::DivCoeffs { c } => EqWhy::Common(Why::DivCoeffs(self.eq_at(c))),
            V::Reorder { c } => EqWhy::Common(Why::Reorder(self.eq_at(c))),
            V::CommRingNorm { c, e, p } => {
                let ring = Given::Ring(e.clone(), terms_of(p));
                EqWhy::Common(Why::CommRingNorm(self.eq_at(c), ring))
            }
            V::Subst { x, c1, c2 } => EqWhy::Subst(x.into(), self.eq_at(c1), self.eq_at(c2)),
            V::OfLeGe { c1, c2 } => EqWhy::OfLeGe(self.le_at(c1), self.le_at(c2)),
            V::OfZeroDvd { c } => EqWhy::OfZeroDvd(self.dvd_at(c)),
            V::OfDvdDiv { c, e, x, t } => {
                let (e, t) = (e.clone(), t.clone());
                EqWhy::OfDvdDiv(self.dvd_at(c), x.into(), Given::DvdDiv { e, t })
            }
            V::Mul { a_q, cs } => {
                let known = cs.iter().map(|t| t.fst().clone()).collect();
                let a = a_q.get().cloned();
                let by = |t: &Prod<Expr, Prod<Int, LEq>>| {
                    (Integer::from(t.snd().fst()), self.eq_at(t.snd().snd()))
                };
                EqWhy::Mul(Given::Mul { a, known }, cs.iter().map(by).collect())
            }
            V::Div { k, y_q, c } => {
                EqWhy::Div(k.into(), y_q.get().map(Natural::from), self.eq_at(c))
            }
            V::Mod { k, y_q, c } => {
                EqWhy::Mod(k.into(), y_q.get().map(Natural::from), self.eq_at(c))
            }
            V::Pow { ka, ca_q, kb, cb_q } => {
                let by = |c: &LOption<LEq>| c.get().map(|c| self.eq_at(c));
                EqWhy::Pow((ka.into(), by(ca_q)), (kb.into(), by(cb_q)))
            }
        }
    }

    fn dvd_why(&self, h: &DvdCnstrProof) -> DvdWhy<Given> {
        use DvdCnstrProofView as V;
        match h.view() {
            V::Core { e } => DvdWhy::Common(Why::Given(Given::Core(e.clone()))),
            V::CoreOfNat { e, thm, d, a } => DvdWhy::Common(Why::Given(Given::DvdOfNat {
                e: e.clone(),
                thm: thm.clone(),
                d: d.into(),
                a: a.clone(),
            })),
            V::Norm { c } => DvdWhy::Common(Why::Norm(self.dvd_at(c))),
            V::DivCoeffs { c } => DvdWhy::Common(Why::DivCoeffs(self.dvd_at(c))),
            V::Reorder { c } => DvdWhy::Common(Why::Reorder(self.dvd_at(c))),
            V::CommRingNorm { c, e, p } => {
                let ring = Given::Ring(e.clone(), terms_of(p));
                DvdWhy::Common(Why::CommRingNorm(self.dvd_at(c), ring))
            }
            V::SolveCombine { c1, c2 } => DvdWhy::SolveCombine(self.dvd_at(c1), self.dvd_at(c2)),
            V::SolveElim { c1, c2 } => DvdWhy::SolveElim(self.dvd_at(c1), self.dvd_at(c2)),
            V::Elim { c } => DvdWhy::Elim(self.dvd_at(c)),
            V::BmodCoeffs { c, a } => DvdWhy::BmodCoeffs(self.dvd_at(c), a.into()),
            V::OfEqZero { c } => DvdWhy::OfEqZero(self.eq_at(c)),
            V::Subst { x, c1, c2 } => DvdWhy::Subst(x.into(), self.eq_at(c1), self.dvd_at(c2)),
            V::Cooper1 { c } => DvdWhy::Cooper1(self.split_at(c)),
            V::Cooper2 { c } => DvdWhy::Cooper2(self.split_at(c)),
        }
    }

    fn le_why(&self, h: &LeCnstrProof) -> LeWhy<Given> {
        use LeCnstrProofView as V;
        let given = |g| LeWhy::Common(Why::Given(g));
        match h.view() {
            V::Core { e } => given(Given::Core(e.clone())),
            V::CoreNeg { e, p } => given(Given::CoreNeg {
                e: e.clone(),
                p: block(p),
            }),
            V::CoreToInt {
                e,
                pos,
                to_int_thm,
                lhs,
                rhs,
            } => given(Given::LeToInt {
                e: e.clone(),
                pos,
                thm: to_int_thm.clone(),
                sides: two(lhs, rhs),
            }),
            V::CoreExpr { e, pos, lhs, rhs } => given(Given::LeExpr {
                e: e.clone(),
                pos,
                sides: two(lhs, rhs),
            }),
            V::Hyp { h, lhs, rhs } => given(Given::Hyp {
                h: h.clone(),
                sides: two(lhs, rhs),
            }),
            V::OrHull { e, alts } => given(Given::OrHull {
                e: e.clone(),
                alts: alts.clone(),
            }),
            V::OfNatNonneg { a } => given(Given::OfNatNonneg(a.clone())),
            V::Bound { h } => given(Given::Bound(h.clone())),
            V::Dec { h } => given(Given::Decided(h.clone())),
            V::Norm { c } => LeWhy::Common(Why::Norm(self.le_at(c))),
            V::DivCoeffs { c } => LeWhy::Common(Why::DivCoeffs(self.le_at(c))),
            V::Reorder { c } => LeWhy::Common(Why::Reorder(self.le_at(c))),
            V::CommRingNorm { c, e, p } => {
                let ring = Given::Ring(e.clone(), terms_of(p));
                LeWhy::Common(Why::CommRingNorm(self.le_at(c), ring))
            }
            V::Combine { c1, c2 } => LeWhy::Combine(self.le_at(c1), self.le_at(c2)),
            V::CombineDivCoeffs { c1, c2, k } => {
                LeWhy::CombineDivCoeffs(self.le_at(c1), self.le_at(c2), k.into())
            }
            V::Subst { x, c1, c2 } => LeWhy::Subst(x.into(), self.eq_at(c1), self.le_at(c2)),
            V::OfLeDiseq { c1, c2 } => LeWhy::OfLeDiseq(self.le_at(c1), self.diseq_at(c2)),
            V::OfDiseqSplit {
                c1,
                dec_var,
                h,
                dec_vars,
            } => {
                let (dec_var, dec_vars) = (dec_var.clone(), dec_vars.clone());
                let given = Given::DiseqSplit { dec_var, dec_vars };
                LeWhy::OfDiseqSplit(self.diseq_at(c1), self.unsat_at(h), given)
            }
            V::Cooper { c } => LeWhy::Cooper(self.split_at(c)),
            V::DvdTightMod { c1, c2, t, g } => LeWhy::DvdTightMod {
                by: self.dvd_at(c1),
                of: self.le_at(c2),
                t: t.into(),
                g: g.into(),
            },
        }
    }

    fn diseq_why(&self, h: &DiseqCnstrProof) -> DiseqWhy<Given> {
        use DiseqCnstrProofView as V;
        let given = |g| DiseqWhy::Common(Why::Given(g));
        match h.view() {
            V::Core0 { a, zero } => given(Given::Zero {
                a: a.clone(),
                zero: zero.clone(),
            }),
            V::Core { a, b, p1, p2 } => {
                let p = [block(p1), block(p2)];
                given(Given::Two {
                    a: a.clone(),
                    b: b.clone(),
                    p,
                })
            }
            V::CoreToInt {
                a,
                b,
                to_int_thm,
                lhs,
                rhs,
            } => given(Given::ToInt {
                a: a.clone(),
                b: b.clone(),
                thm: to_int_thm.clone(),
                sides: two(lhs, rhs),
            }),
            V::Norm { c } => DiseqWhy::Common(Why::Norm(self.diseq_at(c))),
            V::DivCoeffs { c } => DiseqWhy::Common(Why::DivCoeffs(self.diseq_at(c))),
            V::Reorder { c } => DiseqWhy::Common(Why::Reorder(self.diseq_at(c))),
            V::CommRingNorm { c, e, p } => {
                let ring = Given::Ring(e.clone(), terms_of(p));
                DiseqWhy::Common(Why::CommRingNorm(self.diseq_at(c), ring))
            }
            V::Neg { c } => DiseqWhy::Neg(self.diseq_at(c)),
            V::Subst { x, c1, c2 } => DiseqWhy::Subst(x.into(), self.eq_at(c1), self.diseq_at(c2)),
        }
    }

    /// The object of `c`, those of whose named ones were made.
    fn object_of(&self, c: &Cnstr) -> Obj {
        match c {
            Cnstr::Eq(c) => {
                let (p, h) = (lean_poly(&c.p), self.eq_proof(&c.why));
                LEq::mk(p, h, lean_depth(&c.depth)).into_obj()
            }
            Cnstr::Dvd(c) => {
                let (d, p, h) = (int(&c.d), lean_poly(&c.p), self.dvd_proof(&c.why));
                LDvd::mk(d, p, h, lean_depth(&c.depth)).into_obj()
            }
            Cnstr::Le(c) => {
                let (p, h) = (lean_poly(&c.p), self.le_proof(&c.why));
                LLe::mk(p, h, lean_depth(&c.depth)).into_obj()
            }
            Cnstr::Diseq(c) => {
                let (p, h) = (lean_poly(&c.p), self.diseq_proof(&c.why));
                LDiseq::mk(p, h, lean_depth(&c.depth)).into_obj()
            }
            Cnstr::Pred(c) => {
                let dvd = c.dvd.as_ref().map(|c| self.dvd_obj(c));
                let (lower, upper) = (self.le_obj(&c.lower), self.le_obj(&c.upper));
                LPred::mk(c.left, lower, upper, LOption::from_option(dvd)).into_obj()
            }
            Cnstr::Split(c) => {
                let h = match &c.why {
                    SplitWhy::Decided(Given::Decided(h)) => CooperSplitProof::dec(h.clone()),
                    SplitWhy::Last(hs, Given::Last { refuted, dec_vars }) => {
                        let hs = refuted.iter().zip(hs);
                        let hs = hs.map(|(f, h)| Prod::new(f.clone(), self.unsat_obj(h)));
                        CooperSplitProof::last(hs.collect(), dec_vars.clone())
                    }
                    _ => unreachable!("{GONE}"),
                };
                LSplit::mk(self.pred_obj(&c.pred), nat(&c.k), h).into_obj()
            }
        }
    }

    fn eq_proof(&self, why: &EqWhy<Given>) -> EqCnstrProof {
        type P = EqCnstrProof;
        let var = |y: &Option<Natural>| LOption::from_option(y.as_ref().map(nat));
        let by = |c: &Option<Eqn>| LOption::from_option(c.as_ref().map(|c| self.eq_obj(c)));
        match why {
            EqWhy::Common(Why::Given(g)) => match g {
                Given::Zero { a, zero } => P::core0(a.clone(), zero.clone()),
                Given::Two { a, b, p: [p1, p2] } => {
                    P::core(a.clone(), b.clone(), lean_poly(p1), lean_poly(p2))
                }
                Given::ToInt {
                    a,
                    b,
                    thm,
                    sides: [l, r],
                } => P::core_to_int(a.clone(), b.clone(), thm.clone(), l.clone(), r.clone()),
                Given::Hyp { h, sides: [l, r] } => P::hyp(h.clone(), l.clone(), r.clone()),
                Given::Defn { e, p } => P::defn(e.clone(), lean_poly(p)),
                Given::DefnExpr { h, x, is } => P::defn_expr(h.clone(), nat(x), is.clone()),
                Given::DefnCommRing {
                    e,
                    p: [p, q],
                    ring: (re, rp),
                } => {
                    let (p, q, rp) = (lean_poly(p), lean_poly(q), lean_ring_poly(rp));
                    P::defn_comm_ring(e.clone(), p, re.clone(), rp, q)
                }
                Given::DefnExprCommRing {
                    h,
                    x,
                    is,
                    p: [p, q],
                    ring: (re, rp),
                } => {
                    let (p, q, rp) = (lean_poly(p), lean_poly(q), lean_ring_poly(rp));
                    let (h, x, is) = (h.clone(), nat(x), is.clone());
                    P::defn_expr_comm_ring(h, x, is, p, re.clone(), rp, q)
                }
                _ => unreachable!("{GONE}"),
            },
            EqWhy::Common(Why::Norm(c)) => P::norm(self.eq_obj(c)),
            EqWhy::Common(Why::DivCoeffs(c)) => P::div_coeffs(self.eq_obj(c)),
            EqWhy::Common(Why::Reorder(c)) => P::reorder(self.eq_obj(c)),
            EqWhy::Common(Why::CommRingNorm(c, Given::Ring(e, p))) => {
                P::comm_ring_norm(self.eq_obj(c), e.clone(), lean_ring_poly(p))
            }
            EqWhy::Subst(x, c1, c2) => P::subst(nat(x), self.eq_obj(c1), self.eq_obj(c2)),
            EqWhy::OfLeGe(c1, c2) => P::of_le_ge(self.le_obj(c1), self.le_obj(c2)),
            EqWhy::OfZeroDvd(c) => P::of_zero_dvd(self.dvd_obj(c)),
            EqWhy::OfDvdDiv(c, x, Given::DvdDiv { e, t }) => {
                P::of_dvd_div(self.dvd_obj(c), e.clone(), nat(x), t.clone())
            }
            EqWhy::Mul(Given::Mul { a, known }, cs) => {
                let cs = known.iter().zip(cs);
                let cs =
                    cs.map(|(e, (k, c))| Prod::new(e.clone(), Prod::new(int(k), self.eq_obj(c))));
                P::mul(LOption::from_option(a.clone()), cs.collect())
            }
            EqWhy::Div(k, y, c) => P::div(int(k), var(y), self.eq_obj(c)),
            EqWhy::Mod(k, y, c) => P::r#mod(int(k), var(y), self.eq_obj(c)),
            EqWhy::Pow((ka, ca), (kb, cb)) => P::pow(int(ka), by(ca), nat(kb), by(cb)),
            _ => unreachable!("{GONE}"),
        }
    }

    fn dvd_proof(&self, why: &DvdWhy<Given>) -> DvdCnstrProof {
        type P = DvdCnstrProof;
        match why {
            DvdWhy::Common(Why::Given(Given::Core(e))) => P::core(e.clone()),
            DvdWhy::Common(Why::Given(Given::DvdOfNat { e, thm, d, a })) => {
                P::core_of_nat(e.clone(), thm.clone(), nat(d), a.clone())
            }
            DvdWhy::Common(Why::Norm(c)) => P::norm(self.dvd_obj(c)),
            DvdWhy::Common(Why::DivCoeffs(c)) => P::div_coeffs(self.dvd_obj(c)),
            DvdWhy::Common(Why::Reorder(c)) => P::reorder(self.dvd_obj(c)),
            DvdWhy::Common(Why::CommRingNorm(c, Given::Ring(e, p))) => {
                P::comm_ring_norm(self.dvd_obj(c), e.clone(), lean_ring_poly(p))
            }
            DvdWhy::SolveCombine(c1, c2) => P::solve_combine(self.dvd_obj(c1), self.dvd_obj(c2)),
            DvdWhy::SolveElim(c1, c2) => P::solve_elim(self.dvd_obj(c1), self.dvd_obj(c2)),
            DvdWhy::Elim(c) => P::elim(self.dvd_obj(c)),
            DvdWhy::BmodCoeffs(c, a) => P::bmod_coeffs(self.dvd_obj(c), int(a)),
            DvdWhy::OfEqZero(c) => P::of_eq_zero(self.eq_obj(c)),
            DvdWhy::Subst(x, c1, c2) => P::subst(nat(x), self.eq_obj(c1), self.dvd_obj(c2)),
            DvdWhy::Cooper1(c) => P::cooper1(self.split_obj(c)),
            DvdWhy::Cooper2(c) => P::cooper2(self.split_obj(c)),
            _ => unreachable!("{GONE}"),
        }
    }

    fn le_proof(&self, why: &LeWhy<Given>) -> LeCnstrProof {
        type P = LeCnstrProof;
        match why {
            LeWhy::Common(Why::Given(g)) => match g {
                Given::Core(e) => P::core(e.clone()),
                Given::CoreNeg { e, p } => P::core_neg(e.clone(), lean_poly(p)),
                Given::LeToInt {
                    e,
                    pos,
                    thm,
                    sides: [l, r],
                } => P::core_to_int(e.clone(), *pos, thm.clone(), l.clone(), r.clone()),
                Given::LeExpr {
                    e,
                    pos,
                    sides: [l, r],
                } => P::core_expr(e.clone(), *pos, l.clone(), r.clone()),
                Given::Hyp { h, sides: [l, r] } => P::hyp(h.clone(), l.clone(), r.clone()),
                Given::OrHull { e, alts } => P::or_hull(e.clone(), alts.clone()),
                Given::OfNatNonneg(a) => P::of_nat_nonneg(a.clone()),
                Given::Bound(h) => P::bound(h.clone()),
                Given::Decided(h) => P::dec(h.clone()),
                _ => unreachable!("{GONE}"),
            },
            LeWhy::Common(Why::Norm(c)) => P::norm(self.le_obj(c)),
            LeWhy::Common(Why::DivCoeffs(c)) => P::div_coeffs(self.le_obj(c)),
            LeWhy::Common(Why::Reorder(c)) => P::reorder(self.le_obj(c)),
            LeWhy::Common(Why::CommRingNorm(c, Given::Ring(e, p))) => {
                P::comm_ring_norm(self.le_obj(c), e.clone(), lean_ring_poly(p))
            }
            LeWhy::Combine(c1, c2) => P::combine(self.le_obj(c1), self.le_obj(c2)),
            LeWhy::CombineDivCoeffs(c1, c2, k) => {
                P::combine_div_coeffs(self.le_obj(c1), self.le_obj(c2), int(k))
            }
            LeWhy::Subst(x, c1, c2) => P::subst(nat(x), self.eq_obj(c1), self.le_obj(c2)),
            LeWhy::OfLeDiseq(c1, c2) => P::of_le_diseq(self.le_obj(c1), self.diseq_obj(c2)),
            LeWhy::OfDiseqSplit(c, h, Given::DiseqSplit { dec_var, dec_vars }) => {
                let (dec_var, dec_vars) = (dec_var.clone(), dec_vars.clone());
                P::of_diseq_split(self.diseq_obj(c), dec_var, self.unsat_obj(h), dec_vars)
            }
            LeWhy::Cooper(c) => P::cooper(self.split_obj(c)),
            LeWhy::DvdTightMod { by, of, t, g } => {
                P::dvd_tight_mod(self.dvd_obj(by), self.le_obj(of), int(t), int(g))
            }
            _ => unreachable!("{GONE}"),
        }
    }

    fn diseq_proof(&self, why: &DiseqWhy<Given>) -> DiseqCnstrProof {
        type P = DiseqCnstrProof;
        match why {
            DiseqWhy::Common(Why::Given(g)) => match g {
                Given::Zero { a, zero } => P::core0(a.clone(), zero.clone()),
                Given::Two { a, b, p: [p1, p2] } => {
                    P::core(a.clone(), b.clone(), lean_poly(p1), lean_poly(p2))
                }
                Given::ToInt {
                    a,
                    b,
                    thm,
                    sides: [l, r],
                } => P::core_to_int(a.clone(), b.clone(), thm.clone(), l.clone(), r.clone()),
                _ => unreachable!("{GONE}"),
            },
            DiseqWhy::Common(Why::Norm(c)) => P::norm(self.diseq_obj(c)),
            DiseqWhy::Common(Why::DivCoeffs(c)) => P::div_coeffs(self.diseq_obj(c)),
            DiseqWhy::Common(Why::Reorder(c)) => P::reorder(self.diseq_obj(c)),
            DiseqWhy::Common(Why::CommRingNorm(c, Given::Ring(e, p))) => {
                P::comm_ring_norm(self.diseq_obj(c), e.clone(), lean_ring_poly(p))
            }
            DiseqWhy::Neg(c) => P::neg(self.diseq_obj(c)),
            DiseqWhy::Subst(x, c1, c2) => P::subst(nat(x), self.eq_obj(c1), self.diseq_obj(c2)),
            _ => unreachable!("{GONE}"),
        }
    }
}
