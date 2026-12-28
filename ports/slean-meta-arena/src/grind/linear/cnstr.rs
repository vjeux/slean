//! `IneqCnstr`, `EqCnstr`, `DiseqCnstr`, `UnsatProof` and the ring's constraints that they're made of (Lean v4.36.0's
//! `src/Lean/Meta/Tactic/Grind/Arith/Linear/Types.lean`): linear inequalities, equations and disequalities `p ≤ 0`, `p < 0`, `p = 0`,
//! `p ≠ 0`, each with its proof as data, and the rules of `Linear/PropagateEq.lean` and `Linear/Search.lean` that make one of others.
//!
//! A constraint never changes, and whoever names it has a reference to it: the goal's state, its copies at a split, and the proofs of
//! others. What a proof says of terms and of Lean's expressions, `G`, is the caller's.

use crate::grind::shared::shared;
use slean_base::hash::table::FxHashSet;
use slean_base::heartbeats::{as_int, int, nat_abs};
use slean_base::linarith::{Poly, combine_multiples};
use slean_base::number::{Integer, Natural};
use slean_base::sync::Arc;

/// What a constraint is given by, and the polynomials of its ring.
pub trait Givens {
    /// A polynomial of a ring's.
    type RingPoly;
}

/// An inequality, as whoever names it has it.
pub type IneqRef<G> = Arc<IneqCnstr<G>>;
/// An equation, as whoever names it has it.
pub type EqRef<G> = Arc<EqCnstr<G>>;
/// A disequality, as whoever names it has it.
pub type DiseqRef<G> = Arc<DiseqCnstr<G>>;
/// A ring's inequality, as whoever names it has it.
pub type RingIneqRef<G> = Arc<RingIneqCnstr<G>>;
/// A ring's equation, as whoever names it has it.
pub type RingEqRef<G> = Arc<RingEqCnstr<G>>;
/// A ring's disequality, as whoever names it has it.
pub type RingDiseqRef<G> = Arc<RingDiseqCnstr<G>>;

/// `IneqCnstr`: `p ≤ 0`, or `p < 0` where it's `strict`.
pub struct IneqCnstr<G: Givens> {
    /// `p`
    pub p: Poly,
    /// `strict`
    pub strict: bool,
    /// `h`
    pub why: IneqWhy<G>,
}

/// `IneqCnstrProof`
pub enum IneqWhy<G: Givens> {
    /// `core`, `notCore`, `coreOfNat`, `notCoreOfNat`, `dec`, `ofEq`, `ofEqOfNat`: what the caller says.
    Given(G),
    /// `ring c lhs`
    Ring(RingIneqRef<G>, G),
    /// `ringEq c lhs`
    RingEq(RingEqRef<G>, G),
    /// `combine c₁ c₂`
    Combine(IneqRef<G>, IneqRef<G>),
    /// `norm c₁ k`
    Norm(IneqRef<G>, Natural),
    /// `ofDiseqSplit c₁ decVar h decVars`: the variables are the caller's.
    OfDiseqSplit(DiseqRef<G>, Unsat<G>, G),
    /// `oneGtZero`
    OneGtZero,
    /// `subst x c₁ c₂`
    Subst(Natural, EqRef<G>, IneqRef<G>),
    /// (one that's being taken apart)
    Gone,
}

/// `EqCnstr`: `p = 0`
pub struct EqCnstr<G: Givens> {
    /// `p`
    pub p: Poly,
    /// `h`
    pub why: EqWhy<G>,
}

/// `EqCnstrProof`
pub enum EqWhy<G: Givens> {
    /// `core`, `coreCommRing`, `coreOfNat`: what the caller says.
    Given(G),
    /// `neg c`
    Neg(EqRef<G>),
    /// `coeff k c`
    Coeff(Natural, EqRef<G>),
    /// `subst x c₁ c₂`
    Subst(Natural, EqRef<G>, EqRef<G>),
    /// (one that's being taken apart)
    Gone,
}

/// `DiseqCnstr`: `p ≠ 0`
pub struct DiseqCnstr<G: Givens> {
    /// `p`
    pub p: Poly,
    /// `h`
    pub why: DiseqWhy<G>,
}

/// `DiseqCnstrProof`
pub enum DiseqWhy<G: Givens> {
    /// `core`, `coreOfNat`: what the caller says.
    Given(G),
    /// `ring c lhs`
    Ring(RingDiseqRef<G>, G),
    /// `neg c`
    Neg(DiseqRef<G>),
    /// `subst k₁ k₂ c₁ c₂`
    Subst(Integer, Integer, EqRef<G>, DiseqRef<G>),
    /// `subst1 k c₁ c₂`
    Subst1(Integer, EqRef<G>, DiseqRef<G>),
    /// `oneNeZero`
    OneNeZero,
    /// (one that's being taken apart)
    Gone,
}

/// `UnsatProof`: a constraint without variables that doesn't hold.
pub enum Unsat<G: Givens> {
    /// `diseq c`
    Diseq(DiseqRef<G>),
    /// `lt c`
    Lt(IneqRef<G>),
}

/// `RingIneqCnstr`: a ring's `p ≤ 0` or `p < 0`, before it's linear.
pub struct RingIneqCnstr<G: Givens> {
    /// `p`
    pub p: G::RingPoly,
    /// `strict`
    pub strict: bool,
    /// `h`
    pub why: RingWhy<G, RingIneqCnstr<G>>,
}

/// `RingEqCnstr`: a ring's `p = 0`.
pub struct RingEqCnstr<G: Givens> {
    /// `p`
    pub p: G::RingPoly,
    /// `h`
    pub why: RingWhy<G, RingEqCnstr<G>>,
}

/// `RingDiseqCnstr`: a ring's `p ≠ 0`.
pub struct RingDiseqCnstr<G: Givens> {
    /// `p`
    pub p: G::RingPoly,
    /// `h`
    pub why: RingWhy<G, RingDiseqCnstr<G>>,
}

/// `RingIneqCnstrProof`, `RingEqCnstrProof`, `RingDiseqCnstrProof`
pub enum RingWhy<G, C> {
    /// `core`, `notCore`: what the caller says.
    Given(G),
    /// `symm c`, which an equation has.
    Symm(Arc<C>),
    /// `cancelDen c val x n`
    CancelDen(Arc<C>, Integer, Natural, Natural),
    /// (one that's being taken apart)
    Gone,
}

impl<G, C> RingWhy<G, C> {
    fn named(&self) -> Option<&Arc<C>> {
        match self {
            RingWhy::Given(_) | RingWhy::Gone => None,
            RingWhy::Symm(c) | RingWhy::CancelDen(c, ..) => Some(c),
        }
    }

    fn given(&self) -> Option<&G> {
        match self {
            RingWhy::Given(g) => Some(g),
            _ => None,
        }
    }
}

impl<G: Givens> Clone for Unsat<G> {
    fn clone(&self) -> Self {
        match self {
            Unsat::Diseq(c) => Unsat::Diseq(Arc::clone(c)),
            Unsat::Lt(c) => Unsat::Lt(Arc::clone(c)),
        }
    }
}

impl<G: Givens> Unsat<G> {
    /// The constraint.
    pub fn cnstr(&self) -> Cnstr<G> {
        match self {
            Unsat::Diseq(c) => Cnstr::Diseq(Arc::clone(c)),
            Unsat::Lt(c) => Cnstr::Ineq(Arc::clone(c)),
        }
    }
}

/// A constraint of any of the six kinds.
pub enum Cnstr<G: Givens> {
    /// `IneqCnstr`
    Ineq(IneqRef<G>),
    /// `EqCnstr`
    Eq(EqRef<G>),
    /// `DiseqCnstr`
    Diseq(DiseqRef<G>),
    /// `RingIneqCnstr`
    RingIneq(RingIneqRef<G>),
    /// `RingEqCnstr`
    RingEq(RingEqRef<G>),
    /// `RingDiseqCnstr`
    RingDiseq(RingDiseqRef<G>),
}

impl<G: Givens> Clone for Cnstr<G> {
    fn clone(&self) -> Self {
        match self {
            Cnstr::Ineq(c) => Cnstr::Ineq(Arc::clone(c)),
            Cnstr::Eq(c) => Cnstr::Eq(Arc::clone(c)),
            Cnstr::Diseq(c) => Cnstr::Diseq(Arc::clone(c)),
            Cnstr::RingIneq(c) => Cnstr::RingIneq(Arc::clone(c)),
            Cnstr::RingEq(c) => Cnstr::RingEq(Arc::clone(c)),
            Cnstr::RingDiseq(c) => Cnstr::RingDiseq(Arc::clone(c)),
        }
    }
}

impl<G: Givens> Cnstr<G> {
    /// Its address: what tells it from others.
    pub fn at(&self) -> usize {
        match self {
            Cnstr::Ineq(c) => Arc::as_ptr(c).addr(),
            Cnstr::Eq(c) => Arc::as_ptr(c).addr(),
            Cnstr::Diseq(c) => Arc::as_ptr(c).addr(),
            Cnstr::RingIneq(c) => Arc::as_ptr(c).addr(),
            Cnstr::RingEq(c) => Arc::as_ptr(c).addr(),
            Cnstr::RingDiseq(c) => Arc::as_ptr(c).addr(),
        }
    }

    /// The constraints that its proof names, in Lean's order.
    pub fn named(&self) -> [Option<Cnstr<G>>; 2] {
        match self {
            Cnstr::Ineq(c) => c.why.named(),
            Cnstr::Eq(c) => c.why.named(),
            Cnstr::Diseq(c) => c.why.named(),
            Cnstr::RingIneq(c) => [c.why.named().cloned().map(Cnstr::RingIneq), None],
            Cnstr::RingEq(c) => [c.why.named().cloned().map(Cnstr::RingEq), None],
            Cnstr::RingDiseq(c) => [c.why.named().cloned().map(Cnstr::RingDiseq), None],
        }
    }

    /// What its proof has of the caller's.
    pub fn given(&self) -> Option<&G> {
        match self {
            Cnstr::Ineq(c) => match &c.why {
                IneqWhy::Given(g)
                | IneqWhy::Ring(_, g)
                | IneqWhy::RingEq(_, g)
                | IneqWhy::OfDiseqSplit(_, _, g) => Some(g),
                _ => None,
            },
            Cnstr::Eq(c) => match &c.why {
                EqWhy::Given(g) => Some(g),
                _ => None,
            },
            Cnstr::Diseq(c) => match &c.why {
                DiseqWhy::Given(g) | DiseqWhy::Ring(_, g) => Some(g),
                _ => None,
            },
            Cnstr::RingIneq(c) => c.why.given(),
            Cnstr::RingEq(c) => c.why.given(),
            Cnstr::RingDiseq(c) => c.why.given(),
        }
    }
}

/// `f` on what the constraints `of` and all that they name are given by, `p` on their rings' polynomials, each constraint once.
pub fn each_given<G: Givens>(
    of: impl IntoIterator<Item = Cnstr<G>>,
    mut f: impl FnMut(&G),
    mut p: impl FnMut(&G::RingPoly),
) {
    let mut seen = FxHashSet::default();
    let mut left: Vec<Cnstr<G>> = of.into_iter().collect();
    while let Some(c) = left.pop() {
        if seen.insert(c.at()) {
            c.given().into_iter().for_each(&mut f);
            match &c {
                Cnstr::RingIneq(c) => p(&c.p),
                Cnstr::RingEq(c) => p(&c.p),
                Cnstr::RingDiseq(c) => p(&c.p),
                _ => {}
            }
            left.extend(c.named().into_iter().flatten());
        }
    }
}

impl<G: Givens> IneqWhy<G> {
    fn named(&self) -> [Option<Cnstr<G>>; 2] {
        let ineq = |c: &IneqRef<G>| Some(Cnstr::Ineq(Arc::clone(c)));
        match self {
            IneqWhy::Given(_) | IneqWhy::OneGtZero | IneqWhy::Gone => [None, None],
            IneqWhy::Ring(c, _) => [Some(Cnstr::RingIneq(Arc::clone(c))), None],
            IneqWhy::RingEq(c, _) => [Some(Cnstr::RingEq(Arc::clone(c))), None],
            IneqWhy::Combine(c1, c2) => [ineq(c1), ineq(c2)],
            IneqWhy::Norm(c, _) => [ineq(c), None],
            IneqWhy::OfDiseqSplit(c, h, _) => [Some(Cnstr::Diseq(Arc::clone(c))), Some(h.cnstr())],
            IneqWhy::Subst(_, c1, c2) => [Some(Cnstr::Eq(Arc::clone(c1))), ineq(c2)],
        }
    }
}

impl<G: Givens> EqWhy<G> {
    fn named(&self) -> [Option<Cnstr<G>>; 2] {
        let eq = |c: &EqRef<G>| Some(Cnstr::Eq(Arc::clone(c)));
        match self {
            EqWhy::Given(_) | EqWhy::Gone => [None, None],
            EqWhy::Neg(c) | EqWhy::Coeff(_, c) => [eq(c), None],
            EqWhy::Subst(_, c1, c2) => [eq(c1), eq(c2)],
        }
    }
}

impl<G: Givens> DiseqWhy<G> {
    fn named(&self) -> [Option<Cnstr<G>>; 2] {
        let diseq = |c: &DiseqRef<G>| Some(Cnstr::Diseq(Arc::clone(c)));
        match self {
            DiseqWhy::Given(_) | DiseqWhy::OneNeZero | DiseqWhy::Gone => [None, None],
            DiseqWhy::Ring(c, _) => [Some(Cnstr::RingDiseq(Arc::clone(c))), None],
            DiseqWhy::Neg(c) => [diseq(c), None],
            DiseqWhy::Subst(_, _, c1, c2) | DiseqWhy::Subst1(_, c1, c2) => {
                [Some(Cnstr::Eq(Arc::clone(c1))), diseq(c2)]
            }
        }
    }
}

// A chain of proofs can be long, and each freed inside the one before would need a deep stack: so whoever frees one takes it apart, and
// those that nobody else names one after the other.

/// Frees `named`, and what only those name, one after the other.
fn free<G: Givens>(named: [Option<Cnstr<G>>; 2]) {
    let mut left: Vec<Cnstr<G>> = named.into_iter().flatten().collect();
    while let Some(c) = left.pop() {
        // (one that nobody else has: its proof comes out, and it's freed with none)
        macro_rules! own {
            ($c:expr, $gone:expr) => {
                if let Some(mut c) = Arc::into_inner($c) {
                    let why = std::mem::replace(&mut c.why, $gone);
                    left.extend(why.named().into_iter().flatten());
                }
            };
            ($c:expr, $gone:expr, $kind:expr) => {
                if let Some(mut c) = Arc::into_inner($c) {
                    let why = std::mem::replace(&mut c.why, $gone);
                    left.extend(why.named().cloned().map($kind));
                }
            };
        }
        match c {
            Cnstr::Ineq(c) => own!(c, IneqWhy::Gone),
            Cnstr::Eq(c) => own!(c, EqWhy::Gone),
            Cnstr::Diseq(c) => own!(c, DiseqWhy::Gone),
            Cnstr::RingIneq(c) => own!(c, RingWhy::Gone, Cnstr::RingIneq),
            Cnstr::RingEq(c) => own!(c, RingWhy::Gone, Cnstr::RingEq),
            Cnstr::RingDiseq(c) => own!(c, RingWhy::Gone, Cnstr::RingDiseq),
        }
    }
}

macro_rules! taken_apart {
    ($($kind:ident: $gone:expr, $named:expr;)*) => { $(
        impl<G: Givens> Drop for $kind<G> {
            fn drop(&mut self) {
                let why = std::mem::replace(&mut self.why, $gone);
                let named = $named(&why);
                drop(why);
                free(named);
            }
        }
    )* };
}

taken_apart! {
    IneqCnstr: IneqWhy::Gone, IneqWhy::named;
    EqCnstr: EqWhy::Gone, EqWhy::named;
    DiseqCnstr: DiseqWhy::Gone, DiseqWhy::named;
    RingIneqCnstr: RingWhy::Gone, |w: &RingWhy<G, _>| [w.named().cloned().map(Cnstr::RingIneq), None];
    RingEqCnstr: RingWhy::Gone, |w: &RingWhy<G, _>| [w.named().cloned().map(Cnstr::RingEq), None];
    RingDiseqCnstr: RingWhy::Gone, |w: &RingWhy<G, _>| [w.named().cloned().map(Cnstr::RingDiseq), None];
}

/// `c₁` and `c₂`, a lower and an upper bound of one variable, without it (`resolveLowerUpperConflict`); the one without a term, where one
/// has none.
pub fn resolved<G: Givens>(c1: &IneqRef<G>, c2: &IneqRef<G>) -> Result<IneqRef<G>, IneqRef<G>> {
    let (a1, _, p1) = c1.p.split().ok_or_else(|| Arc::clone(c1))?;
    let (a2, _, p2) = c2.p.split().ok_or_else(|| Arc::clone(c2))?;
    let size = |a: &Integer| Integer::from(as_int(nat_abs(a)).clone());
    let (k, l) = (size(a2), size(a1));
    Ok(shared(IneqCnstr {
        p: combine_multiples(p1, Some(&k), p2, Some(&l), usize::MAX),
        strict: c1.strict || c2.strict,
        why: IneqWhy::Combine(Arc::clone(c1), Arc::clone(c2)),
    }))
}

/// `c₂` without `x`, whose coefficient in it is `b`, by the equation `c₁`, where it's `a`, above 0 (`IneqCnstr.applyEq`).
pub fn ineq_without<G: Givens>(
    a: &Natural,
    x: &Natural,
    c1: &EqRef<G>,
    b: &Integer,
    c2: &IneqRef<G>,
) -> IneqRef<G> {
    let (a, b) = (Integer::from(as_int(a).clone()), int(-b));
    let (p, q) = (c1.p.terms(), c2.p.terms());
    shared(IneqCnstr {
        p: combine_multiples(q, Some(&a), p, Some(&b), usize::MAX),
        strict: c2.strict,
        why: IneqWhy::Subst(x.clone(), Arc::clone(c1), Arc::clone(c2)),
    })
}

/// `c₂` without `x`, whose coefficient in it is `a`, by the equation `c₁` (`Poly.substVar`, `EqCnstr.applySubsts`).
pub fn eq_without<G: Givens>(a: &Integer, x: &Natural, c1: &EqRef<G>, c2: &EqRef<G>) -> EqRef<G> {
    let (a, b) = (int(-a), c1.p.coeff(x));
    let (p, q) = (c1.p.terms(), c2.p.terms());
    shared(EqCnstr {
        p: combine_multiples(q, Some(&b), p, Some(&a), usize::MAX),
        why: EqWhy::Subst(x.clone(), Arc::clone(c1), Arc::clone(c2)),
    })
}

/// `c₂` without the variable whose coefficient in it is `b` and `a` in the equation `c₁`; `None` where `a` doesn't divide `b` and the module
/// may have a multiple of something that's 0 (`DiseqCnstr.applyEq?`).
pub fn diseq_without<G: Givens>(
    a: &Integer,
    c1: &EqRef<G>,
    b: &Integer,
    c2: &DiseqRef<G>,
    no_zero_divisors: bool,
) -> Option<DiseqRef<G>> {
    let (p, q) = (c1.p.terms(), c2.p.terms());
    let (c1, c2) = (Arc::clone(c1), Arc::clone(c2));
    if int(b.ediv_emod(a).1).is_zero() {
        let k = int(int(-b).ediv_emod(a).0);
        let p = combine_multiples(p, Some(&k), q, None, usize::MAX);
        let why = DiseqWhy::Subst1(k, c1, c2);
        return Some(shared(DiseqCnstr { p, why }));
    }
    no_zero_divisors.then(|| {
        let a = int(-a);
        let p = combine_multiples(p, Some(b), q, Some(&a), usize::MAX);
        let why = DiseqWhy::Subst(a, b.clone(), c1, c2);
        shared(DiseqCnstr { p, why })
    })
}

/// `-c`
pub fn eq_negated<G: Givens>(c: EqRef<G>) -> EqRef<G> {
    let p = c.p.mul(&-Integer::ONE);
    let why = EqWhy::Neg(c);
    shared(EqCnstr { p, why })
}

/// `-c`
pub fn diseq_negated<G: Givens>(c: DiseqRef<G>) -> DiseqRef<G> {
    let p = c.p.mul(&-Integer::ONE);
    let why = DiseqWhy::Neg(c);
    shared(DiseqCnstr { p, why })
}

/// `c` divided by the greatest common divisor of its coefficients.
pub fn eq_divided<G: Givens>(c: EqRef<G>) -> EqRef<G> {
    let k = c.p.gcd_coeffs();
    if k == Natural::ONE {
        return c;
    }
    let p = c.p.div(&Integer::from(as_int(&k).clone()));
    let why = EqWhy::Coeff(k, c);
    shared(EqCnstr { p, why })
}

#[cfg(test)]
mod tests {
    use super::*;

    impl Givens for Arc<u32> {
        type RingPoly = ();
    }

    /// spec 027 FR81: a proof of a million steps is freed without a deep stack, one that others name stays, and each fact in it is met once.
    #[test]
    fn a_long_proof_is_freed_step_by_step() {
        let given = |n: u32| -> IneqRef<Arc<u32>> {
            let why = IneqWhy::Given(Arc::new(n));
            shared(IneqCnstr {
                p: Poly::nil(),
                strict: false,
                why,
            })
        };
        let first = given(0);
        let mut c = Arc::clone(&first);
        for _ in 0..1_000_000 {
            let why = IneqWhy::Combine(Arc::clone(&c), c);
            c = shared(IneqCnstr {
                p: Poly::nil(),
                strict: false,
                why,
            });
        }
        let mut met = 0;
        each_given([Cnstr::Ineq(Arc::clone(&c))], |_| met += 1, |()| {});
        assert_eq!(met, 1);
        drop(c);
        assert_eq!(Arc::strong_count(&first), 1);
    }
}
