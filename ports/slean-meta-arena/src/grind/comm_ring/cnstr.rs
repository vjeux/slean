//! `EqCnstr`, `PolyDerivation` and `DiseqCnstr` (Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Types.lean`): equations `p = 0`
//! and disequalities between ring expressions, each with its proof as data, and the rules of `CommRing/EqCnstr.lean` that make one of
//! another.
//!
//! A constraint never changes, and whoever names it has a reference to it: the goal's state, its copies at a split, and the proofs of
//! others. What a given one is between, `G`, is the caller's.

use crate::grind::named::{Named, Names, free};
use crate::grind::shared::shared;
use slean_base::heartbeats::{int, nat_abs};
use slean_base::number::{Integer, Natural};
use slean_base::ring::{Mon, Poly, Rewritten, Spol, Term};
use slean_base::sync::Arc;

/// An equation, as whoever names it has it.
pub type EqRef<G> = Arc<EqCnstr<G>>;
/// A polynomial with its rewrites, as whoever names it has it.
pub type DerivationRef<G> = Arc<Derivation<G>>;
/// A disequality, as whoever names it has it.
pub type DiseqRef<G> = Arc<DiseqCnstr<G>>;

/// `EqCnstr`: `p = 0`
pub struct EqCnstr<G> {
    /// `p`
    pub p: Poly,
    /// `h`
    pub why: EqWhy<G>,
    /// The degree that it began with: the queue goes by it.
    pub sugar: Natural,
    /// Its number: each new one has the next, and one that's made of another by a rewrite keeps it.
    pub id: Natural,
}

/// `EqCnstrProof`
pub enum EqWhy<G> {
    /// `core`, `coreS`
    Given(G),
    /// `p = k₁m₁p₁ + k₂m₂p₂`: the leading terms cancel.
    Superpose(Term, EqRef<G>, Term, EqRef<G>),
    /// `p = k₁p₁ + k₂m₂p₂`: a term of `p₁` is rewritten.
    Simp(Integer, EqRef<G>, Term, EqRef<G>),
    /// `p = kp₁`
    Mul(Integer, EqRef<G>),
    /// `kp = p₁`
    Div(Integer, EqRef<G>),
    /// `p = ap₁ + bp₂`, constants, `p` their greatest common divisor.
    Gcd(Integer, Integer, EqRef<G>, EqRef<G>),
    /// `p` is `p₂` without the coefficients that `k` divides, and `p₁` is `k`.
    NumEq0(Natural, EqRef<G>, EqRef<G>),
    /// (one that's being taken apart)
    Gone,
}

impl<G> EqWhy<G> {
    /// The equations that it names, in Lean's order.
    pub fn named(&self) -> [Option<&EqRef<G>>; 2] {
        match self {
            EqWhy::Given(_) | EqWhy::Gone => [None, None],
            EqWhy::Mul(_, c) | EqWhy::Div(_, c) => [Some(c), None],
            EqWhy::Superpose(_, c1, _, c2)
            | EqWhy::Simp(_, c1, _, c2)
            | EqWhy::Gcd(_, _, c1, c2)
            | EqWhy::NumEq0(_, c1, c2) => [Some(c1), Some(c2)],
        }
    }
}

/// `PolyDerivation`: a polynomial, and how it came of another one.
pub struct Derivation<G> {
    /// `p`
    pub p: Poly,
    /// What it's made of.
    pub why: Step<G>,
}

/// The kinds of `PolyDerivation`.
pub enum Step<G> {
    /// It's the one that it began with.
    Input,
    /// `p = k₁d.p + k₂m₂c.p`
    Simp(Integer, DerivationRef<G>, Term, EqRef<G>),
    /// `p` is `d.p` without the coefficients that `c.p`, a constant, divides.
    NormEq0(DerivationRef<G>, EqRef<G>),
    /// (one that's being taken apart)
    Gone,
}

impl<G> Step<G> {
    /// The derivation and the equation that it names.
    pub fn named(&self) -> Option<(&DerivationRef<G>, &EqRef<G>)> {
        match self {
            Step::Input | Step::Gone => None,
            Step::Simp(_, d, _, c) | Step::NormEq0(d, c) => Some((d, c)),
        }
    }
}

/// `DiseqCnstr`: what `given` is between isn't the same, and `d.p`, made of the difference, isn't 0.
pub struct DiseqCnstr<G> {
    /// `lhs`, `rhs`, and what they are read as.
    pub given: Arc<G>,
    /// `d`
    pub d: DerivationRef<G>,
}

/// A constraint of any of the three kinds.
pub enum Cnstr<G> {
    /// `EqCnstr`
    Eq(EqRef<G>),
    /// `PolyDerivation`
    Derived(DerivationRef<G>),
    /// `DiseqCnstr`
    Diseq(DiseqRef<G>),
}

impl<G> Clone for Cnstr<G> {
    fn clone(&self) -> Self {
        match self {
            Cnstr::Eq(c) => Cnstr::Eq(Arc::clone(c)),
            Cnstr::Derived(d) => Cnstr::Derived(Arc::clone(d)),
            Cnstr::Diseq(c) => Cnstr::Diseq(Arc::clone(c)),
        }
    }
}

impl<G> EqWhy<G> {
    fn cnstrs(&self) -> Named<Cnstr<G>> {
        let named = self.named().into_iter().flatten();
        named.map(|c| Cnstr::Eq(Arc::clone(c))).collect()
    }
}

impl<G> Step<G> {
    fn cnstrs(&self) -> Named<Cnstr<G>> {
        let both = |(d, c)| [Cnstr::Derived(Arc::clone(d)), Cnstr::Eq(Arc::clone(c))];
        self.named().map(both).into_iter().flatten().collect()
    }
}

impl<G> Names for Cnstr<G> {
    fn at(&self) -> usize {
        match self {
            Cnstr::Eq(c) => Arc::as_ptr(c).addr(),
            Cnstr::Derived(d) => Arc::as_ptr(d).addr(),
            Cnstr::Diseq(c) => Arc::as_ptr(c).addr(),
        }
    }

    fn named(&self) -> Named<Cnstr<G>> {
        match self {
            Cnstr::Eq(c) => c.why.cnstrs(),
            Cnstr::Derived(d) => d.why.cnstrs(),
            Cnstr::Diseq(c) => std::iter::once(Cnstr::Derived(Arc::clone(&c.d))).collect(),
        }
    }

    fn into_named(self) -> Named<Cnstr<G>> {
        // (its proof comes out, and it's freed with none)
        match self {
            Cnstr::Eq(c) => Arc::into_inner(c).map_or(Named::new(), |mut c| {
                std::mem::replace(&mut c.why, EqWhy::Gone).cnstrs()
            }),
            Cnstr::Derived(d) => Arc::into_inner(d).map_or(Named::new(), |mut d| {
                std::mem::replace(&mut d.why, Step::Gone).cnstrs()
            }),
            Cnstr::Diseq(c) => {
                let of = Arc::into_inner(c).map(|c| Cnstr::Derived(c.d));
                of.into_iter().collect()
            }
        }
    }
}

impl<G> Cnstr<G> {
    /// What it's given by.
    pub fn given(&self) -> Option<&G> {
        match self {
            Cnstr::Eq(c) => match &c.why {
                EqWhy::Given(g) => Some(g),
                _ => None,
            },
            Cnstr::Derived(_) => None,
            Cnstr::Diseq(c) => Some(&c.given),
        }
    }
}

macro_rules! taken_apart {
    ($($kind:ident: $gone:expr;)*) => { $(
        impl<G> Drop for $kind<G> {
            fn drop(&mut self) {
                let why = std::mem::replace(&mut self.why, $gone);
                let named = why.cnstrs();
                drop(why);
                free(named);
            }
        }
    )* };
}

taken_apart! {
    EqCnstr: EqWhy::Gone;
    Derivation: Step::Gone;
}

impl<G> EqCnstr<G> {
    /// `{ c with p, h := why c }`
    fn made(c: &EqRef<G>, p: Poly, why: impl FnOnce(EqRef<G>) -> EqWhy<G>) -> EqRef<G> {
        let (why, sugar, id) = (why(Arc::clone(c)), c.sugar.clone(), c.id.clone());
        shared(EqCnstr { p, why, sugar, id })
    }
}

/// `c₁` rewritten by `c₂`, as `r` says: `simplifyWithCore`'s.
pub fn rewritten<G>(c1: &EqRef<G>, c2: &EqRef<G>, r: Rewritten) -> EqRef<G> {
    let by = Arc::clone(c2);
    EqCnstr::made(c1, r.p, |c1| EqWhy::Simp(r.k1, c1, r.by, by))
}

/// `c` times `k`: its polynomial is `p` then.
pub fn multiplied<G>(c: &EqRef<G>, k: Integer, p: Poly) -> EqRef<G> {
    EqCnstr::made(c, p, |c| EqWhy::Mul(k, c))
}

/// `c` divided by `k`, which divides all its coefficients.
pub fn divided<G>(c: &EqRef<G>, k: Integer) -> EqRef<G> {
    EqCnstr::made(c, c.p.div_const(&k), |c| EqWhy::Div(k, c))
}

/// Of the constants `c₁` and `c₂` the greatest common divisor `g = a * c₁ + b * c₂`.
pub fn common<G>(c1: &EqRef<G>, c2: &EqRef<G>, [g, a, b]: [Integer; 3]) -> EqRef<G> {
    let c2 = Arc::clone(c2);
    EqCnstr::made(c1, Poly::num(g), |c1| EqWhy::Gcd(a, b, c1, c2))
}

/// `c.simplifyUsingNumEq0`, for the constant equation `zero`.
pub fn normalized<G>(c: &EqRef<G>, zero: &EqRef<G>) -> EqRef<G> {
    let Some(k) = zero.p.as_num().map(|k| nat_abs(k).clone()) else {
        return Arc::clone(c);
    };
    let (p, zero) = (c.p.norm_eq0(&k), Arc::clone(zero));
    EqCnstr::made(c, p, |c| EqWhy::NumEq0(k, zero, c))
}

/// Of the S-polynomial of `c₁` and `c₂` what a new equation has: its polynomial and its proof.
pub fn superposed<G>(c1: &EqRef<G>, c2: &EqRef<G>, s: Spol) -> (Poly, EqWhy<G>) {
    let (c1, c2) = (Arc::clone(c1), Arc::clone(c2));
    (s.p, EqWhy::Superpose(s.by1, c1, s.by2, c2))
}

/// `.input p`
pub fn input<G>(p: Poly) -> DerivationRef<G> {
    shared(Derivation {
        p,
        why: Step::Input,
    })
}

/// `d.simplifyWith c`, as `r` says.
pub fn derived<G>(d: DerivationRef<G>, c: &EqRef<G>, r: Rewritten) -> DerivationRef<G> {
    let why = Step::Simp(r.k1, d, r.by, Arc::clone(c));
    shared(Derivation { p: r.p, why })
}

/// `d.simplifyNumEq0`, for the constant equation `zero`.
pub fn derived_mod<G>(d: DerivationRef<G>, zero: &EqRef<G>) -> DerivationRef<G> {
    let Some(k) = zero.p.as_num().map(|k| nat_abs(k).clone()) else {
        return d;
    };
    let p = d.p.norm_eq0(&k);
    let why = Step::NormEq0(d, Arc::clone(zero));
    shared(Derivation { p, why })
}

/// `d.getMultiplier`: the product of the `k₁` of its rewrites.
pub fn multiplier<G>(d: &DerivationRef<G>) -> Integer {
    let (mut k, mut d) = (Integer::ONE, d);
    loop {
        d = match &d.why {
            Step::Input | Step::Gone => return k,
            Step::Simp(k1, of, ..) => {
                k = int(k1 * &k);
                of
            }
            Step::NormEq0(of, _) => of,
        };
    }
}

/// `Mon.findSimp?`: an equation of `basis` whose leading monomial divides `m`, and if `whole` with a leading coefficient that isn't larger than
/// `k`. Of these the first one that has the fewest terms, among those whose leading coefficient divides `k` if there are any.
fn find<'a, G>(basis: &'a [EqRef<G>], k: &Integer, m: &Mon, whole: bool) -> Option<&'a EqRef<G>> {
    let is_small = |c: &EqRef<G>| nat_abs(c.p.leading_coefficient()) <= nat_abs(k);
    let hits = basis.iter();
    let hits = hits.filter(|c| (!whole || is_small(c)) && c.p.divides(m));
    let divides = |c: &EqRef<G>| slean_base::ring::is_multiple(k, c.p.leading_coefficient());
    // order: of two equal ones the first, as in Lean, which takes another one only where it's better
    hits.min_by_key(|c| (!divides(c), c.p.length()))
}

/// `p.findSimp?`: such an equation for the first term of `p` that has one, and which term that is.
pub fn find_in<'a, G>(
    basis: &'a [EqRef<G>],
    p: &Poly,
    whole: bool,
) -> Option<(usize, &'a EqRef<G>)> {
    let terms = p.terms().iter().enumerate();
    terms
        .map(|(i, (k, m))| Some((i, find(basis, k, m, whole)?)))
        .find_map(|x| x)
}

/// Where `addSorted` puts an equation with the leading monomial `m`: in front of the first one whose leading monomial is smaller.
pub fn place<G>(basis: &[EqRef<G>], m: &Mon) -> usize {
    let smaller = |c: &EqRef<G>| match c.p.leading_monomial() {
        Some(n) => m.grevlex(n) == std::cmp::Ordering::Greater,
        // (`lm` of a constant: `unit`)
        None => m.grevlex(&Mon::unit()) == std::cmp::Ordering::Greater,
    };
    basis.iter().position(smaller).unwrap_or(basis.len())
}
