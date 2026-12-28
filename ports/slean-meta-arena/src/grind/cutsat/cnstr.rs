//! `EqCnstr`, `DvdCnstr`, `LeCnstr`, `DiseqCnstr`, `CooperSplit` and `UnsatProof` (Lean v4.37.0's
//! `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Types.lean`): `p = 0`, `d ∣ p`, `p ≤ 0` and `p ≠ 0` for polynomials over the integers, each with
//! its proof as data, and the rules of the files beside that one that make a constraint of others.
//!
//! A constraint never changes, and whoever names it has a reference to it: the goal's state, its copies at a split, and the proofs of
//! others. What a given one is about, `G`, is the caller's: terms, what the solver reads them as, and decisions.

use crate::grind::named::{self, Names, free};
use crate::grind::shared::shared;
use slean_base::heartbeats::{as_int, int, nat, nat_abs};
use slean_base::linear::{Poly, gcd_ext};
use slean_base::number::{Integer, Natural};
use slean_base::sync::Arc;
use smallvec::smallvec;

/// An equation, as whoever names it has it.
pub type EqRef<G> = Arc<EqCnstr<G>>;
/// A divisibility, as whoever names it has it.
pub type DvdRef<G> = Arc<DvdCnstr<G>>;
/// A bound, as whoever names it has it.
pub type LeRef<G> = Arc<LeCnstr<G>>;
/// A disequality, as whoever names it has it.
pub type DiseqRef<G> = Arc<DiseqCnstr<G>>;
/// What a split is on, as whoever names it has it.
pub type PredRef<G> = Arc<CooperPred<G>>;
/// A case of a split, as whoever names it has it.
pub type SplitRef<G> = Arc<CooperSplit<G>>;

/// `EqCnstr`: `p = 0`
#[derive(Clone)]
pub struct EqCnstr<G> {
    /// `p`
    pub p: Poly,
    /// `h`
    pub why: EqWhy<G>,
    /// `depth?`: how many splits the goal that it was stored in is below, if it was ([`stored`]).
    pub depth: Option<Natural>,
}

/// `DvdCnstr`: `d ∣ p`
#[derive(Clone)]
pub struct DvdCnstr<G> {
    /// `d`
    pub d: Integer,
    /// `p`
    pub p: Poly,
    /// `h`
    pub why: DvdWhy<G>,
    /// `depth?`: how many splits the goal that it was stored in is below, if it was ([`stored`]).
    pub depth: Option<Natural>,
}

/// `LeCnstr`: `p ≤ 0`
#[derive(Clone)]
pub struct LeCnstr<G> {
    /// `p`
    pub p: Poly,
    /// `h`
    pub why: LeWhy<G>,
    /// `depth?`: how many splits the goal that it was stored in is below, if it was ([`stored`]).
    pub depth: Option<Natural>,
}

/// `DiseqCnstr`: `p ≠ 0`
#[derive(Clone)]
pub struct DiseqCnstr<G> {
    /// `p`
    pub p: Poly,
    /// `h`
    pub why: DiseqWhy<G>,
    /// `depth?`: how many splits the goal that it was stored in is below, if it was ([`stored`]).
    pub depth: Option<Natural>,
}

/// `p = 0`, which isn't stored yet.
pub fn eqn<G>(p: Poly, why: EqWhy<G>) -> EqRef<G> {
    let depth = None;
    shared(EqCnstr { p, why, depth })
}

/// `d ∣ p`, which isn't stored yet.
pub fn dvd<G>(d: Integer, p: Poly, why: DvdWhy<G>) -> DvdRef<G> {
    let depth = None;
    shared(DvdCnstr { d, p, why, depth })
}

/// `p ≤ 0`, which isn't stored yet.
pub fn le<G>(p: Poly, why: LeWhy<G>) -> LeRef<G> {
    let depth = None;
    shared(LeCnstr { p, why, depth })
}

/// `p ≠ 0`, which isn't stored yet.
pub fn diseq<G>(p: Poly, why: DiseqWhy<G>) -> DiseqRef<G> {
    let depth = None;
    shared(DiseqCnstr { p, why, depth })
}

/// `CooperSplitPred`: a lower and an upper bound of one variable, and what divides it, of which one of finitely many cases holds.
pub struct CooperPred<G> {
    /// Whether the cases are the lower bound's.
    pub left: bool,
    /// `c₁`
    pub lower: LeRef<G>,
    /// `c₂`
    pub upper: LeRef<G>,
    /// `c₃?`
    pub dvd: Option<DvdRef<G>>,
}

/// `CooperSplit`: the case numbered `k` of a split.
pub struct CooperSplit<G> {
    /// `pred`
    pub pred: PredRef<G>,
    /// `k`
    pub k: Natural,
    /// `h`
    pub why: SplitWhy<G>,
}

/// `CooperSplitProof`
pub enum SplitWhy<G> {
    /// `dec h`: it was decided.
    Decided(G),
    /// `last hs decVars`: it's the one that's left when these refuted the others. The decisions are the caller's.
    Last(Vec<Unsat<G>>, G),
}

/// Why a constraint of the kind `C` holds, by a rule that all four kinds have.
pub enum Why<G, C> {
    /// What the caller says: of the core, by definition, a decision.
    Given(G),
    /// `norm c`
    Norm(Arc<C>),
    /// `divCoeffs c`
    DivCoeffs(Arc<C>),
    /// `reorder c`: `c` was in the order of variables before this one.
    Reorder(Arc<C>),
    /// `commRingNorm c e p`: `e` and `p` are the caller's.
    CommRingNorm(Arc<C>, G),
    /// (one that's being taken apart)
    Gone,
}

impl<G: Clone, C> Clone for Why<G, C> {
    fn clone(&self) -> Self {
        match self {
            Why::Given(g) => Why::Given(g.clone()),
            Why::Norm(c) => Why::Norm(Arc::clone(c)),
            Why::DivCoeffs(c) => Why::DivCoeffs(Arc::clone(c)),
            Why::Reorder(c) => Why::Reorder(Arc::clone(c)),
            Why::CommRingNorm(c, g) => Why::CommRingNorm(Arc::clone(c), g.clone()),
            Why::Gone => Why::Gone,
        }
    }
}

/// `EqCnstrProof`
#[derive(Clone)]
pub enum EqWhy<G> {
    /// By a rule that the other kinds have, too.
    Common(Why<G, EqCnstr<G>>),
    /// `subst x c₁ c₂`
    Subst(Natural, EqRef<G>, EqRef<G>),
    /// `ofLeGe c₁ c₂`
    OfLeGe(LeRef<G>, LeRef<G>),
    /// `ofZeroDvd c`
    OfZeroDvd(DvdRef<G>),
    /// `ofDvdDiv c e x t`: `e` and `t` are the caller's.
    OfDvdDiv(DvdRef<G>, Natural, G),
    /// `mul a? cs`: the factors that are known, each a number by an equation. The terms are the caller's.
    Mul(G, Vec<(Integer, EqRef<G>)>),
    /// `div k y? c`
    Div(Integer, Option<Natural>, EqRef<G>),
    /// `mod k y? c`
    Mod(Integer, Option<Natural>, EqRef<G>),
    /// `pow ka ca? kb cb?`
    Pow((Integer, Option<EqRef<G>>), (Natural, Option<EqRef<G>>)),
}

/// `DvdCnstrProof`
#[derive(Clone)]
pub enum DvdWhy<G> {
    /// By a rule that the other kinds have, too.
    Common(Why<G, DvdCnstr<G>>),
    /// `solveCombine c₁ c₂`
    SolveCombine(DvdRef<G>, DvdRef<G>),
    /// `solveElim c₁ c₂`
    SolveElim(DvdRef<G>, DvdRef<G>),
    /// `elim c`
    Elim(DvdRef<G>),
    /// `bmodCoeffs c a`
    BmodCoeffs(DvdRef<G>, Integer),
    /// `ofEqZero c`
    OfEqZero(EqRef<G>),
    /// `subst x c₁ c₂`
    Subst(Natural, EqRef<G>, DvdRef<G>),
    /// `cooper₁ c`
    Cooper1(SplitRef<G>),
    /// `cooper₂ c`, of a split with a divisibility.
    Cooper2(SplitRef<G>),
}

/// `LeCnstrProof`
#[derive(Clone)]
pub enum LeWhy<G> {
    /// By a rule that the other kinds have, too.
    Common(Why<G, LeCnstr<G>>),
    /// `combine c₁ c₂`
    Combine(LeRef<G>, LeRef<G>),
    /// `combineDivCoeffs c₁ c₂ k`
    CombineDivCoeffs(LeRef<G>, LeRef<G>, Integer),
    /// `subst x c₁ c₂`
    Subst(Natural, EqRef<G>, LeRef<G>),
    /// `ofLeDiseq c₁ c₂`
    OfLeDiseq(LeRef<G>, DiseqRef<G>),
    /// `ofDiseqSplit c₁ decVar h decVars`: the decisions are the caller's.
    OfDiseqSplit(DiseqRef<G>, Unsat<G>, G),
    /// `cooper c`
    Cooper(SplitRef<G>),
    /// `dvdTightMod c₁ c₂ t g`
    DvdTightMod {
        /// `c₁`
        by: DvdRef<G>,
        /// `c₂`
        of: LeRef<G>,
        /// `t`
        t: Integer,
        /// `g`
        g: Integer,
    },
}

/// `DiseqCnstrProof`
#[derive(Clone)]
pub enum DiseqWhy<G> {
    /// By a rule that the other kinds have, too.
    Common(Why<G, DiseqCnstr<G>>),
    /// `neg c`
    Neg(DiseqRef<G>),
    /// `subst x c₁ c₂`
    Subst(Natural, EqRef<G>, DiseqRef<G>),
}

/// `UnsatProof`
pub enum Unsat<G> {
    /// `dvd c`
    Dvd(DvdRef<G>),
    /// `le c`
    Le(LeRef<G>),
    /// `eq c`
    Eq(EqRef<G>),
    /// `diseq c`
    Diseq(DiseqRef<G>),
    /// `cooper c₁ c₂ c₃`
    Cooper(LeRef<G>, LeRef<G>, DvdRef<G>),
}

impl<G> Clone for Unsat<G> {
    fn clone(&self) -> Self {
        match self {
            Unsat::Dvd(c) => Unsat::Dvd(Arc::clone(c)),
            Unsat::Le(c) => Unsat::Le(Arc::clone(c)),
            Unsat::Eq(c) => Unsat::Eq(Arc::clone(c)),
            Unsat::Diseq(c) => Unsat::Diseq(Arc::clone(c)),
            Unsat::Cooper(a, b, c) => Unsat::Cooper(Arc::clone(a), Arc::clone(b), Arc::clone(c)),
        }
    }
}

/// A constraint of any kind, a split or what it's on.
pub enum Cnstr<G> {
    /// `EqCnstr`
    Eq(EqRef<G>),
    /// `DvdCnstr`
    Dvd(DvdRef<G>),
    /// `LeCnstr`
    Le(LeRef<G>),
    /// `DiseqCnstr`
    Diseq(DiseqRef<G>),
    /// `CooperSplitPred`
    Pred(PredRef<G>),
    /// `CooperSplit`
    Split(SplitRef<G>),
}

impl<G> Clone for Cnstr<G> {
    fn clone(&self) -> Self {
        match self {
            Cnstr::Eq(c) => c.into(),
            Cnstr::Dvd(c) => c.into(),
            Cnstr::Le(c) => c.into(),
            Cnstr::Diseq(c) => c.into(),
            Cnstr::Pred(c) => c.into(),
            Cnstr::Split(c) => c.into(),
        }
    }
}

macro_rules! kinds {
    ($($kind:ident: $of:ty;)*) => { $(
        impl<G> From<&Arc<$of>> for Cnstr<G> {
            fn from(c: &Arc<$of>) -> Self {
                Cnstr::$kind(Arc::clone(c))
            }
        }
    )* };
}

kinds! {
    Eq: EqCnstr<G>;
    Dvd: DvdCnstr<G>;
    Le: LeCnstr<G>;
    Diseq: DiseqCnstr<G>;
    Pred: CooperPred<G>;
    Split: CooperSplit<G>;
}

/// What a proof names, in Lean's order.
type Named<G> = named::Named<Cnstr<G>>;

impl<G> Names for Cnstr<G> {
    fn at(&self) -> usize {
        match self {
            Cnstr::Eq(c) => Arc::as_ptr(c).addr(),
            Cnstr::Dvd(c) => Arc::as_ptr(c).addr(),
            Cnstr::Le(c) => Arc::as_ptr(c).addr(),
            Cnstr::Diseq(c) => Arc::as_ptr(c).addr(),
            Cnstr::Pred(c) => Arc::as_ptr(c).addr(),
            Cnstr::Split(c) => Arc::as_ptr(c).addr(),
        }
    }

    fn named(&self) -> Named<G> {
        match self {
            Cnstr::Eq(c) => c.why.named(),
            Cnstr::Dvd(c) => c.why.named(),
            Cnstr::Le(c) => c.why.named(),
            Cnstr::Diseq(c) => c.why.named(),
            Cnstr::Pred(c) => c.named(),
            Cnstr::Split(c) => c.named(),
        }
    }

    fn into_named(self) -> Named<G> {
        // (its proof comes out, and it's freed with none)
        macro_rules! own {
            ($c:expr, $why:ident) => {
                Arc::into_inner($c).map_or_else(Named::new, |mut c| {
                    std::mem::replace(&mut c.why, $why::Common(Why::Gone)).named()
                })
            };
        }
        match self {
            Cnstr::Eq(c) => own!(c, EqWhy),
            Cnstr::Dvd(c) => own!(c, DvdWhy),
            Cnstr::Le(c) => own!(c, LeWhy),
            Cnstr::Diseq(c) => own!(c, DiseqWhy),
            Cnstr::Pred(c) => Arc::into_inner(c).map_or_else(Named::new, |c| c.named()),
            Cnstr::Split(c) => Arc::into_inner(c).map_or_else(Named::new, |c| c.named()),
        }
    }
}

impl<G> Cnstr<G> {
    /// What its proof has of the caller's.
    pub fn given(&self) -> Option<&G> {
        match self {
            Cnstr::Eq(c) => match &c.why {
                EqWhy::Common(why) => why.given(),
                EqWhy::Mul(g, _) | EqWhy::OfDvdDiv(_, _, g) => Some(g),
                _ => None,
            },
            Cnstr::Dvd(c) => match &c.why {
                DvdWhy::Common(why) => why.given(),
                _ => None,
            },
            Cnstr::Le(c) => match &c.why {
                LeWhy::Common(why) => why.given(),
                LeWhy::OfDiseqSplit(_, _, g) => Some(g),
                _ => None,
            },
            Cnstr::Diseq(c) => match &c.why {
                DiseqWhy::Common(why) => why.given(),
                _ => None,
            },
            Cnstr::Pred(_) => None,
            Cnstr::Split(c) => match &c.why {
                SplitWhy::Decided(g) | SplitWhy::Last(_, g) => Some(g),
            },
        }
    }
}

impl<G> Unsat<G> {
    /// The constraints that it names.
    pub fn named(&self) -> Named<G> {
        match self {
            Unsat::Dvd(c) => smallvec![c.into()],
            Unsat::Le(c) => smallvec![c.into()],
            Unsat::Eq(c) => smallvec![c.into()],
            Unsat::Diseq(c) => smallvec![c.into()],
            Unsat::Cooper(a, b, c) => smallvec![a.into(), b.into(), c.into()],
        }
    }
}

impl<G, C> Why<G, C> {
    fn named(&self) -> Option<&Arc<C>> {
        match self {
            Why::Given(_) | Why::Gone => None,
            Why::Norm(c) | Why::DivCoeffs(c) | Why::Reorder(c) | Why::CommRingNorm(c, _) => Some(c),
        }
    }

    fn given(&self) -> Option<&G> {
        match self {
            Why::Given(g) | Why::CommRingNorm(_, g) => Some(g),
            _ => None,
        }
    }
}

impl<G> EqWhy<G> {
    fn named(&self) -> Named<G> {
        match self {
            EqWhy::Common(why) => why.named().map(Cnstr::from).into_iter().collect(),
            EqWhy::Subst(_, c1, c2) => smallvec![c1.into(), c2.into()],
            EqWhy::OfLeGe(c1, c2) => smallvec![c1.into(), c2.into()],
            EqWhy::OfZeroDvd(c) | EqWhy::OfDvdDiv(c, ..) => smallvec![c.into()],
            EqWhy::Mul(_, cs) => cs.iter().map(|(_, c)| c.into()).collect(),
            EqWhy::Div(_, _, c) | EqWhy::Mod(_, _, c) => smallvec![c.into()],
            EqWhy::Pow((_, a), (_, b)) => a.iter().chain(b).map(Cnstr::from).collect(),
        }
    }
}

impl<G> DvdWhy<G> {
    fn named(&self) -> Named<G> {
        match self {
            DvdWhy::Common(why) => why.named().map(Cnstr::from).into_iter().collect(),
            DvdWhy::SolveCombine(c1, c2) | DvdWhy::SolveElim(c1, c2) => {
                smallvec![c1.into(), c2.into()]
            }
            DvdWhy::Elim(c) | DvdWhy::BmodCoeffs(c, _) => smallvec![c.into()],
            DvdWhy::OfEqZero(c) => smallvec![c.into()],
            DvdWhy::Subst(_, c1, c2) => smallvec![c1.into(), c2.into()],
            DvdWhy::Cooper1(c) | DvdWhy::Cooper2(c) => smallvec![c.into()],
        }
    }
}

impl<G> LeWhy<G> {
    fn named(&self) -> Named<G> {
        match self {
            LeWhy::Common(why) => why.named().map(Cnstr::from).into_iter().collect(),
            LeWhy::Combine(c1, c2) | LeWhy::CombineDivCoeffs(c1, c2, _) => {
                smallvec![c1.into(), c2.into()]
            }
            LeWhy::Subst(_, c1, c2) => smallvec![c1.into(), c2.into()],
            LeWhy::OfLeDiseq(c1, c2) => smallvec![c1.into(), c2.into()],
            LeWhy::OfDiseqSplit(c, h, _) => {
                let mut named: Named<G> = smallvec![c.into()];
                named.extend(h.named());
                named
            }
            LeWhy::Cooper(c) => smallvec![c.into()],
            LeWhy::DvdTightMod { by, of, .. } => smallvec![by.into(), of.into()],
        }
    }
}

impl<G> DiseqWhy<G> {
    fn named(&self) -> Named<G> {
        match self {
            DiseqWhy::Common(why) => why.named().map(Cnstr::from).into_iter().collect(),
            DiseqWhy::Neg(c) => smallvec![c.into()],
            DiseqWhy::Subst(_, c1, c2) => smallvec![c1.into(), c2.into()],
        }
    }
}

impl<G> CooperPred<G> {
    fn named(&self) -> Named<G> {
        let mut named: Named<G> = smallvec![(&self.lower).into(), (&self.upper).into()];
        named.extend(self.dvd.iter().map(Cnstr::from));
        named
    }
}

impl<G> CooperSplit<G> {
    fn named(&self) -> Named<G> {
        let mut named: Named<G> = smallvec![(&self.pred).into()];
        if let SplitWhy::Last(hs, _) = &self.why {
            named.extend(hs.iter().flat_map(Unsat::named));
        }
        named
    }
}

// (every chain without an end goes through one of these four kinds: a split and what it's on are freed as they are)
macro_rules! taken_apart {
    ($($kind:ident: $why:ident;)*) => { $(
        impl<G> Drop for $kind<G> {
            fn drop(&mut self) {
                let why = std::mem::replace(&mut self.why, $why::Common(Why::Gone));
                let named = why.named();
                drop(why);
                free(named);
            }
        }
    )* };
}

taken_apart! {
    EqCnstr: EqWhy;
    DvdCnstr: DvdWhy;
    LeCnstr: LeWhy;
    DiseqCnstr: DiseqWhy;
}

// ------------------------------------------------------------------------------------------------------------------------------------
// The rules

/// What all four kinds have.
pub trait Kind<G>: Sized {
    /// `p`
    fn p(&self) -> &Poly;
    /// `{ c with p, h := why, depth? := none }`
    fn with(&self, p: Poly, why: Why<G, Self>) -> Arc<Self>;
    /// `depth?`
    fn depth(&mut self) -> &mut Option<Natural>;
}

macro_rules! kind {
    ($($kind:ident: $why:ident, $($d:ident)?;)*) => { $(
        impl<G> Kind<G> for $kind<G> {
            fn p(&self) -> &Poly {
                &self.p
            }
            fn with(&self, p: Poly, why: Why<G, Self>) -> Arc<Self> {
                let (why, depth) = ($why::Common(why), None);
                shared($kind { $($d: self.$d.clone(),)? p, why, depth })
            }
            fn depth(&mut self) -> &mut Option<Natural> {
                &mut self.depth
            }
        }
    )* };
}

kind! {
    EqCnstr: EqWhy, ;
    DvdCnstr: DvdWhy, d;
    LeCnstr: LeWhy, ;
    DiseqCnstr: DiseqWhy, ;
}

/// `markStored c`, in a goal that's below `depth` splits: a constraint that was stored before keeps its own.
pub fn stored<G, C: Kind<G> + Clone>(mut c: Arc<C>, depth: Natural) -> Arc<C> {
    let own = Arc::make_mut(&mut c).depth();
    if own.is_none() {
        *own = Some(depth);
    }
    c
}

/// `EqCnstr.norm c` and `DiseqCnstr.norm c`, and what the other two kinds' do first.
pub fn norm<G, C: Kind<G>>(c: Arc<C>) -> Arc<C> {
    if c.p().is_sorted() {
        return c;
    }
    c.with(c.p().norm(), Why::Norm(Arc::clone(&c)))
}

/// `LeCnstr.norm c`
pub fn le_norm<G>(c: LeRef<G>) -> LeRef<G> {
    let c = norm(c);
    let k = c.p.gcd_of_coeffs();
    if k == Natural::ONE {
        return c;
    }
    c.with(c.p.div(&to_int(&k)), Why::DivCoeffs(Arc::clone(&c)))
}

/// `DvdCnstr.bmodCoeffs c`: the coefficients modulo `d`, each the one nearest to 0; where the first one and `d` have no common divisor, times
/// the first one's inverse before that.
pub fn dvd_bmod_coeffs<G>(c: DvdRef<G>) -> DvdRef<G> {
    let d = nat_abs(&c.d);
    if *d <= Natural::ONE {
        return c;
    }
    let one = Integer::ONE;
    let a = match c.p.split() {
        Some((k, ..)) if *nat_abs(k) != Natural::ONE => {
            let (g, alpha, _) = gcd_ext(k, &to_int(d));
            if g == one { alpha } else { one.clone() }
        }
        _ => one.clone(),
    };
    let p = match a == one {
        true => c.p.bmod_coeffs(d),
        false => c.p.mul(&a).bmod_coeffs(d),
    };
    if p == c.p {
        return c;
    }
    let d = c.d.clone();
    dvd(d, p, DvdWhy::BmodCoeffs(c, a))
}

/// `DvdCnstr.norm c`
pub fn dvd_norm<G>(c: DvdRef<G>) -> DvdRef<G> {
    let c = norm(c);
    let g = c.p.gcd_coeffs(&c.d);
    let g = if c.d.is_below_zero() { int(-g) } else { g };
    if !int(c.p.constant().ediv_emod(&g).1).is_zero() || g == Integer::ONE {
        return dvd_bmod_coeffs(c);
    }
    let (d, p) = (int(c.d.ediv_emod(&g).0), c.p.div(&g));
    dvd_bmod_coeffs(dvd(d, p, DvdWhy::Common(Why::DivCoeffs(c))))
}

/// What an equation or a disequality is divided by before it's kept: `c` divided by `k`, if that isn't 1.
pub fn divided<G, C: Kind<G>>(c: Arc<C>, k: &Integer) -> Arc<C> {
    if *k == Integer::ONE {
        return c;
    }
    c.with(c.p().div(k), Why::DivCoeffs(Arc::clone(&c)))
}

/// `{ p := c.p.reorder old2new, h := .reorder c }`, before that's normalized.
pub fn reordered<G, C: Kind<G>>(c: &Arc<C>, new: impl Fn(&Natural) -> Natural) -> Arc<C> {
    c.with(c.p().rename(new), Why::Reorder(Arc::clone(c)))
}

/// `c` without `x`, whose coefficient in it is `a`, by the equation `c₁` that eliminates it (`Poly.substVar`, `EqCnstr.applySubsts`).
pub fn eq_without<G>(a: &Integer, x: &Natural, c1: &EqRef<G>, c: &EqRef<G>) -> EqRef<G> {
    let p = without(&c.p, a, x, c1);
    let why = EqWhy::Subst(x.clone(), Arc::clone(c1), Arc::clone(c));
    eqn(p, why)
}

/// The same for a disequality (`DiseqCnstr.applySubsts`).
pub fn diseq_without<G>(a: &Integer, x: &Natural, c1: &EqRef<G>, c: &DiseqRef<G>) -> DiseqRef<G> {
    let p = without(&c.p, a, x, c1);
    let why = DiseqWhy::Subst(x.clone(), Arc::clone(c1), Arc::clone(c));
    diseq(p, why)
}

/// `p` without `x`, whose coefficient in it is `a`, by the equation `c` (`Poly.substVar`).
fn without<G>(p: &Poly, a: &Integer, x: &Natural, c: &EqRef<G>) -> Poly {
    p.combine_multiples(&int(-c.p.coeff(x)), &c.p, a)
}

/// `DiseqCnstr.applyEq a x c₁ b c₂`
pub fn diseq_apply_eq<G>(
    a: &Integer,
    x: &Natural,
    c1: &EqRef<G>,
    b: &Integer,
    c2: DiseqRef<G>,
) -> DiseqRef<G> {
    let p = c1.p.combine_multiples(b, &c2.p, &int(-a));
    let why = DiseqWhy::Subst(x.clone(), Arc::clone(c1), c2);
    diseq(p, why)
}

/// `LeCnstr.applyEq a x c₁ b c₂`
pub fn le_apply_eq<G>(
    a: &Integer,
    x: &Natural,
    c1: &EqRef<G>,
    b: &Integer,
    c2: LeRef<G>,
) -> LeRef<G> {
    let (p, q) = (&c1.p, &c2.p);
    let p = match a.is_below_zero() {
        false => q.combine_multiples(a, p, &int(-b)),
        true => p.combine_multiples(b, q, &int(-a)),
    };
    let why = LeWhy::Subst(x.clone(), Arc::clone(c1), c2);
    le(p, why)
}

/// `DvdCnstr.applyEq a x c₁ b c₂`
pub fn dvd_apply_eq<G>(
    a: &Integer,
    x: &Natural,
    c1: &EqRef<G>,
    b: &Integer,
    c2: DvdRef<G>,
) -> DvdRef<G> {
    let d = to_int(nat_abs(&int(a * &c2.d)));
    let p = c2.p.combine_multiples(a, &c1.p, &int(-b));
    let why = DvdWhy::Subst(x.clone(), Arc::clone(c1), c2);
    dvd(d, p, why)
}

/// `c₂`, which eliminates another variable, without `x`, whose coefficient in it is `b`, and in `c`, which eliminates it, `a`
/// (`updateElimEqs`).
pub fn elim_apply_eq<G>(
    a: &Integer,
    x: &Natural,
    c: &EqRef<G>,
    b: &Integer,
    c2: EqRef<G>,
) -> EqRef<G> {
    let p = c2.p.combine_multiples(a, &c.p, &int(-b));
    let why = EqWhy::Subst(x.clone(), c2, Arc::clone(c));
    eqn(p, why)
}

/// `c` with 1 more, since `by` says that it's no equation: `p ≤ 0 → p ≠ 0 → p + 1 ≤ 0`.
pub fn le_and_not_eq<G>(c: LeRef<G>, by: DiseqRef<G>) -> LeRef<G> {
    let p = c.p.add_const(&Integer::ONE);
    let why = LeWhy::OfLeDiseq(c, by);
    le(p, why)
}

/// `-c`, where the first coefficient of `c` has the sign that `is_other` says of (`resolveCooperDiseq`, `resolveRatDiseq`).
pub fn diseq_negated<G>(c: DiseqRef<G>, is_other: impl Fn(&Integer) -> bool) -> DiseqRef<G> {
    if !is_other(&c.p.lead_coeff()) {
        return c;
    }
    let p = c.p.mul(&-Integer::ONE);
    let why = DiseqWhy::Neg(c);
    diseq(p, why)
}

/// `c₁` and `c₂` on one variable solved for it: a constraint that has it, and one that hasn't (`DvdCnstr.assert`). `None`: one has no term.
pub fn dvd_solved<G>(
    c1: &DvdRef<G>,
    c2: &DvdRef<G>,
) -> Option<(DvdRef<G>, impl FnOnce() -> DvdRef<G>)> {
    let (a1, x, _) = c1.p.split()?;
    let (a2, ..) = c2.p.split()?;
    let (d1, d2) = (&c1.d, &c2.d);
    let (p1, p2) = (c1.p.tail(), c2.p.tail());
    let (d, alpha, beta) = gcd_ext(&int(a1 * d2), &int(a2 * d1));
    // `d = α*a₁*d₂ + β*a₂*d₁`, and two implied constraints: `d₁*d₂ ∣ d*x + α*d₂*p₁ + β*d₁*p₂` and `d ∣ a₂*p₁ - a₁*p₂`
    let rest = p1.combine_multiples(&int(alpha * d2), &p2, &int(beta * d1));
    let combined = dvd(
        int(d1 * d2),
        Poly::add(d.clone(), x.clone(), &rest),
        DvdWhy::SolveCombine(Arc::clone(c1), Arc::clone(c2)),
    );
    let elim = move || {
        let p = p1.combine_multiples(a2, &p2, &int(-a1));
        let why = DvdWhy::SolveElim(Arc::clone(c1), Arc::clone(c2));
        dvd(d, p, why)
    };
    Some((combined, elim))
}

/// What `c` says of the others, where no value of its first variable fits them (`resolveDvdConflict`); `None`: it has no term.
pub fn dvd_elim<G>(c: &DvdRef<G>) -> Option<DvdRef<G>> {
    let (a, ..) = c.p.split()?;
    let d = to_int(&gcd(a, &c.d));
    let (p, why) = (c.p.tail(), DvdWhy::Elim(Arc::clone(c)));
    Some(dvd(d, p, why))
}

/// The first part of `tightUsingDvds.tighten c a dvd`: `c` less so many times `dvd`'s terms that `dvd`'s first variable, which has the
/// coefficient `a` in `c`, isn't in it, and how many times that is; `None` where the variable's coefficient in `dvd` isn't 1 or -1.
pub fn less_multiple<G>(c: &LeRef<G>, a: &Integer, by: &DvdRef<G>) -> Option<(Integer, Poly)> {
    let (lead, ..) = by.p.split()?;
    if *nat_abs(lead) != Natural::ONE {
        return None;
    }
    let t = int(a * lead);
    let r = c.p.combine(&by.p.mul(&int(-&t)));
    Some((t, r))
}

/// The rest of it: `c`, of which [`less_multiple`] is `(t, r)`, with the next number that `dvd` lets its terms be; `None` where that's the one
/// that it has, or `dvd` says nothing of it.
pub fn tight<G>(c: &LeRef<G>, by: &DvdRef<G>, (t, r): (Integer, Poly)) -> Option<LeRef<G>> {
    let g = r.gcd_coeffs(&to_int(nat_abs(&by.d)));
    if g <= Integer::ONE {
        return None;
    }
    let shift = int(-slean_base::linear::cmod(r.constant(), &g));
    if shift.is_zero() {
        return None;
    }
    let (by, of) = (Arc::clone(by), Arc::clone(c));
    let why = LeWhy::DvdTightMod { by, of, t, g };
    Some(le(c.p.add_const(&shift), why))
}

/// What the equation `c` says of its terms divided by a number that's one more than the coefficient `k` of one of them (`EqCnstr.elimNonUnit`):
/// that number divides them with each coefficient modulo it, where that one is 1 or -1.
pub fn dvd_of_eq<G>(k: &Integer, c: &EqRef<G>) -> DvdRef<G> {
    let m = nat(nat_abs(k) + &Natural::ONE);
    let of = dvd(to_int(&m), c.p.clone(), DvdWhy::OfEqZero(Arc::clone(c)));
    let (d, p) = (of.d.clone(), c.p.bmod_coeffs(&m));
    dvd(d, p, DvdWhy::BmodCoeffs(of, Integer::ONE))
}

/// `d ∣ p` as `p - d*x = 0`, where `x` is `p / d`: `given` says of which terms.
pub fn eq_of_dvd<G>(c: DvdRef<G>, x: Natural, given: G) -> EqRef<G> {
    let p = c.p.insert(&int(-&c.d), &x);
    eqn(p, EqWhy::OfDvdDiv(c, x, given))
}

/// `c₁` and `c₂`, a lower and an upper bound of one variable, without it (`resolveRealLowerUpperConflict`): the polynomial, before it's
/// divided; `Err`: the one that has no term.
pub fn without_variable<'a, G>(c1: &'a LeRef<G>, c2: &'a LeRef<G>) -> Result<Poly, &'a LeRef<G>> {
    let (a1, ..) = c1.p.split().ok_or(c1)?;
    let (a2, ..) = c2.p.split().ok_or(c2)?;
    let size = |a: &Integer| to_int(nat_abs(a));
    let (p1, p2) = (c1.p.tail(), c2.p.tail());
    Ok(p1.combine_multiples(&size(a2), &p2, &size(a1)))
}

/// The bound that `p` is, made of `c₁` and `c₂` ([`without_variable`]), divided by its coefficients' greatest common divisor.
pub fn le_combined<G>(p: Poly, c1: LeRef<G>, c2: LeRef<G>) -> LeRef<G> {
    let k = p.gcd_of_coeffs();
    if k == Natural::ONE {
        let why = LeWhy::Combine(c1, c2);
        return le(p, why);
    }
    let k = to_int(&k);
    let (p, why) = (p.div(&k), LeWhy::CombineDivCoeffs(c1, c2, k));
    le(p, why)
}

/// `Int.ofNat n`
fn to_int(n: &Natural) -> Integer {
    as_int(n).clone().into()
}

/// `Int.gcd a b`
fn gcd(a: &Integer, b: &Integer) -> Natural {
    nat(nat_abs(a).gcd(nat_abs(b)))
}

/// `Int.lcm a b`
fn lcm(a: &Integer, b: &Integer) -> Natural {
    let (a, b) = (nat_abs(a), nat_abs(b));
    nat(&nat(a * b) / &nat(a.gcd(b)))
}

impl<G> CooperPred<G> {
    /// The two bounds' first coefficients, and the divisibility's, 1 where there's none.
    fn leads(&self) -> [Integer; 3] {
        let c = self.dvd.as_ref().map_or(Integer::ONE, |c| c.p.lead_coeff());
        [self.lower.p.lead_coeff(), self.upper.p.lead_coeff(), c]
    }

    /// `numCases`
    pub fn num_cases(&self) -> Natural {
        let [a, b, c] = self.leads();
        let a = if self.left { a } else { b };
        match &self.dvd {
            None => nat_abs(&a).clone(),
            Some(dvd) => {
                let ad = int(&a * &dvd.d);
                let g = to_int(&gcd(&ad, &c));
                lcm(&a, &int(ad.ediv_emod(&g).0))
            }
        }
    }
}

/// The bound that a case of a split implies (`CooperSplit.assert`).
pub fn split_le<G>(cs: &SplitRef<G>) -> LeRef<G> {
    let pred = &cs.pred;
    let ([a, b, _], k) = (pred.leads(), to_int(&cs.k));
    let (p, q) = (pred.lower.p.tail(), pred.upper.p.tail());
    let minus_a = int(-&a);
    let r = p.combine_multiples(&b, &q, &minus_a);
    let p = r.add_const(&int(if pred.left { &b } else { &minus_a } * &k));
    let why = LeWhy::Cooper(Arc::clone(cs));
    le(p, why)
}

/// What it says of the bound whose cases they are, unless its coefficient is 1 or -1.
pub fn split_dvd<G>(cs: &SplitRef<G>) -> Option<DvdRef<G>> {
    let pred = &cs.pred;
    let of = if pred.left { &pred.lower } else { &pred.upper };
    let d = of.p.lead_coeff();
    if *d.magnitude() == Natural::ONE {
        return None;
    }
    let p = of.p.tail().add_const(&to_int(&cs.k));
    let why = DvdWhy::Cooper1(Arc::clone(cs));
    Some(dvd(d, p, why))
}

/// What it says of the divisibility, if the split has one.
pub fn split_dvd_of_dvd<G>(cs: &SplitRef<G>) -> Option<DvdRef<G>> {
    let pred = &cs.pred;
    let by = pred.dvd.as_ref()?;
    let ([a, b, c], k) = (pred.leads(), to_int(&cs.k));
    let s = by.p.tail();
    let (d, p) = if pred.left {
        let p = pred.lower.p.tail().combine_multiples(&c, &s, &int(-&a));
        (int(&a * &by.d), p.add_const(&int(&c * &k)))
    } else {
        let c = int(-c);
        let p = pred.upper.p.tail().combine_multiples(&c, &s, &b);
        (int(&b * &by.d), p.add_const(&int(&c * &k)))
    };
    let why = DvdWhy::Cooper2(Arc::clone(cs));
    Some(dvd(d, p, why))
}

/// Whether no number is within the bounds and fits the divisibility, for a split on one variable alone (`resolveCooperUnary`):
/// `-x + a ≤ 0`, `x + b ≤ 0` and `d ∣ c*x + e`.
pub fn is_unary_conflict<G>(pred: &CooperPred<G>) -> bool {
    let unary = |p: &Poly| match p.terms() {
        [(k, _)] => Some((k.clone(), p.constant().clone())),
        _ => None,
    };
    let one = Integer::ONE;
    let (Some((l, a)), Some((u, b)), Some(dvd)) =
        (unary(&pred.lower.p), unary(&pred.upper.p), &pred.dvd)
    else {
        return false;
    };
    let Some((c, e)) = unary(&dvd.p).filter(|_| l == -&one && u == one) else {
        return false;
    };
    let d = &dvd.d;
    let (g, alpha, _) = gcd_ext(&c, d);
    if g != one {
        return false;
    }
    let t = int(int(&int(-alpha) * &e).ediv_emod(d).1);
    int(-b) < int(&int(&slean_base::linear::cdiv(&int(&a - &t), d) * d) + &t)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grind::named::each;

    fn poly(terms: &[(i64, u32)], constant: i64) -> Poly {
        let term = |&(k, x): &(i64, u32)| (k.into(), x.into());
        Poly::new(terms.iter().map(term).collect(), constant.into())
    }

    fn le(p: Poly) -> LeRef<u32> {
        super::le(p, LeWhy::Common(Why::Given(0)))
    }

    fn dvd(d: i64, p: Poly) -> DvdRef<u32> {
        super::dvd(d.into(), p, DvdWhy::Common(Why::Given(0)))
    }

    /// spec 027 FR81: a proof of a million steps, through all four kinds and splits, is freed without a deep stack, one that others name
    /// stays, and what each has of the caller's is met once.
    #[test]
    fn a_long_proof_is_freed_step_by_step() {
        let x = || Poly::num(Integer::ZERO);
        let first: LeRef<Arc<u32>> = super::le(x(), LeWhy::Common(Why::Given(Arc::new(7))));
        let mut c = Arc::clone(&first);
        for i in 0..200_000u32 {
            let eq = eqn(x(), EqWhy::OfLeGe(Arc::clone(&c), c));
            let given = diseq(x(), DiseqWhy::Common(Why::Given(Arc::new(i))));
            let diseq = diseq(x(), DiseqWhy::Subst(i.into(), eq, given));
            let le = super::le(x(), LeWhy::OfLeDiseq(Arc::clone(&first), diseq));
            let pred = Arc::new(CooperPred {
                left: true,
                lower: Arc::clone(&le),
                upper: le,
                dvd: None,
            });
            let split = Arc::new(CooperSplit {
                pred,
                k: Natural::ZERO,
                why: SplitWhy::Decided(Arc::new(i)),
            });
            c = super::le(x(), LeWhy::Cooper(split));
        }
        let mut n = 0;
        each([Cnstr::from(&c)], |c| n += c.given().into_iter().count());
        assert_eq!(n, 400_001);
        drop(c);
        assert_eq!(Arc::strong_count(&first), 1);
        let LeWhy::Common(Why::Given(g)) = &first.why else {
            unreachable!()
        };
        assert_eq!((**g, Arc::strong_count(g)), (7, 1));
    }

    /// spec 027 FR81: the rules by hand, in the examples of the comments in Lean's files.
    /// `tightUsingDvds.tighten`
    fn tightened<G>(c: &LeRef<G>, a: &Integer, by: &DvdRef<G>) -> Option<LeRef<G>> {
        tight(c, by, less_multiple(c, a, by)?)
    }

    #[test]
    fn rules_by_hand() {
        // `2 ∣ x + 1` and `x + 2 ≤ 0`: `x + 3 ≤ 0`; `2 ∣ -x + 1` the same
        let (c, one) = (le(poly(&[(1, 0)], 2)), Integer::ONE);
        let p = |c: Option<LeRef<u32>>| c.map(|c| c.p.clone());
        for d in [dvd(2, poly(&[(1, 0)], 1)), dvd(2, poly(&[(-1, 0)], 1))] {
            assert_eq!(p(tightened(&c, &one, &d)), Some(poly(&[(1, 0)], 3)));
        }
        assert_eq!(p(tightened(&c, &one, &dvd(2, poly(&[(1, 0)], 4)))), None);
        // `32768 ∣ x` and `-x + 32768*q + 1 ≤ 0`: `-x + 32768*q + 32768 ≤ 0`
        let (c, d) = (
            le(poly(&[(-1, 1), (32768, 0)], 1)),
            dvd(32768, poly(&[(1, 1)], 0)),
        );
        let to = Some(poly(&[(-1, 1), (32768, 0)], 32768));
        assert_eq!(p(tightened(&c, &-&one, &d)), to);
        // `7*x + 12*y + 31*z - 17 = 0`: `8 ∣ -x - 4*y - z - 1`, and with `s` for the eighth of that `-8*s - x - 4*y - z - 1 = 0`
        let why = EqWhy::Common(Why::Given(0));
        let c = eqn(poly(&[(7, 2), (12, 1), (31, 0)], -17), why);
        let c = dvd_of_eq(&7.into(), &c);
        assert_eq!(
            (&c.d, &c.p),
            (&8.into(), &poly(&[(-1, 2), (-4, 1), (-1, 0)], -1))
        );
        let c = eq_of_dvd(c, 3u32.into(), 0);
        assert_eq!(c.p, poly(&[(-8, 3), (-1, 2), (-4, 1), (-1, 0)], -1));
        // a constraint keeps the first goal that it was stored in
        let c = stored(stored(c, 2u32.into()), 5u32.into());
        assert_eq!(c.depth, Some(2u32.into()));
        // `-3*y + x ≤ 0` and `2*y - 5 ≤ 0`: `2*x - 15 ≤ 0`
        let (l, u) = (le(poly(&[(-3, 1), (1, 0)], 0)), le(poly(&[(2, 1)], -5)));
        let p = without_variable(&l, &u).ok().unwrap();
        assert_eq!(p, poly(&[(2, 0)], -15));
        assert_eq!(le_combined(p, l.clone(), u.clone()).p, poly(&[(1, 0)], -7));
        // its cases: 3 of the lower bound, 2 of the upper one, and with `4 ∣ 6*y + 1` lcm(3, 12/6) and lcm(2, 8/2)
        let pred = |left, dvd| CooperPred {
            left,
            lower: Arc::clone(&l),
            upper: Arc::clone(&u),
            dvd,
        };
        let d = || Some(dvd(4, poly(&[(6, 1)], 1)));
        let n = |p: CooperPred<u32>| p.num_cases().to_u64().unwrap();
        assert_eq!((n(pred(true, None)), n(pred(false, None))), (3, 2));
        assert_eq!((n(pred(true, d())), n(pred(false, d()))), (6, 4));
        // `6 ∣ 4*x - 2`: `3 ∣ 2*x - 1`, and so `3 ∣ x + 1`; `-6 ∣ 4*x`: `3 ∣ -2*x`, and so `3 ∣ x`; `32768 ∣ 5*x`: `32768 ∣ x`
        let to = |d, p| (Integer::from(d), p);
        let of = |d, p| {
            let c = dvd_norm(dvd(d, p));
            (c.d.clone(), c.p.clone())
        };
        assert_eq!(of(6, poly(&[(4, 0)], -2)), to(3, poly(&[(1, 0)], 1)));
        assert_eq!(of(-6, poly(&[(4, 0)], 0)), to(3, poly(&[(1, 0)], 0)));
        assert_eq!(of(32768, poly(&[(5, 0)], 0)), to(32768, poly(&[(1, 0)], 0)));
        // `x = 5..5` and `3 ∣ x`: no number; `3 ∣ x + 1`: 5
        let at_5 = |e| CooperPred {
            left: true,
            lower: le(poly(&[(-1, 0)], 5)),
            upper: le(poly(&[(1, 0)], -5)),
            dvd: Some(dvd(3, poly(&[(1, 0)], e))),
        };
        assert!(is_unary_conflict(&at_5(0)) && !is_unary_conflict(&at_5(1)));
    }
}
