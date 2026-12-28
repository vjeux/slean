//! `EqCnstr` and `DiseqCnstr` (Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/AC/Types.lean`): equations and disequalities between sequences,
//! each with its proof as data, and the rules of `AC/Eq.lean` that make one of another.
//!
//! A constraint never changes, and whoever names it has a reference to it: the goal's state, its copies at a split, and the proofs of
//! others. What a given one is between, `G`, is the caller's.

use crate::grind::named::{Named, Names, free};
use slean_base::ac::{Beside, Seq};
use slean_base::sync::Arc;
use slean_term::Natural;

/// An equation, as whoever names it has it.
pub type EqRef<G> = Arc<EqCnstr<G>>;
/// A disequality, as whoever names it has it.
pub type DiseqRef<G> = Arc<DiseqCnstr<G>>;

/// `EqCnstr`
pub struct EqCnstr<G> {
    /// The larger side, once it's oriented.
    pub lhs: Seq,
    /// The other one.
    pub rhs: Seq,
    /// `h`
    pub why: EqWhy<G>,
    /// Its number: each new one has the next, and one that's made of another by a rewrite keeps it.
    pub id: Natural,
}

/// `DiseqCnstr`
pub struct DiseqCnstr<G> {
    /// One side.
    pub lhs: Seq,
    /// The other.
    pub rhs: Seq,
    /// `h`
    pub why: Why<G, DiseqCnstr<G>>,
}

/// Why a constraint of the kind `C` holds, by a rule that both kinds have.
pub enum Why<G, C> {
    /// `core`
    Given(G),
    /// Of equal neighbours on a side one is left.
    EraseDup(Arc<C>),
    /// The neutral element is gone from the sides.
    Erase0(Arc<C>),
    /// `simp_exact` and the others: `of` with its left or right side rewritten by the equation `by`.
    Simp {
        /// Whether it's the left side.
        lhs: bool,
        /// Where `by`'s left side was there.
        at: At,
        /// The equation.
        by: EqRef<G>,
        /// The one it was.
        of: Arc<C>,
    },
    /// (one that's being taken apart)
    Gone,
}

/// Where the equation's left side is in the side that it rewrites, by what's left of that.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum At {
    /// It's the whole side.
    Exact,
    /// Its variables are among the side's: the others.
    Ac(Seq),
    /// It's the end: what's in front.
    Suffix(Seq),
    /// It's the beginning: what's behind.
    Prefix(Seq),
    /// What's in front, and behind.
    Middle(Seq, Seq),
}

/// `EqCnstrProof`
pub enum EqWhy<G> {
    /// By a rule that disequalities have, too.
    Common(Why<G, EqCnstr<G>>),
    /// The sides turned round.
    Swap(EqRef<G>),
    /// `superpose_ac r₁ c r₂ c₁ c₂`
    SuperposeAc([Seq; 3], EqRef<G>, EqRef<G>),
    /// `superpose p c s c₁ c₂`, as `superposeA` makes it. (Lean's type calls the second one `s` and the third one `c`.)
    Superpose([Seq; 3], EqRef<G>, EqRef<G>),
    /// `superpose_ac_idempotent x c₁`: `x` as a sequence, here and in the next two.
    SuperposeAcIdempotent(Seq, EqRef<G>),
    /// The same, `x` in front.
    SuperposeHeadIdempotent(Seq, EqRef<G>),
    /// The same, `x` behind.
    SuperposeTailIdempotent(Seq, EqRef<G>),
    /// A sequence is itself.
    Refl(Seq),
    /// Of equal neighbours on the right side one is left.
    EraseDupRhs(EqRef<G>),
    /// The neutral element is gone from the right side.
    Erase0Rhs(EqRef<G>),
}

impl<G> EqWhy<G> {
    /// The equations that it names, in Lean's order.
    pub fn named(&self) -> [Option<&EqRef<G>>; 2] {
        match self {
            EqWhy::Common(Why::Given(_) | Why::Gone) | EqWhy::Refl(_) => [None, None],
            EqWhy::Common(Why::Simp { by, of, .. }) => [Some(by), Some(of)],
            EqWhy::SuperposeAc(_, c1, c2) | EqWhy::Superpose(_, c1, c2) => [Some(c1), Some(c2)],
            EqWhy::Common(Why::EraseDup(c) | Why::Erase0(c))
            | EqWhy::Swap(c)
            | EqWhy::SuperposeAcIdempotent(_, c)
            | EqWhy::SuperposeHeadIdempotent(_, c)
            | EqWhy::SuperposeTailIdempotent(_, c)
            | EqWhy::EraseDupRhs(c)
            | EqWhy::Erase0Rhs(c) => [Some(c), None],
        }
    }
}

impl<G> Why<G, DiseqCnstr<G>> {
    /// The equation that it names, and the disequality.
    pub fn named(&self) -> (Option<&EqRef<G>>, Option<&DiseqRef<G>>) {
        match self {
            Why::Given(_) | Why::Gone => (None, None),
            Why::EraseDup(c) | Why::Erase0(c) => (None, Some(c)),
            Why::Simp { by, of, .. } => (Some(by), Some(of)),
        }
    }
}

/// A constraint of either kind.
pub enum AnyCnstr<G> {
    /// `EqCnstr`
    Eq(EqRef<G>),
    /// `DiseqCnstr`
    Diseq(DiseqRef<G>),
}

impl<G> Clone for AnyCnstr<G> {
    fn clone(&self) -> Self {
        match self {
            AnyCnstr::Eq(c) => AnyCnstr::Eq(Arc::clone(c)),
            AnyCnstr::Diseq(c) => AnyCnstr::Diseq(Arc::clone(c)),
        }
    }
}

impl<G> EqWhy<G> {
    fn cnstrs(&self) -> Named<AnyCnstr<G>> {
        let named = self.named().into_iter().flatten();
        named.map(|c| AnyCnstr::Eq(Arc::clone(c))).collect()
    }
}

impl<G> Why<G, DiseqCnstr<G>> {
    fn cnstrs(&self) -> Named<AnyCnstr<G>> {
        let (by, of) = self.named();
        let by = by.map(|c| AnyCnstr::Eq(Arc::clone(c)));
        let of = of.map(|c| AnyCnstr::Diseq(Arc::clone(c)));
        by.into_iter().chain(of).collect()
    }
}

impl<G> Names for AnyCnstr<G> {
    fn at(&self) -> usize {
        match self {
            AnyCnstr::Eq(c) => Arc::as_ptr(c).addr(),
            AnyCnstr::Diseq(c) => Arc::as_ptr(c).addr(),
        }
    }

    fn named(&self) -> Named<AnyCnstr<G>> {
        match self {
            AnyCnstr::Eq(c) => c.why.cnstrs(),
            AnyCnstr::Diseq(c) => c.why.cnstrs(),
        }
    }

    fn into_named(self) -> Named<AnyCnstr<G>> {
        // (its proof comes out, and it's freed with none)
        match self {
            AnyCnstr::Eq(c) => Arc::into_inner(c).map_or(Named::new(), |mut c| {
                std::mem::replace(&mut c.why, EqWhy::Common(Why::Gone)).cnstrs()
            }),
            AnyCnstr::Diseq(c) => Arc::into_inner(c).map_or(Named::new(), |mut c| {
                std::mem::replace(&mut c.why, Why::Gone).cnstrs()
            }),
        }
    }
}

impl<G> AnyCnstr<G> {
    /// What it's given by.
    pub fn given(&self) -> Option<&G> {
        match self {
            AnyCnstr::Eq(c) => match &c.why {
                EqWhy::Common(Why::Given(g)) => Some(g),
                _ => None,
            },
            AnyCnstr::Diseq(c) => match &c.why {
                Why::Given(g) => Some(g),
                _ => None,
            },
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
    EqCnstr: EqWhy::Common(Why::Gone);
    DiseqCnstr: Why::Gone;
}

/// What both kinds of constraint have: the functions that `gen_cnstr_fns` writes for each.
pub trait Cnstr<G>: Sized {
    /// `lhs` and `rhs`
    fn sides(&self) -> [&Seq; 2];
    /// `{ c with lhs, rhs, h := why }`
    fn with(&self, lhs: Seq, rhs: Seq, why: Why<G, Self>) -> Arc<Self>;
}

impl<G> Cnstr<G> for EqCnstr<G> {
    fn sides(&self) -> [&Seq; 2] {
        [&self.lhs, &self.rhs]
    }
    fn with(&self, lhs: Seq, rhs: Seq, why: Why<G, Self>) -> Arc<Self> {
        let (why, id) = (EqWhy::Common(why), self.id.clone());
        Arc::new(EqCnstr { lhs, rhs, why, id })
    }
}

impl<G> Cnstr<G> for DiseqCnstr<G> {
    fn sides(&self) -> [&Seq; 2] {
        [&self.lhs, &self.rhs]
    }
    fn with(&self, lhs: Seq, rhs: Seq, why: Why<G, Self>) -> Arc<Self> {
        Arc::new(DiseqCnstr { lhs, rhs, why })
    }
}

/// `c.eraseDup`, for an operator that is idempotent.
pub fn erase_dup<G, C: Cnstr<G>>(c: Arc<C>) -> Arc<C> {
    normalized(c, Seq::erase_dup, Why::EraseDup)
}

/// `c.erase0`, for an operator that has a neutral element.
pub fn erase0<G, C: Cnstr<G>>(c: Arc<C>) -> Arc<C> {
    normalized(c, Seq::erase0, Why::Erase0)
}

/// `c` with `f` of both sides, if that changes one.
fn normalized<G, C: Cnstr<G>>(
    c: Arc<C>,
    f: impl Fn(&Seq) -> Seq,
    why: impl Fn(Arc<C>) -> Why<G, C>,
) -> Arc<C> {
    let [l, r] = c.sides();
    let (lhs, rhs) = (f(l), f(r));
    if (l, r) == (&lhs, &rhs) {
        return c;
    }
    c.with(lhs, rhs, why(Arc::clone(&c)))
}

/// Where `by.lhs` is in `side`: `subset` for an operator that is commutative, else `subseq`.
pub fn find<G>(by: &EqCnstr<G>, side: &Seq, commutative: bool) -> Option<At> {
    if commutative {
        return Some(by.lhs.subset(side)?.map_or(At::Exact, At::Ac));
    }
    Some(match by.lhs.subseq(side)? {
        Beside {
            front: None,
            behind: None,
        } => At::Exact,
        Beside {
            front: None,
            behind: Some(s),
        } => At::Prefix(s),
        Beside {
            front: Some(s),
            behind: None,
        } => At::Suffix(s),
        Beside {
            front: Some(p),
            behind: Some(s),
        } => At::Middle(p, s),
    })
}

/// `c.simplifyLhsWithA c' r`, `simplifyRhsWithA`, `simplifyLhsWithAC` and `simplifyRhsWithAC`.
pub fn rewrite<G, C: Cnstr<G>>(c: &Arc<C>, by: &EqRef<G>, at: At, lhs: bool) -> Arc<C> {
    let new = match &at {
        At::Exact => by.rhs.clone(),
        At::Ac(s) => by.rhs.union(s),
        At::Prefix(s) => by.rhs.concat(s),
        At::Suffix(s) => s.concat(&by.rhs),
        At::Middle(p, s) => p.concat(&by.rhs).concat(s),
    };
    let [l, r] = c.sides();
    let (l, r) = if lhs {
        (new, r.clone())
    } else {
        (l.clone(), new)
    };
    let (by, of) = (Arc::clone(by), Arc::clone(c));
    c.with(l, r, Why::Simp { lhs, at, by, of })
}

/// `c.simplifyWithA' c'` and `c.simplifyWithAC' c'`: both sides by the one equation, if it fits one.
pub fn rewrite_both<G>(c: &EqRef<G>, by: &EqRef<G>, commutative: bool) -> Option<EqRef<G>> {
    let once = |c: &EqRef<G>, lhs: bool| {
        let side = if lhs { &c.lhs } else { &c.rhs };
        find(by, side, commutative).map(|at| rewrite(c, by, at, lhs))
    };
    let left = once(c, true);
    let right = once(left.as_ref().unwrap_or(c), false);
    right.or(left)
}
