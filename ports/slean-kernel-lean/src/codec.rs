//! Lean's terms made of a store's, and a store's of Lean's: the one place that does it, one function for both ways,
//! for the kernel and for `Meta` (spec 014 FR95).
//!
//! It reads the one form ([`Nodes`]) and builds the other ([`Form`]), children first, without recursion: a term may nest
//! deeper than a thread's stack is. Who asks is a [`Carry`]: it remembers what it has met, and says what a variable, a
//! metavariable and metadata are over there, the parts that aren't the same for everybody. Whatever a store can't
//! hold as Lean has it is an [`Unfit`], never another value.

use crate::names::Unfit;
use lean_obj::{LString, Nat, Shared};
use slean_base::hash::table::FxHashMap;
use slean_kernel::fingerprint::Digits;
use slean_kernel::said::Number;
use slean_term::form::{Form, LevelView, NodeOf, Nodes, View, ViewOf};
use slean_term::{NatValue, Natural, StrId, Terms, TermsMut};
use smallvec::SmallVec;
use std::convert::Infallible;

/// What gives up on a term gives up on one with a node that can't be read, too: why it can't be is `Why`.
pub trait Unread<Why> {
    fn unread(why: Why) -> Self;
}

/// Objects and a store's rows can always be read.
impl<Stop> Unread<Infallible> for Stop {
    fn unread(never: Infallible) -> Stop {
        match never {}
    }
}

impl Unread<slean_pack::raw::Error> for slean_pack::raw::Error {
    fn unread(why: Self) -> Self {
        why
    }
}

/// Who has the terms `F` made into the form `G`.
pub trait Carry<F: Nodes, G: Form> {
    /// Why it gives up on a term. `Infallible`: it never does.
    type Stop: Unread<F::Unread>;

    /// What `e` is there, if that's known.
    fn known(&mut self, f: &F, g: &mut G, e: F::Expr) -> Option<G::Expr>;
    /// `e` is `to` there.
    fn found(&mut self, g: &G, e: F::Expr, to: G::Expr) -> Result<(), Self::Stop>;
    /// What the level `l` is there, if that's known.
    fn known_level(&mut self, g: &mut G, l: F::Level) -> Option<G::Level>;
    /// The level `l` is `to` there.
    fn found_level(&mut self, l: F::Level, to: G::Level);
    /// The level `l`, whose node is `v` there.
    fn make_level(&mut self, g: &mut G, _l: F::Level, v: LevelView<G::Level, G::Name>) -> G::Level {
        g.mk_level(v)
    }

    /// The name `n` there.
    fn name(&mut self, f: &F, g: &mut G, n: F::Name) -> Result<G::Name, Self::Stop>;
    /// The term has the constant, or the structure type, `n`, which is `to` there.
    fn names(&mut self, _f: &F, _n: F::Name, _to: G::Name) {}
    /// The bound variable `i` there.
    fn bvar(&mut self, g: &mut G, i: F::Index) -> Result<G::Index, Self::Stop>;
    /// The field `i` of a projection there.
    fn field(&mut self, g: &mut G, i: F::Index) -> Result<G::Index, Self::Stop>;
    /// The literal `e`, the number `n`, there.
    fn nat(&mut self, f: &F, g: &mut G, e: F::Expr, n: F::Nat) -> Result<ViewOf<G>, Self::Stop>;
    /// The string `s` there.
    fn text(&mut self, f: &F, g: &mut G, s: F::Str) -> Result<G::Str, Self::Stop>;
    /// The free variable `x`, which is the term `e`, there.
    fn fvar(&mut self, f: &F, g: &mut G, e: F::Expr, x: F::FVar) -> Result<ViewOf<G>, Self::Stop>;
    /// The metavariable `m`, which is the term `e`, there.
    fn mvar(&mut self, f: &F, g: &mut G, e: F::Expr, m: F::Name) -> Result<ViewOf<G>, Self::Stop>;
    /// The metavariable `m` of a level there.
    fn level_mvar(&mut self, f: &F, g: &mut G, m: F::Name) -> Result<G::Name, Self::Stop>;
    /// The metadata `m` of the term `e` there; `None` leaves it out.
    fn mdata(
        &mut self,
        f: &F,
        g: &mut G,
        e: F::Expr,
        m: F::MData,
    ) -> Result<Option<G::MData>, Self::Stop>;
}

/// A term whose subterms are being carried: the first `n` are done.
struct Open<F: Nodes, G: Form> {
    e: F::Expr,
    v: NodeOf<F>,
    done: [Option<G::Expr>; 3],
    n: usize,
}

impl<F: Nodes, G: Form> Open<F, G> {
    #[inline(always)]
    fn new(f: &F, e: F::Expr) -> Result<Self, F::Unread> {
        Ok(Open {
            e,
            v: f.node(e)?,
            done: [None; 3],
            n: 0,
        })
    }

    /// The first subterm that isn't done.
    #[inline(always)]
    fn next(&self) -> Option<F::Expr> {
        match (self.v, self.n) {
            (View::App(a, _) | View::Lam(_, a, ..) | View::Pi(_, a, ..), 0) => Some(a),
            (View::App(_, b) | View::Lam(_, _, b, _) | View::Pi(_, _, b, _), 1) => Some(b),
            (View::Let(_, a, ..) | View::MData(_, a) | View::Proj(_, _, a), 0) => Some(a),
            (View::Let(_, _, b, ..), 1) => Some(b),
            (View::Let(_, _, _, c, _), 2) => Some(c),
            _ => None,
        }
    }

    /// The next subterm is `x` there.
    #[inline(always)]
    fn add(&mut self, x: G::Expr) {
        self.done[self.n] = Some(x);
        self.n += 1;
    }
}

/// `root` in the other form.
#[inline]
pub fn expr<F: Nodes, G: Form, C: Carry<F, G>>(
    f: &F,
    g: &mut G,
    root: F::Expr,
    c: &mut C,
) -> Result<G::Expr, C::Stop> {
    match c.known(f, g, root) {
        Some(e) => Ok(e),
        None => new_expr(f, g, root, c),
    }
}

/// [`expr`] of a term that isn't known.
pub fn new_expr<F: Nodes, G: Form, C: Carry<F, G>>(
    f: &F,
    g: &mut G,
    root: F::Expr,
    c: &mut C,
) -> Result<G::Expr, C::Stop> {
    // The terms that wait for one below: each is in the one before.
    let mut open: SmallVec<[Open<F, G>; 16]> = SmallVec::new();
    let mut e = root;
    'down: loop {
        let mut at = Open::new(f, e).map_err(C::Stop::unread)?;
        let mut x = match finish(f, g, &mut at, c)? {
            Ok(x) => x,
            Err(below) => {
                open.push(at);
                e = below;
                continue;
            }
        };
        while let Some(at) = open.last_mut() {
            at.add(x);
            match finish(f, g, at, c)? {
                Ok(up) => x = up,
                Err(below) => {
                    e = below;
                    continue 'down;
                }
            }
            open.truncate(open.len() - 1);
        }
        return Ok(x);
    }
}

/// The term of `at` in the other form, or the first of its subterms that is neither done nor known.
#[inline(always)]
fn finish<F: Nodes, G: Form, C: Carry<F, G>>(
    f: &F,
    g: &mut G,
    at: &mut Open<F, G>,
    c: &mut C,
) -> Result<Result<G::Expr, F::Expr>, C::Stop> {
    while let Some(k) = at.next() {
        match c.known(f, g, k) {
            Some(x) => at.add(x),
            None => return Ok(Err(k)),
        }
    }
    let Some(v) = node(f, g, at, c)? else {
        // Metadata left out: what is below it.
        return Ok(Ok(at.done[0].expect("the term below")));
    };
    let x = g.mk(v);
    c.found(g, at.e, x)?;
    Ok(Ok(x))
}

/// The node of `at` in the other form, its subterms done.
#[inline(always)]
fn node<F: Nodes, G: Form, C: Carry<F, G>>(
    f: &F,
    g: &mut G,
    at: &Open<F, G>,
    c: &mut C,
) -> Result<Option<ViewOf<G>>, C::Stop> {
    let done = |i: usize| at.done[i].expect("done");
    Ok(Some(match at.v {
        View::App(..) => View::App(done(0), done(1)),
        View::Lam(n, _, _, bi) => View::Lam(c.name(f, g, n)?, done(0), done(1), bi),
        View::Pi(n, _, _, bi) => View::Pi(c.name(f, g, n)?, done(0), done(1), bi),
        View::Let(n, _, _, _, nondep) => {
            View::Let(c.name(f, g, n)?, done(0), done(1), done(2), nondep)
        }
        View::Const(n, ls) => {
            let to = c.name(f, g, n)?;
            c.names(f, n, to);
            let mut us: SmallVec<[G::Level; 4]> = SmallVec::new();
            for l in f.levels_of(ls) {
                let l = l.map_err(C::Stop::unread)?;
                us.push(level(f, g, l, c)?);
            }
            View::Const(to, g.mk_levels(&us))
        }
        View::Sort(l) => View::Sort(level(f, g, l, c)?),
        View::BVar(i) => View::BVar(c.bvar(g, i)?),
        View::FVar(x) => c.fvar(f, g, at.e, x)?,
        View::MVar(m) => c.mvar(f, g, at.e, m)?,
        View::Nat(n) => c.nat(f, g, at.e, n)?,
        View::Str(s) => View::Str(c.text(f, g, s)?),
        View::MData(m, _) => match c.mdata(f, g, at.e, m)? {
            Some(m) => View::MData(m, done(0)),
            None => return Ok(None),
        },
        View::Proj(s, i, _) => {
            let to = c.name(f, g, s)?;
            c.names(f, s, to);
            View::Proj(to, c.field(g, i)?, done(0))
        }
    }))
}

/// The level `root` in the other form.
pub fn level<F: Nodes, G: Form, C: Carry<F, G>>(
    f: &F,
    g: &mut G,
    root: F::Level,
    c: &mut C,
) -> Result<G::Level, C::Stop> {
    if let Some(l) = c.known_level(g, root) {
        return Ok(l);
    }
    // The levels that wait for one below: with the first of two, if that is done.
    let mut above: SmallVec<[(F::Level, LevelView<F::Level, F::Name>, Option<G::Level>); 8]> =
        SmallVec::new();
    let mut at = root;
    loop {
        let mut x = match c.known_level(g, at) {
            Some(x) => x,
            None => {
                let v = f.level_node(at).map_err(C::Stop::unread)?;
                let v = match v {
                    v @ (LevelView::Succ(a) | LevelView::Max(a, _) | LevelView::IMax(a, _)) => {
                        above.push((at, v, None));
                        at = a;
                        continue;
                    }
                    LevelView::Zero => LevelView::Zero,
                    LevelView::Param(n) => LevelView::Param(c.name(f, g, n)?),
                    LevelView::MVar(m) => LevelView::MVar(c.level_mvar(f, g, m)?),
                };
                let x = c.make_level(g, at, v);
                c.found_level(at, x);
                x
            }
        };
        loop {
            let Some((l, v, first)) = above.pop() else {
                return Ok(x);
            };
            let to = match (v, first) {
                (LevelView::Max(_, b) | LevelView::IMax(_, b), None) => {
                    above.push((l, v, Some(x)));
                    at = b;
                    break;
                }
                (LevelView::Max(..), Some(a)) => LevelView::Max(a, x),
                (LevelView::IMax(..), Some(a)) => LevelView::IMax(a, x),
                _ => LevelView::Succ(x),
            };
            x = c.make_level(g, l, to);
            c.found_level(l, x);
        }
    }
}

/// Lean's number `n` in `st`: any natural number (spec 014 FR15), below 2^64 always a small one, so that equal
/// numbers are one number of the store.
pub fn nat_value(st: &mut impl TermsMut, n: &Nat) -> Result<NatValue, Unfit> {
    Ok(match crate::names::number(n)? {
        Number::Small(k) => NatValue::Small(k),
        Number::Big(limbs) => NatValue::Big(st.intern_big_nat(Natural::from_limbs(limbs.into()))),
    })
}

/// Lean's object for the number `n` of `st`.
pub fn nat_obj(st: &impl Terms, n: NatValue) -> Nat {
    match n {
        NatValue::Small(n) => Nat::from_u64(n),
        NatValue::Big(n) => st.nat(n).into(),
    }
}

/// Lean's string `s` in `st`.
pub fn str_id(st: &mut impl TermsMut, s: &LString) -> Result<StrId, Unfit> {
    Ok(st.intern_str(crate::names::text(s)?))
}

/// Lean's number `n` in 32 bits, as a store has the places of variables and fields. (To Lean an object is larger than each scalar, whatever its digits say: none is a place.)
pub fn index(n: &Nat) -> Option<u32> {
    n.to_small().and_then(|n| u32::try_from(n).ok())
}

/// The first number of a field that isn't the field's own but one of [`BigFields`]. No structure has so many fields: its
/// constructor's type has a term for each, and a store holds fewer than 2^31.
const BIG_FIELD: u32 = 1 << 31;

/// What a store has for the field `n` of a projection: `n`, and from 2^31 on what `big` has for it.
#[inline]
pub fn field(n: &Nat, big: impl FnOnce(&Nat) -> Option<u32>) -> Option<u32> {
    let small = index(n).and_then(small_field);
    small.or_else(|| big(n))
}

/// The field `i`, if a store has it as itself.
#[inline]
pub fn small_field(i: u32) -> Option<u32> {
    (i < BIG_FIELD).then_some(i)
}

/// The field that a store has as `i`; `None` for one of a [`BigFields`] that `big` doesn't know.
#[inline]
pub fn field_number(i: u32, big: impl FnOnce(u32) -> Option<Nat>) -> Option<Nat> {
    match i.checked_sub(BIG_FIELD) {
        None => Some(Nat::from_u64(i.into())),
        Some(k) => big(k),
    }
}

/// What the number of the field is made of that a store has as `i`, where that isn't `i` itself ([`slean_kernel::fingerprint::Fields`]).
pub fn field_digits(i: u32, big: impl FnOnce(u32) -> Option<Nat>) -> Option<Digits> {
    Some(digits(&big(i.checked_sub(BIG_FIELD)?)?))
}

fn digits(n: &Nat) -> Digits {
    let word = || vec![n.low_u64()];
    (n.form(), n.limbs().map_or_else(word, <[u64]>::to_vec))
}

/// The fields from 2^31 on that the projections of a store name. Any natural number can stand there in Lean, and two of
/// them are two projections, though of no field: only a metaprogram writes one. A store has 32 bits for it, in which
/// 2^31 + `k` is the `k`th of these (spec 014 FR78).
#[derive(Default)]
pub struct BigFields {
    numbers: Vec<Shared<Nat>>,
    /// Which one a number is, by what it's made of.
    known: FxHashMap<Digits, u32>,
}

impl BigFields {
    /// What the store has for `n`; `None` once every number stands for another field.
    pub fn place(&mut self, n: &Nat) -> Option<u32> {
        let digits = digits(n);
        if let Some(&i) = self.known.get(&digits) {
            return Some(i);
        }
        let i = BIG_FIELD + slean_term::number(self.numbers.len(), BIG_FIELD)?;
        self.numbers.push(Shared::new(n.clone()));
        self.known.insert(digits, i);
        Some(i)
    }

    /// Whether there's none.
    pub fn is_empty(&self) -> bool {
        self.numbers.is_empty()
    }

    /// The `k`th.
    pub fn number(&self, k: u32) -> Option<Nat> {
        self.numbers.get(k as usize).map(|n| n.get().clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR78: a field below 2^31 is its own number in a store; each other one has a number of its own, however
    /// long it is, the same whenever it's met, and is given back as it was. One below zero isn't the one of its digits, and neither is one in another form than Lean's:
    /// no structure has that one.
    #[test]
    fn each_field_has_a_number_of_its_own() {
        let mut big = BigFields::default();
        let mut place = |n: &Nat| field(n, |n| big.place(n)).expect("a number");
        let power = |k: usize, more: u64| {
            let n = Nat::from_u64(1).shiftl(&Nat::from_u64(k as u64));
            n.add(&Nat::from_u64(more))
        };
        let last = power(31, 0).sub(&Nat::from_u64(1));
        for n in [Nat::from_u64(0), Nat::from_u64(1), last] {
            assert_eq!(Some(u64::from(place(&n))), n.to_u64());
        }
        let mut fields = Vec::new();
        for k in [31, 32, 33, 63, 64, 65, 200] {
            fields.extend([0, 1, 2].map(|more| power(k, more)));
        }
        let below_zero = |n: &Nat| lean_obj::retype::<_, Nat>(n.to_int().neg());
        fields.extend([power(33, 0), power(65, 1)].map(|n| below_zero(&n)));
        let odd = [
            &[][..],
            &[1],
            &[1, 0],
            &[1 << 40],
            &[1 << 63, 0],
            &[0, 1, 0],
        ];
        fields.extend(odd.map(|limbs| Nat::object_with(false, limbs)));
        let places: Vec<u32> = fields.iter().map(&mut place).collect();
        let again: Vec<u32> = fields.iter().map(&mut place).collect();
        assert_eq!(places, again);
        let mut once = places.clone();
        once.sort_unstable();
        once.dedup();
        assert_eq!(once.len(), fields.len(), "{places:?}");
        assert!(once.iter().all(|&i| i >= BIG_FIELD));
        for (n, i) in fields.iter().zip(places) {
            assert!(field_number(i, |k| big.number(k)).expect("it's held") == *n);
        }
        assert!(field_number(u32::MAX, |k| big.number(k)).is_none());
    }
}
