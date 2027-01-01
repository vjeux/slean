//! What the kernel read of a constant, kept as a text, and whether somebody's objects say it (spec 014 FR98).
//!
//! Lean's objects can be written over after the kernel took a constant in, so whoever relies on it asks whether they still say what was
//! read. The text has each name, level and term once, its parts before it: so it's compared from its last entry to its first, and nothing
//! is made of the objects. An object is *claimed* to say an entry; when the entry's turn comes, each object that was claimed for it is
//! held against it, and its parts are claimed for the entry's parts, whose turn comes later. A yes is proved to be right
//! (`proofs/kernel-said`): then the object stands for the term that the text does, whatever is shared on either side.

use slean_term::decl::{AxiomVal, ConstantInfo, DefinitionSafety, Parts, Valued};
use slean_term::form::{LevelView, NameView, View};
use slean_term::{BinderInfo, Natural};
use smallvec::SmallVec;
use std::borrow::Cow;
use std::convert::Infallible;

/// What ends each entry of a text, for its kind.
pub(crate) mod tag {
    pub const STR: u8 = 1;
    pub const NUM: u8 = 2;
    pub const BIG: u8 = 3;
    pub const NO_TEXT: u8 = 4;

    pub const SUCC: u8 = 1;
    pub const MAX: u8 = 2;
    pub const IMAX: u8 = 3;
    pub const PARAM: u8 = 4;
    pub const LEVEL_MVAR: u8 = 5;

    pub const BVAR: u8 = 1;
    pub const FVAR: u8 = 2;
    pub const MVAR: u8 = 3;
    pub const SORT: u8 = 4;
    pub const CONST: u8 = 5;
    pub const APP: u8 = 6;
    pub const LAM: u8 = 7;
    pub const PI: u8 = 8;
    pub const LET: u8 = 9;
    pub const NAT: u8 = 10;
    pub const BIG_NAT: u8 = 11;
    pub const TEXT: u8 = 12;
    pub const MDATA: u8 = 13;
    pub const PROJ: u8 = 14;
    pub const BIG_PROJ: u8 = 15;
}

/// Entries of one kind, one after the other.
#[derive(Default, Debug)]
pub(crate) struct Writer {
    pub(crate) bytes: Vec<u8>,
    count: u32,
}

impl Writer {
    pub(crate) fn number(&mut self, n: u32) -> &mut Writer {
        self.bytes.extend_from_slice(&n.to_le_bytes());
        self
    }

    pub(crate) fn long(&mut self, n: u64) -> &mut Writer {
        self.bytes.extend_from_slice(&n.to_le_bytes());
        self
    }

    pub(crate) fn byte(&mut self, b: u8) -> &mut Writer {
        self.bytes.push(b);
        self
    }

    /// `s`, and how long it is.
    pub(crate) fn text(&mut self, s: &[u8]) -> &mut Writer {
        self.bytes.extend_from_slice(s);
        self.long(s.len() as u64)
    }

    /// `limbs`, and how many there are.
    pub(crate) fn limbs(&mut self, limbs: &[u64]) -> &mut Writer {
        for &l in limbs {
            self.long(l);
        }
        self.long(limbs.len() as u64)
    }

    /// Ends the entry; its number.
    pub(crate) fn end(&mut self, tag: u8) -> u32 {
        self.bytes.push(tag);
        let n = self.count.checked_add(1);
        self.count = n.expect("a store numbers its terms with 32 bits");
        self.count
    }

    pub(crate) fn clear(&mut self) {
        self.bytes.clear();
        self.count = 0;
    }
}

/// Names, levels and terms, each once. An entry has the numbers of its parts, which are before it. The first name has the number 1, 0 being
/// the anonymous one; the first level too, 0 being the level 0; and so has the first term.
///
/// It has no free variable and no field from 2^31 on ([`crate::fingerprint::Fields`]): what a store has for these says nothing outside it.
#[derive(Debug)]
pub struct Text {
    bytes: Box<[u8]>,
    /// Where the names end, and the levels.
    ends: [usize; 2],
    counts: [u32; 3],
}

impl Text {
    pub(crate) fn of(all: [&Writer; 3]) -> Text {
        let [names, levels, exprs] = all.map(|w| &w.bytes[..]);
        Text {
            bytes: [names, levels, exprs].concat().into(),
            ends: [names.len(), names.len() + levels.len()],
            counts: all.map(|w| w.count),
        }
    }
}

/// The parts of a constant, one after the other, and what it is without them: its kind, its flags, how many it has of each.
#[derive(Debug)]
pub(crate) struct Listed<N, E, C> {
    pub(crate) names: Vec<N>,
    pub(crate) exprs: Vec<E>,
    pub(crate) counts: Vec<C>,
    value: Option<E>,
}

/// What a constant is without its parts.
pub(crate) type Shape = ConstantInfo<(), (), ()>;

impl<N, E, C> Listed<N, E, C> {
    pub(crate) fn of(c: ConstantInfo<N, E, C>) -> (Shape, Listed<N, E, C>) {
        let mut all = Listed {
            names: Vec::new(),
            exprs: Vec::new(),
            counts: Vec::new(),
            value: None,
        };
        let Ok(shape) = c.map(&mut all);
        (shape, all)
    }
}

impl<N, E, C> Parts<N, E, C> for Listed<N, E, C> {
    type Name = ();
    type Expr = ();
    type Count = ();
    type Error = Infallible;
    fn name(&mut self, n: N) -> Result<(), Infallible> {
        self.names.push(n);
        Ok(())
    }
    fn expr(&mut self, e: E) -> Result<(), Infallible> {
        self.exprs.push(e);
        Ok(())
    }
    fn value(&mut self, e: E, _: Valued) -> Result<(), Infallible> {
        self.value = Some(e);
        Ok(())
    }
    fn count(&mut self, c: C, _: &'static str) -> Result<(), Infallible> {
        self.counts.push(c);
        Ok(())
    }
}

/// What the kernel read of a constant ([`crate::fingerprint::Fingerprints::keeping`]).
#[derive(Debug)]
pub struct Said {
    pub(crate) shape: Shape,
    /// Its names, its terms and its counts but for the value, by their numbers in `statement`.
    pub(crate) parts: Listed<u32, u32, u32>,
    pub(crate) statement: Text,
    /// The last term of it is the value.
    pub(crate) value: Option<Text>,
}

/// A natural number: one below 2^64, or its digits, the last of which isn't 0.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Number<'a> {
    /// The number.
    Small(u64),
    /// Its digits, 64 bits each, the lowest first.
    Big(Cow<'a, [u64]>),
}

impl From<&Natural> for Number<'static> {
    fn from(n: &Natural) -> Self {
        let digits = || Number::Big(Cow::Owned(n.limbs().to_vec()));
        n.to_u64().map_or_else(digits, Number::Small)
    }
}

/// A name whose prefix is an `N`, and its hash.
pub type NameIn<'a, N> = (NameView<N, &'a [u8], Number<'a>>, u64);
/// A term whose parts are `E`s, its names `N`s, its levels `L`s and a constant's levels `Ls`. A free variable is said by nothing here.
pub type ExprIn<'a, N, L, Ls, E> = View<E, L, Ls, N, (), u32, Number<'a>, &'a [u8], ()>;

/// Somebody's objects that say names, levels and terms. Two that are equal are one object.
pub trait Heap<'a> {
    /// An object that says a name.
    type Name: Copy + Ord;
    /// One that says a level.
    type Level: Copy + Ord;
    /// One that says a term.
    type Expr: Copy + Ord;
    /// What the name `n` says; `None` for one that no store holds, or that isn't what it says of itself.
    fn name(&self, n: Self::Name) -> Option<NameIn<'a, Self::Name>>;
    /// What the level `l` says.
    fn level(&self, l: Self::Level) -> Option<LevelView<Self::Level, Self::Name>>;
    /// What the term `e` says.
    #[allow(clippy::type_complexity)]
    fn expr(
        &self,
        e: Self::Expr,
    ) -> Option<ExprIn<'a, Self::Name, Self::Level, SmallVec<[Self::Level; 4]>, Self::Expr>>;
}

/// A constant, its names and terms objects of `H`.
pub type ConstantIn<'a, H> = ConstantInfo<<H as Heap<'a>>::Name, <H as Heap<'a>>::Expr, u32>;

/// For each entry of a kind, the objects that were claimed to say it.
struct Claims<T> {
    first: Vec<Option<T>>,
    /// Where in `more` the last of the others is, and one more.
    chain: Vec<u32>,
    more: Vec<(T, u32)>,
}

impl<T: Copy + Ord> Claims<T> {
    fn new(count: u32) -> Option<Claims<T>> {
        let n = usize::try_from(count).ok()?.checked_add(1)?;
        Some(Claims {
            first: vec![None; n],
            chain: vec![0; n],
            more: Vec::new(),
        })
    }

    /// `at` is claimed to say the entry `n`, whose turn comes once those from `above` on had theirs.
    #[inline]
    fn claim(&mut self, n: u32, above: u32, at: T) -> Option<()> {
        if n >= above {
            return None;
        }
        let n = n as usize;
        match self.first.get_mut(n)? {
            Some(first) if *first == at => {}
            Some(_) => {
                self.more.push((at, self.chain[n]));
                self.chain[n] = u32::try_from(self.more.len()).ok()?;
            }
            first @ None => *first = Some(at),
        }
        Some(())
    }

    /// Those that were claimed for `n`, each once.
    #[inline]
    fn of(&self, n: u32) -> SmallVec<[T; 2]> {
        let n = n as usize;
        let mut all: SmallVec<[T; 2]> = self.first[n].into_iter().collect();
        let mut next = self.chain[n];
        while let Some(&(at, before)) = next.checked_sub(1).and_then(|i| self.more.get(i as usize))
        {
            all.push(at);
            next = before;
        }
        if all.len() > 1 {
            all.sort_unstable();
            all.dedup();
        }
        all
    }
}

/// Entries that are read from the last one on.
struct Back<'a>(&'a [u8]);

impl<'a> Back<'a> {
    fn last(&mut self, n: usize) -> Option<&'a [u8]> {
        let (rest, last) = self.0.split_at_checked(self.0.len().checked_sub(n)?)?;
        self.0 = rest;
        Some(last)
    }

    #[inline]
    fn byte(&mut self) -> Option<u8> {
        let (&b, rest) = self.0.split_last()?;
        self.0 = rest;
        Some(b)
    }

    #[inline]
    fn number(&mut self) -> Option<u32> {
        let (rest, n) = self.0.split_last_chunk()?;
        self.0 = rest;
        Some(u32::from_le_bytes(*n))
    }

    #[inline]
    fn long(&mut self) -> Option<u64> {
        let (rest, n) = self.0.split_last_chunk()?;
        self.0 = rest;
        Some(u64::from_le_bytes(*n))
    }

    fn count(&mut self) -> Option<usize> {
        usize::try_from(self.long()?).ok()
    }

    fn text(&mut self) -> Option<&'a [u8]> {
        let n = self.count()?;
        self.last(n)
    }

    fn limbs(&mut self) -> Option<Number<'a>> {
        let n = self.count()?;
        let limbs = self.last(n.checked_mul(8)?)?.as_chunks().0.iter();
        Some(Number::Big(limbs.map(|l| u64::from_le_bytes(*l)).collect()))
    }

    fn name(&mut self) -> Option<NameIn<'a, u32>> {
        let tag = self.byte()?;
        let (prefix, hash) = (self.number()?, self.long()?);
        let n = match tag {
            tag::STR => NameView::Str(prefix, self.text()?),
            tag::NUM => NameView::Num(prefix, Number::Small(self.long()?)),
            tag::BIG => NameView::Num(prefix, self.limbs()?),
            _ => return None,
        };
        Some((n, hash))
    }

    fn level(&mut self) -> Option<LevelView<u32, u32>> {
        let tag = self.byte()?;
        let last = self.number()?;
        Some(match tag {
            tag::SUCC => LevelView::Succ(last),
            tag::MAX => LevelView::Max(self.number()?, last),
            tag::IMAX => LevelView::IMax(self.number()?, last),
            tag::PARAM => LevelView::Param(last),
            tag::LEVEL_MVAR => LevelView::MVar(last),
            _ => return None,
        })
    }

    /// The numbers of a constant's levels are the bytes there.
    #[inline]
    fn expr(&mut self) -> Option<ExprIn<'a, u32, u32, &'a [[u8; 4]], u32>> {
        Some(match self.byte()? {
            tag::APP => {
                let a = self.number()?;
                View::App(self.number()?, a)
            }
            tag::BVAR => View::BVar(self.number()?),
            tag::CONST => {
                let (n, ls) = (self.number()?, self.number()?);
                let ls = self.last(usize::try_from(ls).ok()?.checked_mul(4)?)?;
                View::Const(n, ls.as_chunks().0)
            }
            tag @ (tag::LAM | tag::PI) => {
                let info = BinderInfo::from_u8(self.byte()?)?;
                let (n, body, ty) = (self.number()?, self.number()?, self.number()?);
                match tag {
                    tag::LAM => View::Lam(n, ty, body, info),
                    _ => View::Pi(n, ty, body, info),
                }
            }
            tag::LET => {
                let nondep = self.byte()? != 0;
                let (n, body) = (self.number()?, self.number()?);
                let (value, ty) = (self.number()?, self.number()?);
                View::Let(n, ty, value, body, nondep)
            }
            tag::MVAR => View::MVar(self.number()?),
            tag::SORT => View::Sort(self.number()?),
            tag::NAT => View::Nat(Number::Small(self.long()?)),
            tag::BIG_NAT => View::Nat(self.limbs()?),
            tag::TEXT => View::Str(self.text()?),
            tag::MDATA => View::MData((), self.number()?),
            tag::PROJ => {
                let (i, s) = (self.number()?, self.number()?);
                View::Proj(s, i, self.number()?)
            }
            _ => return None,
        })
    }
}

/// Which objects are claimed to say which entries of a text.
struct Walk<'h, 'a, H: Heap<'a>> {
    heap: &'h H,
    names: Claims<H::Name>,
    levels: Claims<H::Level>,
    exprs: Claims<H::Expr>,
}

impl<'a, H: Heap<'a>> Walk<'_, 'a, H> {
    /// Some if the name `at` says the entry `no`, once its prefix says the one that it's claimed for here.
    fn name(&mut self, (n, hash): &NameIn<'_, u32>, no: u32, at: H::Name) -> Option<()> {
        let (there, kept) = self.heap.name(at)?;
        match (n, there) {
            (NameView::Str(p, s), NameView::Str(q, t)) if *s == t && *hash == kept => {
                self.names.claim(*p, no, q)
            }
            (NameView::Num(p, i), NameView::Num(q, j)) if *i == j && *hash == kept => {
                self.names.claim(*p, no, q)
            }
            _ => None,
        }
    }

    fn level(&mut self, l: LevelView<u32, u32>, no: u32, at: H::Level) -> Option<()> {
        match (l, self.heap.level(at)?) {
            (LevelView::Succ(a), LevelView::Succ(b)) => self.levels.claim(a, no, b),
            (LevelView::Max(a, b), LevelView::Max(c, d))
            | (LevelView::IMax(a, b), LevelView::IMax(c, d)) => {
                self.levels.claim(a, no, c)?;
                self.levels.claim(b, no, d)
            }
            (LevelView::Param(n), LevelView::Param(m))
            | (LevelView::MVar(n), LevelView::MVar(m)) => self.names.claim(n, u32::MAX, m),
            _ => None,
        }
    }

    #[inline]
    fn expr(
        &mut self,
        e: &ExprIn<'_, u32, u32, &[[u8; 4]], u32>,
        no: u32,
        at: H::Expr,
    ) -> Option<()> {
        let there = self.heap.expr(at)?;
        // (a name's turn, and a level's, comes after all terms had theirs)
        let last = u32::MAX;
        let mut below = |n: u32, at: H::Expr| self.exprs.claim(n, no, at);
        match (e, there) {
            (View::App(f, a), View::App(g, b)) => {
                below(*f, g)?;
                below(*a, b)
            }
            (View::BVar(i), View::BVar(j)) if *i == j => Some(()),
            (View::Const(n, ls), View::Const(m, ms)) if ls.len() == ms.len() => {
                self.names.claim(*n, last, m)?;
                let mut each = ls.iter().map(|l| u32::from_le_bytes(*l)).zip(ms);
                each.try_for_each(|(l, m)| self.levels.claim(l, last, m))
            }
            (View::Lam(n, t, b, i), View::Lam(m, u, c, j))
            | (View::Pi(n, t, b, i), View::Pi(m, u, c, j))
                if *i == j =>
            {
                below(*t, u)?;
                below(*b, c)?;
                self.names.claim(*n, last, m)
            }
            (View::Let(n, t, v, b, i), View::Let(m, u, w, c, j)) if *i == j => {
                below(*t, u)?;
                below(*v, w)?;
                below(*b, c)?;
                self.names.claim(*n, last, m)
            }
            (View::MVar(n), View::MVar(m)) => self.names.claim(*n, last, m),
            (View::Sort(l), View::Sort(m)) => self.levels.claim(*l, last, m),
            (View::Nat(i), View::Nat(j)) if *i == j => Some(()),
            (View::Str(s), View::Str(t)) if *s == t => Some(()),
            (View::MData((), e), View::MData((), f)) => below(*e, f),
            (View::Proj(s, i, e), View::Proj(t, j, f)) if *i == j => {
                below(*e, f)?;
                self.names.claim(*s, last, t)
            }
            _ => None,
        }
    }
}

impl Text {
    /// Some if each of these objects says the entry whose number it has.
    fn is_said<'a, H: Heap<'a>>(
        &self,
        heap: &H,
        names: impl Iterator<Item = (u32, H::Name)>,
        exprs: impl Iterator<Item = (u32, H::Expr)>,
    ) -> Option<()> {
        let [n, l, e] = self.counts;
        let mut walk = Walk {
            heap,
            names: Claims::new(n)?,
            levels: Claims::new(l)?,
            exprs: Claims::new(e)?,
        };
        for (n, at) in names {
            walk.names.claim(n, u32::MAX, at)?;
        }
        for (n, at) in exprs {
            walk.exprs.claim(n, u32::MAX, at)?;
        }
        let [names, levels] = self.ends;
        let mut back = Back(self.bytes.get(levels..)?);
        for no in (1..=e).rev() {
            let entry = back.expr()?;
            for at in walk.exprs.of(no) {
                walk.expr(&entry, no, at)?;
            }
        }
        // (no term has the number 0, and nothing is before the first)
        let is_done = |back: Back<'_>| back.0.is_empty().then_some(());
        walk.exprs.of(0).is_empty().then_some(())?;
        is_done(back)?;
        let mut back = Back(self.bytes.get(names..levels)?);
        for no in (1..=l).rev() {
            let entry = back.level()?;
            for at in walk.levels.of(no) {
                walk.level(entry, no, at)?;
            }
        }
        is_done(back)?;
        for at in walk.levels.of(0) {
            matches!(heap.level(at)?, LevelView::Zero).then_some(())?;
        }
        let mut back = Back(self.bytes.get(..names)?);
        for no in (1..=n).rev() {
            let entry = back.name()?;
            for at in walk.names.of(no) {
                walk.name(&entry, no, at)?;
            }
        }
        is_done(back)?;
        for at in walk.names.of(0) {
            matches!(heap.name(at)?.0, NameView::Anonymous).then_some(())?;
        }
        Some(())
    }
}

/// Somebody's names, for who goes through a text: what stands for one is made of what stands for its prefix, and of its last part.
pub trait Names {
    /// What stands for a name.
    type Name: Copy;
    /// What stands for the anonymous one.
    fn anonymous(&mut self) -> Self::Name;
    /// What stands for `n`; `None` where nothing does.
    fn name(&mut self, n: NameIn<'_, Self::Name>) -> Option<Self::Name>;
}

/// The names of a text, and what stands for those that were asked for.
struct NamesOf<'a, N> {
    all: Vec<NameIn<'a, u32>>,
    made: Vec<Option<N>>,
}

impl<N: Copy> NamesOf<'_, N> {
    fn get(&mut self, n: u32, names: &mut impl Names<Name = N>) -> Option<N> {
        let (mut new, mut at) = (SmallVec::<[usize; 8]>::new(), n);
        let mut is = loop {
            let Some(i) = usize::try_from(at).ok()?.checked_sub(1) else {
                break names.anonymous();
            };
            if let Some(made) = *self.made.get(i)? {
                break made;
            }
            new.push(i);
            at = match &self.all.get(i)?.0 {
                NameView::Str(prefix, _) | NameView::Num(prefix, _) => *prefix,
                NameView::Anonymous => return None,
            };
        };
        for i in new.into_iter().rev() {
            let (n, hash) = &self.all[i];
            let n = match n {
                NameView::Str(_, s) => NameView::Str(is, *s),
                NameView::Num(_, i) => NameView::Num(is, i.clone()),
                NameView::Anonymous => return None,
            };
            is = names.name((n, *hash))?;
            self.made[i] = Some(is);
        }
        Some(is)
    }
}

/// A term of a text, as far as the constants in it go.
#[derive(Clone, Copy)]
enum Within {
    Nothing,
    Const(u32),
    /// Its parts, the first one first; 0 for none.
    Terms([u32; 3]),
    /// A projection: its structure's name, and what it's a part of.
    Proj(u32, u32),
}

impl Text {
    fn names<N: Copy>(&self) -> Option<NamesOf<'_, N>> {
        let mut back = Back(self.bytes.get(..self.ends[0])?);
        let count = usize::try_from(self.counts[0]).ok()?;
        let mut all: Vec<_> = (0..count).map(|_| back.name()).collect::<Option<_>>()?;
        all.reverse();
        let made = vec![None; count];
        Some(NamesOf { all, made })
    }

    /// The constants that the term with this number names, each once, by the numbers of their names: in the order in which `Expr.foldConsts` finds them,
    /// depth first, a part before what follows it, and a projection's structure before what it's a part of.
    fn constants(&self, term: u32) -> Option<Vec<u32>> {
        let [names, _, terms] = self.counts.map(|n| n as usize + 1);
        let mut within = vec![Within::Nothing; terms];
        let mut back = Back(self.bytes.get(self.ends[1]..)?);
        for at in within.iter_mut().skip(1).rev() {
            *at = match back.expr()? {
                View::Const(n, _) => Within::Const(n),
                View::App(f, a) => Within::Terms([f, a, 0]),
                View::Lam(_, t, b, _) | View::Pi(_, t, b, _) => Within::Terms([t, b, 0]),
                View::Let(_, t, v, b, _) => Within::Terms([t, v, b]),
                View::MData((), e) => Within::Terms([e, 0, 0]),
                View::Proj(s, _, e) => Within::Proj(s, e),
                View::BVar(_)
                | View::FVar(())
                | View::MVar(_)
                | View::Sort(_)
                | View::Nat(_)
                | View::Str(_) => Within::Nothing,
            };
        }
        let (mut went, mut has) = (vec![false; terms], vec![false; names]);
        let (mut todo, mut all) = (vec![term], Vec::new());
        while let Some(e) = todo.pop() {
            let e = e as usize;
            if e == 0 || std::mem::replace(went.get_mut(e)?, true) {
                continue;
            }
            let named = match within[e] {
                Within::Nothing => continue,
                Within::Const(n) => n,
                Within::Terms(parts) => {
                    todo.extend(parts.into_iter().rev());
                    continue;
                }
                Within::Proj(n, e) => {
                    todo.push(e);
                    n
                }
            };
            if !std::mem::replace(has.get_mut(named as usize)?, true) {
                all.push(named);
            }
        }
        Some(all)
    }
}

impl Said {
    /// Whether it's an axiom.
    pub fn is_axiom(&self) -> bool {
        matches!(self.shape, ConstantInfo::Axiom(_))
    }

    /// Where a report on axioms goes from here, in its order (`CollectAxioms.collect`): to the constants that the type names, to those that the value does,
    /// and to an inductive type's constructors. To none from one of the quotient package. `None`: it isn't known what the value is, or something in it stands
    /// for nothing in `names`.
    pub fn leads_to<T: Names>(&self, names: &mut T) -> Option<Vec<T::Name>> {
        let mut to = Vec::new();
        if matches!(self.shape, ConstantInfo::Quot(_)) {
            return Some(to);
        }
        // (one whose value was left out says nothing of it)
        if self.shape.value().is_some() != self.value.is_some() {
            return None;
        }
        // (the type is its first term)
        let ty = *self.parts.exprs.first()?;
        let ctors = match &self.shape {
            ConstantInfo::Induct(v) => v.ctors.len(),
            _ => 0,
        };
        // (and an inductive type's constructors are the last of its names)
        let ctors = self.parts.names.len().checked_sub(ctors)?;
        let mut stated = self.statement.names()?;
        for n in self.statement.constants(ty)? {
            to.push(stated.get(n, names)?);
        }
        if let Some(value) = &self.value {
            let mut its = value.names()?;
            for n in value.constants(value.counts[2])? {
                to.push(its.get(n, names)?);
            }
        }
        for n in &self.parts.names[ctors..] {
            to.push(stated.get(*n, names)?);
        }
        Some(to)
    }

    /// How much memory it takes.
    pub fn bytes(&self) -> usize {
        let value = self.value.as_ref().map_or(0, |v| v.bytes.len());
        self.statement.bytes.len() + value
    }

    /// Whether the constant `c`, whose names and terms are objects of `heap`, is this one, its value with it. A no says only that
    /// somebody else has to look: this one knows the usual objects alone.
    pub fn is_said<'a, H: Heap<'a>>(&self, heap: &H, c: ConstantIn<'a, H>) -> bool {
        let (shape, there) = Listed::of(c);
        let own = &self.parts;
        // (one shape: as many names, terms and counts on both sides, each at the place of the other's)
        if self.shape != shape || own.counts != there.counts {
            return false;
        }
        let value = match (&self.value, there.value) {
            (Some(text), Some(v)) => Some((text, (text.counts[2], v))),
            (None, None) => None,
            _ => return false,
        };
        self.states(heap, there.names, there.exprs)
            && value.is_none_or(|(text, v)| {
                let (no_names, v) = (std::iter::empty(), std::iter::once(v));
                text.is_said(heap, no_names, v).is_some()
            })
    }

    /// Whether `c` is the axiom that stands for this one where its value isn't shown (`slean_olean::agree::shown`): for a theorem, a
    /// definition or an opaque constant, one of its name, universe parameters and type, and unsafe unless this one is safe.
    pub fn is_shown_by<'a, H: Heap<'a>>(&self, heap: &H, c: ConstantIn<'a, H>) -> bool {
        let is_unsafe = match &self.shape {
            ConstantInfo::Thm(_) => false,
            ConstantInfo::Defn(d) => d.safety != DefinitionSafety::Safe,
            ConstantInfo::Opaque(o) => o.is_unsafe,
            _ => return false,
        };
        let (shape, there) = Listed::of(c);
        let cval = self.shape.cval().clone();
        // (its name and its universe parameters are the first of this one's names, and its type is its first term)
        shape == ConstantInfo::Axiom(AxiomVal { cval, is_unsafe })
            && self.states(heap, there.names, there.exprs)
    }

    /// Whether these say the first of the statement's names, and of its terms.
    fn states<'a, H: Heap<'a>>(&self, heap: &H, names: Vec<H::Name>, exprs: Vec<H::Expr>) -> bool {
        let own = &self.parts;
        let names = own.names.iter().copied().zip(names);
        let exprs = own.exprs.iter().copied().zip(exprs);
        self.statement.is_said(heap, names, exprs).is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fingerprint::{Fingerprints, flags};
    use slean_base::hash::table::FxHashMap;
    use slean_base::number::NatForm;
    use slean_base::random::Random;
    use slean_term::decl::{
        ConstantVal, ConstructorVal, DefinitionVal, InductiveVal, OpaqueVal, QuotKind, QuotVal,
        RecursorRule, RecursorVal, ReducibilityHints, TheoremVal,
    };
    use slean_term::{
        ExprId, ExprView, FVarId, KVMap, LevelId, NameId, NameNumber, NatValue, Natural, Store,
        Terms, TermsMut,
    };
    use std::fmt::{Display, Write as _};
    use std::marker::PhantomData;

    type NameNode = (NameView<u32, Vec<u8>, Number<'static>>, u64);
    type LevelNode = LevelView<u32, u32>;
    type ExprNode = View<u32, u32, Vec<u32>, u32, (), u32, Number<'static>, Vec<u8>, ()>;
    /// A constant whose names and terms have such numbers.
    type Theirs = ConstantInfo<u32, u32, u32>;

    /// Somebody's objects, each by its place.
    #[derive(Clone, Default)]
    struct Objects {
        names: Vec<NameNode>,
        levels: Vec<LevelNode>,
        exprs: Vec<ExprNode>,
    }

    impl<'a> Heap<'a> for &'a Objects {
        type Name = u32;
        type Level = u32;
        type Expr = u32;
        fn name(&self, n: u32) -> Option<NameIn<'a, u32>> {
            let (says, hash) = self.names.get(n as usize)?;
            let says = match says {
                NameView::Anonymous => NameView::Anonymous,
                NameView::Str(p, s) => NameView::Str(*p, &s[..]),
                NameView::Num(p, i) => NameView::Num(*p, i.clone()),
            };
            Some((says, *hash))
        }
        fn level(&self, l: u32) -> Option<LevelNode> {
            self.levels.get(l as usize).copied()
        }
        fn expr(&self, e: u32) -> Option<ExprIn<'a, u32, u32, SmallVec<[u32; 4]>, u32>> {
            Some(match self.exprs.get(e as usize)? {
                View::BVar(i) => View::BVar(*i),
                View::FVar(()) => return None,
                View::MVar(n) => View::MVar(*n),
                View::Sort(l) => View::Sort(*l),
                View::Const(n, ls) => View::Const(*n, ls.iter().copied().collect()),
                View::App(f, a) => View::App(*f, *a),
                View::Lam(n, t, b, i) => View::Lam(*n, *t, *b, *i),
                View::Pi(n, t, b, i) => View::Pi(*n, *t, *b, *i),
                View::Let(n, t, v, b, i) => View::Let(*n, *t, *v, *b, *i),
                View::Nat(n) => View::Nat(n.clone()),
                View::Str(s) => View::Str(&s[..]),
                View::MData((), e) => View::MData((), *e),
                View::Proj(s, i, e) => View::Proj(*s, *i, *e),
            })
        }
    }

    /// The nodes of a store's names, levels and terms, whose parts are numbered as this one says.
    trait Nodes<T: Terms> {
        fn terms(&self) -> &T;
        fn name(&mut self, n: NameId) -> u32;
        fn level(&mut self, l: LevelId) -> u32;
        fn expr(&mut self, e: ExprId) -> u32;

        fn name_node(&mut self, n: NameId) -> NameNode {
            let says = match self.terms().name_view(n) {
                NameView::Anonymous => NameView::Anonymous,
                NameView::Str(p, s) => {
                    let s = self.terms().str(s).into();
                    NameView::Str(self.name(p), s)
                }
                NameView::Num(p, i @ (NameNumber::Small(_) | NameNumber::Big(_))) => {
                    let limbs = self.terms().name_number_limbs(i).to_vec();
                    NameView::Num(self.name(p), Number::from(&Natural::from_limbs(limbs)))
                }
            };
            (says, self.terms().name_hash(n))
        }

        fn level_node(&mut self, l: LevelId) -> LevelNode {
            match self.terms().level_view(l) {
                LevelView::Zero => LevelView::Zero,
                LevelView::Succ(a) => LevelView::Succ(self.level(a)),
                LevelView::Max(a, b) => LevelView::Max(self.level(a), self.level(b)),
                LevelView::IMax(a, b) => LevelView::IMax(self.level(a), self.level(b)),
                LevelView::Param(n) => LevelView::Param(self.name(n)),
                LevelView::MVar(n) => LevelView::MVar(self.name(n)),
            }
        }

        fn expr_node(&mut self, e: ExprId) -> ExprNode {
            match self.terms().expr_view(e) {
                ExprView::BVar(i) => View::BVar(i),
                ExprView::FVar(_) => View::FVar(()),
                ExprView::MVar(n) => View::MVar(self.name(n)),
                ExprView::Sort(l) => View::Sort(self.level(l)),
                ExprView::Const(n, ls) => {
                    let ls = self.terms().levels(ls).to_vec();
                    let ls = ls.into_iter().map(|l| self.level(l)).collect();
                    View::Const(self.name(n), ls)
                }
                ExprView::App(f, a) => View::App(self.expr(f), self.expr(a)),
                ExprView::Lam(n, t, b, i) => View::Lam(self.name(n), self.expr(t), self.expr(b), i),
                ExprView::Pi(n, t, b, i) => View::Pi(self.name(n), self.expr(t), self.expr(b), i),
                ExprView::Let(n, t, v, b, i) => {
                    let (t, v, b) = (self.expr(t), self.expr(v), self.expr(b));
                    View::Let(self.name(n), t, v, b, i)
                }
                ExprView::Nat(NatValue::Small(n)) => View::Nat(Number::Small(n)),
                ExprView::Nat(NatValue::Big(n)) => View::Nat(Number::from(self.terms().nat(n))),
                ExprView::Str(s) => View::Str(self.terms().str(s).into()),
                ExprView::MData(_, e) => View::MData((), self.expr(e)),
                ExprView::Proj(s, i, e) => View::Proj(self.name(s), i, self.expr(e)),
            }
        }
    }

    /// Each by the number that the store has for it.
    struct Own<'t, T>(&'t T);

    impl<T: Terms> Nodes<T> for Own<'_, T> {
        fn terms(&self) -> &T {
            self.0
        }
        fn name(&mut self, n: NameId) -> u32 {
            n.0
        }
        fn level(&mut self, l: LevelId) -> u32 {
            l.0
        }
        fn expr(&mut self, e: ExprId) -> u32 {
            e.0
        }
    }

    /// Makes objects of a store's terms, their parts first: one that's made already is taken again, or now and then made once more.
    struct Copying<'t, 'r, T> {
        t: &'t T,
        r: &'r mut Random,
        to: Objects,
        names: FxHashMap<NameId, u32>,
        levels: FxHashMap<LevelId, u32>,
        exprs: FxHashMap<ExprId, u32>,
    }

    fn place<T>(all: &mut Vec<T>, one: T) -> u32 {
        all.push(one);
        u32::try_from(all.len() - 1).expect("few")
    }

    impl<T: Terms> Nodes<T> for Copying<'_, '_, T> {
        fn terms(&self) -> &T {
            self.t
        }
        fn name(&mut self, n: NameId) -> u32 {
            if let Some(&at) = self.names.get(&n).filter(|_| !self.r.chance(1, 9)) {
                return at;
            }
            let node = self.name_node(n);
            let at = place(&mut self.to.names, node);
            self.names.insert(n, at);
            at
        }
        fn level(&mut self, l: LevelId) -> u32 {
            if let Some(&at) = self.levels.get(&l).filter(|_| !self.r.chance(1, 9)) {
                return at;
            }
            let node = self.level_node(l);
            let at = place(&mut self.to.levels, node);
            self.levels.insert(l, at);
            at
        }
        fn expr(&mut self, e: ExprId) -> u32 {
            if let Some(&at) = self.exprs.get(&e).filter(|_| !self.r.chance(1, 9)) {
                return at;
            }
            let node = self.expr_node(e);
            let at = place(&mut self.to.exprs, node);
            self.exprs.insert(e, at);
            at
        }
    }

    /// Objects that are the constant `c`.
    fn copied(t: &impl Terms, r: &mut Random, c: &ConstantInfo) -> (Objects, Theirs) {
        let mut copying = Copying {
            t,
            r,
            to: Objects::default(),
            names: FxHashMap::default(),
            levels: FxHashMap::default(),
            exprs: FxHashMap::default(),
        };
        let Ok(there) = c.clone().map(&mut Numbered(&mut copying, PhantomData));
        (copying.to, there)
    }

    /// A constant's names and terms by these numbers.
    struct Numbered<'n, N, T>(&'n mut N, PhantomData<T>);

    impl<T: Terms, N: Nodes<T>> Parts<NameId, ExprId, u32> for Numbered<'_, N, T> {
        type Name = u32;
        type Expr = u32;
        type Count = u32;
        type Error = Infallible;
        fn name(&mut self, n: NameId) -> Result<u32, Infallible> {
            Ok(self.0.name(n))
        }
        fn expr(&mut self, e: ExprId) -> Result<u32, Infallible> {
            Ok(self.0.expr(e))
        }
        fn count(&mut self, c: u32, _: &'static str) -> Result<u32, Infallible> {
            Ok(c)
        }
    }

    impl Objects {
        /// Another node in the place of one of these: with another label, or with another object for a part, which can be one that says
        /// the same, or one that has this one for a part.
        fn change(&mut self, r: &mut Random) {
            let (names, levels) = (self.names.len(), self.levels.len());
            let exprs = self.exprs.len();
            let any = |r: &mut Random, n: usize| u32::try_from(r.below(n)).expect("few");
            let of = r.below(names + levels + exprs);
            if of < names {
                let (says, hash) = &mut self.names[of];
                match (r.below(3u8), says) {
                    (0, _) => *hash ^= 1 << r.below(64u32),
                    (1, NameView::Str(p, _) | NameView::Num(p, _)) => *p = any(r, names),
                    (_, NameView::Str(_, s)) => s.push(b'x'),
                    (_, NameView::Num(_, i @ Number::Small(_))) => {
                        *i = Number::Big(vec![7, 1].into());
                    }
                    (_, says) => *says = NameView::Str(any(r, names), b"Nat".into()),
                }
                return;
            }
            if let Some(l) = of.checked_sub(names).filter(|&l| l < levels) {
                let (a, b) = (any(r, levels), any(r, levels));
                self.levels[l] = match (r.below(4u8), self.levels[l]) {
                    (0, LevelView::Max(a, b)) => LevelView::IMax(a, b),
                    (0, LevelView::Param(n)) => LevelView::MVar(n),
                    (1, LevelView::Max(x, _)) => LevelView::Max(x, b),
                    (1, LevelView::IMax(_, y)) => LevelView::IMax(a, y),
                    (_, LevelView::Param(_)) => LevelView::Param(any(r, names)),
                    (2, _) => LevelView::Zero,
                    _ => LevelView::Succ(a),
                };
                return;
            }
            let e = &mut self.exprs[of - names - levels];
            let info = *r.pick(&[BinderInfo::Default, BinderInfo::InstImplicit]);
            match (r.below(6u8), e) {
                (5, e) if r.chance(1, 4) => *e = View::FVar(()),
                (5, e) => *e = View::MData((), any(r, exprs)),
                (0 | 1, View::App(f, _)) => *f = any(r, exprs),
                (_, View::App(_, a)) => *a = any(r, exprs),
                (0, View::Lam(n, ..) | View::Pi(n, ..) | View::Let(n, ..)) => *n = any(r, names),
                (1, View::Lam(.., i) | View::Pi(.., i)) => *i = info,
                (1, View::Let(.., i)) => *i = !*i,
                (2, View::Lam(_, t, ..) | View::Pi(_, t, ..) | View::Let(_, t, ..)) => {
                    *t = any(r, exprs);
                }
                (3, View::Let(_, _, v, ..)) => *v = any(r, exprs),
                (4, View::Lam(n, t, b, i)) => {
                    let pi = View::Pi(*n, *t, *b, *i);
                    self.exprs[of - names - levels] = pi;
                }
                (_, View::Lam(_, _, b, _) | View::Pi(_, _, b, _) | View::Let(.., b, _)) => {
                    *b = any(r, exprs);
                }
                (0 | 1, View::Const(_, ls)) => drop(ls.pop()),
                (2, View::Const(_, ls)) => ls.iter_mut().for_each(|l| *l = any(r, levels)),
                (_, View::Const(n, _) | View::MVar(n)) => *n = any(r, names),
                (_, View::BVar(i)) => *i += 1,
                (_, View::Sort(l)) => *l = any(r, levels),
                (0 | 1, View::Nat(n)) => *n = Number::Small(5),
                (_, View::Nat(n)) => *n = Number::Big(vec![5, 1].into()),
                (_, View::Str(s)) => s.push(b'x'),
                (0, View::Proj(s, ..)) => *s = any(r, names),
                (1, View::Proj(_, i, _)) => *i += 1,
                (_, View::MData((), e) | View::Proj(.., e)) => *e = any(r, exprs),
                (_, e @ View::FVar(())) => *e = View::BVar(0),
            }
        }
    }

    /// What a store has of each kind, all parts of what's there among it.
    struct Made {
        names: Vec<NameId>,
        levels: Vec<LevelId>,
        exprs: Vec<ExprId>,
    }

    /// Names, levels and terms at random, each made of those before it.
    fn made(b: &mut impl TermsMut, r: &mut Random) -> Made {
        let mut names = vec![NameId::ANONYMOUS];
        for _ in 0..12 {
            let p = *r.pick(&names);
            names.push(match r.below(6u8) {
                0 => b.mk_name_num(p, r.below(3)),
                1 => b.mk_name_num(p, r.bits()),
                2 => b.mk_name_num_of_limbs(p, &[r.below(2), 1 + r.below(2)]),
                _ => b.mk_name_str(p, r.pick(&["a", "b", "Nat", "αβ", ""])),
            });
        }
        let mut levels = vec![LevelId::ZERO];
        for _ in 0..10 {
            let (u, v) = (*r.pick(&levels), *r.pick(&levels));
            let n = *r.pick(&names);
            levels.push(b.intern_level(match r.below(6u8) {
                0 => LevelView::Succ(u),
                1 | 2 => LevelView::Max(u, v),
                3 => LevelView::IMax(u, v),
                4 => LevelView::Param(n),
                _ => LevelView::MVar(n),
            }));
        }
        let mdata = b.intern_mdata(KVMap::default());
        let mut exprs = Vec::new();
        for i in 0..40 {
            let n = *r.pick(&names);
            // (of the last ones more often than of those before)
            let from = i - i.min([9, 40][r.below(2usize)]);
            let mut e = || *r.pick(&exprs[from..]);
            let (x, y, z) = if i < 4 {
                (ExprId::NONE, ExprId::NONE, ExprId::NONE)
            } else {
                (e(), e(), e())
            };
            let info = |r: &mut Random| BinderInfo::from_u8(r.below(4)).expect("one of the four");
            let kind = if i < 4 { r.below(7u8) } else { r.below(16u8) };
            exprs.push(match kind {
                0 => b.mk_bvar(r.below(3)),
                1 => b.intern_expr(ExprView::MVar(n)),
                2 => b.mk_sort(*r.pick(&levels)),
                3 => {
                    let ls: Vec<LevelId> = (0..r.below(4u8)).map(|_| *r.pick(&levels)).collect();
                    let ls = b.intern_levels(&ls);
                    b.mk_const(n, ls)
                }
                4 => {
                    let n = [r.below(9), r.bits()][r.below(2usize)];
                    b.mk_nat_lit(&Natural::from(n))
                }
                5 => b.mk_nat_lit(&Natural::from_limbs(vec![r.below(2), r.below(2), 1])),
                6 => {
                    let s = b.intern_str(r.pick(&["", "a", "a\0b", "λ"]));
                    b.intern_expr(ExprView::Str(s))
                }
                7..=10 => b.mk_app(x, y),
                11 => {
                    let i = info(r);
                    b.mk_lam(n, x, y, i)
                }
                12 => {
                    let i = info(r);
                    b.mk_pi(n, x, y, i)
                }
                13 => b.intern_expr(ExprView::Let(n, x, y, z, r.chance(1, 2))),
                14 => b.intern_expr(ExprView::MData(mdata, x)),
                _ => b.intern_expr(ExprView::Proj(n, r.below(3), x)),
            });
        }
        Made {
            names,
            levels,
            exprs,
        }
    }

    impl Made {
        fn some(&self, r: &mut Random) -> Vec<NameId> {
            (0..r.below(4u8)).map(|_| *r.pick(&self.names)).collect()
        }

        fn constant(&self, r: &mut Random) -> ConstantInfo {
            let expr = |r: &mut Random| *r.pick(&self.exprs[20..]);
            let cval = ConstantVal {
                name: *r.pick(&self.names),
                level_params: self.some(r),
                ty: expr(r),
            };
            let (all, value) = (self.some(r), expr(r));
            let mut n = || r.below(3);
            let [a, b, c, d] = [n(), n(), n(), n()];
            let [is_unsafe, x, y] = [r.chance(1, 2), r.chance(1, 2), r.chance(1, 2)];
            // (those that an axiom can stand for more often)
            match [1, 2, 3, r.below(8u8), r.below(8)][r.below(5usize)] {
                0 => ConstantInfo::Axiom(AxiomVal { cval, is_unsafe }),
                1 => ConstantInfo::Defn(DefinitionVal {
                    cval,
                    value,
                    hints: match r.below(4u8) {
                        0 => ReducibilityHints::Opaque,
                        1 => ReducibilityHints::Abbrev,
                        _ => ReducibilityHints::Regular(a),
                    },
                    safety: DefinitionSafety::from_u8(r.below(3)).expect("one of the three"),
                    all,
                }),
                2 => ConstantInfo::Thm(TheoremVal { cval, value, all }),
                3 => ConstantInfo::Opaque(OpaqueVal {
                    cval,
                    value,
                    is_unsafe,
                    all,
                }),
                4 => ConstantInfo::Quot(QuotVal {
                    cval,
                    kind: QuotKind::from_u8(r.below(4)).expect("one of the four"),
                }),
                5 => ConstantInfo::Induct(InductiveVal {
                    cval,
                    num_params: a,
                    num_indices: b,
                    all,
                    ctors: self.some(r),
                    num_nested: c,
                    is_rec: x,
                    is_unsafe,
                    is_reflexive: y,
                }),
                6 => ConstantInfo::Ctor(ConstructorVal {
                    cval,
                    induct: *r.pick(&self.names),
                    cidx: a,
                    num_params: b,
                    num_fields: c,
                    is_unsafe,
                }),
                _ => ConstantInfo::Rec(RecursorVal {
                    cval,
                    all,
                    num_params: a,
                    num_indices: b,
                    num_motives: c,
                    num_minors: d,
                    rules: (0..r.below(3u8))
                        .map(|i| RecursorRule {
                            ctor: *r.pick(&self.names),
                            nfields: i.into(),
                            rhs: expr(r),
                        })
                        .collect(),
                    k: x,
                    is_unsafe,
                }),
            }
        }
    }

    /// `c` with one thing another: a name, a term or a count, a flag, the length of a list, or its kind.
    fn another(made: &Made, r: &mut Random, c: &ConstantInfo) -> ConstantInfo {
        struct One<'m>(&'m Made, usize, u64);
        impl Parts<NameId, ExprId, u32> for One<'_> {
            type Name = NameId;
            type Expr = ExprId;
            type Count = u32;
            type Error = Infallible;
            fn name(&mut self, n: NameId) -> Result<NameId, Infallible> {
                let is_it = self.here();
                Ok(if is_it {
                    *Random::new(self.2).pick(&self.0.names)
                } else {
                    n
                })
            }
            fn expr(&mut self, e: ExprId) -> Result<ExprId, Infallible> {
                let is_it = self.here();
                Ok(if is_it {
                    *Random::new(self.2).pick(&self.0.exprs)
                } else {
                    e
                })
            }
            fn count(&mut self, c: u32, _: &'static str) -> Result<u32, Infallible> {
                Ok(c + u32::from(self.here()))
            }
        }
        impl One<'_> {
            fn here(&mut self) -> bool {
                self.1 = self.1.wrapping_sub(1);
                self.1 == usize::MAX
            }
        }
        let mut c = c.clone();
        let of = r.below(4u8);
        if of == 0 {
            let Ok(c) = c.map(&mut One(made, r.below(8), r.bits()));
            return c;
        }
        let of_kind = |cval: ConstantVal<NameId, ExprId>, value, all, r: &mut Random| {
            let is_unsafe = r.chance(1, 2);
            match r.below(3u8) {
                0 => ConstantInfo::Axiom(AxiomVal { cval, is_unsafe }),
                1 => ConstantInfo::Thm(TheoremVal { cval, value, all }),
                _ => ConstantInfo::Opaque(OpaqueVal {
                    cval,
                    value,
                    is_unsafe,
                    all,
                }),
            }
        };
        let which = r.below(4usize);
        match (of, &mut c) {
            (
                1,
                ConstantInfo::Defn(DefinitionVal {
                    cval, value, all, ..
                }),
            )
            | (1, ConstantInfo::Thm(TheoremVal { cval, value, all }))
            | (
                1,
                ConstantInfo::Opaque(OpaqueVal {
                    cval, value, all, ..
                }),
            ) => {
                return of_kind(cval.clone(), *value, all.clone(), r);
            }
            (2, ConstantInfo::Defn(DefinitionVal { all, .. }))
            | (2, ConstantInfo::Thm(TheoremVal { all, .. }))
            | (2, ConstantInfo::Opaque(OpaqueVal { all, .. }))
            | (2, ConstantInfo::Rec(RecursorVal { all, .. })) => drop(all.pop()),
            (2, ConstantInfo::Induct(v)) => drop([&mut v.all, &mut v.ctors][which / 2].pop()),
            (_, ConstantInfo::Axiom(AxiomVal { is_unsafe, .. }))
            | (_, ConstantInfo::Opaque(OpaqueVal { is_unsafe, .. }))
            | (_, ConstantInfo::Ctor(ConstructorVal { is_unsafe, .. })) => *is_unsafe = !*is_unsafe,
            (_, ConstantInfo::Defn(v)) => match which {
                0 => v.safety = DefinitionSafety::from_u8(r.below(3)).expect("one of the three"),
                1 => v.hints = ReducibilityHints::Regular(256),
                2 => v.hints = ReducibilityHints::Abbrev,
                _ => v.hints = ReducibilityHints::Opaque,
            },
            (_, ConstantInfo::Thm(v)) => drop(v.cval.level_params.pop()),
            (_, ConstantInfo::Quot(v)) => {
                v.kind = QuotKind::from_u8(r.below(4)).expect("one of the four");
            }
            (_, ConstantInfo::Induct(v)) => match which {
                0 => v.is_rec = !v.is_rec,
                1 => v.is_unsafe = !v.is_unsafe,
                _ => v.is_reflexive = !v.is_reflexive,
            },
            (_, ConstantInfo::Rec(v)) => match which {
                0 => v.k = !v.k,
                1 => v.is_unsafe = !v.is_unsafe,
                _ => drop(v.rules.pop()),
            },
        }
        c
    }

    fn list(of: impl IntoIterator<Item = impl Display>) -> String {
        of.into_iter()
            .fold(String::new(), |all, x| format!("{all} {x}"))
    }

    fn digits(n: &Number<'_>) -> (bool, String) {
        match n {
            Number::Small(n) => (true, format!(" {n}")),
            Number::Big(limbs) => (false, list(limbs.iter())),
        }
    }

    fn name_said((says, hash): &NameNode) -> String {
        match says {
            NameView::Anonymous => "anonymous".into(),
            NameView::Str(p, s) => format!("str {hash} n{p}{}", list(s)),
            NameView::Num(p, i) => {
                let (small, i) = digits(i);
                format!("{} {hash} n{p}{i}", if small { "num" } else { "big" })
            }
        }
    }

    fn level_said(says: &LevelNode) -> String {
        match says {
            LevelView::Zero => "zero".into(),
            LevelView::Succ(a) => format!("succ l{a}"),
            LevelView::Max(a, b) => format!("max l{a} l{b}"),
            LevelView::IMax(a, b) => format!("imax l{a} l{b}"),
            LevelView::Param(n) => format!("param n{n}"),
            LevelView::MVar(n) => format!("lmvar n{n}"),
        }
    }

    /// `None`: nothing is said by it.
    fn expr_said(says: &ExprNode) -> Option<String> {
        Some(match says {
            View::FVar(()) => return None,
            View::BVar(i) => format!("bvar {i}"),
            View::MVar(n) => format!("mvar n{n}"),
            View::Sort(l) => format!("sort l{l}"),
            View::Const(n, ls) => format!("const n{n}{}", list(ls.iter().map(|l| format!("l{l}")))),
            View::App(f, a) => format!("app e{f} e{a}"),
            View::Lam(n, t, b, i) => format!("lam {} e{t} e{b} n{n}", *i as u8),
            View::Pi(n, t, b, i) => format!("pi {} e{t} e{b} n{n}", *i as u8),
            View::Let(n, t, v, b, i) => format!("let {} e{t} e{v} e{b} n{n}", u8::from(*i)),
            View::Nat(n) => {
                let (small, n) = digits(n);
                format!("{}{n}", if small { "nat" } else { "bignat" })
            }
            View::Str(s) => format!("text{}", list(s)),
            View::MData((), e) => format!("mdata e{e}"),
            View::Proj(s, i, e) => format!("proj {i} e{e} n{s}"),
        })
    }

    /// `c` as `proofs/kernel-said/Tie.lean` reads it.
    fn constant_said(c: &Theirs) -> String {
        /// Its parts in their order, names and terms together.
        #[derive(Default)]
        struct Told {
            parts: String,
            counts: String,
            value: String,
        }
        impl Parts<u32, u32, u32> for Told {
            type Name = ();
            type Expr = ();
            type Count = ();
            type Error = std::fmt::Error;
            fn name(&mut self, n: u32) -> std::fmt::Result {
                write!(self.parts, " n{n}")
            }
            fn expr(&mut self, e: u32) -> std::fmt::Result {
                write!(self.parts, " e{e}")
            }
            fn value(&mut self, e: u32, _: Valued) -> std::fmt::Result {
                write!(self.value, " e{e}")
            }
            fn count(&mut self, c: u32, _: &'static str) -> std::fmt::Result {
                write!(self.counts, " {c}")
            }
        }
        let mut told = Told::default();
        let shape = c.clone().map(&mut told).expect("a string");
        let (flags, lists) = flags(&shape);
        let Told {
            parts,
            counts,
            value,
        } = told;
        format!(
            "{} /{} /{counts} /{parts} /{value}",
            list(flags),
            list(lists)
        )
    }

    fn text_said(text: &Text, names: &[u32], exprs: &[u32]) -> String {
        let ([a, b], [n, l, e]) = (text.ends, text.counts);
        let parts = names.iter().map(|n| format!("n{n}"));
        let parts = list(parts.chain(exprs.iter().map(|e| format!("e{e}"))));
        let part = |count: u32, bytes: &[u8]| format!("/ {count}{} ", list(bytes));
        let all = [
            part(n, &text.bytes[..a]),
            part(l, &text.bytes[a..b]),
            part(e, &text.bytes[b..]),
        ];
        format!("{parts} {}", all.concat())
    }

    /// spec 014 FR98, spec 006 FR19: what the kernel keeps of a constant, and what it answers about objects that are held against that, is
    /// what `proofs/kernel-said` proves right: a yes exactly for the objects that stand for the very names, levels and terms that the kernel
    /// read, or for the axiom that stands for them where a value isn't shown. The proof holds in stock Lean, on its three axioms. Its model
    /// keeps the same bytes as this code, and gives the same answers, for constants of each kind made at random, about copies that share
    /// otherwise than the kernel's terms, and about copies in which a node, a flag, a count or a list is another.
    #[test]
    fn the_text_is_the_proved_one() {
        let mut trace = String::new();
        // how often each question has which answer
        let mut answers = [[0; 2]; 2];
        for case in 0..40 {
            let r = &mut Random::of_case(98, case);
            let store = Store::new();
            let mut b = store.builder();
            let all = made(&mut b, r);
            trace += "store\n";
            let mut own = Own(&b);
            for &n in &all.names {
                let _ = writeln!(trace, "is n{} {}", n.0, name_said(&own.name_node(n)));
            }
            for &l in &all.levels {
                let _ = writeln!(trace, "is l{} {}", l.0, level_said(&own.level_node(l)));
            }
            for &e in &all.exprs {
                let says = expr_said(&own.expr_node(e)).expect("no free variable");
                let _ = writeln!(trace, "is e{} {says}", e.0);
            }
            for _ in 0..16 {
                let c = all.constant(r);
                let Ok(theirs) = c.clone().map(&mut Numbered(&mut own, PhantomData));
                let _ = writeln!(trace, "constant {}", constant_said(&theirs));
                let (_, said) = Fingerprints::default().keeping(&b, &|_| None, &c);
                let said = said.expect("a text");
                let (names, exprs) = (&said.parts.names[..], &said.parts.exprs[..]);
                let _ = writeln!(
                    trace,
                    "statement {}",
                    text_said(&said.statement, names, exprs)
                );
                match &said.value {
                    None => trace += "novalue\n",
                    Some(v) => {
                        let _ = writeln!(trace, "value {}", text_said(v, &[], &[v.counts[2]]));
                    }
                }
                for i in 0..24 {
                    let mut d = c.clone();
                    if i % 2 == 1 {
                        let (cval, is_unsafe) = (c.cval().clone(), r.chance(1, 2));
                        d = ConstantInfo::Axiom(AxiomVal { cval, is_unsafe });
                    }
                    if i > 5 && r.chance(1, 2) {
                        d = another(&all, r, &d);
                    }
                    let (mut heap, there) = copied(&b, r, &d);
                    for _ in 0..[0, 0, 1, 1, 1, 2][r.below(6usize)] {
                        heap.change(r);
                    }
                    trace += "objects\n";
                    for (i, n) in heap.names.iter().enumerate() {
                        let _ = writeln!(trace, "at n{i} {}", name_said(n));
                    }
                    for (i, l) in heap.levels.iter().enumerate() {
                        let _ = writeln!(trace, "at l{i} {}", level_said(l));
                    }
                    for (i, e) in heap.exprs.iter().enumerate() {
                        if let Some(says) = expr_said(e) {
                            let _ = writeln!(trace, "at e{i} {says}");
                        }
                    }
                    let is = [
                        said.is_said(&&heap, there.clone()),
                        said.is_shown_by(&&heap, there.clone()),
                    ];
                    for (answers, is) in answers.iter_mut().zip(is) {
                        answers[usize::from(is)] += 1;
                    }
                    let [is_said, is_shown] = is.map(u8::from);
                    let there = constant_said(&there);
                    let _ = writeln!(trace, "ask {is_said} {is_shown} {there}");
                }
            }
        }
        let (theorems, said) = slean_test_env::tied("kernel-said", &trace);
        assert_eq!(theorems.len(), 2, "{theorems:?}");
        println!("{said}{answers:?}");
        assert!(said.ends_with("; 0 differ\n"), "{said}");
        assert!(answers.iter().flatten().all(|&n| n > 1_000), "{answers:?}");
    }

    /// spec 014 FR99: where a report on axioms goes from a constant by the text that is kept of it is where Lean goes (`CollectAxioms.collect`): to
    /// the constants that its type names, to those that its value does, each time as `Expr.getUsedConstants` has them, and to a type's constructors; from one of
    /// the quotient package nowhere. Lean's walk is written down here once more, over the kernel's own terms, for constants of each kind made at random.
    #[test]
    fn a_text_leads_where_lean_goes() {
        /// Names as texts, each with all that it's made of.
        struct Texts(Vec<String>);
        fn with(prefix: &str, part: &NameView<(), &[u8], Number<'_>>) -> String {
            match part {
                NameView::Anonymous => String::new(),
                NameView::Str((), s) => format!("{prefix} {s:?}"),
                NameView::Num((), i) => format!("{prefix} #{i:?}"),
            }
        }
        impl Names for Texts {
            type Name = usize;
            fn anonymous(&mut self) -> usize {
                0
            }
            fn name(&mut self, (n, _): NameIn<'_, usize>) -> Option<usize> {
                let (prefix, part) = match n {
                    NameView::Anonymous => return None,
                    NameView::Str(p, s) => (p, NameView::Str((), s)),
                    NameView::Num(p, i) => (p, NameView::Num((), i)),
                };
                self.0.push(with(&self.0[prefix], &part));
                Some(self.0.len() - 1)
            }
        }
        fn text(t: &impl Terms, n: NameId) -> String {
            match t.name_view(n) {
                NameView::Anonymous => String::new(),
                NameView::Str(p, s) => with(&text(t, p), &NameView::Str((), t.str(s).as_bytes())),
                NameView::Num(p, i) => {
                    let limbs = t.name_number_limbs(i).to_vec();
                    let i = Number::from(&Natural::from_limbs(limbs));
                    with(&text(t, p), &NameView::Num((), i))
                }
            }
        }
        /// `FoldConstsImpl.fold`
        struct Fold<'t, T>(&'t T, Vec<ExprId>, Vec<NameId>);
        impl<T: Terms> Fold<'_, T> {
            fn constant(&mut self, n: NameId) {
                if !self.2.contains(&n) {
                    self.2.push(n);
                }
            }
            fn visit(&mut self, e: ExprId) {
                if self.1.contains(&e) {
                    return;
                }
                self.1.push(e);
                match self.0.expr_view(e) {
                    ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => {
                        self.visit(d);
                        self.visit(b);
                    }
                    ExprView::MData(_, b) => self.visit(b),
                    ExprView::Let(_, t, v, b, _) => {
                        self.visit(t);
                        self.visit(v);
                        self.visit(b);
                    }
                    ExprView::App(f, a) => {
                        self.visit(f);
                        self.visit(a);
                    }
                    ExprView::Proj(s, _, b) => {
                        self.constant(s);
                        self.visit(b);
                    }
                    ExprView::Const(c, _) => self.constant(c),
                    _ => {}
                }
            }
        }
        fn used(t: &impl Terms, e: ExprId) -> Vec<NameId> {
            let mut fold = Fold(t, Vec::new(), Vec::new());
            fold.visit(e);
            fold.2
        }
        let mut most = 0;
        for case in 0..400 {
            let r = &mut Random::of_case(99, case);
            let store = Store::new();
            let mut b = store.builder();
            let all = made(&mut b, r);
            for _ in 0..16 {
                let c = all.constant(r);
                let mut goes_to = used(&b, c.cval().ty);
                match &c {
                    ConstantInfo::Quot(_) => goes_to.clear(),
                    ConstantInfo::Induct(v) => goes_to.extend(&v.ctors),
                    _ => goes_to.extend(c.value().into_iter().flat_map(|v| used(&b, v))),
                }
                let (_, said) = Fingerprints::default().keeping(&b, &|_| None, &c);
                let said = said.expect("a text");
                let mut texts = Texts(vec![String::new()]);
                let to = said.leads_to(&mut texts).expect("each has a text");
                let to: Vec<&String> = to.iter().map(|n| &texts.0[*n]).collect();
                let goes_to: Vec<String> = goes_to.iter().map(|n| text(&b, *n)).collect();
                assert_eq!(to, goes_to.iter().collect::<Vec<_>>(), "{c:?}");
                assert_eq!(said.is_axiom(), matches!(c, ConstantInfo::Axiom(_)));
                most = most.max(to.len());
            }
        }
        assert!(most > 5, "{most}");
    }

    /// spec 014 FR99: of a constant whose value was left out nobody can say from its text what that names.
    #[test]
    fn a_text_without_the_value_leads_nowhere() {
        let store = Store::new();
        let mut b = store.builder();
        let ty = b.mk_sort(LevelId::ZERO);
        let leads = |value| {
            let cval = ConstantVal {
                name: NameId::ANONYMOUS,
                level_params: vec![],
                ty,
            };
            let all = vec![];
            let c = ConstantInfo::Thm(TheoremVal { cval, value, all });
            let said = Fingerprints::default().keeping(&b, &|_| None, &c).1;
            said.expect("a text").leads_to(&mut Nobodys)
        };
        /// Names that nothing stands for.
        struct Nobodys;
        impl Names for Nobodys {
            type Name = ();
            fn anonymous(&mut self) {}
            fn name(&mut self, _: NameIn<'_, ()>) -> Option<()> {
                None
            }
        }
        assert_eq!(leads(ty), Some(vec![]));
        assert_eq!(leads(ExprId::NONE), None);
    }

    /// spec 014 FR98: nothing is kept of a constant that has something no object is compared with, a free variable or a field from 2^31 on:
    /// what a store has for either is no number of its own.
    #[test]
    fn nothing_is_kept_of_an_odd_constant() {
        let store = Store::new();
        let mut b = store.builder();
        let sort = b.mk_sort(LevelId::ZERO);
        let free = b.intern_expr(ExprView::FVar(FVarId(3)));
        let long = b.intern_expr(ExprView::Proj(NameId::ANONYMOUS, 1 << 31, sort));
        let short = b.intern_expr(ExprView::Proj(NameId::ANONYMOUS, 7, sort));
        let field = |i: u32| (i >= 1 << 31).then(|| (NatForm::Leans, vec![1 << 40]));
        let mut all = Fingerprints::default();
        let mut keeps = |ty, value| {
            let cval = ConstantVal {
                name: NameId::ANONYMOUS,
                level_params: vec![],
                ty,
            };
            let all_ = vec![];
            let c = ConstantInfo::Thm(TheoremVal {
                cval,
                value,
                all: all_,
            });
            all.keeping(&b, &field, &c).1.is_some()
        };
        let says = [
            (sort, short),
            (sort, long),
            (long, sort),
            (free, sort),
            (sort, free),
            (short, sort),
        ];
        let kept = says.map(|(ty, value)| keeps(ty, value));
        assert_eq!(kept, [true, false, false, false, false, true]);
    }
}
