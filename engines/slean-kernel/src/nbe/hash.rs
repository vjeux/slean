//! spec 014 FR87: the hash that finds the values of one term ([`Vk::key`]).
//!
//! A value is a term whose loose variables stand for its environment's values, and a check meets one
//! written term under as many environments as it has binders around it. The hash of a term is a sum over
//! its nodes, each times a factor for its place, so that a written term adds the same under every
//! environment but for its loose variables, and each of these its value's hash times the factors of its
//! places. [`Linear`] keeps both, and a closure's hash takes a step for each variable it reads instead of
//! a walk of its term. Universe levels that name a parameter add theirs like the variables, by the closure's
//! substitution.

use std::collections::BinaryHeap;

use rustc_hash::FxHashMap;
use slean_term::*;
use smallvec::SmallVec;

use super::Vk;
use super::slots::Slots;
use super::value::*;
use crate::error::R;

/// A term's hash and its height, one more than its higher part's. Terms of one hash are compared only when
/// they are as high, and each one's parts are lower than both: a comparison asks for the keys of lower
/// terms alone, so that it ends whatever terms a hash brings together.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Hash {
    pub sum: u32,
    pub height: u32,
}

impl Hash {
    /// Whether the term is higher than a height can say, so that its parts may not be lower.
    pub(super) fn too_high(self) -> bool {
        self.height == u32::MAX
    }

    /// Both in one word.
    pub(super) fn word(self) -> u64 {
        #[cfg(test)]
        if tests::ONE_HASH.with(|one| one.get()) {
            return u64::from(self.height) << 32;
        }
        u64::from(self.height) << 32 | u64::from(self.sum)
    }

    /// A part's hash more, at the place `p`.
    #[inline(always)]
    fn add(&mut self, p: Place, part: Hash) {
        self.sum = self.sum.wrapping_add(part.sum.wrapping_mul(p.f));
        self.height = self.height.max(p.way.saturating_add(part.height));
    }
}

/// The hash of a node's own.
#[inline(always)]
const fn own(sum: u32) -> Hash {
    Hash { sum, height: 0 }
}

// The kinds of leaves.
const SORT: u32 = 1;
const CONST: u32 = 2;
const NAT: u32 = 3;
const STR: u32 = 4;
const FVAR: u32 = 5;
const PROJ: u32 = 6;
const LEVEL: u32 = 7;
const LEVELS: u32 = 8;
const MAP: u32 = 9;

/// What a node adds, then the factors of its parts: odd numbers without a pattern.
const APP: [u32; 3] = [0x71a4_52c7, 0x9e37_79b1, 0x85eb_ca77];
const LAM: [u32; 3] = [0x2f0b_4c47, 0xc2b2_ae3d, 0x27d4_eb2f];
const PI: [u32; 3] = [0x6c8e_9cf5, 0x1656_67b1, 0xb529_7a4d];
const LET: [u32; 4] = [0x4cf5_ad43, 0x68e3_1da5, 0x1b87_3593, 0xe654_6b65];
const DATA: [u32; 2] = [0x38b3_4ae5, 0xa136_aaad];
const FIELD: u32 = 0x9f6d_62d7;
/// The leaf of a bound variable is this times [`UNDER`] for each binder between it and its own.
const BOUND: u32 = 0x7ed5_5d15;
const UNDER: u32 = 0x5bd1_e995;

/// What a factor, an odd number, times this is 1.
const fn inverse(f: u32) -> u32 {
    // Right in its last 3 bits, then in twice as many each time.
    let mut x = f;
    let mut bits = 3;
    while bits < 32 {
        x = x.wrapping_mul(2u32.wrapping_sub(f.wrapping_mul(x)));
        bits *= 2;
    }
    x
}
const _: () = assert!(UNDER.wrapping_mul(inverse(UNDER)) == 1);

/// The hash of a leaf of the kind `tag` that `a` and `b` tell apart.
#[inline(always)]
fn leaf(tag: u32, a: u64, b: u64) -> u32 {
    (mix2(a.wrapping_add(u64::from(tag) << 32), b) >> 32) as u32
}

/// The universe levels of a sort or of a use of a constant: a part of its leaf of their own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Univ {
    Sort(LevelId),
    Const(LevelsId),
}

impl Univ {
    #[inline(always)]
    fn leaf(self) -> u32 {
        match self {
            Univ::Sort(l) => leaf(LEVEL, u64::from(l.0), 0),
            Univ::Const(ls) => leaf(LEVELS, u64::from(ls.0), 0),
        }
    }
}

/// The leaf of the bound variable of index `i`.
#[inline(always)]
#[allow(clippy::indexing_slicing)] // the table's own loop
fn bound(i: u32) -> u32 {
    const NEAR: [u32; 16] = {
        let mut t = [BOUND; 16];
        let mut i = 1;
        while i < 16 {
            t[i] = t[i - 1].wrapping_mul(UNDER);
            i += 1;
        }
        t
    };
    match NEAR.get(i as usize) {
        Some(&h) => h,
        None => BOUND.wrapping_mul(UNDER.wrapping_pow(i)),
    }
}

/// A place in a term.
#[derive(Clone, Copy)]
struct Place {
    /// The binders around it.
    under: u32,
    /// The way down to it.
    way: u32,
    /// Its factor.
    f: u32,
    /// Its factor times [`UNDER`] for each binder around it.
    g: u32,
}

impl Place {
    /// The term's own.
    const ROOT: Place = Place {
        under: 0,
        way: 0,
        f: 1,
        g: 1,
    };

    /// The place of a part, of the factor `f`.
    #[inline(always)]
    fn part(self, f: u32) -> Place {
        Place {
            under: self.under,
            way: self.way + 1,
            f: self.f.wrapping_mul(f),
            g: self.g.wrapping_mul(f),
        }
    }

    /// The place of a binder's body, of the factor `f`.
    #[inline(always)]
    fn body(self, f: u32) -> Place {
        let p = self.part(f);
        Place {
            under: p.under + 1,
            g: p.g.wrapping_mul(UNDER),
            ..p
        }
    }
}

/// What the places of a loose variable of a written term add to the term's hash.
#[derive(Clone, Copy, Debug, Default)]
struct Var {
    /// Its index.
    i: u32,
    /// The places' [`Place::f`], added up: this times its value's hash, where the variable stands for a
    /// value.
    f: u32,
    /// Their [`Place::g`]: this times [`bound`] of its index, where a binder further out binds it.
    g: u32,
    /// The longest way down to one of them.
    way: u32,
}

/// What a written term leaves open to its closure.
#[derive(Clone, Copy, Debug)]
enum Open {
    Var(Var),
    /// Levels that name a parameter, and their places' [`Place::f`], added up.
    Univ(Univ, u32),
}

/// The hash of a written term but for what it leaves open, `open[first..first + n]` of [`Linears`].
#[derive(Clone, Copy, Debug)]
struct Linear {
    own: Hash,
    first: u32,
    n: u32,
}

/// The [`Linear`]s of the terms met, by the term: one another term took the place of is worked out again.
/// Those of the store's terms stay from one check to the next, as the terms do.
pub(super) struct Linears {
    slots: Slots<(u32, Linear), SLOTS>,
    open: Vec<Open>,
    /// Sums not in use.
    spare: Vec<Sum>,
}

const SLOTS: usize = 1 << 14;
const NO_LINEAR: (u32, Linear) = (
    u32::MAX,
    Linear {
        own: own(0),
        first: 0,
        n: 0,
    },
);
/// The [`Open`]s kept, past which all are dropped before the next term, and 4 times past which they are in
/// the middle of one.
const OPENS: usize = 1 << 18;
/// The range of loose variables of a binder whose sum is kept whenever it is read.
const FEW: u32 = 32;
/// How many steps after the last sum kept that of the next part is, one that is no such binder: a part met
/// again is then read again no further than to the next ones kept. (A term's parts are shared, and reading
/// them whole at each use takes a time exponential in its depth; and a term that grows by one part at a time,
/// a proof by `Eq.trans` step after step, would be read to its end at each step.)
///
/// As many as the part has loose variables, if these are more: `n` terms under `n` binders can have `n²` of
/// them in all, and to keep these takes no more steps than the reading did.
const KEPT_EACH: u32 = 32;

impl Linears {
    pub(super) fn new() -> Linears {
        Linears {
            slots: Slots::new(NO_LINEAR),
            open: Vec::new(),
            spare: Vec::new(),
        }
    }

    #[inline(always)]
    fn slot(e: ExprId) -> usize {
        (e.0.wrapping_mul(0x9e37_79b1) >> (32 - SLOTS.trailing_zeros())) as usize
    }

    #[inline(always)]
    fn get(&self, e: ExprId) -> Option<Linear> {
        let (of, l) = self.slots.get(Self::slot(e));
        (of == e.0).then_some(l)
    }

    fn put(&mut self, e: ExprId, s: &Sum) -> Linear {
        let first = self.open.len();
        self.open.extend(s.vars.iter().map(|&v| Open::Var(v)));
        self.open
            .extend(s.levels.iter().map(|&(l, f)| Open::Univ(l, f)));
        let l = Linear {
            own: s.own,
            first: first as u32,
            n: (self.open.len() - first) as u32,
        };
        if e.is_local() {
            self.slots.put(Self::slot(e), (e.0, l));
        } else {
            self.slots.keep(Self::slot(e), (e.0, l));
        }
        l
    }

    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // what a kept term leaves open is there
    fn open(&self, l: Linear) -> &[Open] {
        &self.open[l.first as usize..(l.first + l.n) as usize]
    }

    /// Drops them all.
    pub(super) fn clear(&mut self) {
        self.open.clear();
        self.slots.clear_all();
    }

    /// Drops those of the overlay's terms, whose ids are given out again.
    pub(super) fn forget(&mut self) {
        self.slots.clear();
        if self.open.capacity() > 2 * OPENS {
            self.open.shrink_to(OPENS);
        }
        self.spare.truncate(4);
    }

    pub(super) fn bytes(&self) -> usize {
        self.slots.bytes() + self.open.capacity() * std::mem::size_of::<Open>()
    }
}

/// The levels before that new ones are looked for among: a term's are the same few again and again.
const LEVELS_READ: usize = 8;

/// A term's hash as it is added up.
#[derive(Default)]
struct Sum {
    own: Hash,
    /// Its loose variables, in the order met.
    vars: Vec<Var>,
    /// By a variable's index, one more than its place in `vars`; 0 where it has none.
    at: Vec<u32>,
    /// Its levels that name a parameter, and their factors.
    levels: Vec<(Univ, u32)>,
}

impl Sum {
    /// Adds a part at `p`, of the hash `own` but for what it leaves `open`.
    #[inline(always)]
    fn add(&mut self, p: Place, own: Hash, open: &[Open]) {
        self.own.add(p, own);
        for &x in open {
            match x {
                Open::Var(v) => self.var(p, v),
                Open::Univ(l, f) => self.univ(l, f.wrapping_mul(p.f)),
            }
        }
    }

    /// Adds levels at places whose factors add up to `f`.
    #[inline(always)]
    fn univ(&mut self, l: Univ, f: u32) {
        let mut last = self.levels.iter_mut().rev().take(LEVELS_READ);
        match last.find(|x| x.0 == l) {
            Some(x) => x.1 = x.1.wrapping_add(f),
            None => self.levels.push((l, f)),
        }
    }

    /// Makes one of each of its levels.
    fn merge_levels(&mut self) {
        // As few were each looked for among all the others.
        if self.levels.len() > LEVELS_READ {
            self.levels.sort_unstable();
            self.levels.dedup_by(|b, a| {
                let same = a.0 == b.0;
                if same {
                    a.1 = a.1.wrapping_add(b.1);
                }
                same
            });
        }
    }

    /// Adds the variable `v.i` of the part at `p`, its places those of `v`.
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // `at` holds places of `vars`
    fn var(&mut self, p: Place, v: Var) {
        let Some(i) = v.i.checked_sub(p.under) else {
            // One of the term's own binders'.
            let sum = v.g.wrapping_mul(bound(v.i));
            self.own.add(p, Hash { sum, height: v.way });
            return;
        };
        let k = i as usize;
        if k >= self.at.len() {
            self.at.resize(k + 1, 0);
        }
        if self.at[k] == 0 {
            self.vars.push(Var {
                i,
                ..Var::default()
            });
            self.at[k] = self.vars.len() as u32;
        }
        let s = &mut self.vars[self.at[k] as usize - 1];
        s.f = s.f.wrapping_add(v.f.wrapping_mul(p.f));
        s.g = s.g.wrapping_add(v.g.wrapping_mul(p.g));
        s.way = s.way.max(p.way.saturating_add(v.way));
    }

    /// The same one for another term, but the room of one of very many variables.
    #[allow(clippy::indexing_slicing)] // `at` has a place for each of `vars`
    fn emptied(mut self) -> Option<Sum> {
        for v in self.vars.drain(..) {
            self.at[v.i as usize] = 0;
        }
        self.levels.clear();
        self.own = own(0);
        (self.at.len() <= 1 << 10).then_some(self)
    }
}

/// A type or `let` the checker made, one of a chain of these each under the one before ([`Vk::hash_of_bound`]).
struct Bound {
    v: V,
    /// Its binder's variable; none where nothing names it.
    x: V,
    /// The place of what is under the binder, in the whole.
    under: Place,
    /// The [`Place::f`] and the [`Place::g`] of the variable's places there, each added up.
    f: u32,
    g: u32,
}

/// The parts read of a term.
struct Parts {
    /// The steps since the last sum of one of them was kept: one for each part read, and one for each thing a
    /// kept one leaves open.
    steps: u32,
    /// How many there are before the next one is kept ([`KEPT_EACH`]).
    due: u32,
    /// Those kept, for one whose place in the table another took.
    kept: FxHashMap<u32, Linear>,
}

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// Metadata's own: the same for all that holds syntax, whose place in the source does not count
    /// ([`Vk::metadata`]).
    fn data(&self, m: MDataId) -> Hash {
        let syntax = self.syntax_in(m);
        own(DATA[0].wrapping_add(leaf(
            MAP,
            if syntax { 0 } else { u64::from(m.0) },
            u64::from(syntax),
        )))
    }

    /// Adds what is written as `e` to `s`, at the place `p`.
    fn add_term(&mut self, mut e: ExprId, mut p: Place, s: &mut Sum, parts: &mut Parts) -> R<()> {
        self.guard()?;
        loop {
            let n = self.ex(e);
            let shape = n.shape();
            let binder = match shape {
                Shape::BVar(i) => {
                    let one = Var {
                        i,
                        f: 1,
                        g: 1,
                        way: 0,
                    };
                    s.var(p, one);
                    return Ok(());
                }
                Shape::Lam(..) | Shape::Pi(..) | Shape::Let(..) => true,
                Shape::App(..) | Shape::Proj(..) | Shape::MData(..) => false,
                _ => {
                    let (h, levels) = match shape {
                        Shape::Sort(l) => (leaf(SORT, 0, 0), Some(Univ::Sort(l))),
                        Shape::Const(c, ls) => {
                            (leaf(CONST, u64::from(c.0), 0), Some(Univ::Const(ls)))
                        }
                        Shape::NatSmall(n) => (leaf(NAT, n, 0), None),
                        Shape::NatBig(n) => (leaf(NAT, Self::big_hash(self.st.nat(n)), 1), None),
                        Shape::Str(t) => (leaf(STR, u64::from(t.0), 0), None),
                        // No declaration holds another one: it has no value.
                        _ => (0, None),
                    };
                    s.own.add(p, own(h));
                    match levels {
                        Some(l) if n.has_level_param() => s.univ(l, p.f),
                        Some(l) => s.own.add(p, own(l.leaf())),
                        None => {}
                    }
                    return Ok(());
                }
            };
            // A part whose sum is kept, or is worth keeping; the term itself is the one being added up.
            if p.way > 0 {
                let kept = self.linears.get(e);
                if let Some(l) = kept.or_else(|| parts.kept.get(&e.0).copied()) {
                    s.add(p, l.own, self.linears.open(l));
                    parts.steps = parts.steps.saturating_add(l.n);
                    return Ok(());
                }
                parts.steps = parts.steps.saturating_add(1);
                let range = n.loose_bvar_range();
                if parts.steps >= parts.due && parts.steps < range {
                    parts.due = self.count_support(e, &n);
                }
                if binder && range <= FEW || parts.steps >= parts.due {
                    return self.add_kept(e, p, s, parts);
                }
            }
            stat!(self.key_terms);
            // The last part in the loop, and an application's function in one of its own: neither a chain
            // of a million `Nat.succ` nor a million arguments take the stack.
            (e, p) = match shape {
                Shape::App(f, a) => {
                    s.own.add(p, own(APP[0]));
                    let (mut f, mut q) = (f, p.part(APP[1]));
                    while let Shape::App(g, b) = self.ex(f).shape()
                        && self.linears.get(f).is_none()
                    {
                        parts.steps = parts.steps.saturating_add(1);
                        stat!(self.key_terms);
                        s.own.add(q, own(APP[0]));
                        self.add_term(b, q.part(APP[2]), s, parts)?;
                        (f, q) = (g, q.part(APP[1]));
                    }
                    self.add_term(f, q, s, parts)?;
                    (a, p.part(APP[2]))
                }
                Shape::Lam(t, b) => {
                    s.own.add(p, own(LAM[0]));
                    self.add_term(t, p.part(LAM[1]), s, parts)?;
                    (b, p.body(LAM[2]))
                }
                Shape::Pi(t, b) => {
                    s.own.add(p, own(PI[0]));
                    self.add_term(t, p.part(PI[1]), s, parts)?;
                    (b, p.body(PI[2]))
                }
                Shape::Let(t, v) => {
                    s.own.add(p, own(LET[0]));
                    self.add_term(t, p.part(LET[1]), s, parts)?;
                    self.add_term(v, p.part(LET[2]), s, parts)?;
                    (self.st.let_body(e), p.body(LET[3]))
                }
                Shape::Proj(i, x) => {
                    let of = self.st.proj_struct(e);
                    s.own.add(p, own(leaf(PROJ, u64::from(of.0), u64::from(i))));
                    (x, p.part(FIELD))
                }
                Shape::MData(m, x) => {
                    s.own.add(p, self.data(m));
                    (x, p.part(DATA[1]))
                }
                _ => unreachable!("a leaf"),
            };
        }
    }

    /// [`Vk::add_term`] by a sum of the part's own, which is kept.
    fn add_kept(&mut self, e: ExprId, p: Place, s: &mut Sum, parts: &mut Parts) -> R<()> {
        (parts.steps, parts.due) = (0, KEPT_EACH);
        let part = self.sum_of(e, parts)?;
        s.own.add(p, part.own);
        part.vars.iter().for_each(|&v| s.var(p, v));
        let levels = part.levels.iter();
        levels.for_each(|&(l, f)| s.univ(l, f.wrapping_mul(p.f)));
        if self.linears.open.len() > 4 * OPENS {
            self.linears.clear();
            parts.kept.clear();
        }
        let l = self.linears.put(e, &part);
        parts.kept.insert(e.0, l);
        (parts.steps, parts.due) = (l.n, KEPT_EACH);
        self.linears.spare.extend(part.emptied());
        Ok(())
    }

    /// The sum of what is written as `e`, a term with parts.
    fn sum_of(&mut self, e: ExprId, parts: &mut Parts) -> R<Sum> {
        stat!(self.key_fixed);
        let mut s = self.linears.spare.pop().unwrap_or_default();
        self.add_term(e, Place::ROOT, &mut s, parts)?;
        s.merge_levels();
        Ok(s)
    }

    /// The hash of the closure of `e`, a binder or a `let`, but for what it leaves open; and that, apart from
    /// the table: a variable's value may be of terms not met yet.
    #[inline(always)]
    fn linear(&mut self, e: ExprId) -> R<(Hash, SmallVec<[Open; 8]>)> {
        let l = match self.linears.get(e) {
            Some(l) => l,
            None => self.new_linear(e)?,
        };
        Ok((l.own, SmallVec::from_slice(self.linears.open(l))))
    }

    #[inline(never)]
    fn new_linear(&mut self, e: ExprId) -> R<Linear> {
        if self.linears.open.len() > OPENS {
            self.linears.clear();
        }
        let mut parts = Parts {
            steps: 0,
            due: KEPT_EACH,
            kept: FxHashMap::default(),
        };
        let s = self.sum_of(e, &mut parts)?;
        let l = self.linears.put(e, &s);
        self.linears.spare.extend(s.emptied());
        Ok(l)
    }

    /// The hash of the term `v` stands for.
    #[inline]
    pub(super) fn hash_of(&mut self, v: V) -> R<Hash> {
        let n = self.node(v);
        Ok(own(match n.tag {
            Tag::Sort => leaf(SORT, 0, 0).wrapping_add(Univ::Sort(LevelId(n.a)).leaf()),
            Tag::Const => {
                let levels = Univ::Const(LevelsId(n.b)).leaf();
                leaf(CONST, u64::from(n.a), 0).wrapping_add(levels)
            }
            Tag::Nat => leaf(NAT, u64::from(n.a) | u64::from(n.b) << 32, 0),
            Tag::NatBig => {
                let h = self.big_hashes.get(n.a as usize).copied().unwrap_or(0);
                leaf(NAT, h, 1)
            }
            Tag::Str => leaf(STR, u64::from(n.a), 0),
            Tag::FVar => leaf(FVAR, u64::from(n.a), 0),
            _ => {
                return match self.hash_kept(v) {
                    Some(h) => Ok(h),
                    None => self.hash_of_parts(v),
                };
            }
        }))
    }

    /// The hash found of `v`, a value with parts.
    #[inline(always)]
    fn hash_kept(&self, v: V) -> Option<Hash> {
        (self.hashes.get(v.0 as usize).copied()).filter(|h| h.height != 0)
    }

    #[allow(clippy::indexing_slicing)] // `v` has a place
    fn keep_hash(&mut self, v: V, h: Hash) {
        let i = v.0 as usize;
        if self.hashes.len() <= i {
            self.hashes.resize(self.vals.len(), Hash::default());
        }
        self.hashes[i] = h;
    }

    #[inline(never)]
    fn hash_of_parts(&mut self, v: V) -> R<Hash> {
        self.guard()?;
        stat!(self.key_values);
        let n = self.node(v);
        let one = |mut h: Hash, f: u32, x: Hash| {
            h.add(Place::ROOT.part(f), x);
            h
        };
        let h = match n.tag {
            Tag::App => {
                let mut h = Hash::default();
                for p in self.parts(v, |k, p| k.hash_kept(p).is_some()) {
                    h = self.hash_of(self.part_before(p).unwrap_or(V::of_field(n.a)))?;
                    let args: SmallVec<[V; 32]> = SmallVec::from_slice(self.last_args(p));
                    for a in args {
                        let a = self.hash_of(a)?;
                        h = one(own(APP[0]), APP[1], h);
                        h.add(Place::ROOT.part(APP[2]), a);
                    }
                    self.keep_hash(p, h);
                }
                return Ok(h);
            }
            Tag::Proj => {
                let x = self.hash_of(V::of_field(n.c))?;
                one(own(leaf(PROJ, u64::from(n.a), u64::from(n.b))), FIELD, x)
            }
            Tag::MData => {
                let x = self.hash_of(V::of_field(n.c))?;
                one(self.data(MDataId(n.a)), DATA[1], x)
            }
            Tag::PiTyped | Tag::LetTyped => return self.hash_of_bound(v),
            _ => {
                let (mut h, open) = self.linear(ExprId(n.a))?;
                for x in open {
                    let part = match x {
                        Open::Var(x) => {
                            let v = self.env_get(EnvId::of_field(n.b), x.i)?;
                            let v = self.hash_of(v)?;
                            h.height = h.height.max(x.way.saturating_add(v.height));
                            v.sum.wrapping_mul(x.f)
                        }
                        Open::Univ(l, f) => {
                            let l = match l {
                                Univ::Sort(l) => Univ::Sort(self.subst_level(Sub(n.c), l)),
                                Univ::Const(l) => Univ::Const(self.subst_levels(Sub(n.c), l)),
                            };
                            l.leaf().wrapping_mul(f)
                        }
                    };
                    h.sum = h.sum.wrapping_add(part);
                }
                h
            }
        };
        self.keep_hash(v, h);
        Ok(h)
    }

    /// The hash of `v`, a type or `let` the checker made, whose binder's own variable stands in it. What is
    /// under the binder has a hash in which the variable is free, whose leaves are exchanged for bound ones.
    ///
    /// Such a value ends in another one most of the time, which is asked for too: each one's hash is made of
    /// the next one's, and the places of all their variables are found at once, in one pass over the values
    /// that name one of them, from the last made to the first: a value is made after its parts, so that each
    /// comes when the factors of all its places are added up.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened, and `bound` has places of `chain`
    fn hash_of_bound(&mut self, v: V) -> R<Hash> {
        let mut chain: SmallVec<[Bound; 8]> = SmallVec::new();
        // The values not read yet, with [`Place::f`] and [`Place::g`] of their places added up.
        let mut todo: BinaryHeap<(V, u32, u32)> = BinaryHeap::new();
        let (mut t, mut p) = (v, Place::ROOT);
        while self.hash_kept(t).is_none() {
            let n = self.node(t);
            let x = V::of_field(n.b);
            let mut part = |v: V, f: u32| {
                let p = p.part(f);
                todo.push((v, p.f, p.g));
            };
            let body = match n.tag {
                Tag::PiTyped => {
                    part(V::of_field(n.d), PI[1]);
                    PI[2]
                }
                Tag::LetTyped => {
                    let l = self.lctx[self.node(x).a as usize];
                    part(l.ty, LET[1]);
                    part(l.val, LET[2]);
                    LET[3]
                }
                _ => break,
            };
            p = p.body(body);
            chain.push(Bound {
                v: t,
                x,
                under: p,
                f: 0,
                g: 0,
            });
            t = V::of_field(n.c);
        }
        todo.push((t, p.f, p.g));
        let named = chain.iter().enumerate().filter(|(_, b)| !b.x.is_none());
        let mut bound: SmallVec<[(V, usize); 8]> = named.map(|(i, b)| (b.x, i)).collect();
        bound.sort_unstable();
        // A value names only variables made before it.
        let first = bound.first().map_or(V::NONE, |b| b.0);
        while let Some((v, mut f, mut g)) = todo.pop() {
            while let Some(&(w, x, y)) = todo.peek()
                && w == v
            {
                (f, g) = (f.wrapping_add(x), g.wrapping_add(y));
                todo.pop();
            }
            let n = self.node(v);
            if !n.open || v < first {
                continue;
            }
            let mut part = |x: u32, a: u32, b: u32| {
                todo.push((V::of_field(x), f.wrapping_mul(a), g.wrapping_mul(b)));
            };
            match n.tag {
                Tag::FVar => {
                    if let Ok(i) = bound.binary_search_by_key(&v, |b| b.0) {
                        let b = &mut chain[bound[i].1];
                        b.f = f.wrapping_mul(inverse(b.under.f));
                        b.g = g.wrapping_mul(inverse(b.under.g));
                    }
                }
                Tag::App => {
                    let mut k = 1u32;
                    for &a in self.last_args(v).iter().rev() {
                        part(a.0, k.wrapping_mul(APP[2]), k.wrapping_mul(APP[2]));
                        k = k.wrapping_mul(APP[1]);
                    }
                    let f = self.part_before(v).unwrap_or(V::of_field(n.a));
                    part(f.0, k, k);
                }
                Tag::Proj => part(n.c, FIELD, FIELD),
                Tag::MData => part(n.c, DATA[1], DATA[1]),
                Tag::PiTyped => {
                    part(n.d, PI[1], PI[1]);
                    part(n.c, PI[2], PI[2].wrapping_mul(UNDER));
                }
                Tag::LetTyped => {
                    let l = self.lctx[self.node(V::of_field(n.b)).a as usize];
                    part(l.ty.0, LET[1], LET[1]);
                    part(l.val.0, LET[2], LET[2]);
                    part(n.c, LET[3], LET[3].wrapping_mul(UNDER));
                }
                _ => {
                    let (_, open) = self.linear(ExprId(n.a))?;
                    for x in open {
                        if let Open::Var(x) = x {
                            let y = self.env_get(EnvId::of_field(n.b), x.i)?;
                            part(y.0, x.f, x.g);
                        }
                    }
                }
            }
        }
        let mut h = self.hash_of(t)?;
        for b in chain.into_iter().rev() {
            let n = self.node(b.v);
            if !b.x.is_none() {
                let free = leaf(FVAR, u64::from(self.node(b.x).a), 0);
                h.sum = h.sum.wrapping_sub(b.f.wrapping_mul(free));
                h.sum = h.sum.wrapping_add(b.g.wrapping_mul(BOUND));
            }
            let mut whole = Hash::default();
            let mut part = |f: u32, x: Hash| whole.add(Place::ROOT.part(f), x);
            if n.tag == Tag::PiTyped {
                part(PI[1], self.hash_of(V::of_field(n.d))?);
                part(PI[2], h);
                whole.sum = whole.sum.wrapping_add(PI[0]);
            } else {
                let l = self.lctx[self.node(b.x).a as usize];
                part(LET[1], self.hash_of(l.ty)?);
                part(LET[2], self.hash_of(l.val)?);
                part(LET[3], h);
                whole.sum = whole.sum.wrapping_add(LET[0]);
            }
            h = whole;
            self.keep_hash(b.v, h);
        }
        Ok(h)
    }
}

#[cfg(test)]
#[allow(clippy::indexing_slicing)] // tests index what they built
pub(super) mod tests {
    use super::super::same::{At, Kind, Leaf, Side, View};
    use super::super::{EnvId, Sub, Vk};
    use super::*;
    use slean_term::{BinderInfo, Builder, LevelId, LevelsId, NameId, Store, TermsMut};

    thread_local! {
        /// Whether every term has the same hash, but for its height.
        pub(in super::super) static ONE_HASH: std::cell::Cell<bool> =
            const { std::cell::Cell::new(false) };
    }

    thread_local! {
        /// The nodes [`read`] has read.
        static READ: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    /// The hash of a node that adds `k`, of its parts' by their factors.
    fn node(k: u32, parts: &[(u32, Hash)]) -> Hash {
        let mut h = own(k);
        for &(f, x) in parts {
            h.add(Place::ROOT.part(f), x);
        }
        h
    }

    /// The hash of the term at `x`, read node by node, as it is defined.
    fn read(w: &mut Vk<'_>, x: At, s: &mut Side, depth: u32) -> Hash {
        READ.with(|n| n.set(n.get() + 1));
        let x = w.resolve(x, s, depth).expect("a place");
        let under = |w: &mut Vk<'_>, t: At, x: V, s: &mut Side| {
            if x.is_none() {
                return read(w, t, s, depth + 1);
            }
            let outer = s.b.enter(x, depth);
            let h = read(w, t, s, depth + 1);
            s.b.leave(outer);
            h
        };
        match w.view(x, s, depth).expect("a node") {
            View::Leaf(l) => own(match l {
                Leaf::Bound(i) => (0..i).fold(BOUND, |h, _| h.wrapping_mul(UNDER)),
                Leaf::FVar(i) => leaf(FVAR, u64::from(i), 0),
                Leaf::Sort(l) => leaf(SORT, 0, 0).wrapping_add(Univ::Sort(l).leaf()),
                Leaf::Const(c, ls) => {
                    leaf(CONST, u64::from(c.0), 0).wrapping_add(Univ::Const(ls).leaf())
                }
                Leaf::Nat(n) => leaf(NAT, n, 0),
                Leaf::NatBig(i) => leaf(NAT, Vk::<'_, false>::big_hash(w.big(i)), 1),
                Leaf::Str(i) => leaf(STR, u64::from(i), 0),
            }),
            View::App(f, a) => {
                let (f, a) = (read(w, f, s, depth), read(w, a, s, depth));
                node(APP[0], &[(APP[1], f), (APP[2], a)])
            }
            View::Binder(k, t, b, x) => {
                let c = if k == Kind::Lam { LAM } else { PI };
                let t = read(w, t, s, depth);
                node(c[0], &[(c[1], t), (c[2], under(w, b, x, s))])
            }
            View::Let(t, v, b, x, _) => {
                let (t, v) = (read(w, t, s, depth), read(w, v, s, depth));
                let b = under(w, b, x, s);
                node(LET[0], &[(LET[1], t), (LET[2], v), (LET[3], b)])
            }
            View::Proj(n, i, x) => {
                let of = leaf(PROJ, u64::from(n.0), u64::from(i));
                node(of, &[(FIELD, read(w, x, s, depth))])
            }
            View::Data(m, x) => node(w.data(m).sum, &[(DATA[1], read(w, x, s, depth))]),
        }
    }

    struct Random(u64);

    impl Random {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 11) as usize % n
        }

        fn of<T: Copy>(&mut self, l: &[T]) -> T {
            l[self.below(l.len())]
        }
    }

    /// The universe parameters of [`terms`].
    fn params(b: &mut impl TermsMut) -> [NameId; 2] {
        ["u", "v"].map(|s| b.mk_name_str(NameId::ANONYMOUS, s))
    }

    /// `n` terms over `free` loose variables, their parts taken from those before.
    fn terms(b: &mut Builder<'_>, r: &mut Random, n: usize, free: u32) -> Vec<ExprId> {
        let d = BinderInfo::Default;
        let [f, g, s] = ["f", "g", "S"].map(|s| b.mk_name_str(NameId::ANONYMOUS, s));
        let [u, v] = params(b).map(|u| b.mk_param(u));
        let (one, w) = (b.mk_succ(LevelId::ZERO), b.mk_max(u, v));
        let some = [vec![], vec![one], vec![u], vec![v], vec![w, one]];
        let mut all = vec![
            b.mk_sort(LevelId::ZERO),
            b.mk_sort(w),
            b.mk_nat_small(3),
            b.mk_nat_lit(&(num_bigint::BigUint::from(7u32) << 90)),
        ];
        for ls in some {
            let ls = b.intern_levels(&ls);
            all.push(b.mk_const(if ls == LevelsId::EMPTY { f } else { g }, ls));
        }
        let words = ["", "ab", "a longer text, past both of its ends"];
        for t in words {
            all.push(b.mk_str_lit(t));
        }
        for i in 0..free {
            all.push(b.mk_bvar(i));
        }
        let map = b.intern_mdata(KVMap(Vec::new()));
        // What reading a term node by node takes.
        let mut sizes = vec![1usize; all.len()];
        while all.len() < n {
            // Near the end most of the time, so that terms grow high and share their parts.
            let near = all.len() - all.len().min(12);
            let mut size = 1;
            let mut part = || {
                let from = if r.below(3) == 0 { 0 } else { near };
                let i = from + r.below(all.len() - from);
                size += sizes[i];
                all[i]
            };
            let (x, y, z) = (part(), part(), part());
            if size > 3000 {
                // Low again.
                all.push(x);
                sizes.push(size);
                let low = r.below(9);
                all.push(all[low]);
                sizes.push(1);
                continue;
            }
            let i = r.below(3) as u32;
            let e = match r.below(12) {
                0..=4 => b.mk_app(x, y),
                5 | 6 => b.mk_lam(f, x, y, d),
                7 | 8 => b.mk_pi(g, x, y, d),
                9 => b.mk_let(f, x, y, z, i == 0),
                10 => b.mk_proj(s, i, x),
                _ => b.mk_mdata(map, x),
            };
            all.push(e);
            sizes.push(size);
        }
        all
    }

    /// A value of a term of `written` under an environment of `values`, the last ones more often.
    fn some_value(
        w: &mut Vk<'_>,
        r: &mut Random,
        written: &[ExprId],
        values: &[V],
        subs: &[Sub],
    ) -> V {
        let e = r.of(written);
        let near = &values[values.len() - values.len().min(12)..];
        let mut one = || {
            if r.below(2) == 0 {
                r.of(near)
            } else {
                r.of(values)
            }
        };
        let vs: Vec<V> = (0..w.ex(e).loose_bvar_range()).map(|_| one()).collect();
        let env = w.push_all(EnvId::EMPTY, &vs).expect("room");
        w.eval(e, env, r.of(subs)).expect("a value")
    }

    /// spec 014 FR87: the hash put together from a written term's sum and its environment's values' is the
    /// one of the term the value stands for, read node by node: of closures of few and of many variables, of
    /// terms that share their parts, of values that hold others, and of a lambda's type and a `let`'s, a
    /// variable of the checker's bound in them.
    #[test]
    fn a_hash_put_together_is_the_term_s() {
        for (seed, free) in [(1u64, 3), (2, 3), (3, 12), (4, 40), (5, 70)] {
            let r = &mut Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let store = Store::new();
            let written = {
                let mut b = store.builder();
                terms(&mut b, r, 420, free)
            };
            let store = store.freeze();
            let env = crate::build_env(&store, &[]).expect("an empty environment");
            let mut w = Vk::<'_>::new(&store, &env);
            let w = &mut w;
            // The parameters as they are, exchanged, and of values that make two uses of a constant one.
            let us = params(&mut w.st);
            let [u, v] = us.map(|u| w.st.mk_param(u));
            let one = w.st.mk_succ(LevelId::ZERO);
            let subs = [[u, v], [v, u], [one, LevelId::ZERO], [one, one]].map(|vs| {
                let vs = w.st.intern_levels(&vs);
                w.mk_sub(us[0], &us, vs).expect("as many")
            });
            let find = |k| (written.iter().copied()).find(|&e| store.expr(e).kind() == k);
            let binder = [ExprKind::Lam, ExprKind::Let].map(|k| find(k).expect("one of them"));
            let mut values = vec![w.w.sort0, w.w.nat];
            let (mut binds, mut ends) = (0, 0);
            for i in 0..900 {
                if i % 60 == 0 {
                    let (t, v) = (r.of(&values), r.of(&values));
                    let v = if i % 120 == 0 { V::NONE } else { v };
                    let x = w.open_local(t, v);
                    values.push(x);
                }
                // Under up to 5 variables of the checker's, bound again when it leaves them: the types of
                // lambdas and of `let`s, one in the other.
                let outside = values.len();
                let mut opened = Vec::new();
                for _ in 0..(1 + r.below(5)) * (r.below(3) / 2) {
                    let (t, v) = (r.of(&values), r.of(&values));
                    let x = w.open_local(t, if r.below(3) == 0 { v } else { V::NONE });
                    opened.push(x);
                    values.push(x);
                    values.push(some_value(w, r, &written, &values, &subs));
                }
                let mut v = some_value(w, r, &written, &values, &subs);
                for x in opened.into_iter().rev() {
                    let l = w.lctx[w.node(x).a as usize];
                    v = if l.val.is_none() {
                        w.bind_pi(&[(binder[0], x, l.ty)], v).expect("a type")
                    } else {
                        w.intern(Node::new(Tag::LetTyped, true, binder[1].0, x.0, v.0, 0))
                    };
                    binds += 1;
                }
                values.truncate(outside);
                let h = w.hash_of(v).expect("a hash");
                let whole = read(w, At::Value(v, 0), &mut Side::default(), 0);
                assert_eq!(h, whole, "{seed} {i}: {}", w.pp(v, 6));
                // Not what is too large to be read node by node in others, nor a type of these: it is part of
                // no other term, but at the end of one.
                let inferred = |t| matches!(t, Tag::PiTyped | Tag::LetTyped);
                if READ.with(|n| n.replace(0)) < 400 && !inferred(w.tag(v)) {
                    values.push(v);
                }
                // Each one it ends in has had its hash since then.
                while inferred(w.tag(v)) {
                    v = V::of_field(w.node(v).c);
                    if inferred(w.tag(v)) {
                        let whole = read(w, At::Value(v, 0), &mut Side::default(), 0);
                        assert_eq!(w.hash_kept(v), Some(whole), "{seed} {i}: {}", w.pp(v, 6));
                        ends += 1;
                    }
                }
                READ.with(|n| n.set(0));
            }
            assert!(binds > 100 && ends > 100, "{binds} {ends}");
        }
    }

    /// spec 014 FR87: no part of a term is as high as the term, however high it is: a term past what a height
    /// can say has no key, and its declaration is declined.
    #[test]
    fn a_term_past_the_greatest_height_has_no_key() {
        let mut h = own(1);
        h.add(
            Place::ROOT.part(3),
            Hash {
                sum: 1,
                height: u32::MAX - 2,
            },
        );
        assert!(h.height == u32::MAX - 1 && !h.too_high());
        for _ in 0..3 {
            let part = h;
            h.add(Place::ROOT.part(3), part);
        }
        assert!(h.too_high());
        let store = Store::new();
        let lam = {
            let mut b = store.builder();
            let prop = b.mk_sort(LevelId::ZERO);
            b.mk_lam(NameId::ANONYMOUS, prop, prop, BinderInfo::Default)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let v = w.eval(lam, EnvId::EMPTY, Sub::ID).expect("a value");
        w.keep_hash(v, h);
        let e = w.key(v).expect_err("no key");
        assert_eq!(e.msg, super::super::OUT_OF_NUMBERS);
    }

    /// spec 014 FR87: a term that holds each of its parts twice, 1,000 of them one in the other, is read in no
    /// time, with few variables or with more than a sum is kept for: read whole at each use, it has 2^1000
    /// nodes. And a term of one part more takes a few steps more, not the whole term's.
    #[test]
    fn a_term_s_shared_parts_are_read_a_few_times() {
        let test = std::thread::Builder::new().stack_size(64 << 20);
        let test = test.spawn(shared_parts).expect("a thread");
        test.join().expect("every hash");
    }

    fn shared_parts() {
        const N: usize = 1_000;
        for free in [0, 3, 40, 300u32] {
            let store = Store::new();
            let (f, lams) = {
                let mut b = store.builder();
                let f = b.mk_name_str(NameId::ANONYMOUS, "f");
                let f = b.mk_const(f, LevelsId::EMPTY);
                let prop = b.mk_sort(LevelId::ZERO);
                let mut e = f;
                for i in 1..=free {
                    let x = b.mk_bvar(i);
                    e = b.mk_app(e, x);
                }
                let mut lams = Vec::new();
                for _ in 0..N {
                    let g = b.mk_app(f, e);
                    e = b.mk_app(g, e);
                    lams.push(b.mk_lam(NameId::ANONYMOUS, prop, e, BinderInfo::Default));
                }
                (f, lams)
            };
            let store = store.freeze();
            let env = crate::build_env(&store, &[]).expect("an empty environment");
            let mut w: Vk<'_> = Vk::new(&store, &env);
            w.set_stack_room(48 << 20);
            let vals: Vec<V> = (0..free).map(|i| w.mk_nat_small(u64::from(i))).collect();
            let at = w.push_all(EnvId::EMPTY, &vals).expect("room");
            let f = w.eval(f, EnvId::EMPTY, Sub::ID).expect("a value");
            let f = w.hash_of(f).expect("a hash");
            let mut e = f;
            for &x in vals.iter().rev() {
                let x = w.hash_of(x).expect("a hash");
                e = node(APP[0], &[(APP[1], e), (APP[2], x)]);
            }
            let prop = w.hash_of(w.w.sort0).expect("a hash");
            for lam in lams {
                let g = node(APP[0], &[(APP[1], f), (APP[2], e)]);
                e = node(APP[0], &[(APP[1], g), (APP[2], e)]);
                let v = w.eval(lam, at, Sub::ID).expect("a value");
                let whole = node(LAM[0], &[(LAM[1], prop), (LAM[2], e)]);
                assert_eq!(w.hash_of(v).expect("a hash"), whole, "{free}");
            }
        }
    }

    /// spec 014 FR87: a chain of a million terms, each a binder around the one before, has a million
    /// hashes: each is higher than the one before.
    #[test]
    fn a_long_chain_of_binders_has_as_many_hashes() {
        for c in [LAM, PI] {
            let mut h = own(leaf(CONST, 1, 0));
            for height in 0..1_000_000 {
                assert_eq!((h.word() >> 32, h.height), (u64::from(height), height));
                let mut next = own(c[0]);
                next.add(Place::ROOT.part(c[1]), own(leaf(SORT, 0, 0)));
                next.add(Place::ROOT.part(c[2]), h);
                h = next;
            }
        }
    }
}
