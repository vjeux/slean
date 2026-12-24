//! spec 014 FR87: one key for one term.
//!
//! Lean's kernel keeps what it finds by the term (`expr_map`, `expr_pair_set`: structural equality,
//! binder names left out). A value is a term, but two values can be the same one: a closure keeps its
//! term and its environment apart, so a term met under another number of binders, or with a part of it
//! come from the environment, is another value. [`Vk::key`] gives every value of one term the same
//! value, and everything the checker remembers is kept under it.

use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_term::*;
use smallvec::SmallVec;

use super::Vk;
use super::value::*;
use crate::error::R;

/// The variables bound by the types of lambdas and `let`s around the place being read, the innermost last.
#[derive(Default)]
struct Binders {
    vars: SmallVec<[Bound; 4]>,
    /// How many of them were made before the one that's bound around them: none, nearly always, and then they are found by
    /// their order (spec 014 FR88: a term can stand under thousands).
    older: usize,
    /// Which binders these are, among all that were entered.
    now: u64,
    entered: u64,
    /// What the values that may name them hash to, by the binders around the place.
    done: FxHashMap<(V, u32, u64), u64>,
}

#[derive(Clone, Copy)]
struct Bound {
    var: V,
    /// The number of binders outside its own.
    outside: u32,
    /// Which binders are around the body: what [`Binders::now`] is there.
    now: u64,
}

impl Binders {
    /// The innermost of them that was made no later than `v` was.
    fn last_before(&self, v: V) -> Option<&Bound> {
        let before = |b: &Bound| b.var.0 <= v.0;
        match self.older {
            0 => self
                .vars
                .get(self.vars.partition_point(before).wrapping_sub(1)),
            _ => self.vars.iter().rev().find(|b| before(b)),
        }
    }

    /// Whether a value made as `v` may name one of them (a value names only variables made before it).
    fn may_be_in(&self, v: V, open: bool) -> bool {
        open && self.last_before(v).is_some()
    }

    /// The binders whose variables a value made as `v` may name, by the innermost of them ([`Binders::now`]).
    fn around(&self, v: V, open: bool) -> u64 {
        let named = self.last_before(v).filter(|_| open);
        named.map_or(0, |b| b.now)
    }

    /// How many binders are outside of the innermost one that binds the variable `v`, if one does.
    fn outside(&self, v: V) -> Option<u32> {
        let binds = |b: &&Bound| b.var == v;
        let bound = match self.older {
            0 => self.last_before(v).filter(binds),
            _ => self.vars.iter().rev().find(binds),
        };
        bound.map(|b| b.outside)
    }

    /// Enters a binder of the variable `var`, `outside` binders around it: what [`Binders::leave`] takes.
    fn enter(&mut self, var: V, outside: u32) -> u64 {
        self.entered += 1;
        self.older += usize::from(self.is_older(var));
        let now = self.entered;
        self.vars.push(Bound { var, outside, now });
        std::mem::replace(&mut self.now, now)
    }

    fn leave(&mut self, outer: u64) {
        if let Some(b) = self.vars.pop() {
            self.older -= usize::from(self.is_older(b.var));
        }
        self.now = outer;
    }

    /// Whether `var` was made before the innermost of them.
    fn is_older(&self, var: V) -> bool {
        self.vars.last().is_some_and(|b| var.0 < b.var.0)
    }
}

/// A closure being read: its environment and substitution, the binders around it, and what its terms
/// met so far hash to, by the binders of the closure around them.
struct Walk {
    env: EnvId,
    sub: Sub,
    depth: u32,
    steps: u64,
    done: FxHashMap<(u32, u32), u64>,
}

const SORT: u32 = 1;
const CONST: u32 = 2;
const NAT: u32 = 3;
const STR: u32 = 4;
const FVAR: u32 = 5;
const BVAR: u32 = 6;
const APP: u32 = 7;
const PROJ: u32 = 8;
const LAM: u32 = 9;
const PI: u32 = 10;
const LET: u32 = 11;
const DATA: u32 = 12;

/// Terms of a closure read past which what they hash to is kept: a term's parts are shared, and reading
/// them again at each use takes a time exponential in its depth.
const KEPT_FROM: u64 = 64;

/// The hash of a term of the kind `tag` from its parts': 32 bits, and above them the term's height, one
/// more than its higher part's. Two terms of one hash are then as high, and the parts of each lower than
/// both: a comparison of the two ([`Vk::closure_key`]) asks for keys of lower terms alone, so that it
/// ends whatever terms the 32 bits bring together. (And no chain of binders, each hashed from the last,
/// comes back to a hash it had, as one of 32 bits did after some 80,000.)
#[inline(always)]
fn mix(tag: u32, a: u64, b: u64) -> u64 {
    let height = (a >> 32).max(b >> 32) + 1;
    height << 32 | leaf(tag, a, b)
}

/// The hash of a term of the kind `tag` without parts, of height 0.
#[inline(always)]
fn leaf(tag: u32, a: u64, b: u64) -> u64 {
    #[cfg(test)]
    if tests::ONE_HASH.with(|one| one.get()) {
        return 0;
    }
    mix2(a.wrapping_add(u64::from(tag) << 32), b) >> 32
}

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// The one value of the term `v` stands for that what is found about the term is kept under. A
    /// value without a binder or a `let` in it is the only one of its term.
    #[inline(always)]
    pub(super) fn key(&mut self, v: V) -> R<V> {
        if !self.node(v).binds {
            return Ok(v);
        }
        let k = self.memo(v).key;
        if !k.is_none() {
            return Ok(k);
        }
        self.key_miss(v)
    }

    #[inline(never)]
    fn key_miss(&mut self, v: V) -> R<V> {
        self.guard()?;
        stat!(self.key_misses);
        let n = self.node(v);
        // An application's, a projection's or metadata's: the same of its parts' keys.
        let k = match n.tag {
            Tag::App if self.part_before(v).is_some() => return self.long_app_key(v),
            Tag::App => {
                let h = self.key(V::of_field(n.a))?;
                let mut args = self.args(v);
                let mut same = h == V::of_field(n.a);
                for a in &mut args {
                    let k = self.key(*a)?;
                    same &= k == *a;
                    *a = k;
                }
                if same { v } else { self.mk_apps(h, &args) }
            }
            Tag::Proj => {
                let x = V::of_field(n.c);
                let k = self.key(x)?;
                if k == x {
                    v
                } else {
                    self.mk_proj(NameId(n.a), n.b, k)
                }
            }
            Tag::MData => {
                let k = self.key(V::of_field(n.c))?;
                self.mk_mdata(MDataId(n.a), k)
            }
            _ => self.closure_key(v)?,
        };
        self.memo.memo_mut(v).key = k;
        self.memo.memo_mut(k).key = k;
        Ok(k)
    }

    /// The key of an application that goes on from another ([`Vk::part_before`]): from that one's, so
    /// that the forms of a term that takes one argument after another are read once, not each whole
    /// (spec 014 FR88).
    #[cold]
    #[inline(never)]
    fn long_app_key(&mut self, v: V) -> R<V> {
        // Those it goes on from that have no key yet, the last one first.
        let mut parts: SmallVec<[V; 8]> = smallvec::smallvec![v];
        let mut p = v;
        while let Some(before) = self.part_before(p)
            && self.node(before).binds
            && self.memo(before).key.is_none()
        {
            parts.push(before);
            p = before;
        }
        let mut k = v;
        while let Some(p) = parts.pop() {
            // (Its own key, for the first of them: it goes on from none.)
            let Some(before) = self.part_before(p) else {
                k = self.key(p)?;
                continue;
            };
            let f = self.key(before)?;
            let mut args: SmallVec<[V; 32]> = SmallVec::from_slice(self.last_args(p));
            let mut same = f == before;
            for a in &mut args {
                let k = self.key(*a)?;
                same &= k == *a;
                *a = k;
            }
            k = if same { p } else { self.mk_apps(f, &args) };
            self.memo.memo_mut(p).key = k;
            self.memo.memo_mut(k).key = k;
        }
        Ok(k)
    }

    /// The key of a binder's or a `let`'s value: the first met of its term, found by the term's hash
    /// among those met, then compared with it in full.
    fn closure_key(&mut self, v: V) -> R<V> {
        stat!(self.key_closures);
        let h = self.hash_value(v, &mut Binders::default(), 0)?;
        // The table takes its groups from one end of the hash and its tags from the other.
        let wide = |h: u64| h ^ h << 32;
        let met: SmallVec<[V; 4]> = self
            .keys
            .iter_hash(wide(h))
            .filter(|&&(g, _)| g == h)
            .map(|&(_, c)| c)
            .collect();
        for c in met {
            if c == v || self.same_term(v, c)? {
                stat!(self.key_twins);
                return Ok(c);
            }
        }
        self.keys.insert_unique(wide(h), (h, v), |&(g, _)| wide(g));
        Ok(v)
    }

    /// The metadata `m`, or the first met this session that is the same to Lean's `==`
    /// ([`crate::expr::mdata_eqv`]): the store has one of each content already, but for syntax, whose
    /// place in the source does not count.
    pub(super) fn metadata(&mut self, m: MDataId) -> MDataId {
        let syntax = |(_, v): &(NameId, DataValue)| matches!(v, DataValue::Syntax(_));
        if !self.st.mdata(m).0.iter().any(syntax) {
            return m;
        }
        if let Some(&(_, n)) = self.syntax_data.iter().find(|&&(k, _)| k == m) {
            return n;
        }
        let mut met = self.syntax_data.iter().map(|&(_, n)| n);
        let n = met
            .find(|&n| crate::expr::mdata_eqv(&self.st, m, n))
            .unwrap_or(m);
        self.syntax_data.push((m, n));
        n
    }

    /// The hash of the term `v` stands for, under `depth` binders, those of `b` among them.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn hash_value(&mut self, v: V, b: &mut Binders, depth: u32) -> R<u64> {
        let n = self.node(v);
        let (na, nb) = (u64::from(n.a), u64::from(n.b));
        match n.tag {
            Tag::Sort => return Ok(leaf(SORT, na, 0)),
            Tag::Const => return Ok(leaf(CONST, na, nb)),
            Tag::Unread => return Self::no_term(),
            Tag::Nat => return Ok(leaf(NAT, na | nb << 32, 0)),
            Tag::NatBig => {
                let h = self.big_hashes.get(n.a as usize).copied().unwrap_or(0);
                return Ok(leaf(NAT, h, 1));
            }
            Tag::Str => return Ok(leaf(STR, na, 0)),
            Tag::FVar => {
                return Ok(match b.outside(v) {
                    Some(outside) => leaf(BVAR, u64::from(depth - 1 - outside), 0),
                    None => leaf(FVAR, na, 0),
                });
            }
            _ => {}
        }
        if let Some(h) = self.kept_hash(v, b, depth) {
            return Ok(h);
        }
        self.guard()?;
        stat!(self.key_values);
        let h = match n.tag {
            Tag::App if self.part_before(v).is_some() => self.hash_long_app(v, b, depth)?,
            Tag::App => {
                let mut h = self.hash_value(V::of_field(n.a), b, depth)?;
                for a in self.args(v) {
                    h = mix(APP, h, self.hash_value(a, b, depth)?);
                }
                h
            }
            Tag::Proj => {
                let x = self.hash_value(V::of_field(n.c), b, depth)?;
                mix(PROJ, leaf(PROJ, na, nb), x)
            }
            Tag::MData => {
                let x = self.hash_value(V::of_field(n.c), b, depth)?;
                mix(DATA, leaf(DATA, na, 0), x)
            }
            Tag::Lam | Tag::Pi | Tag::Let => {
                let mut w = Walk {
                    env: EnvId::of_field(n.b),
                    sub: Sub(n.c),
                    depth,
                    steps: 0,
                    done: FxHashMap::default(),
                };
                self.hash_term(ExprId(n.a), 0, &mut w, b)?
            }
            Tag::PiTyped | Tag::Expansion => {
                let d = self.hash_value(V::of_field(n.d), b, depth)?;
                let t = self.hash_under(V::of_field(n.b), V::of_field(n.c), b, depth)?;
                mix(if n.tag == Tag::PiTyped { PI } else { LAM }, d, t)
            }
            _ => {
                let x = V::of_field(n.b);
                let d = self.lctx[self.node(x).a as usize];
                let t = self.hash_value(d.ty, b, depth)?;
                let v = self.hash_value(d.val, b, depth)?;
                let body = self.hash_under(x, V::of_field(n.c), b, depth)?;
                mix(LET, mix(LET, t, v), body)
            }
        };
        self.keep_hash(v, b, depth, h);
        Ok(h)
    }

    /// [`Vk::hash_value`] of an application that goes on from another: on from the last of those before
    /// whose hash is kept, or from its head's (spec 014 FR88).
    #[cold]
    #[inline(never)]
    fn hash_long_app(&mut self, v: V, b: &mut Binders, depth: u32) -> R<u64> {
        let mut parts: SmallVec<[V; 8]> = smallvec::smallvec![v];
        let mut p = v;
        let mut h = loop {
            let Some(before) = self.part_before(p) else {
                break self.hash_value(self.head(v).0, b, depth)?;
            };
            if let Some(h) = self.kept_hash(before, b, depth) {
                break h;
            }
            parts.push(before);
            p = before;
        };
        while let Some(p) = parts.pop() {
            let args: SmallVec<[V; 32]> = SmallVec::from_slice(self.last_args(p));
            for a in args {
                h = mix(APP, h, self.hash_value(a, b, depth)?);
            }
            if p != v {
                self.keep_hash(p, b, depth, h);
            }
        }
        Ok(h)
    }

    /// What [`Vk::hash_value`] kept of `v` there.
    fn kept_hash(&self, v: V, b: &Binders, depth: u32) -> Option<u64> {
        if b.may_be_in(v, self.open(v)) {
            b.done.get(&(v, depth, b.now)).copied()
        } else {
            self.term_hashes.get(&(v.0, 0)).copied()
        }
    }

    fn keep_hash(&mut self, v: V, b: &mut Binders, depth: u32, h: u64) {
        if b.may_be_in(v, self.open(v)) {
            b.done.insert((v, depth, b.now), h);
        } else {
            self.term_hashes.insert((v.0, 0), h);
        }
    }

    /// The hash of `t` under one more binder, whose variable is `x` (`V::NONE`: one `t` does not name).
    fn hash_under(&mut self, x: V, t: V, b: &mut Binders, depth: u32) -> R<u64> {
        if x.is_none() {
            return self.hash_value(t, b, depth + 1);
        }
        let outer = b.enter(x, depth);
        let r = self.hash_value(t, b, depth + 1);
        b.leave(outer);
        r
    }

    /// The hash of the term `e` of the closure `w`, under `d` of its binders.
    fn hash_term(&mut self, e: ExprId, d: u32, w: &mut Walk, b: &mut Binders) -> R<u64> {
        let n = self.ex(e);
        if n.loose_bvar_range() <= d {
            return self.hash_fixed(e, w.sub);
        }
        if let Shape::BVar(i) = n.shape() {
            let v = self.env_get(w.env, i - d)?;
            return self.hash_value(v, b, w.depth + d);
        }
        stat!(self.key_terms);
        w.steps += 1;
        let kept = w.steps > KEPT_FROM;
        if kept && let Some(&h) = w.done.get(&(e.0, d)) {
            return Ok(h);
        }
        self.guard()?;
        let h = match n.shape() {
            Shape::App(..) => {
                let mut args: SmallVec<[ExprId; 16]> = SmallVec::new();
                let mut f = e;
                loop {
                    let fnode = self.ex(f);
                    if fnode.kind() != ExprKind::App || fnode.loose_bvar_range() <= d {
                        break;
                    }
                    args.push(fnode.app_arg());
                    f = fnode.app_fn();
                }
                let mut h = self.hash_term(f, d, w, b)?;
                for a in args.into_iter().rev() {
                    h = mix(APP, h, self.hash_term(a, d, w, b)?);
                }
                h
            }
            Shape::Lam(t, body) => {
                let t = self.hash_term(t, d, w, b)?;
                mix(LAM, t, self.hash_term(body, d + 1, w, b)?)
            }
            Shape::Pi(t, body) => {
                let t = self.hash_term(t, d, w, b)?;
                mix(PI, t, self.hash_term(body, d + 1, w, b)?)
            }
            Shape::Let(t, v) => {
                let body = self.st.let_body(e);
                let t = self.hash_term(t, d, w, b)?;
                let v = self.hash_term(v, d, w, b)?;
                mix(LET, mix(LET, t, v), self.hash_term(body, d + 1, w, b)?)
            }
            Shape::Proj(i, x) => {
                let s = self.st.proj_struct(e);
                let s = leaf(PROJ, u64::from(s.0), u64::from(i));
                mix(PROJ, s, self.hash_term(x, d, w, b)?)
            }
            Shape::MData(k, x) => {
                let k = leaf(DATA, u64::from(self.metadata(k).0), 0);
                mix(DATA, k, self.hash_term(x, d, w, b)?)
            }
            _ => unreachable!("a leaf names no variable"),
        };
        if kept {
            w.done.insert((e.0, d), h);
        }
        Ok(h)
    }

    /// The hash of the term `e`, whose loose variables are its closure's own binders', under `sub`.
    fn hash_fixed(&mut self, e: ExprId, sub: Sub) -> R<u64> {
        let n = self.ex(e);
        match n.shape() {
            Shape::BVar(i) => return Ok(leaf(BVAR, u64::from(i), 0)),
            Shape::Sort(l) => {
                let l = self.subst_level(sub, l);
                return Ok(leaf(SORT, u64::from(l.0), 0));
            }
            Shape::Const(c, ls) => {
                let ls = self.subst_levels(sub, ls);
                return Ok(leaf(CONST, u64::from(c.0), u64::from(ls.0)));
            }
            Shape::NatSmall(v) => return Ok(leaf(NAT, v, 0)),
            _ => {}
        }
        let sub = if n.has_level_param() { sub } else { Sub::ID };
        if let Some(&h) = self.term_hashes.get(&(e.0, sub.0 + 1)) {
            return Ok(h);
        }
        self.guard()?;
        stat!(self.key_fixed);
        let h = match n.shape() {
            Shape::App(f, a) => {
                let f = self.hash_fixed(f, sub)?;
                mix(APP, f, self.hash_fixed(a, sub)?)
            }
            Shape::Lam(t, b) => {
                let t = self.hash_fixed(t, sub)?;
                mix(LAM, t, self.hash_fixed(b, sub)?)
            }
            Shape::Pi(t, b) => {
                let t = self.hash_fixed(t, sub)?;
                mix(PI, t, self.hash_fixed(b, sub)?)
            }
            Shape::Let(t, v) => {
                let b = self.st.let_body(e);
                let t = self.hash_fixed(t, sub)?;
                let v = self.hash_fixed(v, sub)?;
                mix(LET, mix(LET, t, v), self.hash_fixed(b, sub)?)
            }
            Shape::Proj(i, x) => {
                let s = self.st.proj_struct(e);
                let s = leaf(PROJ, u64::from(s.0), u64::from(i));
                mix(PROJ, s, self.hash_fixed(x, sub)?)
            }
            Shape::MData(k, x) => {
                let k = leaf(DATA, u64::from(self.metadata(k).0), 0);
                mix(DATA, k, self.hash_fixed(x, sub)?)
            }
            _ => {
                let v = self.eval(e, EnvId::EMPTY, sub)?;
                self.hash_value(v, &mut Binders::default(), 0)?
            }
        };
        self.term_hashes.insert((e.0, sub.0 + 1), h);
        Ok(h)
    }
}

/// A place in the term a value stands for ([`Vk::same_term`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum At {
    /// A value without its last arguments, that many of those it holds itself.
    Value(V, u32),
    /// A term of a closure of the side ([`Side::closures`], by its index), under that many of its
    /// binders.
    Term(ExprId, u32, u32),
    /// One whose loose variables are its closure's own binders', under the closure's substitution (none
    /// for a term without universe parameters): the same term under any number of binders.
    Fixed(ExprId, Sub),
    /// The variable of a binder around the place: its de Bruijn index there.
    Bound(u32),
}

/// One of the two terms being compared.
#[derive(Default)]
struct Side {
    b: Binders,
    /// The closures entered.
    closures: Vec<Entered>,
}

/// A closure whose term is being compared.
struct Entered {
    /// Its environment, then that under each number of the term's own binders ([`Vk::by_value`]).
    envs: SmallVec<[EnvId; 4]>,
    sub: Sub,
}

impl Entered {
    fn env(&self) -> EnvId {
        self.envs.first().copied().unwrap_or(EnvId::EMPTY)
    }
}

/// Comparisons past which the pairs of places found equal are kept: a term's parts are shared, and
/// comparing them again at each use takes a time exponential in its depth.
const SEEN_FROM: u64 = 64;

/// The pairs of places compared so far, and those found equal, with what else around them their terms
/// depend on ([`Vk::places`]).
#[derive(Default)]
struct Seen {
    steps: u64,
    equal: FxHashSet<(At, At, u32, u64, u64)>,
}

/// What stands at a place, with the places of its parts.
enum View {
    Leaf(Leaf),
    App(At, At),
    /// A binder: its type, and its body with the variable of a type made by the checker
    /// (`V::NONE` for a term's binder).
    Binder(u32, At, At, V),
    Let(At, At, At, V, bool),
    Proj(NameId, u32, At),
    Data(MDataId, At),
}

#[derive(PartialEq, Eq)]
enum Leaf {
    Bound(u32),
    FVar(u32),
    Sort(LevelId),
    Const(NameId, LevelsId),
    Nat(u64),
    NatBig(u32),
    Str(u32),
}

impl<const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// Whether two closures are one term: Lean's `==` on the terms they stand for, read in full.
    fn same_term(&mut self, v: V, w: V) -> R<bool> {
        let (mut a, mut b) = (Side::default(), Side::default());
        let seen = &mut Seen::default();
        // The closures themselves, whose keys are being asked for, by their parts.
        self.same_parts(At::Value(v, 0), &mut a, At::Value(w, 0), &mut b, 0, seen)
    }

    /// Whether the places `x` of `a` and `y` of `b`, both under `depth` binders, hold one term.
    fn same_at(
        &mut self,
        x: At,
        a: &mut Side,
        y: At,
        b: &mut Side,
        depth: u32,
        seen: &mut Seen,
    ) -> R<bool> {
        let (x, y) = (self.resolve(x, a, depth)?, self.resolve(y, b, depth)?);
        match (x, y) {
            (At::Bound(i), At::Bound(j)) => return Ok(i == j),
            (At::Bound(_), _) | (_, At::Bound(_)) => return Ok(false),
            // Two values that name no variable bound around the places: lower terms' keys.
            (At::Value(v, 0), At::Value(w, 0))
                if !a.b.may_be_in(v, self.open(v)) && !b.b.may_be_in(w, self.open(w)) =>
            {
                return Ok(self.key(v)? == self.key(w)?);
            }
            (At::Fixed(..), At::Fixed(..)) if x == y => return Ok(true),
            _ => {}
        }
        if let Some(v) = self.one_value(x, a)?
            && let Some(w) = self.one_value(y, b)?
        {
            if v == w {
                return Ok(true);
            }
            // (No key is asked for that isn't known: a part's own hash would be read to its end for each closure.)
            if let (Some(k), Some(l)) = (self.known_key(v), self.known_key(w)) {
                return Ok(k == l);
            }
        }
        self.same_parts(x, a, y, b, depth, seen)
    }

    /// The key of `v`, if it was asked for before.
    fn known_key(&self, v: V) -> Option<V> {
        if !self.node(v).binds {
            return Some(v);
        }
        let k = self.memo(v).key;
        (!k.is_none()).then_some(k)
    }

    /// The value at the place `x`, if it's one wherever the same stands: none that names a variable bound around the place.
    fn one_value(&mut self, x: At, s: &mut Side) -> R<Option<V>> {
        let v = match x {
            At::Value(v, 0) => Some(v),
            _ => self.by_value(x, s)?,
        };
        Ok(v.filter(|&v| !s.b.may_be_in(v, self.open(v))))
    }

    /// [`Vk::same_at`] of two places by their parts.
    fn same_parts(
        &mut self,
        x: At,
        a: &mut Side,
        y: At,
        b: &mut Side,
        depth: u32,
        seen: &mut Seen,
    ) -> R<bool> {
        seen.steps += 1;
        let keep = seen.steps > SEEN_FROM;
        let places = self.places(x, a, y, b, depth);
        if keep && seen.equal.contains(&places) {
            return Ok(true);
        }
        self.guard()?;
        let same = match (self.view(x, a, depth)?, self.view(y, b, depth)?) {
            (View::Leaf(l), View::Leaf(m)) => l == m,
            (View::App(f, t), View::App(g, u)) => {
                self.same_at(t, a, u, b, depth, seen)? && self.same_at(f, a, g, b, depth, seen)?
            }
            (View::Binder(k, t, body, x), View::Binder(l, u, other, y)) => {
                k == l
                    && self.same_at(t, a, u, b, depth, seen)?
                    && self.same_under((body, x), a, (other, y), b, depth, seen)?
            }
            (View::Let(t, v, body, x, dep), View::Let(u, w, other, y, pend)) => {
                dep == pend
                    && self.same_at(t, a, u, b, depth, seen)?
                    && self.same_at(v, a, w, b, depth, seen)?
                    && self.same_under((body, x), a, (other, y), b, depth, seen)?
            }
            (View::Proj(s, i, t), View::Proj(r, j, u)) => {
                s == r && i == j && self.same_at(t, a, u, b, depth, seen)?
            }
            (View::Data(k, t), View::Data(l, u)) => {
                k == l && self.same_at(t, a, u, b, depth, seen)?
            }
            _ => false,
        };
        if same && keep {
            seen.equal.insert(places);
        }
        Ok(same)
    }

    /// The places `x` of `a` and `y` of `b`, with what decides beside them whether their terms are one.
    ///
    /// The variables bound around a place are named in two ways. A [`At::Fixed`] term names them by their
    /// indices: whether two such are one term does not depend on the binders around. Every other place
    /// names them by the binders themselves: a value as the variables they opened, a closure's term as its
    /// environment's values and the binders it was entered under; two such do not depend on how many
    /// binders are around either. One of each does. (A shared part compared once for each number of
    /// binders around it took a proof of `A ∧ A` 46 s, whose halves are one term but for the names of its
    /// binders: 2.5 million places of 13,655 pairs, forty times over.)
    fn places(&self, x: At, a: &Side, y: At, b: &Side, depth: u32) -> (At, At, u32, u64, u64) {
        let by_index = |x: At| matches!(x, At::Fixed(..) | At::Bound(_));
        let depth = if by_index(x) == by_index(y) { 0 } else { depth };
        let around = |x: At, s: &Side| match x {
            At::Value(v, _) => s.b.around(v, self.open(v)),
            _ => 0,
        };
        (x, y, depth, around(x, a), around(y, b))
    }

    /// [`Vk::same_at`] of two bodies, under one more binder, each with its variable.
    fn same_under(
        &mut self,
        (x, v): (At, V),
        a: &mut Side,
        (y, w): (At, V),
        b: &mut Side,
        depth: u32,
        seen: &mut Seen,
    ) -> R<bool> {
        let outer =
            [(&mut *a, v), (&mut *b, w)].map(|(s, v)| (!v.is_none()).then(|| s.b.enter(v, depth)));
        let r = self.same_at(x, a, y, b, depth + 1, seen);
        for (s, outer) in [a, b].into_iter().zip(outer) {
            if let Some(outer) = outer {
                s.b.leave(outer);
            }
        }
        r
    }

    /// The place `x` past what stands for another place: a term's variable for its environment's value,
    /// an application without arguments left for its head, a variable for the binder that binds it.
    fn resolve(&mut self, mut x: At, s: &Side, depth: u32) -> R<At> {
        if let At::Term(e, i, d) = x {
            let n = self.ex(e);
            if n.loose_bvar_range() <= d {
                x = self.fixed(e, self.sub_of(s, i));
            } else if let Shape::BVar(k) = n.shape() {
                let env = s.closures.get(i as usize);
                let env = env.map_or(EnvId::EMPTY, Entered::env);
                x = At::Value(self.env_get(env, k - d)?, 0);
            }
        }
        if let At::Fixed(e, _) = x
            && let Shape::BVar(k) = self.ex(e).shape()
        {
            return Ok(At::Bound(k));
        }
        if let At::Value(v, k) = x {
            let n = self.node(v);
            let v = if n.tag == Tag::App && n.c == k {
                V::of_field(n.a)
            } else if k == 0 {
                v
            } else {
                return Ok(x);
            };
            if self.tag(v) == Tag::FVar
                && let Some(outside) = s.b.outside(v)
            {
                return Ok(At::Bound(depth - 1 - outside));
            }
            x = At::Value(v, 0);
        }
        Ok(x)
    }

    /// The value of the part `x` of a closure's term, if it names none of the closure's own binders. All closures that have
    /// this part have one value there, whatever is around it in each, so that a long term that many of them end in is
    /// compared once and not in each (spec 014 FR88).
    fn by_value(&mut self, x: At, s: &mut Side) -> R<Option<V>> {
        match x {
            At::Fixed(e, sub) if self.ex(e).is_closed() => {
                self.eval(e, EnvId::EMPTY, sub).map(Some)
            }
            At::Term(e, i, d) if self.is_trimmed(e) && !self.names_first(e, d) => {
                let Some(c) = s.closures.get_mut(i as usize) else {
                    return Ok(None);
                };
                let mut env = c.envs.get(d as usize).copied();
                while env.is_none() {
                    let under = c.envs.last().copied().unwrap_or(EnvId::EMPTY);
                    c.envs.push(self.push(under, self.w.unread)?);
                    env = c.envs.get(d as usize).copied();
                }
                self.eval(e, env.unwrap_or(EnvId::EMPTY), c.sub).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// The place of `e`, whose loose variables are its closure's own binders', under `sub`.
    fn fixed(&self, e: ExprId, sub: Sub) -> At {
        let levels = self.ex(e).has_level_param();
        At::Fixed(e, if levels { sub } else { Sub::ID })
    }

    /// The place of `e`, a part of the term at `x`, under `more` binders of that term's.
    fn part(&self, x: At, e: ExprId, more: u32) -> At {
        match x {
            At::Term(_, i, d) => At::Term(e, i, d + more),
            At::Fixed(_, sub) => self.fixed(e, sub),
            _ => unreachable!("a value's parts are values"),
        }
    }

    fn sub_of(&self, s: &Side, i: u32) -> Sub {
        s.closures.get(i as usize).map_or(Sub::ID, |c| c.sub)
    }

    /// What stands at the place `x` ([`Vk::resolve`]d) of `s`.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn view(&mut self, mut x: At, s: &mut Side, depth: u32) -> R<View> {
        let e = match x {
            At::Bound(k) => return Ok(View::Leaf(Leaf::Bound(k))),
            At::Term(e, ..) | At::Fixed(e, _) => e,
            At::Value(v, k) => {
                let n = self.node(v);
                let part = |f: u32| At::Value(V::of_field(f), 0);
                match n.tag {
                    Tag::App => {
                        let own = self.last_args(v);
                        let arg = own[own.len() - 1 - k as usize];
                        let f = match self.part_before(v) {
                            Some(before) if k as usize + 1 == own.len() => At::Value(before, 0),
                            _ => At::Value(v, k + 1),
                        };
                        return Ok(View::App(f, At::Value(arg, 0)));
                    }
                    Tag::Sort => return Ok(View::Leaf(Leaf::Sort(LevelId(n.a)))),
                    Tag::Const => {
                        return Ok(View::Leaf(Leaf::Const(NameId(n.a), LevelsId(n.b))));
                    }
                    Tag::FVar => return Ok(View::Leaf(Leaf::FVar(n.a))),
                    Tag::Nat => {
                        let x = u64::from(n.a) | (u64::from(n.b) << 32);
                        return Ok(View::Leaf(Leaf::Nat(x)));
                    }
                    Tag::NatBig => return Ok(View::Leaf(Leaf::NatBig(n.a))),
                    Tag::Str => return Ok(View::Leaf(Leaf::Str(n.a))),
                    Tag::Unread => return Self::no_term(),
                    Tag::Proj => return Ok(View::Proj(NameId(n.a), n.b, part(n.c))),
                    Tag::MData => return Ok(View::Data(MDataId(n.a), part(n.c))),
                    Tag::PiTyped | Tag::Expansion => {
                        let kind = if n.tag == Tag::PiTyped { PI } else { LAM };
                        return Ok(View::Binder(kind, part(n.d), part(n.c), V::of_field(n.b)));
                    }
                    Tag::LetTyped => {
                        let x = V::of_field(n.b);
                        let l = self.lctx[self.node(x).a as usize];
                        let (t, v) = (At::Value(l.ty, 0), At::Value(l.val, 0));
                        return Ok(View::Let(t, v, part(n.c), x, false));
                    }
                    Tag::Lam | Tag::Pi | Tag::Let => {
                        let i = self.number(s.closures.len())?;
                        s.closures.push(Entered {
                            envs: smallvec::smallvec![EnvId::of_field(n.b)],
                            sub: Sub(n.c),
                        });
                        x = At::Term(ExprId(n.a), i, 0);
                        ExprId(n.a)
                    }
                }
            }
        };
        let sub = match x {
            At::Fixed(_, sub) => sub,
            At::Term(_, i, _) => self.sub_of(s, i),
            _ => Sub::ID,
        };
        let part = |w: &Self, e| w.part(x, e, 0);
        let under = |w: &Self, e| w.part(x, e, 1);
        Ok(match self.ex(e).shape() {
            Shape::App(f, a) => View::App(part(self, f), part(self, a)),
            Shape::Lam(t, b) => View::Binder(LAM, part(self, t), under(self, b), V::NONE),
            Shape::Pi(t, b) => View::Binder(PI, part(self, t), under(self, b), V::NONE),
            Shape::Let(t, v) => {
                let (b, dep) = (self.st.let_body(e), self.st.let_nondep(e));
                let (t, v) = (part(self, t), part(self, v));
                View::Let(t, v, under(self, b), V::NONE, dep)
            }
            Shape::Proj(k, x) => View::Proj(self.st.proj_struct(e), k, part(self, x)),
            Shape::MData(k, x) => View::Data(self.metadata(k), part(self, x)),
            Shape::Const(c, ls) => View::Leaf(Leaf::Const(c, self.subst_levels(sub, ls))),
            Shape::Sort(l) => View::Leaf(Leaf::Sort(self.subst_level(sub, l))),
            // A literal: its value's.
            _ => {
                let v = self.eval(e, EnvId::EMPTY, sub)?;
                return self.view(At::Value(v, 0), s, depth);
            }
        })
    }
}

#[cfg(test)]
#[allow(clippy::indexing_slicing)] // tests index what they built
mod tests {
    use super::super::terms::ReadBack;
    use super::super::{EnvId, Sub, Vk};
    use super::*;
    use slean_base::random::Random;
    use slean_term::{BinderInfo, LevelId, LevelsId, NameId, Store, TermsMut};

    thread_local! {
        /// Whether every term has the same 32 bits of hash, under its height.
        pub(super) static ONE_HASH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    /// Runs `f` on the terms of `make` twice: with their hashes, then with one hash for all of a height.
    fn with<T>(make: impl Fn(&mut slean_term::Builder<'_>) -> T, f: impl Fn(&mut Vk<'_>, T)) {
        with_store(make, f);
    }

    /// [`with`] for a checker with terms of its own, or without.
    fn with_store<const OWN: bool, T>(
        make: impl Fn(&mut slean_term::Builder<'_>) -> T,
        f: impl Fn(&mut Vk<'_, OWN>, T),
    ) {
        for one in [false, true] {
            let store = Store::new();
            let terms = {
                let mut b = store.builder();
                make(&mut b)
            };
            let store = store.freeze();
            let env = crate::build_env(&store, &[]).expect("an empty environment");
            ONE_HASH.with(|h| h.set(one));
            f(&mut Vk::new(&store, &env), terms);
            ONE_HASH.with(|h| h.set(false));
        }
    }

    /// spec 014 FR87: a term has one key whatever stands around it: under another number of binders,
    /// with its binders named otherwise, and with a part of it come from the environment.
    #[test]
    fn one_term_has_one_key() {
        let d = BinderInfo::Default;
        with(
            |b| {
                let [f, c, x, y] =
                    ["f", "c", "x", "y"].map(|s| b.mk_name_str(NameId::ANONYMOUS, s));
                let (f, c) = (
                    b.mk_const(f, LevelsId::EMPTY),
                    b.mk_const(c, LevelsId::EMPTY),
                );
                let prop = b.mk_sort(LevelId::ZERO);
                // `x ↦ f (f c) x`, its `c` the variable `i`, or its `f c` the variable `i`.
                let mut open = |i: u32, name: NameId, whole: bool| {
                    let (v, own) = (b.mk_bvar(i + 1), b.mk_bvar(0));
                    let fc = if whole { v } else { b.mk_app(f, v) };
                    let g = b.mk_app(f, fc);
                    let body = b.mk_app(g, own);
                    [
                        b.mk_lam(name, prop, body, d),
                        b.mk_pi(name, prop, body, d),
                        b.mk_let(name, prop, prop, body, false),
                    ]
                };
                let shifted = [open(0, x, false), open(3, y, false), open(2, x, true)];
                let fc = b.mk_app(f, c);
                (c, fc, shifted)
            },
            |w, (c, fc, [at0, at3, whole])| {
                let c = w.eval(c, EnvId::EMPTY, Sub::ID).expect("a value");
                let fc = w.eval(fc, EnvId::EMPTY, Sub::ID).expect("a value");
                let z = w.w.sort0;
                let env0 = w.push_all(EnvId::EMPTY, &[c]).expect("room");
                let env3 = w.push_all(EnvId::EMPTY, &[c, z, z, z]).expect("room");
                let env2 = w.push_all(EnvId::EMPTY, &[fc, z, z]).expect("room");
                let mut keys = Vec::new();
                for i in 0..3 {
                    let vs = [(at0[i], env0), (at3[i], env3), (whole[i], env2)]
                        .map(|(e, env)| w.eval(e, env, Sub::ID).expect("a value"));
                    assert!(
                        vs[0] != vs[1] && vs[1] != vs[2] && vs[0] != vs[2],
                        "three values"
                    );
                    let ks = vs.map(|v| w.key(v).expect("a key"));
                    assert_eq!(ks, [vs[0]; 3], "the first met");
                    // Of an application and a projection of them, too.
                    let apps = vs.map(|v| w.mk_app(c, v)).map(|v| w.key(v).expect("a key"));
                    assert_eq!(apps, [apps[0]; 3]);
                    let projs = vs.map(|v| w.mk_proj(NameId::ANONYMOUS, 1, v));
                    let projs = projs.map(|v| w.key(v).expect("a key"));
                    assert_eq!(projs, [projs[0]; 3]);
                    // Of applications to a hundred of them, whose keys are asked for one after another
                    // or only at the end (spec 014 FR88).
                    for each in [true, false] {
                        let mut apps = [if each { c } else { fc }; 3];
                        for n in 1..=100 {
                            let args = [vs[n % 3], vs[(n + 1) % 3], ks[0]];
                            for (f, a) in apps.iter_mut().zip(args) {
                                *f = w.mk_app(*f, a);
                            }
                            if each || n == 100 {
                                let k = apps.map(|v| w.key(v).expect("a key"));
                                assert_eq!(k, [apps[2]; 3], "{n} arguments");
                            }
                        }
                    }
                    keys.push(ks[0]);
                }
                assert!(keys[0] != keys[1] && keys[1] != keys[2] && keys[0] != keys[2]);
            },
        );
    }

    /// spec 014 FR87: the type of a lambda, its body's type with a variable bound in it, has the key of
    /// the same type written as a term, under binders of its own too.
    #[test]
    fn a_lambda_s_type_has_the_key_of_the_term_it_is() {
        let d = BinderInfo::Default;
        with(
            |b| {
                let n = b.mk_name_str(NameId::ANONYMOUS, "f");
                let f = b.mk_const(n, LevelsId::EMPTY);
                let prop = b.mk_sort(LevelId::ZERO);
                let lam = b.mk_lam(NameId::ANONYMOUS, prop, prop, d);
                // `(x : Prop) → (y : f x) → f (f x y) (z ↦ f z x)`
                let v = |b: &mut slean_term::Builder<'_>, i| b.mk_bvar(i);
                let (x0, x1, y, z, x2) = (v(b, 0), v(b, 1), v(b, 0), v(b, 0), v(b, 2));
                let fx = b.mk_app(f, x0);
                let fxy = b.mk_app(f, x1);
                let fxy = b.mk_app(fxy, y);
                let fz = b.mk_app(f, z);
                let fzx = b.mk_app(fz, x2);
                let g = b.mk_lam(NameId::ANONYMOUS, prop, fzx, d);
                let body = b.mk_app(f, fxy);
                let body = b.mk_app(body, g);
                let inner = b.mk_pi(NameId::ANONYMOUS, fx, body, d);
                (lam, b.mk_pi(NameId::ANONYMOUS, prop, inner, d), fx, body)
            },
            |w, (lam, pi, fx, body)| {
                let prop = w.w.sort0;
                let bound = |w: &mut Vk<'_>, late: bool| {
                    // What `bind_pi` makes of the type of `fun x y => …`, the variables older or younger
                    // than what the types name.
                    if late {
                        w.eval(body, EnvId::EMPTY, Sub::ID).ok();
                    }
                    let (x, t) = w.with_local(prop, V::NONE, |w, x| {
                        let env = w.push(EnvId::EMPTY, x).expect("room");
                        let dom = w.eval(fx, env, Sub::ID).expect("a value");
                        let (y, t) = w.with_local(dom, V::NONE, |w, y| {
                            let env = w.push(env, y).expect("room");
                            (y, w.eval(body, env, Sub::ID).expect("a value"))
                        });
                        (x, w.bind_pi(&[(lam, y, dom)], t).expect("a type"))
                    });
                    w.bind_pi(&[(lam, x, prop)], t).expect("a type")
                };
                let (first, second) = (bound(w, false), bound(w, false));
                assert_ne!(first, second, "other variables");
                let written = w.eval(pi, EnvId::EMPTY, Sub::ID).expect("a value");
                let keys = [written, first, second].map(|v| w.key(v).expect("a key"));
                assert_eq!(keys, [written; 3]);
            },
        );
    }

    /// spec 014 FR84: metadata is told apart by its content, a piece of syntax by what it says and not by
    /// where it stands: a term has one value under two maps that Lean's `==` finds equal, two under others.
    #[test]
    fn metadata_is_one_for_one_content() {
        with(
            |b| {
                let [k, x, y] = ["k", "x", "y"].map(|s| b.mk_name_str(NameId::ANONYMOUS, s));
                let sources = ["let x := y", "y + x"].map(|s| b.intern_str(s));
                let mut said = |of: usize, start: u64, val: NameId, atom: bool| {
                    let raw_val = Substring {
                        str: sources[of],
                        start,
                        stop: start + 1,
                    };
                    let info = SourceInfo::Synthetic {
                        pos: start,
                        end_pos: start + 1,
                        canonical: false,
                    };
                    let node = if atom {
                        let val = b.intern_str(if val == x { "x" } else { "y" });
                        SyntaxNode::Atom { info, val }
                    } else {
                        SyntaxNode::Ident {
                            info,
                            raw_val,
                            val,
                            preresolved: Vec::new(),
                        }
                    };
                    let leaf = b.intern_syntax(node);
                    let whole = b.intern_syntax(SyntaxNode::Node {
                        info: SourceInfo::None,
                        kind: k,
                        args: vec![leaf],
                    });
                    b.intern_mdata(KVMap(vec![(k, DataValue::Syntax(whole))]))
                };
                // `x` in either source, `y` in either, a name that is not what the text says, and atoms.
                let mut maps = vec![
                    vec![said(0, 4, x, false), said(1, 4, x, false)],
                    vec![said(0, 9, y, false), said(1, 0, y, false)],
                    vec![said(0, 4, y, false)],
                    vec![said(0, 4, x, true), said(1, 4, x, true)],
                    vec![said(0, 9, y, true)],
                ];
                let mut plain = |v| b.intern_mdata(KVMap(vec![(k, v)]));
                maps.push(vec![
                    plain(DataValue::Bool(true)),
                    plain(DataValue::Bool(true)),
                ]);
                maps.push(vec![plain(DataValue::Bool(false))]);
                maps.push(vec![b.intern_mdata(KVMap(Vec::new()))]);
                let prop = b.mk_sort(LevelId::ZERO);
                let term = |b: &mut slean_term::Builder<'_>, m| b.mk_mdata(m, prop);
                maps.into_iter()
                    .map(|l| l.into_iter().map(|m| term(b, m)).collect::<Vec<_>>())
                    .collect::<Vec<_>>()
            },
            |w, terms| {
                let mut seen = Vec::new();
                for same in terms {
                    let v: Vec<V> = same
                        .iter()
                        .map(|&e| w.eval(e, EnvId::EMPTY, Sub::ID).expect("a value"))
                        .collect();
                    assert!(v.iter().all(|&x| x == v[0]));
                    assert!(!seen.contains(&v[0]));
                    seen.push(v[0]);
                }
            },
        );
    }

    /// So many variables stand around a term made at random.
    const ENV: usize = 5;

    /// The closed terms and those with variables that [`random_value`] makes values of, and what the universe parameter
    /// `u` in them may stand for.
    struct Parts {
        u: NameId,
        levels: Vec<LevelsId>,
        leaves: Vec<ExprId>,
        open: Vec<ExprId>,
        lam: ExprId,
        dependent: ExprId,
        data: [MDataId; 2],
    }

    /// Two that aren't one to Lean.
    fn metadata(b: &mut slean_term::Builder<'_>) -> [MDataId; 2] {
        let c = b.mk_name_str(NameId::ANONYMOUS, "c");
        [false, true].map(|v| b.intern_mdata(KVMap(vec![(c, DataValue::Bool(v))])))
    }

    /// A term with [`ENV`] variables around it, and `under` binders of its own.
    fn random_term(
        b: &mut slean_term::Builder<'_>,
        r: &mut Random,
        size: u32,
        under: u32,
    ) -> ExprId {
        let n = NameId::ANONYMOUS;
        let part = |b: &mut _, r: &mut _, under| random_term(b, r, size - 1, under);
        match if size == 0 {
            r.below(5u32)
        } else {
            r.below(13)
        } {
            0..=2 => b.mk_bvar(r.below(under + ENV as u32)),
            3 => b.mk_sort(LevelId::ZERO),
            4 => {
                let u = b.mk_name_str(n, "u");
                let u = b.mk_param(u);
                let u = (0..r.below(3u32)).fold(u, |l, _| b.mk_succ(l));
                match r.below(2u32) {
                    0 => b.mk_sort(u),
                    _ => {
                        let (c, u) = (b.mk_name_str(n, "c"), b.intern_levels(&[u]));
                        b.mk_const(c, u)
                    }
                }
            }
            5 => {
                let (t, x) = (part(b, r, under), part(b, r, under + 1));
                b.mk_lam(n, t, x, BinderInfo::Default)
            }
            6 => {
                let (t, x) = (part(b, r, under), part(b, r, under + 1));
                b.mk_pi(n, t, x, BinderInfo::Default)
            }
            7 => {
                let (t, v) = (part(b, r, under), part(b, r, under));
                let x = part(b, r, under + 1);
                b.mk_let(n, t, v, x, r.below(2u32) == 0)
            }
            8 => {
                let x = part(b, r, under);
                b.mk_proj(n, r.below(2), x)
            }
            9 => {
                let (m, x) = (metadata(b)[r.below(2usize)], part(b, r, under));
                b.mk_mdata(m, x)
            }
            _ => {
                let (f, a) = (part(b, r, under), part(b, r, under));
                b.mk_app(f, a)
            }
        }
    }

    /// A value made at random, in the ways the checker makes them, that may name the variables `scope`.
    fn random_value(
        w: &mut Vk<'_, true>,
        p: &Parts,
        r: &mut Random,
        size: u32,
        scope: &mut Vec<V>,
    ) -> R<V> {
        if size == 0 || r.below(8u32) == 0 {
            let i = r.below(p.leaves.len() + scope.len());
            return match scope.get(i) {
                Some(&x) => Ok(x),
                None => w.eval(p.leaves[i - scope.len()], EnvId::EMPTY, Sub::ID),
            };
        }
        let size = size - 1;
        match r.below(9u32) {
            0..=2 => {
                let mut around = [V::NONE; ENV];
                for v in &mut around {
                    *v = random_value(w, p, r, size, scope)?;
                }
                let env = w.push_all(EnvId::EMPTY, &around)?;
                let sub = match p.levels.get(r.below(p.levels.len() + 1)) {
                    Some(&of) => w.mk_sub(NameId::ANONYMOUS, &[p.u], of)?,
                    None => Sub::ID,
                };
                w.eval(p.open[r.below(p.open.len())], env, sub)
            }
            3 | 4 => {
                let f = random_value(w, p, r, size, scope)?;
                let n = r.below(3u32) + 1;
                let args: R<Vec<V>> = (0..n).map(|_| random_value(w, p, r, size, scope)).collect();
                Ok(w.mk_apps(f, &args?))
            }
            5 => {
                let x = random_value(w, p, r, size, scope)?;
                if r.below(2u32) == 0 {
                    return Ok(w.mk_mdata(p.data[r.below(2usize)], x));
                }
                Ok(w.mk_proj(NameId::ANONYMOUS, r.below(2), x))
            }
            // The type of a lambda.
            6 | 7 => {
                let d = random_value(w, p, r, size, scope)?;
                let (x, t) = w.with_local(d, V::NONE, |w, x| {
                    scope.push(x);
                    let t = random_value(w, p, r, size, scope);
                    scope.pop();
                    (x, t)
                });
                w.bind_pi(&[(p.lam, x, d)], t?)
            }
            // The type of a `let`.
            _ => {
                let (d, v) = (
                    random_value(w, p, r, size, scope)?,
                    random_value(w, p, r, size, scope)?,
                );
                let (x, t) = w.with_local(d, v, |w, x| {
                    scope.push(x);
                    let t = random_value(w, p, r, size, scope);
                    scope.pop();
                    (x, t)
                });
                w.bind_lets(&[(p.dependent, x)], t?)
            }
        }
    }

    /// spec 014 FR87, FR88: a value's key is that of the term it stands for, which reading it back tells: values made at random,
    /// each made a second time with other variables and a third time of its term as it's written, have one key, and those of
    /// other terms have others.
    #[test]
    fn a_value_has_the_key_of_its_term() {
        for case in 0..400 {
            with_store(
                |b| {
                    let r = &mut Random::of_case(87, case);
                    let n = NameId::ANONYMOUS;
                    let [f, c] = ["f", "c"].map(|s| b.mk_name_str(n, s));
                    let prop = b.mk_sort(LevelId::ZERO);
                    let u = b.mk_name_str(n, "u");
                    let of = [b.mk_param(u), LevelId::ZERO, b.mk_succ(LevelId::ZERO)];
                    let levels = of.map(|l| b.intern_levels(&[l]));
                    Parts {
                        u,
                        levels: levels.to_vec(),
                        leaves: vec![
                            prop,
                            b.mk_sort(of[2]),
                            b.mk_const(f, LevelsId::EMPTY),
                            b.mk_const(c, levels[1]),
                            b.mk_nat_small(7),
                        ],
                        open: (0..8).map(|_| random_term(b, r, 4, 0)).collect(),
                        lam: b.mk_lam(n, prop, prop, BinderInfo::Default),
                        dependent: b.mk_let(n, prop, prop, prop, false),
                        data: metadata(b),
                    }
                },
                |w, p| {
                    let mut key_of: FxHashMap<ExprId, V> = Default::default();
                    let mut term_of: FxHashMap<V, ExprId> = Default::default();
                    let mut read = ReadBack::new(Default::default());
                    for i in 0..12 {
                        let seed = Random::of_case(case, i).bits();
                        let make = |w: &mut Vk<'_, true>| {
                            random_value(w, &p, &mut Random::new(seed), 4, &mut Vec::new())
                                .expect("a value")
                        };
                        let (first, again) = (make(w), make(w));
                        let term = w.term_of(first, &mut read).expect("a term");
                        assert_eq!(w.term_of(again, &mut read).ok(), Some(term), "{case} {i}");
                        let written = w.eval(term, EnvId::EMPTY, Sub::ID).expect("a value");
                        for v in [first, again, written] {
                            let k = w.key(v).expect("a key");
                            assert_eq!(
                                *key_of.entry(term).or_insert(k),
                                k,
                                "{case} {i}: {}",
                                w.pp(v, 9)
                            );
                            assert_eq!(
                                *term_of.entry(k).or_insert(term),
                                term,
                                "{case} {i}: {}",
                                w.pp(v, 9)
                            );
                        }
                    }
                },
            );
        }
    }

    /// spec 014 FR88: a term that many closures end in is compared once and not again for each: terms that each hold the one
    /// before take twice the steps where there are twice as many, not four times, whether the long part is closed, names a
    /// variable of the closure's environment or stands under a binder of the closure's own. (`simp`'s proof about a tuple of
    /// 5,000 parts, with the tuple's type at each of its ends, took 50 s, Lean 0.16.)
    #[test]
    fn a_term_s_tail_is_compared_once_for_all_that_end_in_it() {
        let steps = |n: usize, named: bool, under: bool| {
            let total = std::cell::Cell::new(0);
            with(
                |b| {
                    let d = BinderInfo::Default;
                    let f = b.mk_name_str(NameId::ANONYMOUS, "f");
                    let f = b.mk_const(f, LevelsId::EMPTY);
                    let prop = b.mk_sort(LevelId::ZERO);
                    // `x ↦ f tail x`, or `x y ↦ f tail x`, for a tail under those binders.
                    let ending = |b: &mut slean_term::Builder<'_>, tail| {
                        let ft = b.mk_app(f, tail);
                        let x = b.mk_bvar(u32::from(under));
                        let mut e = b.mk_app(ft, x);
                        for _ in 0..=u32::from(under) {
                            e = b.mk_lam(NameId::ANONYMOUS, prop, e, d);
                        }
                        e
                    };
                    let outer = b.mk_bvar(1 + u32::from(under));
                    let open = ending(b, outer);
                    // `f f (f f (… a))`, its `a` the constant or the variable of the environment.
                    let last =
                        |b: &mut slean_term::Builder<'_>, i| if named { b.mk_bvar(i) } else { f };
                    let (mut tail, mut inside) = (last(b, 0), last(b, 1 + u32::from(under)));
                    let mut all = Vec::new();
                    for _ in 0..n {
                        let ff = b.mk_app(f, f);
                        tail = b.mk_app(ff, tail);
                        inside = b.mk_app(ff, inside);
                        all.push((tail, ending(b, inside)));
                    }
                    (f, open, all)
                },
                |w, (f, open, all)| {
                    let f = w.eval(f, EnvId::EMPTY, Sub::ID).expect("a value");
                    let around = w.push(EnvId::EMPTY, f).expect("room");
                    for (tail, whole) in all {
                        // The same term, its tail from the environment, and written in it.
                        let tail = w.eval(tail, around, Sub::ID).expect("a value");
                        let env = w.push(EnvId::EMPTY, tail).expect("room");
                        let v = w.eval(open, env, Sub::ID).expect("a value");
                        let u = w.eval(whole, around, Sub::ID).expect("a value");
                        assert_ne!(v, u, "two values");
                        let (mut a, mut b, mut seen) = Default::default();
                        let (x, y) = (At::Value(v, 0), At::Value(u, 0));
                        let same = w.same_parts(x, &mut a, y, &mut b, 0, &mut seen);
                        assert_eq!(same.ok(), Some(true));
                        total.set(total.get() + seen.steps);
                    }
                },
            );
            total.get()
        };
        for (named, under) in [(false, false), (true, false), (false, true), (true, true)] {
            let (one, two) = (steps(200, named, under), steps(400, named, under));
            assert!(two < 3 * one, "{one} steps, and {two} for twice as many");
        }
    }

    /// spec 014 FR88: what a comparison meets of functions inside one another grows with their number, however many variables
    /// each of them names, more than an environment is trimmed for too: `Xₖ₊₁ = h (fun _ => g Xₖ)`, or with `Xₖ` in it twice, once
    /// under no more binder and once under one more. (A value for each part and a key for that took 33 s for 800 of them that
    /// name 800 variables, and 0.2 s without.)
    #[test]
    fn functions_inside_one_another_are_compared_in_as_many_steps() {
        // (a debug build takes most of a mebibyte for them)
        const STACK: usize = 128 << 20;
        let steps = |levels: u32, vars: u32, twice: bool| {
            let total = std::cell::Cell::new(0);
            with(
                |b| {
                    let n = NameId::ANONYMOUS;
                    let [f, g, h] = ["f", "g", "h"].map(|s| b.mk_name_str(n, s));
                    let [f, g, h] = [f, g, h].map(|c| b.mk_const(c, LevelsId::EMPTY));
                    let prop = b.mk_sort(LevelId::ZERO);
                    [0, 1].map(|more| {
                        let mut x = f;
                        for i in 0..vars {
                            // (The first is the outermost function's own, the others are the environment's.)
                            let v = b.mk_bvar(levels + if i == 0 { 0 } else { more + i });
                            x = b.mk_app(x, v);
                        }
                        for _ in 0..levels {
                            let mut e = h;
                            for f in [g, f].into_iter().take(1 + usize::from(twice)) {
                                let gx = b.mk_app(f, x);
                                let gx = b.mk_lam(n, prop, gx, BinderInfo::Default);
                                e = b.mk_app(e, gx);
                            }
                            x = e;
                        }
                        b.mk_lam(n, prop, x, BinderInfo::Default)
                    })
                },
                |w, terms| {
                    w.set_stack_room(STACK);
                    let a = w.w.sort0;
                    // The same term under other numbers of variables: two closures of one term.
                    let vs = [0, 1].map(|more: usize| {
                        let env = vec![a; vars as usize + more];
                        let env = w.push_all(EnvId::EMPTY, &env).expect("room");
                        w.eval(terms[more], env, Sub::ID).expect("a value")
                    });
                    assert_ne!(vs[0], vs[1], "two values");
                    let (mut a, mut b, mut seen) = Default::default();
                    let [x, y] = vs.map(|v| At::Value(v, 0));
                    let same = w.same_parts(x, &mut a, y, &mut b, 0, &mut seen);
                    assert_eq!(same.ok(), Some(true));
                    total.set(total.get() + seen.steps + w.vals.len() as u64);
                },
            );
            total.get()
        };
        let check = move || {
            for (vars, twice) in [(3, false), (3, true), (300, false), (300, true)] {
                let (one, two) = (steps(100, vars, twice), steps(200, vars, twice));
                let around = 8 * u64::from(vars);
                assert!(
                    two < 3 * one + around,
                    "{one} steps and values, and {two} for twice as many, {vars} variables"
                );
            }
        };
        let thread = std::thread::Builder::new().stack_size(STACK).spawn(check);
        let checked = thread.expect("a thread").join();
        checked.unwrap_or_else(|e| std::panic::resume_unwind(e));
    }

    /// spec 014 FR88: a part of a closure's term is taken for its value however many variables are around it, those of the
    /// closure's own binders and those of its environment: past the most that an environment is trimmed for too, where it
    /// stays as it is.
    #[test]
    fn a_part_is_what_its_variables_stand_for_however_many_are_around() {
        for (own, outer) in [
            (1, 1),
            (1, 63),
            (40, 40),
            (63, 1),
            (64, 1),
            (65, 1),
            (130, 5),
            (2, 16_400),
        ] {
            with(
                |b| {
                    let d = BinderInfo::Default;
                    let [f, c] = ["f", "c"].map(|s| b.mk_name_str(NameId::ANONYMOUS, s));
                    let [f, c] = [f, c].map(|n| b.mk_const(n, LevelsId::EMPTY));
                    let prop = b.mk_sort(LevelId::ZERO);
                    // `x₁ … xₙ ↦ f (f a) x₁`, its `a` the last variable of the environment, or `c`, or the binder's own `x₁`.
                    let whole = |b: &mut slean_term::Builder<'_>, a| {
                        let fa = b.mk_app(f, a);
                        let g = b.mk_app(f, fa);
                        let x = b.mk_bvar(own - 1);
                        let mut e = b.mk_app(g, x);
                        for _ in 0..own {
                            e = b.mk_lam(NameId::ANONYMOUS, prop, e, d);
                        }
                        e
                    };
                    let (last, mine) = (b.mk_bvar(own + outer - 1), b.mk_bvar(own - 1));
                    (c, [last, c, mine].map(|a| whole(b, a)))
                },
                |w, (c, [open, closed, other])| {
                    let c = w.eval(c, EnvId::EMPTY, Sub::ID).expect("a value");
                    let prop = w.w.sort0;
                    let mut around = vec![prop; outer as usize];
                    let mut keys = Vec::new();
                    for last in [c, prop] {
                        around[0] = last;
                        let env = w.push_all(EnvId::EMPTY, &around).expect("room");
                        let vs = [open, closed, other]
                            .map(|e| w.eval(e, env, Sub::ID).expect("a value"));
                        keys.extend(vs.map(|v| w.key(v).expect("a key")));
                    }
                    let [x, y, z, o, p, q] = keys[..] else {
                        panic!()
                    };
                    assert_eq!((x, y, z), (p, p, q), "one term each");
                    assert!(o != p && o != q && p != q, "three terms");
                },
            );
        }
    }

    /// spec 014 FR88: whether a term names one of the innermost binders around it, however many are, is what its variables say.
    #[test]
    fn a_term_names_the_binders_that_its_variables_say() {
        const MOST: u32 = super::super::TRIM_MAX;
        const SETS: [&[u32]; 13] = [
            &[],
            &[0],
            &[5],
            &[5, 62],
            &[63],
            &[64, 130],
            &[130],
            &[1, 200],
            &[128],
            &[191, 64],
            &[MOST - 1],
            &[130, MOST],
            &[MOST, MOST + 1],
        ];
        let many = (0..320).chain([4_096, MOST - 1, MOST, MOST + 1, MOST + 2]);
        with(
            |b| {
                let f = b.mk_name_str(NameId::ANONYMOUS, "f");
                let f = b.mk_const(f, LevelsId::EMPTY);
                let prop = b.mk_sort(LevelId::ZERO);
                SETS.map(|vars| {
                    let mut e = f;
                    for &i in vars {
                        // Under a binder of its own, too.
                        let (x, y) = (b.mk_bvar(i), b.mk_bvar(i + 1));
                        let g = b.mk_lam(NameId::ANONYMOUS, prop, y, BinderInfo::Default);
                        let a = if i % 2 == 0 { x } else { g };
                        e = b.mk_app(e, a);
                    }
                    (e, vars)
                })
            },
            |w, terms| {
                for (e, vars) in terms {
                    for d in many.clone() {
                        let named = vars.iter().any(|&i| i < d);
                        assert_eq!(w.names_first(e, d), named, "{vars:?} under {d}");
                    }
                }
            },
        );
    }

    /// spec 014 FR88: the binders around a place that a value may name are those that looking at each one finds, whether their
    /// variables were made in the order of the binders, as nearly always, or not.
    #[test]
    fn a_variable_is_found_among_the_binders_around() {
        let r = &mut Random::of_case(88, 0);
        let mut b = Binders::default();
        let (mut all, mut outer) = (Vec::<(u32, u32, u64)>::new(), Vec::new());
        let mut entered = 0;
        for step in 0..4_000u32 {
            if all.is_empty() || r.below(5u32) > 1 {
                let last = all.last().map_or(0, |x| x.0);
                let in_order = step % 400 < 300;
                let x = match in_order {
                    true => last + r.below(3u32),
                    false => r.below(last + 5),
                };
                let outside = all.len() as u32;
                entered += 1;
                outer.push(b.enter(V::of_field(x), outside));
                all.push((x, outside, entered));
            } else {
                all.pop();
                b.leave(outer.pop().expect("as many"));
            }
            assert_eq!(b.now, all.last().map_or(0, |x| x.2));
            let in_order = all.windows(2).all(|x| x[0].0 <= x[1].0);
            assert_eq!(
                b.older == 0,
                in_order,
                "looked at one by one only where they have to be"
            );
            let most = all.iter().map(|x| x.0).max().unwrap_or(0) + 2;
            for v in [0, r.below(most), r.below(most), most] {
                let before = all.iter().rev().find(|x| x.0 <= v);
                let it = all.iter().rev().find(|x| x.0 == v);
                let v = V::of_field(v);
                assert_eq!(b.may_be_in(v, true), before.is_some());
                assert_eq!(b.around(v, true), before.map_or(0, |x| x.2));
                assert_eq!(b.outside(v), it.map(|x| x.1));
                assert!(!b.may_be_in(v, false) && b.around(v, false) == 0);
            }
        }
    }

    /// spec 014 FR87: a part of a term is compared once, however many binders are around it at each of its
    /// uses: in a term's own binders, and in those the checker made of a chain of lambdas.
    #[test]
    fn a_shared_part_is_compared_once() {
        const N: u64 = 100;
        let steps = |w: &mut Vk<'_>, v: V, u: V| {
            assert_ne!(v, u, "two values");
            let (mut a, mut b, mut seen) = Default::default();
            let (x, y) = (At::Value(v, 0), At::Value(u, 0));
            let same = w.same_parts(x, &mut a, y, &mut b, 0, &mut seen);
            assert_eq!(same.ok(), Some(true));
            assert!(seen.steps < 10 * N, "{} comparisons", seen.steps);
        };
        with(
            |b| {
                let f = b.mk_name_str(NameId::ANONYMOUS, "f");
                let f = b.mk_const(f, LevelsId::EMPTY);
                let prop = b.mk_sort(LevelId::ZERO);
                // `fun x … x => f`, and `fun x => f (fun x => f (…) part) part`, by either name of `x`.
                let terms = ["x", "y"].map(|x| {
                    let x = b.mk_name_str(NameId::ANONYMOUS, x);
                    let mut part = f;
                    for _ in 0..N {
                        part = b.mk_lam(x, prop, part, BinderInfo::Default);
                    }
                    let mut e = f;
                    for _ in 0..N {
                        let g = b.mk_app(f, e);
                        let g = b.mk_app(g, part);
                        e = b.mk_lam(x, prop, g, BinderInfo::Default);
                    }
                    e
                });
                (f, terms)
            },
            |w, (f, terms)| {
                let [v, u] = terms.map(|e| w.eval(e, EnvId::EMPTY, Sub::ID).expect("a value"));
                steps(w, v, u);
                // `(x : Prop) → (y₁ : f part x) → (y₂ : f part y₁) → …`, whose part names `x`.
                let (f, prop) = (
                    w.eval(f, EnvId::EMPTY, Sub::ID).expect("a value"),
                    w.w.sort0,
                );
                let lam = terms[0];
                let [v, u] = [(); 2].map(|()| {
                    let x = w.open_local(prop, V::NONE);
                    let mut part = x;
                    for _ in 0..N {
                        part = w.mk_app(f, part);
                    }
                    let (mut chain, mut last) = (vec![(lam, x, prop)], x);
                    for _ in 0..N {
                        let d = w.mk_apps(f, &[part, last]);
                        last = w.open_local(d, V::NONE);
                        chain.push((lam, last, d));
                    }
                    let t = w.bind_pi(&chain, last).expect("a type");
                    for &(_, x, _) in chain.iter().rev() {
                        w.close(x);
                    }
                    t
                });
                steps(w, v, u);
            },
        );
    }

    /// spec 014 FR87: the type of a chain of Pis is found with nothing looked up for the Pis inside it, as
    /// in Lean's `infer_pi`, whether a term is the chain or the type the checker made of a lambda. (A key
    /// for each read the rest of the chain: 16,000 binders took 33 s, Lean 0.1 s.)
    #[test]
    fn a_chain_of_binders_asks_for_no_key_inside_it() {
        let d = BinderInfo::Default;
        const N: u32 = 100;
        with(
            |b| {
                let prop = b.mk_sort(LevelId::ZERO);
                let first = b.mk_bvar(N - 1);
                // `(x₁ … xₙ : Prop) → x₁`, and `fun x₁ … xₙ : Prop => x₁`, of type `(x₁ … xₙ : Prop) → Prop`.
                let (mut pi, mut lam) = (first, first);
                for _ in 0..N {
                    pi = b.mk_pi(NameId::ANONYMOUS, prop, pi, d);
                    lam = b.mk_lam(NameId::ANONYMOUS, prop, lam, d);
                }
                (pi, lam)
            },
            |w, (pi, lam)| {
                let pi = w.eval(pi, EnvId::EMPTY, Sub::ID).expect("a value");
                assert_eq!(w.type_of(pi).ok(), Some(w.w.sort0), "a proposition");
                assert_eq!(w.check_v(pi).ok(), Some(w.w.sort0));
                let lam = w.eval(lam, EnvId::EMPTY, Sub::ID).expect("a value");
                let t = w.check_v(lam).expect("a type");
                assert_eq!(w.tag(t), Tag::PiTyped);
                let s = w.type_of(t).expect("a sort");
                let one = w.st.mk_succ(LevelId::ZERO);
                assert_eq!(s, w.mk_sort(one));
                assert_eq!(w.lctx.opened(), [], "every variable is closed");
                assert!(w.keys.len() < 10, "{} keys", w.keys.len());
            },
        );
    }

    /// spec 014 FR87, FR88: an application to very many arguments, which holds its last ones alone, has
    /// one key where they name a variable bound around it, whether a term or the checker binds it; and
    /// another key when one argument, wherever it stands, is another.
    #[test]
    fn a_long_application_under_a_binder_has_one_key() {
        let d = BinderInfo::Default;
        for n in [1, 31, 32, 33, 64, 65, 100usize] {
            with(
                |b| {
                    let f = b.mk_name_str(NameId::ANONYMOUS, "f");
                    let f = b.mk_const(f, LevelsId::EMPTY);
                    let prop = b.mk_sort(LevelId::ZERO);
                    let lam = b.mk_lam(NameId::ANONYMOUS, prop, prop, d);
                    let (x, under) = (b.mk_bvar(0), b.mk_bvar(1));
                    let fz = b.mk_app(f, x);
                    let fzx = b.mk_app(fz, under);
                    let g = b.mk_lam(NameId::ANONYMOUS, prop, fzx, d);
                    // `f x (z ↦ f z x) x …`, or with `f x` for one argument.
                    let mut bodies = Vec::new();
                    for other in [None, Some(0), Some(n / 2), Some(n - 1)] {
                        let mut e = f;
                        for i in 0..n {
                            let a = if i % 2 == 0 { x } else { g };
                            e = b.mk_app(e, if other == Some(i) { fz } else { a });
                        }
                        bodies.push((e, b.mk_pi(NameId::ANONYMOUS, prop, e, d)));
                    }
                    bodies.sort_unstable();
                    bodies.dedup();
                    (lam, bodies)
                },
                |w, (lam, bodies)| {
                    let prop = w.w.sort0;
                    let mut keys = FxHashSet::default();
                    for &(body, pi) in &bodies {
                        let bound = |w: &mut Vk<'_>| {
                            let (x, t) = w.with_local(prop, V::NONE, |w, x| {
                                let env = w.push(EnvId::EMPTY, x).expect("room");
                                (x, w.eval(body, env, Sub::ID).expect("a value"))
                            });
                            w.bind_pi(&[(lam, x, prop)], t).expect("a type")
                        };
                        let vs = [
                            bound(w),
                            w.eval(pi, EnvId::EMPTY, Sub::ID).expect("a value"),
                            bound(w),
                        ];
                        let ks = vs.map(|v| w.key(v).expect("a key"));
                        assert_eq!(ks, [vs[0]; 3], "{n} arguments");
                        assert!(keys.insert(vs[0]), "{n} arguments, another one");
                    }
                },
            );
        }
    }

    /// spec 014 FR87: a chain of a million terms, each a binder around the one before, has a million hashes
    /// (one of 32 bits came back to one of its own after some 80,000).
    #[test]
    fn a_long_chain_of_binders_has_as_many_hashes() {
        for tag in [LAM, PI, LET] {
            let mut met = FxHashSet::default();
            let mut h = leaf(CONST, 1, 0);
            for height in 0..1_000_000 {
                assert!(h >> 32 == height && met.insert(h));
                h = mix(tag, leaf(SORT, 1, 0), h);
            }
        }
    }

    /// spec 014 FR87: a term's key is found whatever terms have its hash, those that hold the term among
    /// them: only terms of one height are compared, whose parts are lower.
    #[test]
    fn a_term_among_others_of_its_hash_has_a_key() {
        let d = BinderInfo::Default;
        with(
            |b| {
                let [f, c] = ["f", "c"].map(|s| b.mk_name_str(NameId::ANONYMOUS, s));
                let (f, c) = (
                    b.mk_const(f, LevelsId::EMPTY),
                    b.mk_const(c, LevelsId::EMPTY),
                );
                let prop = b.mk_sort(LevelId::ZERO);
                let (x, y) = (b.mk_bvar(1), b.mk_bvar(0));
                let g = b.mk_app(f, x);
                let g = b.mk_app(g, y);
                (b.mk_lam(NameId::ANONYMOUS, prop, g, d), c)
            },
            |w, (e, c)| {
                // The first is `c`, each other `fun y => f x y` of the one before, `x`.
                let mut vs = vec![w.eval(c, EnvId::EMPTY, Sub::ID).expect("a value")];
                for i in 0..6 {
                    let env = w.push_all(EnvId::EMPTY, &[vs[i]]).expect("room");
                    vs.push(w.eval(e, env, Sub::ID).expect("a value"));
                }
                // The one that holds them all has its key first.
                for i in [6, 1, 2, 3, 4, 5, 0] {
                    assert_eq!(w.key(vs[i]).expect("a key"), vs[i], "{i}");
                }
            },
        );
    }

    /// spec 014 FR87: terms that differ in one place have keys of their own, when their hashes are the
    /// same too: the hash finds a term's key, and the terms decide it.
    #[test]
    fn terms_that_differ_have_other_keys_whatever_their_hashes() {
        let d = BinderInfo::Default;
        with(
            |b| {
                let [n, m, x, y] =
                    ["n", "m", "x", "y"].map(|s| b.mk_name_str(NameId::ANONYMOUS, s));
                let one = b.mk_succ(LevelId::ZERO);
                let us = [b.intern_levels(&[LevelId::ZERO]), b.intern_levels(&[one])];
                let (p, t) = (b.mk_sort(LevelId::ZERO), b.mk_sort(one));
                let mut bodies = vec![p, t];
                bodies.extend([
                    b.mk_const(n, LevelsId::EMPTY),
                    b.mk_const(m, LevelsId::EMPTY),
                    b.mk_const(n, us[0]),
                    b.mk_const(n, us[1]),
                    b.mk_bvar(0),
                    b.mk_bvar(1),
                    b.mk_bvar(2),
                    b.mk_nat_small(1),
                    b.mk_nat_small(2),
                ]);
                let c = bodies.clone();
                for (f, a) in [(2, 3), (3, 2), (2, 2), (6, 2), (2, 6), (7, 2), (2, 7)] {
                    bodies.push(b.mk_app(c[f], c[a]));
                }
                for (s, i, x) in [(n, 0, 2), (n, 1, 2), (m, 0, 2), (n, 0, 3), (n, 0, 6)] {
                    bodies.push(b.mk_proj(s, i, c[x]));
                }
                for (ty, body) in [(0, 6), (1, 6), (0, 7), (0, 8)] {
                    bodies.push(b.mk_lam(n, c[ty], c[body], d));
                    bodies.push(b.mk_pi(n, c[ty], c[body], d));
                    for dep in [false, true] {
                        bodies.push(b.mk_let(n, c[ty], c[2], c[body], dep));
                        bodies.push(b.mk_let(n, c[ty], c[3], c[body], dep));
                    }
                }
                let mut all = Vec::new();
                for &x in &bodies {
                    all.push(b.mk_lam(n, p, x, d));
                    all.push(b.mk_pi(n, p, x, d));
                }
                (all, [x, y])
            },
            |w, (all, outer)| {
                let outer = outer.map(|x| w.mk_const(x, LevelsId::EMPTY));
                let env = w.push_all(EnvId::EMPTY, &outer).expect("room");
                let vs: Vec<V> = all
                    .iter()
                    .map(|&e| w.eval(e, env, Sub::ID).expect("a value"))
                    .collect();
                for (i, &v) in vs.iter().enumerate() {
                    assert_eq!(w.key(v).expect("a key"), v, "{i}: {}", w.pp(v, 9));
                    for (j, &u) in vs.iter().enumerate() {
                        assert_eq!(w.same_term(v, u).expect("no error"), i == j, "{i} {j}");
                    }
                }
            },
        );
    }
}
