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

/// The variables bound by the types of lambdas and `let`s around the place being read, each with the
/// number of binders outside its own.
#[derive(Default)]
struct Binders {
    /// With what [`Binders::now`] was then.
    vars: SmallVec<[(V, u32, u64); 4]>,
    /// Which binders these are, among all that were entered.
    now: u64,
    entered: u64,
    /// What the values that may name them hash to, by the binders around the place.
    done: FxHashMap<(V, u32, u64), u64>,
}

impl Binders {
    /// Whether a value made as `v` may name one of them (a value names only variables made before it).
    fn may_be_in(&self, v: V, open: bool) -> bool {
        open && self.vars.iter().any(|&(x, ..)| x.0 <= v.0)
    }

    /// The binders whose variables a value made as `v` may name, by the innermost of them ([`Binders::now`]).
    fn around(&self, v: V, open: bool) -> u64 {
        let named = self.vars.iter().rev().find(|&&(x, ..)| x.0 <= v.0);
        named.filter(|_| open).map_or(0, |&(.., now)| now)
    }

    /// Enters a binder of the variable `x`, `outside` binders around it: what [`Binders::leave`] takes.
    fn enter(&mut self, x: V, outside: u32) -> u64 {
        self.entered += 1;
        self.vars.push((x, outside, self.entered));
        std::mem::replace(&mut self.now, self.entered)
    }

    fn leave(&mut self, outer: u64) {
        self.vars.pop();
        self.now = outer;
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

/// How many terms of a closure are read before what they hash to is kept, and how many places are compared before those found equal
/// are: a term's parts are shared, and reading them again at each use takes a time exponential in its depth.
const KEPT_FROM: u64 = 64;

/// [`KEPT_FROM`]; none in some tests, whose terms are small.
#[inline(always)]
fn kept_from() -> u64 {
    #[cfg(test)]
    if tests::KEPT_AT_ONCE.with(|k| k.get()) {
        return 0;
    }
    KEPT_FROM
}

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
    /// value without a binder or a `let` in it is the only one of its term, but for its metadata.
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
                let first = self.metadata(MDataId(n.a));
                self.mk_mdata(first, k)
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

    /// The metadata `m`, or the first met that is the same to Lean's `==` ([`crate::expr::mdata_eqv`]): the store has
    /// one of each content already, but for a syntax's place in the source, which doesn't count. Two terms that differ
    /// in that alone have one key, and each value has its own metadata, which is what's given back of it.
    pub(super) fn metadata(&mut self, m: MDataId) -> MDataId {
        let kv = &self.st.mdata(m).0;
        // (by the reader of Lean's objects, which knows the first one)
        if let [(n, DataValue::Kept(k))] = kv[..] {
            return match k.first() {
                first if first == k => m,
                first => self
                    .st
                    .intern_mdata(slean_term::KVMap(vec![(n, DataValue::Kept(first))])),
            };
        }
        let syntax = |(_, v): &(NameId, DataValue)| matches!(v, DataValue::Syntax(_));
        if !kv.iter().any(syntax) {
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

    /// The hash of the term `v` stands for.
    pub(super) fn term_hash(&mut self, v: V) -> R<u64> {
        self.hash_value(v, &mut Binders::default(), 0)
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
                return Ok(match b.vars.iter().rev().find(|&&(x, ..)| x == v) {
                    Some(&(_, outside, _)) => leaf(BVAR, u64::from(depth - 1 - outside), 0),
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
                let first = self.metadata(MDataId(n.a));
                let x = self.hash_value(V::of_field(n.c), b, depth)?;
                mix(DATA, leaf(DATA, u64::from(first.0), 0), x)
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
        let kept = w.steps > kept_from();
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
    /// The closures entered: their environment and substitution.
    closures: Vec<(EnvId, Sub)>,
}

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
            (At::Fixed(..), At::Fixed(..)) => {
                if x == y {
                    return Ok(true);
                }
            }
            // Two places that name no variable bound around them, one of them a value: lower terms' keys. A closure's own term has a value,
            // too, and so it's read once, and not again beside each value that stands in its place in another closure.
            _ if self.is_closed(x, a) && self.is_closed(y, b) => {
                let (v, w) = (self.value_at(x)?, self.value_at(y)?);
                return Ok(self.key(v)? == self.key(w)?);
            }
            _ => {}
        }
        self.same_parts(x, a, y, b, depth, seen)
    }

    /// Whether the term at the place `x` of `s` names no variable bound around it, as far as that's known at once.
    fn is_closed(&self, x: At, s: &Side) -> bool {
        match x {
            At::Value(v, 0) => !s.b.may_be_in(v, self.open(v)),
            At::Fixed(e, _) => self.ex(e).loose_bvar_range() == 0,
            _ => false,
        }
    }

    /// The value of the term at such a place.
    fn value_at(&mut self, x: At) -> R<V> {
        match x {
            At::Value(v, _) => Ok(v),
            At::Fixed(e, sub) => self.eval(e, EnvId::EMPTY, sub),
            _ => unreachable!("a closed place"),
        }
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
        let keep = seen.steps > kept_from();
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
                let env = s.closures.get(i as usize).map_or(EnvId::EMPTY, |c| c.0);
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
            // (one binder binds it: the checker makes a variable for each binder that it goes under, and binds it once)
            if self.tag(v) == Tag::FVar
                && let Some(&(_, outside, _)) = s.b.vars.iter().rev().find(|&&(x, ..)| x == v)
            {
                return Ok(At::Bound(depth - 1 - outside));
            }
            x = At::Value(v, 0);
        }
        Ok(x)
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
        s.closures.get(i as usize).map_or(Sub::ID, |c| c.1)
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
                    Tag::MData => {
                        return Ok(View::Data(self.metadata(MDataId(n.a)), part(n.c)));
                    }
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
                        s.closures.push((EnvId::of_field(n.b), Sub(n.c)));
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
        /// Whether what is found of a term's parts is kept from the first one on ([`kept_from`]).
        pub(super) static KEPT_AT_ONCE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    /// Runs `f` on the terms of `make` four times: with their hashes and with one hash for all of a height, and with what is found of a
    /// term's parts kept from the 65th on and from the first.
    fn with<T>(make: impl Fn(&mut slean_term::Builder<'_>) -> T, f: impl Fn(&mut Vk<'_>, T)) {
        with_store(make, f);
    }

    /// [`with`] for a checker with terms of its own, or without.
    fn with_store<const OWN: bool, T>(
        make: impl Fn(&mut slean_term::Builder<'_>) -> T,
        f: impl Fn(&mut Vk<'_, OWN>, T),
    ) {
        for (one, at_once) in [(false, false), (true, false), (false, true), (true, true)] {
            let store = Store::new();
            let terms = {
                let mut b = store.builder();
                make(&mut b)
            };
            let store = store.freeze();
            let env = crate::build_env(&store, &[]).expect("an empty environment");
            let set = |one, at_once| {
                ONE_HASH.with(|h| h.set(one));
                KEPT_AT_ONCE.with(|k| k.set(at_once));
            };
            set(one, at_once);
            f(&mut Vk::new(&store, &env), terms);
            set(false, false);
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
    /// where it stands: a term has one key under two maps that Lean's `==` finds equal, two under others. A map that a
    /// reader of Lean's objects keeps has the first one like it with it. And each value has its own map.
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
                let kept = |object, like| {
                    let by = slean_term::Keeper::Declarations;
                    DataValue::Kept(slean_term::Kept { by, object, like })
                };
                // (one that's met before its first one, too)
                for (first, others) in [(3, [5, 4]), (7, [6, 9])] {
                    let all = [others[0], first, others[1]].map(|k| plain(kept(k, first)));
                    maps.push(all.to_vec());
                }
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
                    let keys = same.iter().map(|&e| {
                        let v = w.eval(e, EnvId::EMPTY, Sub::ID).expect("a value");
                        let back = w.term_of(v, &mut ReadBack::new(Default::default()));
                        assert_eq!(back.expect("a term"), e, "its own metadata");
                        w.key(v).expect("a key")
                    });
                    let keys: Vec<V> = keys.collect();
                    assert!(keys.iter().all(|&k| k == keys[0]));
                    assert!(!seen.contains(&keys[0]));
                    seen.push(keys[0]);
                }
            },
        );
    }

    /// spec 014 FR87: a closed term that stands in a closure is compared as its value with one that another closure has from its
    /// environment, by their keys, and not read again beside each.
    #[test]
    fn a_closed_term_of_a_closure_is_compared_by_its_key() {
        const N: u32 = 100;
        with(
            |b| {
                let f = b.mk_name_str(NameId::ANONYMOUS, "f");
                let f = b.mk_const(f, LevelsId::EMPTY);
                let prop = b.mk_sort(LevelId::ZERO);
                // `f (f … (fun x => x))`, by either name of `x`, so that it's two values.
                let deep = ["x", "y"].map(|x| {
                    let (x, own) = (b.mk_name_str(NameId::ANONYMOUS, x), b.mk_bvar(0));
                    let id = b.mk_lam(x, prop, own, BinderInfo::Default);
                    (0..N).fold(id, |e, _| b.mk_app(f, e))
                });
                // `fun _ => f … f deep`, with the term itself and with a variable for it.
                let mut under = |part: ExprId, n: u32| {
                    let e = (0..n).fold(part, |e, _| b.mk_app(f, e));
                    b.mk_lam(NameId::ANONYMOUS, prop, e, BinderInfo::Default)
                };
                let own: Vec<ExprId> = (1..4).map(|n| under(deep[0], n)).collect();
                let one = b.mk_bvar(1);
                let mut under = |n: u32| {
                    let e = (0..n).fold(one, |e, _| b.mk_app(f, e));
                    b.mk_lam(NameId::ANONYMOUS, prop, e, BinderInfo::Default)
                };
                (deep[1], own, (1..4).map(&mut under).collect::<Vec<_>>())
            },
            |w, (deep, own, given)| {
                let part = w.eval(deep, EnvId::EMPTY, Sub::ID).expect("a value");
                let env = w.push(EnvId::EMPTY, part).expect("room");
                for (own, given) in own.into_iter().zip(given) {
                    let v = w.eval(own, EnvId::EMPTY, Sub::ID).expect("a value");
                    let u = w.eval(given, env, Sub::ID).expect("a value");
                    assert_ne!(v, u, "two values");
                    let (mut a, mut b, mut seen) = Default::default();
                    let (x, y) = (At::Value(v, 0), At::Value(u, 0));
                    let same = w.same_parts(x, &mut a, y, &mut b, 0, &mut seen);
                    assert_eq!(same.ok(), Some(true));
                    assert!(seen.steps < 10, "{} comparisons", seen.steps);
                }
            },
        );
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
                    // order: the pairs themselves
                    bodies.sort_unstable_by_key(|&(a, b): &(ExprId, ExprId)| {
                        (a.any_order(), b.any_order())
                    });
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

    /// So many variables stand around a term made at random.
    const ENV: usize = 5;

    /// The closed terms and those with variables that [`random_value`] makes values of, and what the universe parameter
    /// `u` in them may stand for.
    struct Parts {
        u: NameId,
        levels: Vec<LevelsId>,
        leaves: Vec<ExprId>,
        /// Each with one that differs from it in one place.
        open: Vec<[ExprId; 2]>,
        /// Two that differ in one thing, for each thing there is.
        pairs: Vec<[ExprId; 2]>,
        lam: ExprId,
        dependent: ExprId,
        /// [`metadata`]
        data: [[MDataId; 2]; 2],
        /// In which order the binders of two variables come at each place that has them, a bit for each place.
        orders: std::cell::Cell<u64>,
        /// Terms `e` with one variable around them, each with `∀ x : Prop, c (∀ y : Prop, e y) (e x)`.
        twice: Vec<(ExprId, ExprId)>,
    }

    /// Two pairs: those of a pair are one to Lean and two objects, and those of two pairs aren't one.
    fn metadata(b: &mut slean_term::Builder<'_>) -> [[MDataId; 2]; 2] {
        let by = slean_term::Keeper::Declarations;
        [[4, 2], [7, 9]].map(|pair| {
            let like = pair[1];
            pair.map(|object| {
                let kept = DataValue::Kept(slean_term::Kept { by, object, like });
                b.intern_mdata(KVMap(vec![(NameId::ANONYMOUS, kept)]))
            })
        })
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
                let m = metadata(b)[r.below(2usize)][r.below(2usize)];
                let x = part(b, r, under);
                b.mk_mdata(m, x)
            }
            _ => {
                let (f, a) = (part(b, r, under), part(b, r, under));
                b.mk_app(f, a)
            }
        }
    }

    /// `e` with one place in it made another one.
    fn with_one_other(b: &mut slean_term::Builder<'_>, r: &mut Random, e: ExprId) -> ExprId {
        let at = r.below(4u32);
        let mut other = |b: &mut _, e| with_one_other(b, r, e);
        match b.expr_view(e) {
            ExprView::BVar(i) => b.mk_bvar(if i == 0 { 1 } else { i - 1 }),
            ExprView::Sort(l) => {
                let l = b.mk_succ(l);
                b.mk_sort(l)
            }
            ExprView::Const(c, _) => b.mk_const(c, LevelsId::EMPTY),
            ExprView::App(f, a) => match at {
                0 | 1 => {
                    let f = other(b, f);
                    b.mk_app(f, a)
                }
                2 => {
                    let a = other(b, a);
                    b.mk_app(f, a)
                }
                _ => b.mk_app(a, f),
            },
            ExprView::Lam(n, t, x, i) | ExprView::Pi(n, t, x, i) => {
                let is_lam = matches!(b.expr_view(e), ExprView::Lam(..));
                let (t, x) = match at {
                    0 => (other(b, t), x),
                    1 | 2 => (t, other(b, x)),
                    _ => (t, x),
                };
                match is_lam == (at < 3) {
                    true => b.mk_lam(n, t, x, i),
                    false => b.mk_pi(n, t, x, i),
                }
            }
            ExprView::Let(n, t, v, x, dependent) => match at {
                0 => {
                    let t = other(b, t);
                    b.mk_let(n, t, v, x, dependent)
                }
                1 => {
                    let v = other(b, v);
                    b.mk_let(n, t, v, x, dependent)
                }
                2 => {
                    let x = other(b, x);
                    b.mk_let(n, t, v, x, dependent)
                }
                _ => b.mk_let(n, t, v, x, !dependent),
            },
            ExprView::Proj(s, i, x) if at == 0 => b.mk_proj(s, i ^ 1, x),
            ExprView::Proj(s, i, x) => {
                let x = other(b, x);
                b.mk_proj(s, i, x)
            }
            ExprView::MData(m, x) if at == 0 => {
                let of = metadata(b);
                b.mk_mdata(of[usize::from(of[0].contains(&m))][r.below(2usize)], x)
            }
            ExprView::MData(m, x) => {
                let x = other(b, x);
                b.mk_mdata(m, x)
            }
            _ => unreachable!("random_term makes no other"),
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
        match r.below(11u32) {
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
                let [e, other] = p.open[r.below(p.open.len())];
                let v = w.eval(e, env, sub)?;
                if r.below(4u32) > 0 {
                    return Ok(v);
                }
                let other = w.eval(other, env, sub)?;
                Ok(w.mk_app(v, other))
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
                    return Ok(w.mk_mdata(p.data[r.below(2usize)][r.below(2usize)], x));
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
            // A body under the binders of two variables, several times, each time in an order of its own: the same parts, whose
            // variables are bound by other binders.
            8 | 9 => {
                let d = random_value(w, p, r, size, scope)?;
                let body = w.with_local(d, V::NONE, |w, x| {
                    w.with_local(d, V::NONE, |w, y| {
                        scope.extend([x, y]);
                        let t = random_value(w, p, r, size, scope);
                        scope.truncate(scope.len() - 2);
                        t.map(|t| (x, y, t))
                    })
                });
                let (x, y, t) = body?;
                let mut all = w.eval(p.leaves[2], EnvId::EMPTY, Sub::ID)?;
                for _ in 0..3 {
                    let orders = p.orders.get();
                    p.orders.set(orders >> 1);
                    let (outer, inner) = if orders & 1 == 0 { (x, y) } else { (y, x) };
                    let bound = w.bind_pi(&[(p.lam, inner, d)], t)?;
                    let bound = w.bind_pi(&[(p.lam, outer, d)], bound)?;
                    all = w.mk_app(all, bound);
                }
                Ok(all)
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

    /// What the values of the case `case` are made of: a fourth of the terms are up to `large` high, the others up to four.
    fn parts(b: &mut slean_term::Builder<'_>, case: u64, large: u32) -> Parts {
        let r = &mut Random::of_case(87, case);
        let n = NameId::ANONYMOUS;
        let [f, c] = ["f", "c"].map(|s| b.mk_name_str(n, s));
        let prop = b.mk_sort(LevelId::ZERO);
        let u = b.mk_name_str(n, "u");
        let of = [b.mk_param(u), LevelId::ZERO, b.mk_succ(LevelId::ZERO)];
        let levels = of.map(|l| b.intern_levels(&[l]));
        let big = |k: u64| Natural::from_limbs(vec![k, 1]);
        let (c0, x, y) = (b.mk_const(c, levels[1]), b.mk_bvar(0), b.mk_bvar(1));
        let of_x = [
            b.mk_app(c0, x),
            b.mk_app(x, x),
            b.mk_pi(n, prop, y, BinderInfo::Default),
            b.mk_lam(n, x, y, BinderInfo::Default),
        ];
        let twice = of_x.map(|e| {
            let inner = b.mk_pi(n, prop, e, BinderInfo::Default);
            let both = b.mk_app(c0, inner);
            let both = b.mk_app(both, e);
            (e, b.mk_pi(n, prop, both, BinderInfo::Default))
        });
        let open: Vec<[ExprId; 2]> = (0..8)
            .map(|k| {
                let e = random_term(b, r, if k < 6 { 4 } else { large }, 0);
                [e, with_one_other(b, r, e)]
            })
            .collect();
        let ([s, t], [x, y], d) = ([f, c], [open[0][0], open[1][0]], BinderInfo::Default);
        let (data, text) = (metadata(b), ["a", "b"].map(|s| b.mk_str_lit(s)));
        let pairs = [
            [0, 1].map(|i| b.mk_proj(s, i, x)),
            [s, t].map(|s| b.mk_proj(s, 0, x)),
            data.map(|of| b.mk_mdata(of[0], x)),
            data[1].map(|m| b.mk_mdata(m, x)),
            [b.mk_lam(n, x, y, d), b.mk_pi(n, x, y, d)],
            [false, true].map(|dependent| b.mk_let(n, x, y, x, dependent)),
            [s, t].map(|c| b.mk_const(c, levels[0])),
            [0, 1].map(|i| b.mk_const(c, levels[i])),
            [of[0], of[2]].map(|l| b.mk_sort(l)),
            [b.mk_app(x, y), b.mk_app(y, x)],
            [7, 8].map(|k| b.mk_nat_small(k)),
            [1, 2].map(|k| b.mk_nat_lit(&big(k))),
            text,
        ];
        // (under a binder: elsewhere an application's key is that of its parts' keys, and nothing is compared)
        let mut under = |e| {
            let e = b.mk_app(c0, e);
            b.mk_pi(n, prop, e, d)
        };
        let pairs = pairs.map(|pair| pair.map(&mut under));
        Parts {
            u,
            levels: levels.to_vec(),
            leaves: vec![
                prop,
                b.mk_sort(of[2]),
                b.mk_const(f, LevelsId::EMPTY),
                b.mk_const(c, levels[1]),
                b.mk_nat_small(7),
                b.mk_nat_lit(&big(1)),
                b.mk_nat_lit(&big(2)),
                b.mk_str_lit("a text"),
            ],
            open,
            pairs: pairs.to_vec(),
            lam: b.mk_lam(n, prop, prop, BinderInfo::Default),
            dependent: b.mk_let(n, prop, prop, prop, false),
            data,
            orders: Default::default(),
            twice: twice.to_vec(),
        }
    }

    /// The session's tables, as `proofs/kernel-key/Tie.lean` reads them: all its values, and what their closures name of the store's
    /// terms, of the environments and of the substitutions.
    fn tables(w: &mut Vk<'_, true>) -> String {
        use std::fmt::Write as _;
        let mut out = String::new();
        let or_none = |v: V| match v.is_none() {
            true => "-".to_string(),
            false => v.0.to_string(),
        };
        let all = |w: &Vk<'_, true>| (0..w.vals.len() as u32).map(V::of_field);
        let mut terms: Vec<(ExprId, Sub)> = Vec::new();
        let mut envs: std::collections::BTreeMap<u32, u32> = Default::default();
        for v in all(w) {
            let n = w.node(v);
            if matches!(n.tag, Tag::Lam | Tag::Pi | Tag::Let) {
                let range = w.ex(ExprId(n.a)).loose_bvar_range();
                let of = envs.entry(n.b).or_default();
                *of = range.max(*of);
                terms.push((ExprId(n.a), Sub(n.c)));
            }
        }
        let (mut met, mut written) = (FxHashSet::default(), FxHashSet::default());
        while let Some((e, sub)) = terms.pop() {
            if !met.insert((e, sub)) {
                continue;
            }
            let n = w.ex(e);
            let leaf = |w: &mut Vk<'_, true>, out: &mut String| match n.shape() {
                Shape::Sort(l) => {
                    let r = w.subst_level(sub, l);
                    if r != l {
                        let _ = writeln!(out, "sub {} sort {} sort {}", sub.0, l.0, r.0);
                    }
                    format!("sort {}", l.0)
                }
                Shape::Const(c, ls) => {
                    let r = w.subst_levels(sub, ls);
                    if r != ls {
                        let (c, ls, r) = (c.0, ls.0, r.0);
                        let _ = writeln!(out, "sub {} const {c} {ls} const {c} {r}", sub.0);
                    }
                    format!("const {} {}", c.0, ls.0)
                }
                // (a literal: the leaf that its value is)
                _ => {
                    let v = w.eval(e, EnvId::EMPTY, Sub::ID).expect("a literal");
                    let n = w.node(v);
                    match n.tag {
                        Tag::Nat => format!("nat {}", u64::from(n.a) | u64::from(n.b) << 32),
                        Tag::NatBig => format!("big {}", n.a),
                        _ => format!("str {}", n.a),
                    }
                }
            };
            let (shape, parts) = match n.shape() {
                Shape::BVar(i) => (format!("bvar {i}"), vec![]),
                Shape::App(f, a) => (format!("app {} {}", f.0, a.0), vec![f, a]),
                Shape::Lam(t, b) => (format!("lam {} {}", t.0, b.0), vec![t, b]),
                Shape::Pi(t, b) => (format!("pi {} {}", t.0, b.0), vec![t, b]),
                Shape::Let(t, v) => {
                    let (b, dep) = (w.st.let_body(e), u8::from(w.st.let_nondep(e)));
                    let shape = format!("let {dep} {} {} {}", t.0, v.0, b.0);
                    (shape, vec![t, v, b])
                }
                Shape::Proj(i, x) => {
                    let s = w.st.proj_struct(e).0;
                    (format!("proj {s} {i} {}", x.0), vec![x])
                }
                Shape::MData(m, x) => {
                    let _ = writeln!(out, "canon {} {}", m.0, w.metadata(m).0);
                    (format!("data {} {}", m.0, x.0), vec![x])
                }
                _ => (leaf(w, &mut out), vec![]),
            };
            // (Those of one hash come out of a table in an order that isn't the model's, so the model can compare two that this code didn't
            // come to: the value of each closed term is there for that.)
            if n.loose_bvar_range() == 0 {
                let of = if n.has_level_param() { sub } else { Sub::ID };
                w.eval(e, EnvId::EMPTY, of).expect("a value");
            }
            terms.extend(parts.into_iter().map(|e| (e, sub)));
            if written.insert(e) {
                let (range, params) = (n.loose_bvar_range(), u8::from(n.has_level_param()));
                let _ = writeln!(out, "term {} {range} {params} {shape}", e.0);
            }
        }
        for (env, range) in envs {
            let _ = write!(out, "env {env}");
            for i in 0..range {
                let v = w.env_get(EnvId::of_field(env), i).expect("a value");
                let _ = write!(out, " {}", v.0);
            }
            out.push('\n');
        }
        for v in all(w) {
            let n = w.node(v);
            let (a, b, c, d) = (n.a, n.b, n.c, n.d);
            let kind = match n.tag {
                Tag::Sort => format!("sort {a}"),
                Tag::Const => format!("const {a} {b}"),
                Tag::Nat => format!("nat {}", u64::from(a) | u64::from(b) << 32),
                Tag::NatBig => format!("big {a}"),
                Tag::Str => format!("str {a}"),
                Tag::FVar => format!("fvar {a}"),
                Tag::Unread => "unread".to_string(),
                Tag::App => {
                    let before = w
                        .part_before(v)
                        .map_or("-".to_string(), |p| p.0.to_string());
                    let own = w.last_args(v).iter().map(|a| format!(" {}", a.0));
                    format!("app {a} {before} {c}{}", own.collect::<String>())
                }
                Tag::Proj => format!("proj {a} {b} {c}"),
                Tag::MData => {
                    let _ = writeln!(out, "canon {a} {}", w.metadata(MDataId(a)).0);
                    format!("data {a} {c}")
                }
                Tag::Lam | Tag::Pi | Tag::Let => format!("closure {a} {b} {c}"),
                Tag::PiTyped => format!("typed pi {} {d} {c}", or_none(V::of_field(b))),
                Tag::Expansion => format!("typed lam {} {d} {c}", or_none(V::of_field(b))),
                Tag::LetTyped => {
                    let of = w.lctx[w.node(V::of_field(b)).a as usize];
                    format!("let {b} {} {} {c}", of.ty.0, of.val.0)
                }
            };
            let (open, binds) = (u8::from(n.open), u8::from(n.binds));
            let _ = writeln!(out, "value {open} {binds} {kind}");
        }
        let big = w.big_hashes.iter().map(|h| format!(" {h}"));
        let _ = writeln!(out, "big{}", big.collect::<String>());
        out
    }

    /// spec 014 FR87, spec 006 FR19: the key is the one that `proofs/kernel-key` proves right: two values have one exactly if they stand
    /// for one term, whatever was asked before them and in between. The proof holds in stock Lean, on its three axioms; its model gives
    /// each value the key that this code does, one after another, in sessions made at random, with the hashes as they are and with one hash
    /// for all terms of a height, and with what is found of a term's parts kept from the first on and only from the 65th on; and the
    /// tables of each session are what the proof asks of them.
    #[test]
    fn the_key_is_the_proved_one() {
        use std::fmt::Write as _;
        let trace = std::cell::RefCell::new(String::new());
        for case in 0..24 {
            with_store(
                |b| parts(b, case, 9),
                |w, p| {
                    let one = u8::from(ONE_HASH.with(|h| h.get()));
                    let from = kept_from();
                    let mut calls = String::new();
                    let mut ask = |w: &mut Vk<'_, true>, v: V| {
                        let k = w.key(v).expect("a key");
                        let _ = writeln!(calls, "key {} {}", v.0, k.0);
                    };
                    let mut read = ReadBack::new(Default::default());
                    let mut made = Vec::new();
                    for i in 0..18 {
                        // (each third is the one before with its binders in other orders)
                        let seed = Random::of_case(case, i / 3).bits();
                        let make = |w: &mut Vk<'_, true>| {
                            p.orders.set(if i % 3 == 0 {
                                0
                            } else {
                                Random::of_case(case, 99 + i).bits()
                            });
                            random_value(w, &p, &mut Random::new(seed), 5, &mut Vec::new())
                                .expect("a value")
                        };
                        let first = make(w);
                        let term = w.term_of(first, &mut read).expect("a term");
                        let written = w.eval(term, EnvId::EMPTY, Sub::ID).expect("a value");
                        // (some are asked for before the next is made, the others at the end)
                        let these = [first, make(w), written];
                        if i % 3 > 0 {
                            these.iter().for_each(|&v| ask(w, v));
                        }
                        made.extend(these);
                        // applications in several parts, whose arguments differ and are one term
                        let r = &mut Random::of_case(case, i);
                        let n = 28 + r.below(60usize);
                        let which: Vec<usize> = (0..n).map(|_| r.below(made.len() / 3)).collect();
                        for of in 0..3 {
                            let args: Vec<V> = which.iter().map(|&k| made[3 * k + of]).collect();
                            let long = w.mk_apps(made[of], &args);
                            made.extend((i % 4 == 0).then_some([long; 3]).into_iter().flatten());
                            ask(w, long);
                        }
                    }
                    made.iter().for_each(|&v| ask(w, v));
                    // applications in several parts under a binder that their arguments name, each with two others that have one
                    // argument less or another one
                    let prop = w.eval(p.leaves[0], EnvId::EMPTY, Sub::ID).expect("a value");
                    for i in 0..4 {
                        let r = &mut Random::of_case(case, 200 + i);
                        let (seed, n) = (r.bits(), 20 + r.below(60usize));
                        // (a part has 32 of them)
                        let at = [0, 31, 32, 63, 64, n - 1, r.below(n)][r.below(7usize)];
                        for how in [0, 0, 1, 2] {
                            let bound = w.with_local(prop, V::NONE, |w, x| {
                                let (r, scope) = (&mut Random::new(seed), &mut vec![x]);
                                let f = random_value(w, &p, r, 1, scope)?;
                                let args = (0..n).map(|k| match k % 3 {
                                    0 => Ok(x),
                                    _ => random_value(w, &p, r, 1, scope),
                                });
                                let mut args = args.collect::<R<Vec<V>>>()?;
                                match how {
                                    1 if at < n => drop(args.remove(at)),
                                    2 if at < n => args[at] = if args[at] == x { f } else { x },
                                    _ => {}
                                }
                                let t = w.mk_apps(f, &args);
                                w.bind_pi(&[(p.lam, x, prop)], t)
                            });
                            ask(w, bound.expect("a value"));
                        }
                    }
                    // two terms that differ in one thing, in one environment
                    let around: Vec<V> = made.iter().step_by(5).take(ENV).copied().collect();
                    let env = w.push_all(EnvId::EMPTY, &around).expect("room");
                    for &pair in p.pairs.iter().chain(&p.open) {
                        for e in pair {
                            let v = w.eval(e, env, Sub::ID).expect("a value");
                            ask(w, v);
                        }
                    }
                    // `∀ x, c (∀ y, e x) (e x)`, made of one value at both places, beside `∀ x, c (∀ y, e y) (e x)`, whose term is
                    // one at both: they agree under one binder, and not under two
                    for &(e, both) in &p.twice {
                        let c = w.eval(p.leaves[3], EnvId::EMPTY, Sub::ID).expect("a value");
                        let x_only = w.with_local(prop, V::NONE, |w, x| {
                            let env = w.push(EnvId::EMPTY, x)?;
                            let e = w.eval(e, env, Sub::ID)?;
                            let inner = w.with_local(prop, V::NONE, |w, y| {
                                w.bind_pi(&[(p.lam, y, prop)], e)
                            })?;
                            let t = w.mk_apps(c, &[inner, e]);
                            w.bind_pi(&[(p.lam, x, prop)], t)
                        });
                        ask(w, x_only.expect("a value"));
                        let both = w.eval(both, EnvId::EMPTY, Sub::ID).expect("a value");
                        ask(w, both);
                    }
                    let mut trace = trace.borrow_mut();
                    let _ = write!(trace, "session {one} {from}\n{}{calls}end\n", tables(w));
                },
            );
        }
        let (theorems, said) = slean_test_env::tied("kernel-key", &trace.borrow());
        let right = |l: &String| l.ends_with(slean_test_env::STANDARD_AXIOMS);
        assert!(
            theorems.len() == 6 && theorems.iter().all(right),
            "{theorems:?}"
        );
        println!("{said}");
        assert!(said.ends_with("; 0 differ\n"), "{said}");
    }

    /// spec 014 FR87, FR88: a value's key is that of the term it stands for, which reading it back tells: values made at random,
    /// each made a second time with other variables and a third time of its term as it's written, have one key, and those of
    /// other terms have others.
    #[test]
    fn a_value_has_the_key_of_its_term() {
        for case in 0..400 {
            with_store(
                |b| parts(b, case, 4),
                |w, p| {
                    let mut met: Vec<(ExprId, V)> = Vec::new();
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
                            met.push((term, k));
                            for &(other, l) in &met {
                                let one = crate::expr::expr_eqv(&w.st, term, other);
                                assert_eq!(one, k == l, "{case} {i}: {}", w.pp(v, 9));
                            }
                        }
                    }
                },
            );
        }
    }
}
