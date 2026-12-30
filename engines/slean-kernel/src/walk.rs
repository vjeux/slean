//! Walks over terms, and what they remember (spec 014 FR75).
//!
//! A term is a graph: a part that occurs in many places is there once. A walk that goes down every path meets it
//! once a path, and with each level of `f x x` there are twice as many. So a walk remembers where it was. Most
//! walks are short, and a table for each would hash all their parts for nothing: the first parts are a list, and
//! only a longer walk has a table. The tables come from a pool of the thread's, emptied, with the room that a long
//! walk gave them.
//!
//! - [`Walk`] goes from part to part. Whoever looks for something in a term asks it for the next one.
//! - [`Seen`] and [`Memo`] are for what a walk can't say: two terms side by side, or a term made anew from another.

use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::mem::{for_the_process, with_room};
use slean_term::{ExprId, ExprNode, Shape, Terms};
use smallvec::SmallVec;
use std::cell::RefCell;
use std::hash::Hash;

/// The first parts of a walk, which are a list and no table.
const LISTED: usize = 64;
/// The most tables of a kind that a thread keeps, and the most room a kept one may have.
const POOLED: usize = 4;
const POOLED_ROOM: usize = 1 << 16;

/// The emptied tables of one kind of key that a thread keeps for its next walks. One walk may start another, so there
/// are some.
#[derive(Debug)]
pub struct Pool<K> {
    seen: Vec<FxHashSet<K>>,
    memos: Vec<FxHashMap<K, ExprId>>,
}

/// What a walk remembers: a term, a term under some binders, two terms.
pub trait Key: Copy + Eq + Hash + 'static {
    /// `f` with the thread's emptied tables.
    fn with_pool<R>(f: impl FnOnce(&mut Pool<Self>) -> R) -> R;
}

macro_rules! key {
    ($($t:ty),*) => {$(
        impl Key for $t {
            fn with_pool<R>(f: impl FnOnce(&mut Pool<Self>) -> R) -> R {
                thread_local! {
                    static POOL: RefCell<Pool<$t>> =
                        const { RefCell::new(Pool { seen: Vec::new(), memos: Vec::new() }) };
                }
                POOL.with(|p| f(&mut p.borrow_mut()))
            }
        }
    )*};
}
key!(ExprId, (ExprId, u32), (ExprId, ExprId));

/// Which parts a walk has visited.
#[derive(Debug)]
pub struct Seen<K: Key> {
    listed: SmallVec<[K; LISTED]>,
    table: Option<FxHashSet<K>>,
}

impl<K: Key> Default for Seen<K> {
    fn default() -> Self {
        Seen {
            listed: SmallVec::new(),
            table: None,
        }
    }
}

impl<K: Key> Seen<K> {
    /// Whether the walk is past its first parts.
    pub fn past_first_parts(&self) -> bool {
        self.table.is_some()
    }

    /// Whether `k` is met for the first time.
    #[inline]
    pub fn first(&mut self, k: K) -> bool {
        if let Some(t) = &mut self.table {
            return with_room(t).insert(k);
        }
        if self.listed.contains(&k) {
            return false;
        }
        if self.listed.len() < LISTED {
            self.listed.push(k);
        } else {
            self.table(k);
        }
        true
    }

    /// The list and `k` as a table.
    #[cold]
    fn table(&mut self, k: K) {
        let mut t = K::with_pool(|p| p.seen.pop()).unwrap_or_default();
        for_the_process(|| t.reserve(LISTED + 1));
        t.extend(self.listed.drain(..));
        t.insert(k);
        self.table = Some(t);
    }
}

impl<K: Key> Drop for Seen<K> {
    fn drop(&mut self) {
        if let Some(mut t) = self.table.take()
            && t.capacity() <= POOLED_ROOM
        {
            t.clear();
            K::with_pool(|p| {
                if p.seen.len() < POOLED {
                    with_room(&mut p.seen).push(t);
                }
            });
        }
    }
}

/// What a term made anew from another one asks while it's made.
pub(crate) trait Remembers<K: Key> {
    /// What was made of `k`.
    fn get(&self, k: K) -> Option<ExprId>;
    /// `r` was made of `k`, or is it.
    fn insert(&mut self, k: K, r: ExprId);
    /// Another term was made of `k`.
    fn made(&mut self, _: K) {}
}

impl<K: Key> Remembers<K> for Memo<K> {
    #[inline]
    fn get(&self, k: K) -> Option<ExprId> {
        Memo::get(self, k)
    }

    #[inline]
    fn insert(&mut self, k: K, r: ExprId) {
        Memo::insert(self, k, r);
    }
}

/// [`Memo`], and of how many parts another term was made, each counted once.
pub(crate) struct Counted<K: Key> {
    memo: Memo<K>,
    /// The first of them.
    first: SmallVec<[K; LISTED]>,
    made: u32,
}

impl<K: Key> Counted<K> {
    pub(crate) fn new() -> Self {
        Counted {
            memo: Memo::default(),
            first: SmallVec::new(),
            made: 0,
        }
    }

    /// How many there were.
    pub(crate) fn count(&self) -> u32 {
        self.made
    }
}

impl<K: Key> Remembers<K> for Counted<K> {
    #[inline]
    fn get(&self, k: K) -> Option<ExprId> {
        self.memo.get(k)
    }

    #[inline]
    fn insert(&mut self, k: K, r: ExprId) {
        self.memo.insert(k, r);
    }

    /// (A part that the memo doesn't remember is one of the first [`LISTED`] visited, so if it was made before, it's one of the
    /// first [`LISTED`] made.)
    #[inline]
    fn made(&mut self, k: K) {
        // (no way out of the loop, so that it's done some at a time)
        let mut again = false;
        for &x in &self.first {
            again |= x == k;
        }
        if again {
            return;
        }
        self.made = self.made.saturating_add(1);
        if self.first.len() < LISTED {
            self.first.push(k);
        }
    }
}

/// What a walk made of each part it visited. Its first parts are not remembered: one met twice among them is made twice,
/// to the same term.
#[derive(Debug)]
pub struct Memo<K: Key> {
    visits: usize,
    made: Option<FxHashMap<K, ExprId>>,
}

impl<K: Key> Default for Memo<K> {
    fn default() -> Self {
        Memo {
            visits: 0,
            made: None,
        }
    }
}

impl<K: Key> Memo<K> {
    /// What was made of `k`.
    #[inline]
    pub fn get(&self, k: K) -> Option<ExprId> {
        self.made.as_ref().and_then(|m| m.get(&k).copied())
    }

    /// `r` was made of `k`: remembered once the first parts are past.
    #[inline]
    pub fn insert(&mut self, k: K, r: ExprId) {
        self.visits += 1;
        if self.visits > LISTED {
            self.record(k, r);
        }
    }

    /// `r` was made of `k`: remembered from the first step on.
    pub fn record(&mut self, k: K, r: ExprId) {
        let made = self
            .made
            .get_or_insert_with(|| K::with_pool(|p| p.memos.pop()).unwrap_or_default());
        with_room(made).insert(k, r);
    }
}

impl<K: Key> Drop for Memo<K> {
    fn drop(&mut self) {
        if let Some(mut m) = self.made.take()
            && m.capacity() <= POOLED_ROOM
        {
            m.clear();
            K::with_pool(|p| {
                if p.memos.len() < POOLED {
                    with_room(&mut p.memos).push(m);
                }
            });
        }
    }
}

/// Where a walk is: at a part ([`ExprId`]), or at a part under as many binders of the term as the number says.
pub trait Place: Key {
    /// At a whole term.
    fn at(e: ExprId) -> Self;
    /// The part there.
    fn part(self) -> ExprId;
    /// At its part `e`, under `binders` more.
    fn down(self, e: ExprId, binders: u32) -> Self;
}

impl Place for ExprId {
    #[inline(always)]
    fn at(e: ExprId) -> Self {
        e
    }

    #[inline(always)]
    fn part(self) -> ExprId {
        self
    }

    #[inline(always)]
    fn down(self, e: ExprId, _: u32) -> Self {
        e
    }
}

impl Place for (ExprId, u32) {
    #[inline(always)]
    fn at(e: ExprId) -> Self {
        (e, 0)
    }

    #[inline(always)]
    fn part(self) -> ExprId {
        self.0
    }

    #[inline(always)]
    fn down(self, e: ExprId, binders: u32) -> Self {
        (e, self.1 + binders)
    }
}

/// A walk over a term, from part to part, each once: a part before its own parts, a function before its argument, a
/// binder's type before its body, a `let`'s value between them. That is the order of Lean's `Expr.forEach`, of its
/// collectors and of its checks that stop at the first part they look for.
#[derive(Debug)]
pub struct Walk<P: Place = ExprId> {
    todo: SmallVec<[P; 24]>,
    seen: Seen<P>,
    /// How many of `todo` are the parts of the last one given.
    parts: usize,
}

impl<P: Place> Walk<P> {
    /// A walk over `e`.
    pub fn new(e: ExprId) -> Self {
        Walk::over(&[e])
    }

    /// A walk over the terms `es`, one after the other.
    pub fn over(es: &[ExprId]) -> Self {
        Walk {
            todo: es.iter().rev().map(|&e| P::at(e)).collect(),
            seen: Seen::default(),
            parts: 0,
        }
    }

    /// The next part whose node is `wanted`; its own parts follow it. What isn't wanted is left out with all its
    /// parts, so that a walk that looks for a free variable asks for the terms that have one.
    #[inline]
    pub fn next<T: Terms>(&mut self, st: &T, wanted: impl Fn(P, &ExprNode) -> bool) -> Option<P> {
        while let Some(p) = self.todo.pop() {
            let e = p.part();
            let n = st.expr(e);
            if !wanted(p, n) || !self.seen.first(p) {
                continue;
            }
            let before = self.todo.len();
            match n.shape() {
                Shape::App(f, a) => self.todo.extend([p.down(a, 0), p.down(f, 0)]),
                Shape::Lam(t, b) | Shape::Pi(t, b) => {
                    self.todo.extend([p.down(b, 1), p.down(t, 0)])
                }
                Shape::Let(t, v) => {
                    let b = st.let_body(e);
                    self.todo.extend([p.down(b, 1), p.down(v, 0), p.down(t, 0)])
                }
                Shape::MData(_, x) | Shape::Proj(_, x) => self.todo.push(p.down(x, 0)),
                _ => {}
            }
            self.parts = self.todo.len() - before;
            return Some(p);
        }
        None
    }

    /// The parts of the last one given are left out.
    pub fn past(&mut self) {
        self.todo.truncate(self.todo.len() - self.parts);
        self.parts = 0;
    }

    /// The term `e` is walked too, before all that is left: a metavariable's value.
    pub fn also(&mut self, e: ExprId) {
        self.parts = 0;
        self.todo.push(P::at(e));
    }
}

/// Whether some part of `e` whose node is `wanted` is what `p` looks for.
pub fn find<T: Terms>(
    st: &T,
    e: ExprId,
    wanted: impl Fn(ExprId, &ExprNode) -> bool,
    mut p: impl FnMut(ExprId) -> bool,
) -> bool {
    let mut walk = Walk::new(e);
    while let Some(x) = walk.next(st, &wanted) {
        if p(x) {
            return true;
        }
    }
    false
}

/// Whether the free variable `x` occurs in `e`.
pub fn has_fvar<T: Terms>(st: &T, e: ExprId, x: ExprId) -> bool {
    find(st, e, |_, n| n.has_fvar(), |y| y == x)
}

/// The free variables of `e`, in the order of Lean's `CollectFVars`.
pub fn fvars<T: Terms>(st: &T, e: ExprId) -> Vec<ExprId> {
    let mut out = Vec::new();
    let mut walk = Walk::new(e);
    while let Some(x) = walk.next(st, |_, n: &ExprNode| n.has_fvar()) {
        if matches!(st.expr(x).shape(), Shape::FVar(_)) {
            out.push(x);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_term::{BinderInfo, ExprKind, ExprView, FVarId, LevelId, TermsMut};

    /// `leaf (leaf leaf) …`, each level the application of the one below to itself: 2^40 paths.
    fn doubled<T: TermsMut>(st: &mut T, leaf: ExprId) -> ExprId {
        (0..40).fold(leaf, |e, _| st.mk_app(e, e))
    }

    /// spec 014 FR75: a walk keeps its first parts in a list, and has a table only once there are more; a part is
    /// new once either way.
    #[test]
    fn a_walk_has_a_table_once_it_is_long() {
        let part = |i: usize| ExprId(i as u32);
        let mut seen: Seen<ExprId> = Seen::default();
        assert!((0..LISTED).all(|i| seen.first(part(i))));
        assert!((0..LISTED).all(|i| !seen.first(part(i))));
        assert!(seen.table.is_none());
        assert!(seen.first(part(1000)));
        assert!(seen.table.is_some());
        assert!((0..LISTED).all(|i| !seen.first(part(i))));
        assert!(!seen.first(part(1000)));
        let mut memo: Memo<ExprId> = Memo::default();
        for i in 0..LISTED {
            memo.insert(part(i), part(1));
        }
        assert_eq!((memo.made.is_none(), memo.get(part(0))), (true, None));
        memo.insert(part(1000), part(2));
        memo.record(part(1001), part(3));
        assert_eq!(memo.get(part(1000)), Some(part(2)));
        assert_eq!(memo.get(part(1001)), Some(part(3)));
    }

    /// spec 014 FR75: each walk over a term of 2^40 paths ends, and finds what is there and nothing else.
    #[test]
    fn a_shared_part_is_not_visited_once_a_path() {
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let n = b.mk_name_from_dotted("x");
        let prop = b.mk_sort(LevelId::ZERO);
        let (x, y) = (b.mk_fvar(FVarId(1)), b.mk_fvar(FVarId(2)));
        let (v0, v1) = (b.mk_bvar(0), b.mk_bvar(1));
        let leaf = b.mk_apps(prop, &[x, v0]);
        let e = doubled(&mut b, leaf);
        assert!(has_fvar(&b, e, x) && !has_fvar(&b, e, y));
        assert_eq!(fvars(&b, e), [x]);
        let kind = |k| find(&b, e, |_, _| true, |p| b.expr(p).kind() == k);
        assert!(kind(ExprKind::BVar) && !kind(ExprKind::Lam));
        assert!(crate::expr::has_loose_bvar(&b, e, 0) && !crate::expr::has_loose_bvar(&b, e, 1));
        let leaf2 = b.mk_apps(prop, &[x, v1]);
        let e2 = doubled(&mut b, leaf2);
        assert!(crate::expr::expr_eqv(&b, e, e) && !crate::expr::expr_eqv(&b, e, e2));
        let l = b.mk_lam(n, prop, e, BinderInfo::Default);
        assert!(!crate::expr::has_loose_bvar(&b, l, 0));
        // under a binder, a place is the part with the binders around it
        let two = b.mk_app(e, l);
        let mut under: Walk<(ExprId, u32)> = Walk::new(two);
        let mut loose = Vec::new();
        while let Some((p, k)) = under.next(&b, |p, n| n.loose_bvar_range() > p.1) {
            if matches!(b.expr_view(p), ExprView::BVar(_)) {
                loose.push(k);
            }
        }
        assert_eq!(loose, [0], "`#0` is bound under the `fun`");
    }

    /// spec 014 FR75: the parts come in the order of Lean's `Expr.forEach`, those of a part left out don't, and a
    /// term walked too comes before what is left.
    #[test]
    fn a_walk_goes_in_leans_order() {
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let n = b.mk_name_from_dotted("x");
        let v: Vec<ExprId> = (1..8).map(|i| b.mk_fvar(FVarId(i))).collect();
        let app = b.mk_app(v[1], v[2]);
        let l = b.mk_let(n, v[0], app, v[3], false);
        let pi = b.mk_pi(n, v[4], v[5], BinderInfo::Default);
        let e = b.mk_app(l, pi);
        let all: Vec<ExprId> = {
            let mut w: Walk = Walk::new(e);
            std::iter::from_fn(|| w.next(&b, |_, _| true)).collect()
        };
        assert_eq!(all, [e, l, v[0], app, v[1], v[2], v[3], pi, v[4], v[5]]);
        assert_eq!(fvars(&b, e), v[..6]);
        let mut w: Walk = Walk::new(e);
        let mut some = Vec::new();
        while let Some(p) = w.next(&b, |_, _| true) {
            some.push(p);
            if p == l {
                w.past();
                w.also(v[6]);
            }
        }
        assert_eq!(some, [e, l, v[6], pi, v[4], v[5]]);
    }

    /// The parts of `e`, `k` binders down, as a recursion written out meets them.
    fn plain<T: Terms>(st: &T, e: ExprId, k: u32, out: &mut Vec<(ExprId, u32)>) {
        if out.contains(&(e, k)) {
            return;
        }
        out.push((e, k));
        match st.expr_view(e) {
            ExprView::App(f, a) => {
                plain(st, f, k, out);
                plain(st, a, k, out);
            }
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                plain(st, t, k, out);
                plain(st, b, k + 1, out);
            }
            ExprView::Let(_, t, v, b, _) => {
                plain(st, t, k, out);
                plain(st, v, k, out);
                plain(st, b, k + 1, out);
            }
            ExprView::MData(_, x) | ExprView::Proj(_, _, x) => plain(st, x, k, out),
            _ => {}
        }
    }

    /// spec 014 FR75: over 300 random terms, of up to 400 parts of which any may stand in many places, a walk gives
    /// just the parts that a recursion meets, in its order.
    #[test]
    fn a_walk_gives_what_a_recursion_meets() {
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let n = b.mk_name_from_dotted("x");
        let mut random = slean_base::random::Random::new(0);
        let mut below = |n: usize| random.below(n);
        for round in 0..300 {
            let mut all: Vec<ExprId> = vec![b.mk_sort(LevelId::ZERO)];
            all.extend((0..4).map(|i| b.mk_bvar(i)));
            all.extend((0..4).map(|i| b.mk_fvar(FVarId(i))));
            for _ in 0..round + 100 {
                // mostly of late parts, so that the term is deep
                let mut any = || all[all.len() - 1 - below(all.len()).min(below(all.len()))];
                let (x, y, z) = (any(), any(), any());
                all.push(match below(6) {
                    0 | 1 => b.mk_app(x, y),
                    2 => b.mk_lam(n, x, y, BinderInfo::Default),
                    3 => b.mk_pi(n, x, y, BinderInfo::Default),
                    4 => b.mk_let(n, x, y, z, false),
                    _ => b.mk_proj(n, 0, x),
                });
            }
            let e = *all.last().unwrap();
            let mut under: Vec<(ExprId, u32)> = Vec::new();
            plain(&b, e, 0, &mut under);
            let mut walk: Walk<(ExprId, u32)> = Walk::new(e);
            let walked: Vec<_> = std::iter::from_fn(|| walk.next(&b, |_, _| true)).collect();
            assert!(walked == under, "round {round}");
            let mut parts: Vec<ExprId> = Vec::new();
            for (p, _) in under {
                if !parts.contains(&p) {
                    parts.push(p);
                }
            }
            let mut walk: Walk = Walk::new(e);
            let walked: Vec<_> = std::iter::from_fn(|| walk.next(&b, |_, _| true)).collect();
            assert!(walked.len() == parts.len(), "round {round}");
            assert!(walked.iter().all(|p| parts.contains(p)), "round {round}");
        }
    }
}
