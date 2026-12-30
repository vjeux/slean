//! Port of Lean v4.36.0's `src/kernel/for_each_fn.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): traversals visiting each subterm, skipping shared subterms already visited,
//! and `Expr.findImpl?`/`findExtImpl?` (`lean_find_expr`, `lean_find_ext_expr`).

use crate::obj::*;
use lean_obj::closure::Closure;
use slean_base::hash::table::FxHashSet;
use slean_base::mem::with_room;
use std::cell::RefCell;
use std::thread::LocalKey;

thread_local! {
    /// The emptied visited sets of finished [`ForEach`]es and [`ForEachOffset`]s, reused by the
    /// next ones (stacks: the callbacks nest traversals), as replace.rs pools its caches. A fresh
    /// set per traversal (every `Expr.find?`, `forEach`, `hasAnyFVar`, ...) was allocated,
    /// rehashed while it grew and freed. The visiting decisions are unchanged; only the sets'
    /// memory is reused.
    static VISITED: RefCell<Vec<FxHashSet<usize>>> = const { RefCell::new(Vec::new()) };
    static VISITED_OFFSET: RefCell<Vec<FxHashSet<(usize, u32)>>> =
        const { RefCell::new(Vec::new()) };
}

/// A set above this capacity is freed instead of pooled (replace.rs's bound: `clear` costs the
/// capacity, which a small traversal reusing a large set would pay in full).
const POOLED_SET_CAPACITY: usize = 448;

/// A pooled set, or a fresh one.
fn take_set<T>(pool: &'static LocalKey<RefCell<Vec<FxHashSet<T>>>>) -> FxHashSet<T> {
    pool.try_with(|p| p.borrow_mut().pop())
        .ok()
        .flatten()
        .unwrap_or_default()
}

/// `set` emptied back into `pool`, unless it never allocated or grew too large (then freed).
fn give_set<T>(pool: &'static LocalKey<RefCell<Vec<FxHashSet<T>>>>, mut set: FxHashSet<T>) {
    if set.capacity() == 0 || set.capacity() > POOLED_SET_CAPACITY {
        return;
    }
    set.clear();
    // During thread teardown the pool may be gone: the set is then just freed.
    let _ = pool.try_with(|p| with_room(&mut *p.borrow_mut()).push(set));
}

/// C++ `for_each_fn<partial_apps>`: `f(e)` returns whether to visit `e`'s children. With
/// `PARTIAL_APPS`, the function parts of applications (`g a` in `g a b`) are visited too;
/// otherwise only the head and the arguments.
pub struct ForEach<F: FnMut(&Expr) -> bool, const PARTIAL_APPS: bool> {
    cache: FxHashSet<usize>,
    f: F,
}

impl<F: FnMut(&Expr) -> bool, const PARTIAL_APPS: bool> Drop for ForEach<F, PARTIAL_APPS> {
    fn drop(&mut self) {
        give_set(&VISITED, std::mem::take(&mut self.cache));
    }
}

impl<F: FnMut(&Expr) -> bool, const PARTIAL_APPS: bool> ForEach<F, PARTIAL_APPS> {
    pub fn new(f: F) -> Self {
        ForEach {
            cache: take_set(&VISITED),
            f,
        }
    }

    fn visited(&mut self, e: &Expr) -> bool {
        if e.is_likely_unshared() {
            return false;
        }
        !with_room(&mut self.cache).insert(e.obj().addr())
    }

    fn apply_fn(&mut self, e: &Expr) {
        let n = ExprNode::of(e);
        if n.kind == ExprKind::App {
            self.apply_fn(n.expr(0));
            self.apply(n.expr(1));
        } else {
            self.apply(e);
        }
    }

    pub fn apply(&mut self, e: &Expr) {
        let n = ExprNode::of(e);
        if let ExprKind::Const | ExprKind::BVar | ExprKind::Sort = n.kind {
            (self.f)(e);
            return;
        }
        if self.visited(e) {
            return;
        }
        if !(self.f)(e) {
            return;
        }
        match n.kind {
            ExprKind::Const
            | ExprKind::BVar
            | ExprKind::Sort
            | ExprKind::Lit
            | ExprKind::MVar
            | ExprKind::FVar => {}
            ExprKind::MData => self.apply(n.expr(1)),
            ExprKind::Proj => self.apply(n.expr(2)),
            ExprKind::App => {
                if PARTIAL_APPS {
                    self.apply(n.expr(0));
                } else {
                    self.apply_fn(n.expr(0));
                }
                self.apply(n.expr(1));
            }
            ExprKind::Lambda | ExprKind::Pi => {
                self.apply(n.expr(1));
                self.apply(n.expr(2));
            }
            ExprKind::Let => {
                self.apply(n.expr(1));
                self.apply(n.expr(2));
                self.apply(n.expr(3));
            }
        }
    }
}

/// C++ `for_each_offset_fn`: like [`ForEach`] (with partial applications), passing the number
/// of binders above each subterm; shared subterms are skipped per (pointer, offset).
pub struct ForEachOffset<F: FnMut(&Expr, u32) -> bool> {
    cache: FxHashSet<(usize, u32)>,
    f: F,
}

impl<F: FnMut(&Expr, u32) -> bool> Drop for ForEachOffset<F> {
    fn drop(&mut self) {
        give_set(&VISITED_OFFSET, std::mem::take(&mut self.cache));
    }
}

impl<F: FnMut(&Expr, u32) -> bool> ForEachOffset<F> {
    pub fn new(f: F) -> Self {
        ForEachOffset {
            cache: take_set(&VISITED_OFFSET),
            f,
        }
    }

    fn visited(&mut self, e: &Expr, offset: u32) -> bool {
        if e.is_likely_unshared() {
            return false;
        }
        !with_room(&mut self.cache).insert((e.obj().addr(), offset))
    }

    pub fn apply(&mut self, e: &Expr, offset: u32) {
        let n = ExprNode::of(e);
        if let ExprKind::Const | ExprKind::BVar | ExprKind::Sort = n.kind {
            (self.f)(e, offset);
            return;
        }
        if self.visited(e, offset) {
            return;
        }
        if !(self.f)(e, offset) {
            return;
        }
        match n.kind {
            ExprKind::Const
            | ExprKind::BVar
            | ExprKind::Sort
            | ExprKind::Lit
            | ExprKind::MVar
            | ExprKind::FVar => {}
            ExprKind::MData => self.apply(n.expr(1), offset),
            ExprKind::Proj => self.apply(n.expr(2), offset),
            ExprKind::App => {
                self.apply(n.expr(0), offset);
                self.apply(n.expr(1), offset);
            }
            ExprKind::Lambda | ExprKind::Pi => {
                self.apply(n.expr(1), offset);
                self.apply(n.expr(2), offset + 1);
            }
            ExprKind::Let => {
                self.apply(n.expr(1), offset);
                self.apply(n.expr(2), offset);
                self.apply(n.expr(3), offset + 1);
            }
        }
    }
}

/// C++ `for_each(e, f(e, offset))`.
pub fn for_each_offset(e: &Expr, f: impl FnMut(&Expr, u32) -> bool) {
    ForEachOffset::new(f).apply(e, 0)
}

/// `some found` (a new `Option.some` holding a new reference) or `none`.
pub fn mk_option(found: Option<&Expr>) -> lean_types::Option<Expr> {
    use lean_types::OptionApi as _;
    lean_types::Option::from_option(found.cloned())
}

/// Calls the Lean closure `p` on `e`, returning the unboxed result (a `Bool` or `FindStep`).
pub fn call(p: &lean_obj::closure::Closure, e: &Expr) -> usize {
    p.apply1(e.clone().into_obj())
        .unbox()
        .expect("a boxed Bool or FindStep")
}

// The C entries' functions (slean-frontend's `native fn` lines name them, and Rust callers call
// them directly).

/// `e.find? p`: the first subterm (partial applications included) satisfying `p`.
pub fn find(e: &Expr, mut p: impl FnMut(&Expr) -> bool) -> Option<Expr> {
    let mut found: Option<Expr> = None;
    ForEach::<_, true>::new(|e: &Expr| {
        if found.is_none() && p(e) {
            found = Some(e.clone());
        }
        found.is_none()
    })
    .apply(e);
    found
}

/// `Expr.findImpl? p e`: [`find`], by a Lean closure.
pub fn find_expr(p: &Closure, e: &Expr) -> lean_types::Option<Expr> {
    mk_option(find(e, |e| call(p, e) != 0).as_ref())
}

/// `Expr.findExtImpl? p e`: like [`find_expr`] with a `FindStep` (`found`, `visit`, `done`).
pub fn find_ext_expr(p: &Closure, e: &Expr) -> lean_types::Option<Expr> {
    let mut found: Option<Expr> = None;
    ForEach::<_, false>::new(|e: &Expr| {
        if found.is_some() {
            return false;
        }
        match call(p, e) {
            0 => {
                found = Some(e.clone());
                false
            }
            1 => true,
            2 => false,
            _ => unreachable!("FindStep has three constructors"),
        }
    })
    .apply(e);
    mk_option(found.as_ref())
}
