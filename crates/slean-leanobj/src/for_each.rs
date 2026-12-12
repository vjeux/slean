//! Port of Lean v4.36.0's `src/kernel/for_each_fn.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): traversals visiting each subterm, skipping shared subterms already visited,
//! and `Expr.findImpl?`/`findExtImpl?` (`lean_find_expr`, `lean_find_ext_expr`).

use crate::fx::FxHashSet;
use crate::obj::*;
use slean_rt::lean::*;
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
    let _ = pool.try_with(|p| p.borrow_mut().push(set));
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
        !self.cache.insert(e.raw() as usize)
    }

    fn apply_fn(&mut self, e: &Expr) {
        if e.kind() == ExprKind::App {
            self.apply_fn(e.app_fn());
            self.apply(e.app_arg());
        } else {
            self.apply(e);
        }
    }

    pub fn apply(&mut self, e: &Expr) {
        if let ExprKind::Const | ExprKind::BVar | ExprKind::Sort = e.kind() {
            (self.f)(e);
            return;
        }
        if self.visited(e) {
            return;
        }
        if !(self.f)(e) {
            return;
        }
        match e.kind() {
            ExprKind::Const
            | ExprKind::BVar
            | ExprKind::Sort
            | ExprKind::Lit
            | ExprKind::MVar
            | ExprKind::FVar => {}
            ExprKind::MData => self.apply(e.mdata_expr()),
            ExprKind::Proj => self.apply(e.proj_expr()),
            ExprKind::App => {
                if PARTIAL_APPS {
                    self.apply(e.app_fn());
                } else {
                    self.apply_fn(e.app_fn());
                }
                self.apply(e.app_arg());
            }
            ExprKind::Lambda | ExprKind::Pi => {
                self.apply(e.binding_domain());
                self.apply(e.binding_body());
            }
            ExprKind::Let => {
                self.apply(e.let_type());
                self.apply(e.let_value());
                self.apply(e.let_body());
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
        !self.cache.insert((e.raw() as usize, offset))
    }

    pub fn apply(&mut self, e: &Expr, offset: u32) {
        if let ExprKind::Const | ExprKind::BVar | ExprKind::Sort = e.kind() {
            (self.f)(e, offset);
            return;
        }
        if self.visited(e, offset) {
            return;
        }
        if !(self.f)(e, offset) {
            return;
        }
        match e.kind() {
            ExprKind::Const
            | ExprKind::BVar
            | ExprKind::Sort
            | ExprKind::Lit
            | ExprKind::MVar
            | ExprKind::FVar => {}
            ExprKind::MData => self.apply(e.mdata_expr(), offset),
            ExprKind::Proj => self.apply(e.proj_expr(), offset),
            ExprKind::App => {
                self.apply(e.app_fn(), offset);
                self.apply(e.app_arg(), offset);
            }
            ExprKind::Lambda | ExprKind::Pi => {
                self.apply(e.binding_domain(), offset);
                self.apply(e.binding_body(), offset + 1);
            }
            ExprKind::Let => {
                self.apply(e.let_type(), offset);
                self.apply(e.let_value(), offset);
                self.apply(e.let_body(), offset + 1);
            }
        }
    }
}

/// C++ `for_each(e, f(e, offset))`.
pub fn for_each_offset(e: &Expr, f: impl FnMut(&Expr, u32) -> bool) {
    ForEachOffset::new(f).apply(e, 0)
}

/// `some found` (a new `Option.some` holding a new reference) or `none`.
pub unsafe fn mk_option(found: *mut lean_object) -> *mut lean_object {
    if found.is_null() {
        return lean_box(0);
    }
    // SAFETY: `found` is a live object of the borrowed input.
    unsafe {
        lean_inc(found);
        let r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, found);
        r
    }
}

/// Calls the Lean closure `p` (borrowed) on `e`, returning the unboxed result.
pub unsafe fn call(p: *mut lean_object, e: &Expr) -> usize {
    // SAFETY: `lean_apply_1` consumes a reference to `p` and to `e`; the result is a boxed
    // `Bool` or `FindStep`.
    unsafe {
        lean_inc(p);
        lean_inc(e.raw());
        lean_unbox(lean_apply_1(p, e.raw()))
    }
}
