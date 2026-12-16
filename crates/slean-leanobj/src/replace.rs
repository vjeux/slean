//! Port of Lean v4.36.0's `src/kernel/replace_fn.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): rebuild an expression by a callback on each subterm, caching the results for
//! shared subterms, and `Expr.replaceImpl` (`lean_replace_expr`).

use crate::fx::FxHashMap;
use crate::obj::*;
use lean_obj::Value;
use lean_obj::closure::Closure;
use std::cell::RefCell;

thread_local! {
    /// The emptied caches of finished [`ReplaceRec`]s, reused by the next ones (a stack: the
    /// callbacks nest replaces). A fresh map per `replace` (every `instantiate`, `abstract`,
    /// `lift_loose_bvars`, ...) allocated, rehashed while it grew and freed: about 3% of the
    /// instructions of a grind-heavy file (lean-bench core/grind, perf: `reserve_rehash`,
    /// `drop_inner_table`). The caching decisions are unchanged; only the map's memory is reused.
    static REPLACE_CACHES: RefCell<Vec<FxHashMap<(usize, u32), Expr>>> =
        const { RefCell::new(Vec::new()) };
}

/// A cache above this capacity is freed instead of pooled: `clear` costs its capacity (a memset of
/// the control bytes and a scan for the cached values), which a small replace reusing a large map
/// pays in full (at 4096: `drop_glue` 1.5% + `memset` 0.9% of core/grind, more than the
/// allocations saved). 448 is hashbrown's capacity at 512 buckets.
const POOLED_CACHE_CAPACITY: usize = 448;

/// C++ `replace_rec_fn`: `f(e, offset)` returns the replacement of `e` under `offset` binders,
/// or `None` to visit its children. Results for subterms that are not likely unshared are
/// cached by (pointer, offset).
///
/// `keep(e, offset)` is the test with which `f` returns `e` itself (instantiate's "no loose bound
/// variable at or above `offset`", abstract's "no free or meta variable"): such a subterm is
/// returned before the cache is consulted and is not cached. The result is the same object `f`
/// would have returned and the cache would have handed back; the C++ looked each one up and
/// stored it (every shared constant, sort and free variable a traversal reaches).
pub struct ReplaceRec<
    F: FnMut(&Expr, u32) -> Option<Expr>,
    K: Fn(&Expr, u32) -> bool = fn(&Expr, u32) -> bool,
> {
    cache: FxHashMap<(usize, u32), Expr>,
    f: F,
    keep: K,
    use_cache: bool,
}

impl<F: FnMut(&Expr, u32) -> Option<Expr>, K: Fn(&Expr, u32) -> bool> Drop for ReplaceRec<F, K> {
    fn drop(&mut self) {
        let mut cache = std::mem::take(&mut self.cache);
        if cache.capacity() == 0 || cache.capacity() > POOLED_CACHE_CAPACITY {
            return;
        }
        // `clear` writes every control byte even when nothing was cached (most `instantiate`s
        // return their unchanged subterms before the cache: 1% of TauCeti's InfiniteSum). An empty
        // map has no entry and, as entries are never removed, no tombstone to reset.
        if !cache.is_empty() {
            cache.clear();
        }
        // During thread teardown the pool may be gone: the map is then just freed.
        let _ = REPLACE_CACHES.try_with(|p| p.borrow_mut().push(cache));
    }
}

impl<F: FnMut(&Expr, u32) -> Option<Expr>> ReplaceRec<F> {
    pub fn new(f: F, use_cache: bool) -> Self {
        ReplaceRec::new_keeping(f, |_, _| false, use_cache)
    }
}

impl<F: FnMut(&Expr, u32) -> Option<Expr>, K: Fn(&Expr, u32) -> bool> ReplaceRec<F, K> {
    pub fn new_keeping(f: F, keep: K, use_cache: bool) -> Self {
        let cache = if use_cache {
            REPLACE_CACHES
                .try_with(|p| p.borrow_mut().pop())
                .ok()
                .flatten()
                .unwrap_or_default()
        } else {
            FxHashMap::default()
        };
        ReplaceRec {
            cache,
            f,
            keep,
            use_cache,
        }
    }

    fn save_result(&mut self, e: &Expr, offset: u32, r: Expr, shared: bool) -> Expr {
        if shared {
            // `unordered_map::insert` keeps an existing entry.
            self.cache
                .entry((e.obj().addr(), offset))
                .or_insert_with(|| r.clone());
        }
        r
    }

    pub fn apply(&mut self, e: &Expr, offset: u32) -> Expr {
        if (self.keep)(e, offset) {
            return e.clone();
        }
        let mut shared = false;
        if self.use_cache && !e.is_likely_unshared() {
            if let Some(r) = self.cache.get(&(e.obj().addr(), offset)) {
                return r.clone();
            }
            shared = true;
        }
        if let Some(r) = (self.f)(e, offset) {
            return self.save_result(e, offset, r, shared);
        }
        let n = ExprNode::of(e);
        let r = match n.kind {
            ExprKind::Const
            | ExprKind::Sort
            | ExprKind::BVar
            | ExprKind::Lit
            | ExprKind::MVar
            | ExprKind::FVar => e.clone(),
            ExprKind::MData => {
                let new_e = self.apply(n.expr(1), offset);
                update_node(e, &n, &[new_e])
            }
            ExprKind::Proj => {
                let new_e = self.apply(n.expr(2), offset);
                update_node(e, &n, &[new_e])
            }
            ExprKind::App => {
                let new_f = self.apply(n.expr(0), offset);
                let new_a = self.apply(n.expr(1), offset);
                update_node(e, &n, &[new_f, new_a])
            }
            ExprKind::Pi | ExprKind::Lambda => {
                let new_d = self.apply(n.expr(1), offset);
                let new_b = self.apply(n.expr(2), offset + 1);
                update_node(e, &n, &[new_d, new_b])
            }
            ExprKind::Let => {
                let new_t = self.apply(n.expr(1), offset);
                let new_v = self.apply(n.expr(2), offset);
                let new_b = self.apply(n.expr(3), offset + 1);
                update_node(e, &n, &[new_t, new_v, new_b])
            }
        };
        self.save_result(e, offset, r, shared)
    }
}

/// C++ `replace(e, f, use_cache = true)`.
pub fn replace(e: &Expr, f: impl FnMut(&Expr, u32) -> Option<Expr>) -> Expr {
    ReplaceRec::new(f, true).apply(e, 0)
}

/// [`replace`] whose `f` returns every subterm satisfying `keep` unchanged (see [`ReplaceRec`]).
#[inline]
pub fn replace_keeping(
    e: &Expr,
    keep: impl Fn(&Expr, u32) -> bool,
    f: impl FnMut(&Expr, u32) -> Option<Expr>,
) -> Expr {
    ReplaceRec::new_keeping(f, keep, true).apply(e, 0)
}

/// C++ `replace_fn`: like [`ReplaceRec`] without offsets, with a Lean closure
/// `Expr → Option Expr` as callback and caching on `is_shared`.
struct ReplaceLean<'f> {
    cache: FxHashMap<usize, Expr>,
    f: &'f Closure,
}

impl ReplaceLean<'_> {
    fn save_result(&mut self, e: &Expr, r: &Expr, shared: bool) -> Expr {
        if shared {
            self.cache
                .entry(e.obj().addr())
                .or_insert_with(|| r.clone());
        }
        r.clone()
    }

    fn apply(&mut self, e: &Expr) -> Expr {
        let mut shared = false;
        if e.is_shared() {
            if let Some(r) = self.cache.get(&e.obj().addr()) {
                return r.clone();
            }
            shared = true;
        }
        let r = self.f.apply1(e.clone().into_obj());
        if !r.is_scalar() {
            // `some e_new`: take a reference to the field, release the option.
            let e_new = Expr::cast_ref(r.field(0)).clone();
            drop(r);
            return self.save_result(e, &e_new, shared);
        }
        let n = ExprNode::of(e);
        let r = match n.kind {
            ExprKind::Const
            | ExprKind::Sort
            | ExprKind::BVar
            | ExprKind::Lit
            | ExprKind::MVar
            | ExprKind::FVar => return self.save_result(e, e, shared),
            ExprKind::MData => {
                let new_e = self.apply(n.expr(1));
                update_node(e, &n, &[new_e])
            }
            ExprKind::Proj => {
                let new_e = self.apply(n.expr(2));
                update_node(e, &n, &[new_e])
            }
            ExprKind::App => {
                let new_f = self.apply(n.expr(0));
                let new_a = self.apply(n.expr(1));
                update_node(e, &n, &[new_f, new_a])
            }
            ExprKind::Pi | ExprKind::Lambda => {
                let new_d = self.apply(n.expr(1));
                let new_b = self.apply(n.expr(2));
                update_node(e, &n, &[new_d, new_b])
            }
            ExprKind::Let => {
                let new_t = self.apply(n.expr(1));
                let new_v = self.apply(n.expr(2));
                let new_b = self.apply(n.expr(3));
                update_node(e, &n, &[new_t, new_v, new_b])
            }
        };
        self.save_result(e, &r, shared)
    }
}

/// C++ `replace_fn` with a Lean closure (`Expr.replaceImpl`).
pub fn replace_lean(f: &Closure, e: &Expr) -> Expr {
    ReplaceLean {
        cache: FxHashMap::default(),
        f,
    }
    .apply(e)
}

// The C entries' functions (slean-frontend's `native fn` lines name them, and Rust callers call
// them directly instead of through lean-calls).

/// `Expr.replaceImpl f e`.
pub fn replace_expr(f: &Closure, e: &Expr) -> Expr {
    crate::replace::replace_lean(f, e)
}
