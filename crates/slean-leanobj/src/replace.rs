//! Port of Lean v4.36.0's `src/kernel/replace_fn.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): rebuild an expression by a callback on each subterm, caching the results for
//! shared subterms, and `Expr.replaceImpl` (`lean_replace_expr`).

use crate::fx::FxHashMap;
use crate::obj::*;
use slean_rt::lean::*;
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
pub struct ReplaceRec<F: FnMut(&Expr, u32) -> Option<Expr>> {
    cache: FxHashMap<(usize, u32), Expr>,
    f: F,
    use_cache: bool,
}

impl<F: FnMut(&Expr, u32) -> Option<Expr>> Drop for ReplaceRec<F> {
    fn drop(&mut self) {
        let mut cache = std::mem::take(&mut self.cache);
        if cache.capacity() == 0 || cache.capacity() > POOLED_CACHE_CAPACITY {
            return;
        }
        cache.clear();
        // During thread teardown the pool may be gone: the map is then just freed.
        let _ = REPLACE_CACHES.try_with(|p| p.borrow_mut().push(cache));
    }
}

impl<F: FnMut(&Expr, u32) -> Option<Expr>> ReplaceRec<F> {
    pub fn new(f: F, use_cache: bool) -> Self {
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
            use_cache,
        }
    }

    fn save_result(&mut self, e: &Expr, offset: u32, r: Expr, shared: bool) -> Expr {
        if shared {
            // `unordered_map::insert` keeps an existing entry.
            self.cache
                .entry((e.raw() as usize, offset))
                .or_insert_with(|| r.clone());
        }
        r
    }

    pub fn apply(&mut self, e: &Expr, offset: u32) -> Expr {
        let mut shared = false;
        if self.use_cache && !e.is_likely_unshared() {
            if let Some(r) = self.cache.get(&(e.raw() as usize, offset)) {
                return r.clone();
            }
            shared = true;
        }
        if let Some(r) = (self.f)(e, offset) {
            return self.save_result(e, offset, r, shared);
        }
        match e.kind() {
            ExprKind::Const
            | ExprKind::Sort
            | ExprKind::BVar
            | ExprKind::Lit
            | ExprKind::MVar
            | ExprKind::FVar => self.save_result(e, offset, e.clone(), shared),
            ExprKind::MData => {
                let new_e = self.apply(e.mdata_expr(), offset);
                let r = update_mdata(e, &new_e);
                self.save_result(e, offset, r, shared)
            }
            ExprKind::Proj => {
                let new_e = self.apply(e.proj_expr(), offset);
                let r = update_proj(e, &new_e);
                self.save_result(e, offset, r, shared)
            }
            ExprKind::App => {
                let new_f = self.apply(e.app_fn(), offset);
                let new_a = self.apply(e.app_arg(), offset);
                let r = update_app(e, &new_f, &new_a);
                self.save_result(e, offset, r, shared)
            }
            ExprKind::Pi | ExprKind::Lambda => {
                let new_d = self.apply(e.binding_domain(), offset);
                let new_b = self.apply(e.binding_body(), offset + 1);
                let r = update_binding(e, &new_d, &new_b);
                self.save_result(e, offset, r, shared)
            }
            ExprKind::Let => {
                let new_t = self.apply(e.let_type(), offset);
                let new_v = self.apply(e.let_value(), offset);
                let new_b = self.apply(e.let_body(), offset + 1);
                let r = update_let(e, &new_t, &new_v, &new_b);
                self.save_result(e, offset, r, shared)
            }
        }
    }
}

/// C++ `replace(e, f, use_cache = true)`.
pub fn replace(e: &Expr, f: impl FnMut(&Expr, u32) -> Option<Expr>) -> Expr {
    ReplaceRec::new(f, true).apply(e, 0)
}

/// C++ `replace_fn`: like [`ReplaceRec`] without offsets, with a Lean closure
/// `Expr → Option Expr` as callback and caching on `is_shared`.
struct ReplaceLean {
    cache: FxHashMap<usize, Expr>,
    f: *mut lean_object,
}

impl ReplaceLean {
    fn save_result(&mut self, e: &Expr, r: &Expr, shared: bool) -> Expr {
        if shared {
            self.cache
                .entry(e.raw() as usize)
                .or_insert_with(|| r.clone());
        }
        r.clone()
    }

    fn apply(&mut self, e: &Expr) -> Expr {
        let mut shared = false;
        if e.is_shared() {
            if let Some(r) = self.cache.get(&(e.raw() as usize)) {
                return r.clone();
            }
            shared = true;
        }
        // SAFETY: `f` is a live closure; `lean_apply_1` consumes one reference to it and to `e`.
        let r = unsafe {
            lean_inc(e.raw());
            lean_inc_ref(self.f);
            lean_apply_1(self.f, e.raw())
        };
        if !lean_is_scalar(r) {
            // `some e_new`: take a reference to the field, release the option.
            // SAFETY: `r` is an `Option Expr` constructor object we own.
            let e_new = unsafe { Expr(ObjRef::from_borrowed(lean_ctor_get(r, 0))) };
            unsafe { lean_dec_ref(r) };
            return self.save_result(e, &e_new, shared);
        }
        match e.kind() {
            ExprKind::Const
            | ExprKind::Sort
            | ExprKind::BVar
            | ExprKind::Lit
            | ExprKind::MVar
            | ExprKind::FVar => self.save_result(e, e, shared),
            ExprKind::MData => {
                let new_e = self.apply(e.mdata_expr());
                self.save_result(e, &update_mdata(e, &new_e), shared)
            }
            ExprKind::Proj => {
                let new_e = self.apply(e.proj_expr());
                self.save_result(e, &update_proj(e, &new_e), shared)
            }
            ExprKind::App => {
                let new_f = self.apply(e.app_fn());
                let new_a = self.apply(e.app_arg());
                self.save_result(e, &update_app(e, &new_f, &new_a), shared)
            }
            ExprKind::Pi | ExprKind::Lambda => {
                let new_d = self.apply(e.binding_domain());
                let new_b = self.apply(e.binding_body());
                self.save_result(e, &update_binding(e, &new_d, &new_b), shared)
            }
            ExprKind::Let => {
                let new_t = self.apply(e.let_type());
                let new_v = self.apply(e.let_value());
                let new_b = self.apply(e.let_body());
                self.save_result(e, &update_let(e, &new_t, &new_v, &new_b), shared)
            }
        }
    }
}

/// C++ `replace_fn` with a Lean closure (`Expr.replaceImpl`): `f` is borrowed.
pub fn replace_lean(f: *mut lean_object, e: &Expr) -> Expr {
    ReplaceLean {
        cache: FxHashMap::default(),
        f,
    }
    .apply(e)
}
