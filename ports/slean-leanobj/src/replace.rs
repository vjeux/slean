//! Port of Lean v4.37.0's `src/kernel/replace_fn.cpp` (Copyright Microsoft Corporation,
//! Apache 2.0): rebuild an expression by a callback on each subterm, caching the results for
//! shared subterms, and `Expr.replaceImpl` (`lean_replace_expr`).

use crate::obj::*;
use lean_obj::Value;
use lean_obj::closure::Closure;
use slean_base::mem::{for_the_process, with_room};
use std::cell::RefCell;

/// Flat generation-stamped open-addressing cache for [`ReplaceRec`] and [`ReplaceLean`]:
/// maps `(addr, offset) -> Expr` with keeps-first insertion semantics (matching C++
/// `unordered_map::insert`), O(`vals.len()`) clear (dropping only the actually-inserted values and
/// bumping `generation`, never scanning empty slots), and pooling up to [`POOLED_CACHE_SLOTS`].
/// This avoids hashbrown's 448-entry pooling cap, rehashes on large Mathlib terms, and empty-slot
/// drop/memset scans (matching `expr_eq::PairCache`).
struct ReplaceCache {
    slots: Vec<ReplaceSlot>,
    /// `64 - log2(slots.len())`: the hash keeps its top bits.
    shift: u32,
    generation: u32,
    /// Dense table of live cached values for the current generation; cleared in O(len).
    vals: Vec<Expr>,
}

#[derive(Clone, Copy, Default)]
struct ReplaceSlot {
    addr: usize,
    offset: u32,
    generation: u32,
    val_idx: u32,
}

impl ReplaceCache {
    const MIN_SLOTS: usize = 64;

    fn new() -> Self {
        ReplaceCache {
            slots: vec![ReplaceSlot::default(); Self::MIN_SLOTS],
            shift: 64 - Self::MIN_SLOTS.trailing_zeros(),
            generation: 1,
            vals: Vec::with_capacity(32),
        }
    }

    #[inline]
    fn index(&self, addr: usize, offset: u32) -> usize {
        let h = ((addr as u64) >> 3) ^ (u64::from(offset).wrapping_mul(0x517c_c1b7_2722_0a95));
        (h.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.shift) as usize
    }

    #[inline]
    fn get(&self, addr: usize, offset: u32) -> Option<&Expr> {
        let mask = self.slots.len() - 1;
        let live = self.generation;
        let mut i = self.index(addr, offset);
        loop {
            let s = &self.slots[i];
            if s.generation != live {
                return None;
            }
            if s.addr == addr && s.offset == offset {
                return Some(&self.vals[s.val_idx as usize]);
            }
            i = (i + 1) & mask;
        }
    }

    /// Inserts `(addr, offset) -> val` only if absent (C++ `unordered_map::insert` keeps an
    /// existing entry).
    #[inline]
    fn insert_if_absent(&mut self, addr: usize, offset: u32, val: &Expr) {
        if 4 * (self.vals.len() + 1) > 3 * self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let live = self.generation;
        let mut i = self.index(addr, offset);
        loop {
            let s = &mut self.slots[i];
            if s.generation != live {
                let val_idx = self.vals.len() as u32;
                with_room(&mut self.vals).push(val.clone());
                *s = ReplaceSlot {
                    addr,
                    offset,
                    generation: live,
                    val_idx,
                };
                return;
            }
            if s.addr == addr && s.offset == offset {
                return;
            }
            i = (i + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let n = self.slots.len() * 2;
        let new = for_the_process(|| vec![ReplaceSlot::default(); n]);
        let old = std::mem::replace(&mut self.slots, new);
        let live = self.generation;
        self.shift = 64 - n.trailing_zeros();
        self.generation = 1;
        let mask = n - 1;
        for s in old {
            if s.generation == live {
                let mut i = self.index(s.addr, s.offset);
                while self.slots[i].generation == 1 {
                    i = (i + 1) & mask;
                }
                self.slots[i] = ReplaceSlot {
                    addr: s.addr,
                    offset: s.offset,
                    generation: 1,
                    val_idx: s.val_idx,
                };
            }
        }
    }

    /// Empties the table in O(`vals.len()`), keeping its allocated capacity.
    #[inline]
    fn clear(&mut self) {
        if !self.vals.is_empty() {
            self.vals.clear();
        }
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill(ReplaceSlot::default());
            self.generation = 1;
        }
    }
}

thread_local! {
    /// The emptied caches of finished [`ReplaceRec`] / [`ReplaceLean`] calls, reused by the next
    /// ones (a stack: callbacks may nest replaces).
    static REPLACE_CACHES: RefCell<Vec<ReplaceCache>> = const { RefCell::new(Vec::new()) };
}

/// A cache above this many slots (24 bytes each = 1.5 MiB) is freed instead of pooled.
const POOLED_CACHE_SLOTS: usize = 1 << 16;

#[cold]
#[inline(never)]
fn take_cache() -> ReplaceCache {
    REPLACE_CACHES
        .try_with(|p| p.borrow_mut().pop())
        .ok()
        .flatten()
        .unwrap_or_else(|| for_the_process(ReplaceCache::new))
}

#[cold]
#[inline(never)]
fn return_cache(mut cache: ReplaceCache) {
    if cache.slots.len() <= POOLED_CACHE_SLOTS {
        cache.clear();
        // During thread teardown the pool may be gone: the cache is then just freed.
        let _ = REPLACE_CACHES.try_with(|p| with_room(&mut *p.borrow_mut()).push(cache));
    }
}

/// C++ `replace_rec_fn`: `f(e, offset)` returns the replacement of `e` under `offset` binders,
/// or `None` to visit its children. Results for subterms that are not likely unshared are
/// cached by `(pointer, offset)`.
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
    cache: Option<ReplaceCache>,
    f: F,
    keep: K,
    use_cache: bool,
}

impl<F: FnMut(&Expr, u32) -> Option<Expr>, K: Fn(&Expr, u32) -> bool> Drop for ReplaceRec<F, K> {
    #[inline]
    fn drop(&mut self) {
        if let Some(cache) = self.cache.take() {
            return_cache(cache);
        }
    }
}

impl<F: FnMut(&Expr, u32) -> Option<Expr>> ReplaceRec<F> {
    pub fn new(f: F, use_cache: bool) -> Self {
        ReplaceRec::new_keeping(f, |_, _| false, use_cache)
    }
}

impl<F: FnMut(&Expr, u32) -> Option<Expr>, K: Fn(&Expr, u32) -> bool> ReplaceRec<F, K> {
    #[inline]
    pub fn new_keeping(f: F, keep: K, use_cache: bool) -> Self {
        ReplaceRec {
            cache: None,
            f,
            keep,
            use_cache,
        }
    }

    #[inline]
    fn save_result(&mut self, addr: usize, offset: u32, r: Expr, shared: bool) -> Expr {
        if shared {
            let cache = self.cache.get_or_insert_with(take_cache);
            cache.insert_if_absent(addr, offset, &r);
        }
        r
    }

    pub fn apply(&mut self, e: &Expr, offset: u32) -> Expr {
        if (self.keep)(e, offset) {
            return e.clone();
        }
        let mut shared = false;
        let addr = e.obj().addr();
        if self.use_cache && !e.is_likely_unshared() {
            if let Some(cache) = self.cache.as_ref()
                && let Some(r) = cache.get(addr, offset)
            {
                return r.clone();
            }
            shared = true;
        }
        if let Some(r) = (self.f)(e, offset) {
            return self.save_result(addr, offset, r, shared);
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
                let child = n.expr(1);
                let new_e = self.apply(child, offset);
                if !child.ptr_eq(&new_e) {
                    mk_mdata_owned(&n.fields[0], new_e)
                } else {
                    e.clone()
                }
            }
            ExprKind::Proj => {
                let child = n.expr(2);
                let new_e = self.apply(child, offset);
                if !child.ptr_eq(&new_e) {
                    mk_proj_owned(&n.fields[0], &n.fields[1], new_e)
                } else {
                    e.clone()
                }
            }
            ExprKind::App => {
                let f = n.expr(0);
                let a = n.expr(1);
                let new_f = self.apply(f, offset);
                let new_a = self.apply(a, offset);
                if !f.ptr_eq(&new_f) || !a.ptr_eq(&new_a) {
                    mk_app_owned(new_f, new_a)
                } else {
                    e.clone()
                }
            }
            ExprKind::Pi | ExprKind::Lambda => {
                let d = n.expr(1);
                let b = n.expr(2);
                let new_d = self.apply(d, offset);
                let new_b = self.apply(b, offset + 1);
                if !d.ptr_eq(&new_d) || !b.ptr_eq(&new_b) {
                    mk_binding_owned(n.kind, &n.fields[0], new_d, new_b, e.binding_info())
                } else {
                    e.clone()
                }
            }
            ExprKind::Let => {
                let t = n.expr(1);
                let v = n.expr(2);
                let b = n.expr(3);
                let new_t = self.apply(t, offset);
                let new_v = self.apply(v, offset);
                let new_b = self.apply(b, offset + 1);
                if !t.ptr_eq(&new_t) || !v.ptr_eq(&new_v) || !b.ptr_eq(&new_b) {
                    mk_let_owned(&n.fields[0], new_t, new_v, new_b, e.let_nondep())
                } else {
                    e.clone()
                }
            }
        };
        self.save_result(addr, offset, r, shared)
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
    cache: Option<ReplaceCache>,
    f: &'f Closure,
}

impl Drop for ReplaceLean<'_> {
    #[inline]
    fn drop(&mut self) {
        if let Some(cache) = self.cache.take() {
            return_cache(cache);
        }
    }
}

impl ReplaceLean<'_> {
    #[inline]
    fn save_result(&mut self, addr: usize, r: Expr, shared: bool) -> Expr {
        if shared {
            let cache = self.cache.get_or_insert_with(take_cache);
            cache.insert_if_absent(addr, 0, &r);
        }
        r
    }

    fn apply(&mut self, e: &Expr) -> Expr {
        let mut shared = false;
        let addr = e.obj().addr();
        if e.is_shared() {
            if let Some(cache) = self.cache.as_ref()
                && let Some(r) = cache.get(addr, 0)
            {
                return r.clone();
            }
            shared = true;
        }
        let r = self.f.apply1(e.clone().into_obj());
        if !r.is_scalar() {
            // `some e_new`: take a reference to the field, release the option.
            let e_new = Expr::cast_ref(r.field(0)).clone();
            drop(r);
            return self.save_result(addr, e_new, shared);
        }
        let n = ExprNode::of(e);
        let r = match n.kind {
            ExprKind::Const
            | ExprKind::Sort
            | ExprKind::BVar
            | ExprKind::Lit
            | ExprKind::MVar
            | ExprKind::FVar => return self.save_result(addr, e.clone(), shared),
            ExprKind::MData => {
                let child = n.expr(1);
                let new_e = self.apply(child);
                if !child.ptr_eq(&new_e) {
                    mk_mdata_owned(&n.fields[0], new_e)
                } else {
                    e.clone()
                }
            }
            ExprKind::Proj => {
                let child = n.expr(2);
                let new_e = self.apply(child);
                if !child.ptr_eq(&new_e) {
                    mk_proj_owned(&n.fields[0], &n.fields[1], new_e)
                } else {
                    e.clone()
                }
            }
            ExprKind::App => {
                let f = n.expr(0);
                let a = n.expr(1);
                let new_f = self.apply(f);
                let new_a = self.apply(a);
                if !f.ptr_eq(&new_f) || !a.ptr_eq(&new_a) {
                    mk_app_owned(new_f, new_a)
                } else {
                    e.clone()
                }
            }
            ExprKind::Pi | ExprKind::Lambda => {
                let d = n.expr(1);
                let b = n.expr(2);
                let new_d = self.apply(d);
                let new_b = self.apply(b);
                if !d.ptr_eq(&new_d) || !b.ptr_eq(&new_b) {
                    mk_binding_owned(n.kind, &n.fields[0], new_d, new_b, e.binding_info())
                } else {
                    e.clone()
                }
            }
            ExprKind::Let => {
                let t = n.expr(1);
                let v = n.expr(2);
                let b = n.expr(3);
                let new_t = self.apply(t);
                let new_v = self.apply(v);
                let new_b = self.apply(b);
                if !t.ptr_eq(&new_t) || !v.ptr_eq(&new_v) || !b.ptr_eq(&new_b) {
                    mk_let_owned(&n.fields[0], new_t, new_v, new_b, e.let_nondep())
                } else {
                    e.clone()
                }
            }
        };
        self.save_result(addr, r, shared)
    }
}

/// C++ `replace_fn` with a Lean closure (`Expr.replaceImpl`).
pub fn replace_lean(f: &Closure, e: &Expr) -> Expr {
    ReplaceLean { cache: None, f }.apply(e)
}

// The C entries' functions (slean-frontend's `native fn` lines name them, and Rust callers call
// them directly).

/// `Expr.replaceImpl f e`.
pub fn replace_expr(f: &Closure, e: &Expr) -> Expr {
    crate::replace::replace_lean(f, e)
}

#[cfg(test)]
mod replace_cache_tests {
    use super::ReplaceCache;
    use crate::obj::Expr;
    use lean_obj::{Obj, Value};
    use std::collections::HashMap;

    fn dummy_expr(tag: usize) -> Expr {
        Expr::from_obj(Obj::boxed(tag))
    }

    #[test]
    fn replace_cache_answers_as_keeps_first_map_across_growth_and_clears() {
        let mut cache = ReplaceCache::new();
        for round in 0..4usize {
            let mut model: HashMap<(usize, u32), usize> = HashMap::new();
            let count: usize = if round == 2 { 1200 } else { 80 };
            for i in 0..count {
                let addr = (i.wrapping_mul(37) % (count / 2 + 1)) * 8 + 0x1000;
                let offset = (i % 5) as u32;
                let val = round * 100_000 + i;
                let e = dummy_expr(val);
                let got_before = cache.get(addr, offset).and_then(|x| x.as_obj().unbox());
                assert_eq!(got_before, model.get(&(addr, offset)).copied());
                cache.insert_if_absent(addr, offset, &e);
                model.entry((addr, offset)).or_insert(val);
                let got_after = cache.get(addr, offset).and_then(|x| x.as_obj().unbox());
                assert_eq!(got_after, model.get(&(addr, offset)).copied());
            }
            cache.clear();
            // After clear, every old entry is absent while capacity stays warm.
            for ((addr, offset), _) in &model {
                assert!(cache.get(*addr, *offset).is_none());
            }
            assert!(cache.vals.is_empty());
        }
        // Generation wrap-around clears cleanly.
        cache.generation = u32::MAX;
        let e = dummy_expr(42);
        cache.insert_if_absent(0x2000, 1, &e);
        assert_eq!(
            cache.get(0x2000, 1).and_then(|x| x.as_obj().unbox()),
            Some(42)
        );
        cache.clear();
        assert_eq!(cache.generation, 1);
        assert!(cache.get(0x2000, 1).is_none());
    }
}
