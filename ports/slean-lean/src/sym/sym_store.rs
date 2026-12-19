//! Flat-arena thread-local stores for `SymM`'s `AlphaShareCommonState` and `Sym.State` caches
//! (`inferType`, `getLevel`, `isDefEqI`, `Canon.State`) (spec 027 FR26).
//!
//! Follows the exact `ExternalValue` + `Kept<Pool>` pattern of `grind::egraph_store`:
//! - Tokens (`AlphaShareToken`, `SymCacheToken`) are 16-byte `Send + Sync + 'static` structs with
//!   zero `Obj` fields, stored in `AlphaShareCommonState.set` and `SymState.infer_type` (field 4).
//! - Exclusive updates (`token.is_exclusive()`) mutate flat Rust `FxHashMap`/`FxHashSet` slots in
//!   place with zero `PersistentHashSet`/`PersistentHashMap`/`ExprPtr`/`AlphaKey` allocations.
//! - Shared states (`!token.is_exclusive()`, e.g. after `saveState`) clone the flat slot on first
//!   mutation, preserving exact persistent semantics.
//! - `Drop` queues slot ids for deferred recycling without touching Lean RCs or panicking inside
//!   the finalizer; `release()` frees all pools on worker idle / thread exit (spec 003 FR17,
//!   spec 010 FR24).

use crate::sym::alpha_share_common_safe::{alpha_eq, alpha_hash, is_reducible_ref};
use crate::sym::expr_ptr::is_same_expr;
use lean_obj::external::{ExternalClass, ExternalValue};
use lean_obj::{Obj, Value};
use lean_types::lean::expr::{Expr, ExprApi as _, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::alpha_share_common::{
    AlphaShareCommonState, AlphaShareCommonStateApi as _, Context as ShareCtx,
    ContextApi as ShareCtxApi,
};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi as _};
use lean_types::lean::meta::sym::sym_m::{SymState, SymStateApi};
use lean_types::lean_std::data::hash_map::basic::HashMap as LeanHashMap;
use lean_types::monad::SymM;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_rt::containers::HashMapExt as _;
use slean_rt::containers::regions::Kept;
use smallvec::SmallVec;
use std::cell::{Cell, RefCell};
use std::hash::{Hash, Hasher};
use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

/// Field index of `infer_type` in `SymState` (`ports/lean-types/src/lean/meta/sym/sym_m.rs`).
pub(crate) const SYM_STATE_INFER_TYPE_FIELD: usize = 4;

static NEXT_POOL_ID: AtomicU64 = AtomicU64::new(1);

// -----------------------------------------------------------------------------
// AlphaShareCommon flat-arena store
// -----------------------------------------------------------------------------

struct AlphaShareToken {
    slot: u32,
    pool_id: u64,
    pending_frees: Arc<Mutex<Vec<u32>>>,
}

impl ExternalValue for AlphaShareToken {}

impl Drop for AlphaShareToken {
    fn drop(&mut self) {
        // Safe on ANY thread: queues `self.slot` back to the owning pool without touching `Obj`s.
        if let Ok(mut q) = self.pending_frees.lock() {
            q.push(self.slot);
        }
    }
}

fn alpha_token_class() -> ExternalClass<AlphaShareToken> {
    static CLASS: OnceLock<ExternalClass<AlphaShareToken>> = OnceLock::new();
    *CLASS.get_or_init(ExternalClass::<AlphaShareToken>::of)
}

#[derive(Clone, Default)]
struct AlphaShareSlot {
    /// Addresses of every expression currently stored as a canonical representative in `buckets`.
    /// Every address is kept alive by the `Expr` owned inside `buckets`.
    by_addr: FxHashSet<usize>,
    /// `alpha_hash(e)` -> canonical representatives with that hash.
    buckets: FxHashMap<u64, SmallVec<[Expr; 2]>>,
}

impl AlphaShareSlot {
    #[inline]
    fn find(&self, e: &Expr) -> Option<Expr> {
        let addr = e.as_obj().addr();
        if self.by_addr.contains(&addr) {
            return Some(e.clone());
        }
        let h = alpha_hash(e);
        let bucket = self.buckets.get(&h)?;
        for prev in bucket {
            if alpha_eq(e, prev) {
                return Some(prev.clone());
            }
        }
        None
    }

    #[inline]
    fn contains_exact(&self, e: &Expr) -> bool {
        if self.by_addr.contains(&e.as_obj().addr()) {
            return true;
        }
        self.find(e).is_some_and(|prev| is_same_expr(&prev, e))
    }

    #[inline]
    fn save_inc(&mut self, e: Expr) -> Expr {
        let addr = e.as_obj().addr();
        if self.by_addr.contains(&addr) {
            return e;
        }
        let h = alpha_hash(&e);
        if let Some(bucket) = self.buckets.get(&h) {
            for prev in bucket {
                if alpha_eq(&e, prev) {
                    return prev.clone();
                }
            }
        }
        self.by_addr.insert(addr);
        self.buckets.entry(h).or_default().push(e.clone());
        e
    }
}

struct AlphaSharePool {
    pool_id: u64,
    slots: Vec<Option<AlphaShareSlot>>,
    free_slots: Vec<u32>,
    live_count: usize,
    pending_frees: Arc<Mutex<Vec<u32>>>,
}

impl AlphaSharePool {
    fn new() -> Self {
        Self {
            pool_id: NEXT_POOL_ID.fetch_add(1, Ordering::Relaxed),
            slots: Vec::new(),
            free_slots: Vec::new(),
            live_count: 0,
            pending_frees: Arc::new(Mutex::new(Vec::new())),
        }
    }

    fn alloc(&mut self, s: AlphaShareSlot) -> (u32, u64, Arc<Mutex<Vec<u32>>>) {
        let idx = if let Some(free) = self.free_slots.pop() {
            self.slots[free as usize] = Some(s);
            free
        } else {
            let idx = self.slots.len() as u32;
            self.slots.push(Some(s));
            idx
        };
        self.live_count += 1;
        (idx, self.pool_id, Arc::clone(&self.pending_frees))
    }
}

// -----------------------------------------------------------------------------
// Sym.State cache flat-arena store (`inferType`, `getLevel`, `isDefEqI`, `Canon.State`)
// -----------------------------------------------------------------------------

#[derive(Clone)]
pub(crate) struct EqvExprKey {
    expr: Expr,
    hash: u32,
}

impl EqvExprKey {
    #[inline(always)]
    fn new(expr: Expr) -> Self {
        let hash = expr.data() as u32;
        Self { expr, hash }
    }
}

impl PartialEq for EqvExprKey {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.expr.as_obj().addr() == other.expr.as_obj().addr()
            || (self.hash == other.hash
                && slean_leanobj::expr_eq::expr_eqv(&self.expr, &other.expr))
    }
}

impl Eq for EqvExprKey {}

impl Hash for EqvExprKey {
    #[inline(always)]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.hash.hash(state);
    }
}

struct SymCacheToken {
    slot: u32,
    pool_id: u64,
    pending_frees: Arc<Mutex<Vec<u32>>>,
}

impl ExternalValue for SymCacheToken {}

impl Drop for SymCacheToken {
    fn drop(&mut self) {
        if let Ok(mut q) = self.pending_frees.lock() {
            q.push(self.slot);
        }
    }
}

fn sym_cache_token_class() -> ExternalClass<SymCacheToken> {
    static CLASS: OnceLock<ExternalClass<SymCacheToken>> = OnceLock::new();
    *CLASS.get_or_init(ExternalClass::<SymCacheToken>::of)
}

#[derive(Clone, Default)]
pub(crate) struct SymCacheSlot {
    pub(crate) infer_type: FxHashMap<usize, Expr>,
    pub(crate) get_level: FxHashMap<usize, Level>,
    pub(crate) def_eq_i: FxHashMap<(usize, usize), bool>,
    pub(crate) canon_addr: FxHashMap<usize, Expr>,
    pub(crate) canon: FxHashMap<EqvExprKey, Expr>,
    pub(crate) canon_in_type_addr: FxHashMap<usize, Expr>,
    pub(crate) canon_in_type: FxHashMap<EqvExprKey, Expr>,
    /// Objects kept alive so address keys in `infer_type`/`get_level`/`def_eq_i`/`canon*_addr`
    /// can never be freed and reused while the `SymState` lives.
    pub(crate) kept_keys: Vec<Obj>,
}

struct SymCachePool {
    pool_id: u64,
    slots: Vec<Option<SymCacheSlot>>,
    free_slots: Vec<u32>,
    live_count: usize,
    pending_frees: Arc<Mutex<Vec<u32>>>,
}

impl SymCachePool {
    fn new() -> Self {
        Self {
            pool_id: NEXT_POOL_ID.fetch_add(1, Ordering::Relaxed),
            slots: Vec::new(),
            free_slots: Vec::new(),
            live_count: 0,
            pending_frees: Arc::new(Mutex::new(Vec::new())),
        }
    }

    fn alloc(&mut self, s: SymCacheSlot) -> (u32, u64, Arc<Mutex<Vec<u32>>>) {
        let idx = if let Some(free) = self.free_slots.pop() {
            self.slots[free as usize] = Some(s);
            free
        } else {
            let idx = self.slots.len() as u32;
            self.slots.push(Some(s));
            idx
        };
        self.live_count += 1;
        (idx, self.pool_id, Arc::clone(&self.pending_frees))
    }
}

thread_local! {
    static ALPHA_POOL: ManuallyDrop<RefCell<Kept<AlphaSharePool>>> =
        const { ManuallyDrop::new(RefCell::new(Kept::empty())) };
    static SYM_CACHE_POOL: ManuallyDrop<RefCell<Kept<SymCachePool>>> =
        const { ManuallyDrop::new(RefCell::new(Kept::empty())) };
    static AT_THREAD_END: Cell<bool> = const { Cell::new(false) };
}

/// spec 010 FR24, spec 044 FR3: drains dropped `Sym` slots on worker idle / session switch, and
/// releases each pool only when zero live tokens remain (`live_count == 0`). Never drops live
/// slots while an outer `SymM` call on this thread is suspended across a stolen task.
pub fn release() {
    drain_alpha_frees();
    drain_sym_cache_frees();
    let t1 = ALPHA_POOL
        .try_with(|cell| {
            let Ok(mut k) = cell.try_borrow_mut() else {
                return Kept::empty();
            };
            if k.get_mut().is_none_or(|p| p.live_count == 0) {
                std::mem::take(&mut *k)
            } else {
                Kept::empty()
            }
        })
        .unwrap_or_default();
    let t2 = SYM_CACHE_POOL
        .try_with(|cell| {
            let Ok(mut k) = cell.try_borrow_mut() else {
                return Kept::empty();
            };
            if k.get_mut().is_none_or(|p| p.live_count == 0) {
                std::mem::take(&mut *k)
            } else {
                Kept::empty()
            }
        })
        .unwrap_or_default();
    drop(t1);
    drop(t2);
}

extern "C" fn release_at_thread_end(_: *mut core::ffi::c_void) {
    drain_alpha_frees();
    drain_sym_cache_frees();
    let t1 = ALPHA_POOL
        .try_with(|cell| {
            cell.try_borrow_mut()
                .map(|mut k| std::mem::take(&mut *k))
                .unwrap_or_default()
        })
        .unwrap_or_default();
    let t2 = SYM_CACHE_POOL
        .try_with(|cell| {
            cell.try_borrow_mut()
                .map(|mut k| std::mem::take(&mut *k))
                .unwrap_or_default()
        })
        .unwrap_or_default();
    drop(t1);
    drop(t2);
}

fn ensure_cleanup_registered() {
    static IDLE: std::sync::Once = std::sync::Once::new();
    IDLE.call_once(|| slean_rt::task::on_worker_idle(release));
    if let Ok(false) = AT_THREAD_END.try_with(|c| c.replace(true)) {
        slean_rt::init::register_thread_finalizer(release_at_thread_end, std::ptr::null_mut());
    }
}

fn drain_alpha_frees() {
    let freed: Vec<AlphaShareSlot> = ALPHA_POOL
        .try_with(|cell| {
            let Ok(mut k) = cell.try_borrow_mut() else {
                return Vec::new();
            };
            let Some(pool) = k.get_mut() else {
                return Vec::new();
            };
            let pending = {
                let Ok(mut q) = pool.pending_frees.lock() else {
                    return Vec::new();
                };
                if q.is_empty() {
                    return Vec::new();
                }
                std::mem::take(&mut *q)
            };
            let mut out = Vec::with_capacity(pending.len());
            for idx in pending {
                if let Some(slot_opt) = pool.slots.get_mut(idx as usize)
                    && let Some(s) = slot_opt.take()
                {
                    pool.live_count -= 1;
                    pool.free_slots.push(idx);
                    out.push(s);
                }
            }
            out
        })
        .unwrap_or_default();
    drop(freed);
}

fn drain_sym_cache_frees() {
    let freed: Vec<SymCacheSlot> = SYM_CACHE_POOL
        .try_with(|cell| {
            let Ok(mut k) = cell.try_borrow_mut() else {
                return Vec::new();
            };
            let Some(pool) = k.get_mut() else {
                return Vec::new();
            };
            let pending = {
                let Ok(mut q) = pool.pending_frees.lock() else {
                    return Vec::new();
                };
                if q.is_empty() {
                    return Vec::new();
                }
                std::mem::take(&mut *q)
            };
            let mut out = Vec::with_capacity(pending.len());
            for idx in pending {
                if let Some(slot_opt) = pool.slots.get_mut(idx as usize)
                    && let Some(s) = slot_opt.take()
                {
                    pool.live_count -= 1;
                    pool.free_slots.push(idx);
                    out.push(s);
                }
            }
            out
        })
        .unwrap_or_default();
    drop(freed);
}

/// Test probe verifying `release()` never wipes live `AlphaSharePool`/`SymCachePool` slots across
/// `on_session_switch` and that cross-thread drops reclaim slots cleanly (`spec 027 FR26`,
/// `spec 044 FR3`).
#[doc(hidden)]
pub fn assert_pools_survive_idle_and_cross_thread_drop() {
    release();
    let a1 = new_alpha_share_token();
    let c1 = new_sym_cache_token();
    let (as1, ap1) = {
        let t = alpha_token_class().get(&a1).expect("AlphaShareToken 1");
        (t.slot, t.pool_id)
    };
    let (cs1, cp1) = {
        let t = sym_cache_token_class().get(&c1).expect("SymCacheToken 1");
        (t.slot, t.pool_id)
    };
    release();
    ALPHA_POOL.with(|cell| {
        let mut k = cell.borrow_mut();
        let p = k
            .get_mut()
            .expect("ALPHA_POOL must survive release while live");
        assert_eq!(p.pool_id, ap1);
        assert_eq!(p.live_count, 1);
        assert!(p.slots[as1 as usize].is_some());
    });
    SYM_CACHE_POOL.with(|cell| {
        let mut k = cell.borrow_mut();
        let p = k
            .get_mut()
            .expect("SYM_CACHE_POOL must survive release while live");
        assert_eq!(p.pool_id, cp1);
        assert_eq!(p.live_count, 1);
        assert!(p.slots[cs1 as usize].is_some());
    });
    let a2 = new_alpha_share_token();
    let c2 = new_sym_cache_token();
    assert_ne!(alpha_token_class().get(&a2).unwrap().slot, as1);
    assert_ne!(sym_cache_token_class().get(&c2).unwrap().slot, cs1);
    drop(a2);
    drop(c2);
    release();
    let sa1 = lean_obj::Shared::new(a1);
    let sc1 = lean_obj::Shared::new(c1);
    std::thread::spawn(move || {
        drop(sa1);
        drop(sc1);
    })
    .join()
    .unwrap();
    release();
    ALPHA_POOL.with(|cell| assert!(cell.borrow().current().is_none()));
    SYM_CACHE_POOL.with(|cell| assert!(cell.borrow().current().is_none()));
}

// -----------------------------------------------------------------------------
// AlphaShareCommon public API
// -----------------------------------------------------------------------------

/// Allocates a fresh empty flat-arena `AlphaShareToken` object.
pub(crate) fn new_alpha_share_token() -> Obj {
    ensure_cleanup_registered();
    drain_alpha_frees();
    let (slot, pool_id, pending_frees, stale) = ALPHA_POOL.with(|cell| {
        let mut k = cell.borrow_mut();
        let stale = k
            .get_mut()
            .is_none()
            .then(|| k.replace(AlphaSharePool::new()));
        let pool = k.get_mut().expect("just initialized");
        let (slot, pid, pf) = pool.alloc(AlphaShareSlot::default());
        (slot, pid, pf, stale)
    });
    drop(stale);
    alpha_token_class().wrap(AlphaShareToken {
        slot,
        pool_id,
        pending_frees,
    })
}

/// Allocates a fresh empty flat-arena `AlphaShareCommonState`.
pub(crate) fn new_alpha_share_state() -> AlphaShareCommonState {
    AlphaShareCommonState::mk(new_alpha_share_token())
}

/// Zero-allocation placeholder `AlphaShareCommonState` used only while swapping `share` out of
/// `SymState` for an exclusive update.
#[inline(always)]
pub(crate) fn dummy_share_state() -> AlphaShareCommonState {
    AlphaShareCommonState::mk(Obj::boxed(0))
}

/// Looks up `e` in `set_obj` (returns `None` when not found or when `set_obj` is an empty
/// uninitialized state).
#[inline]
pub(crate) fn alpha_find_obj(set_obj: &Obj, e: &Expr) -> Option<Expr> {
    let tok = alpha_token_class().get(set_obj)?;
    let (slot, pid) = (tok.slot as usize, tok.pool_id);
    ALPHA_POOL.with(|cell| {
        let mut k = cell.borrow_mut();
        let pool = k.get_mut()?;
        if pool.pool_id != pid {
            return None;
        }
        let s = pool.slots.get(slot)?.as_ref()?;
        s.find(e)
    })
}

/// Checks whether `e` is its own canonical representative in `set_obj`.
#[inline]
pub(crate) fn alpha_contains_exact_obj(set_obj: &Obj, e: &Expr) -> bool {
    let Some(tok) = alpha_token_class().get(set_obj) else {
        return false;
    };
    let (slot, pid) = (tok.slot as usize, tok.pool_id);
    ALPHA_POOL.with(|cell| {
        let mut k = cell.borrow_mut();
        let Some(pool) = k.get_mut() else {
            return false;
        };
        if pool.pool_id != pid {
            return false;
        }
        pool.slots
            .get(slot)
            .and_then(|s| s.as_ref())
            .is_some_and(|s| s.contains_exact(e))
    })
}

/// Mutates an `AlphaShareToken` object (`*set_obj`) in place when exclusive, COW-clones it when
/// shared, or lazily installs a fresh empty `AlphaShareToken` when `*set_obj` came from a default
/// empty state.
fn with_alpha_obj_mut<R>(set_obj: &mut Obj, f: impl FnOnce(&mut AlphaShareSlot) -> R) -> R {
    if alpha_token_class().get(set_obj).is_none() {
        let old = std::mem::replace(set_obj, new_alpha_share_token());
        drop(old);
    }
    let (slot, pid) = {
        let tok = alpha_token_class().get(set_obj).expect("installed above");
        (tok.slot as usize, tok.pool_id)
    };
    if set_obj.is_exclusive() {
        ALPHA_POOL.with(|cell| {
            let mut k = cell.borrow_mut();
            let pool = k.get_mut().expect("live AlphaShareToken pool");
            assert_eq!(
                pool.pool_id, pid,
                "AlphaShareToken used on wrong thread or after pool reset"
            );
            let s = pool.slots[slot].as_mut().expect("live AlphaShareSlot");
            f(s)
        })
    } else {
        drain_alpha_frees();
        let mut out = None;
        let (new_slot, new_pid, pf) = ALPHA_POOL.with(|cell| {
            let mut k = cell.borrow_mut();
            let pool = k.get_mut().expect("live AlphaShareToken pool");
            assert_eq!(
                pool.pool_id, pid,
                "AlphaShareToken used on wrong thread or after pool reset"
            );
            let mut cloned = pool.slots[slot]
                .as_ref()
                .expect("live AlphaShareSlot")
                .clone();
            out = Some(f(&mut cloned));
            pool.alloc(cloned)
        });
        let old = std::mem::replace(
            set_obj,
            alpha_token_class().wrap(AlphaShareToken {
                slot: new_slot,
                pool_id: new_pid,
                pending_frees: pf,
            }),
        );
        drop(old);
        out.expect("populated")
    }
}

/// Inserts `e` into `set_obj`, returning its canonical representative.
#[inline]
pub(crate) fn alpha_save_inc_obj(set_obj: &mut Obj, e: Expr) -> Expr {
    with_alpha_obj_mut(set_obj, |s| s.save_inc(e))
}

/// Inserts `(e, r)` into `set_obj` and records `e -> canon` (plus `canon -> canon` when newly
/// inserted) in `cache` (for `Lean.Meta.Sym.save`).
pub(crate) fn alpha_save_st_obj(
    set_obj: &mut Obj,
    mut cache: LeanHashMap<ExprPtr, Expr>,
    e: &Expr,
    r: Expr,
) -> (Expr, LeanHashMap<ExprPtr, Expr>) {
    let (canon, was_new) = with_alpha_obj_mut(set_obj, |slot| {
        if let Some(prev) = slot.find(&r) {
            (prev, false)
        } else {
            let c = slot.save_inc(r);
            (c, true)
        }
    });
    cache = cache.insert(ExprPtr::mk(e.clone()), canon.clone());
    if was_new {
        cache = cache.insert(ExprPtr::mk(canon.clone()), canon.clone());
    }
    (canon, cache)
}

fn update_app(e: &Expr, f: Expr, a: Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, arg } if is_same_expr(r#fn, &f) && is_same_expr(arg, &a) => e.clone(),
        _ => Expr::app(f, a),
    }
}

fn update_let(e: &Expr, t: Expr, v: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            if is_same_expr(r#type, &t) && is_same_expr(value, &v) && is_same_expr(body, &b) {
                e.clone()
            } else {
                Expr::let_e(decl_name.clone(), t, v, b, nondep)
            }
        }
        _ => unreachable!("updateLetE!"),
    }
}

fn update_binder(e: &Expr, d: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if is_same_expr(binder_type, &d) && is_same_expr(body, &b) {
                e.clone()
            } else {
                Expr::forall_e(binder_name.clone(), d, b, binder_info)
            }
        }
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if is_same_expr(binder_type, &d) && is_same_expr(body, &b) {
                e.clone()
            } else {
                Expr::lam(binder_name.clone(), d, b, binder_info)
            }
        }
        _ => unreachable!("updateForallE!/updateLambdaE!"),
    }
}

fn update_mdata(e: &Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::Mdata { data_0, expr } => {
            if is_same_expr(expr, &b) {
                e.clone()
            } else {
                Expr::mdata(data_0.clone(), b)
            }
        }
        _ => unreachable!("updateMData!"),
    }
}

fn update_proj(e: &Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            if is_same_expr(r#struct, &b) {
                e.clone()
            } else {
                Expr::proj(type_name.clone(), idx.clone(), b)
            }
        }
        _ => unreachable!("updateProj!"),
    }
}

/// Fast flat-arena `shareCommonAlphaInc.go`: zero `PersistentHashSet` / `AlphaKey` allocations.
fn go_inc_slot(ctx: &ShareCtx, slot: &mut AlphaShareSlot, e: &Expr) -> Option<Expr> {
    if let Some(prev) = slot.find(e) {
        return Some(prev);
    }
    match e.view() {
        ExprView::Bvar { .. }
        | ExprView::Mvar { .. }
        | ExprView::Fvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Lit { .. } => Some(slot.save_inc(e.clone())),
        ExprView::Const { decl_name, .. } => {
            if is_reducible_ref(ctx, decl_name) {
                return None;
            }
            Some(slot.save_inc(e.clone()))
        }
        ExprView::App { r#fn, arg } => {
            let f = go_inc_slot(ctx, slot, r#fn)?;
            let a = go_inc_slot(ctx, slot, arg)?;
            Some(slot.save_inc(update_app(e, f, a)))
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            let t = go_inc_slot(ctx, slot, r#type)?;
            let v = go_inc_slot(ctx, slot, value)?;
            let b = go_inc_slot(ctx, slot, body)?;
            Some(slot.save_inc(update_let(e, t, v, b)))
        }
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => {
            let d = go_inc_slot(ctx, slot, binder_type)?;
            let b = go_inc_slot(ctx, slot, body)?;
            Some(slot.save_inc(update_binder(e, d, b)))
        }
        ExprView::Mdata { expr, .. } => {
            let b = go_inc_slot(ctx, slot, expr)?;
            Some(slot.save_inc(update_mdata(e, b)))
        }
        ExprView::Proj { r#struct, .. } => {
            if ctx.check_proj() {
                return None;
            }
            let b = go_inc_slot(ctx, slot, r#struct)?;
            Some(slot.save_inc(update_proj(e, b)))
        }
    }
}

/// Runs `shareCommonAlphaInc` on `set_obj`.
pub(crate) fn alpha_share_inc_obj(set_obj: &mut Obj, ctx: &ShareCtx, e: &Expr) -> Option<Expr> {
    if let Some(prev) = alpha_find_obj(set_obj, e) {
        return Some(prev);
    }
    with_alpha_obj_mut(set_obj, |slot| go_inc_slot(ctx, slot, e))
}

/// Fast flat-arena `shareCommonAlpha.go` using a stack-local Rust `FxHashMap<usize, (Expr, Expr)>`
/// memo instead of allocating a Lean `HashMap<ExprPtr, Expr>` + `ExprPtr::mk` on every node.
fn go_full_slot(
    ctx: &ShareCtx,
    slot: &mut AlphaShareSlot,
    memo: &mut FxHashMap<usize, (Expr, Expr)>,
    ext_cache: &LeanHashMap<ExprPtr, Expr>,
    e: &Expr,
) -> Option<Expr> {
    let addr = e.as_obj().addr();
    if let Some((_, r)) = memo.get(&addr) {
        return Some(r.clone());
    }
    if !ext_cache.is_empty()
        && let Some(r) = ext_cache.get(ExprPtr::cast_ref(e.as_obj()))
    {
        return Some(r.clone());
    }
    if let Some(prev) = slot.find(e) {
        return Some(prev);
    }
    match e.view() {
        ExprView::Bvar { .. }
        | ExprView::Mvar { .. }
        | ExprView::Fvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Lit { .. } => Some(slot.save_inc(e.clone())),
        ExprView::Const { decl_name, .. } => {
            if is_reducible_ref(ctx, decl_name) {
                return None;
            }
            Some(slot.save_inc(e.clone()))
        }
        ExprView::App { r#fn, arg } => {
            let f = go_full_slot(ctx, slot, memo, ext_cache, r#fn)?;
            let a = go_full_slot(ctx, slot, memo, ext_cache, arg)?;
            let r = slot.save_inc(update_app(e, f, a));
            memo.insert(addr, (e.clone(), r.clone()));
            Some(r)
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            let t = go_full_slot(ctx, slot, memo, ext_cache, r#type)?;
            let v = go_full_slot(ctx, slot, memo, ext_cache, value)?;
            let b = go_full_slot(ctx, slot, memo, ext_cache, body)?;
            let r = slot.save_inc(update_let(e, t, v, b));
            memo.insert(addr, (e.clone(), r.clone()));
            Some(r)
        }
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => {
            let d = go_full_slot(ctx, slot, memo, ext_cache, binder_type)?;
            let b = go_full_slot(ctx, slot, memo, ext_cache, body)?;
            let r = slot.save_inc(update_binder(e, d, b));
            memo.insert(addr, (e.clone(), r.clone()));
            Some(r)
        }
        ExprView::Mdata { expr, .. } => {
            let b = go_full_slot(ctx, slot, memo, ext_cache, expr)?;
            let r = slot.save_inc(update_mdata(e, b));
            memo.insert(addr, (e.clone(), r.clone()));
            Some(r)
        }
        ExprView::Proj { r#struct, .. } => {
            if ctx.check_proj() {
                return None;
            }
            let b = go_full_slot(ctx, slot, memo, ext_cache, r#struct)?;
            let r = slot.save_inc(update_proj(e, b));
            memo.insert(addr, (e.clone(), r.clone()));
            Some(r)
        }
    }
}

/// Runs `shareCommonAlpha` on `set_obj` (`Ok(expr)` on success, `Err(updated_cache)` on check failure).
pub(crate) fn alpha_share_full_obj(
    set_obj: &mut Obj,
    ctx: &ShareCtx,
    mut cache: LeanHashMap<ExprPtr, Expr>,
    e: &Expr,
) -> Result<Expr, LeanHashMap<ExprPtr, Expr>> {
    if let Some(prev) = alpha_find_obj(set_obj, e) {
        return Ok(prev);
    }
    let mut memo: FxHashMap<usize, (Expr, Expr)> = FxHashMap::default();
    let res = with_alpha_obj_mut(set_obj, |slot| {
        go_full_slot(ctx, slot, &mut memo, &cache, e)
    });
    match res {
        Some(r) => Ok(r),
        None => {
            for (_, (k, v)) in memo {
                cache = cache.insert(ExprPtr::mk(k), v);
            }
            Err(cache)
        }
    }
}

/// Runs `shareCommonAlpha.go` returning both the updated `cache` and the result (for `Lean.Meta.Sym.go`).
pub(crate) fn alpha_share_go_obj(
    set_obj: &mut Obj,
    ctx: &ShareCtx,
    mut cache: LeanHashMap<ExprPtr, Expr>,
    e: &Expr,
) -> (Option<Expr>, LeanHashMap<ExprPtr, Expr>) {
    let mut memo: FxHashMap<usize, (Expr, Expr)> = FxHashMap::default();
    let res = with_alpha_obj_mut(set_obj, |slot| {
        go_full_slot(ctx, slot, &mut memo, &cache, e)
    });
    for (_, (k, v)) in memo {
        cache = cache.insert(ExprPtr::mk(k), v);
    }
    (res, cache)
}

// -----------------------------------------------------------------------------
// Sym.State flat-arena cache API (`inferType`, `getLevel`, `isDefEqI`, `Canon.State`)
// -----------------------------------------------------------------------------

/// Allocates a fresh empty `SymCacheToken` to store in `SymState.infer_type` (field 4).
pub(crate) fn new_sym_cache_token() -> Obj {
    ensure_cleanup_registered();
    drain_sym_cache_frees();
    let (slot, pool_id, pending_frees, stale) = SYM_CACHE_POOL.with(|cell| {
        let mut k = cell.borrow_mut();
        let stale = k
            .get_mut()
            .is_none()
            .then(|| k.replace(SymCachePool::new()));
        let pool = k.get_mut().expect("just initialized");
        let (slot, pid, pf) = pool.alloc(SymCacheSlot::default());
        (slot, pid, pf, stale)
    });
    drop(stale);
    sym_cache_token_class().wrap(SymCacheToken {
        slot,
        pool_id,
        pending_frees,
    })
}

#[inline]
fn with_sym_cache_ref<R>(s: &mut SymM<'_>, f: impl FnOnce(&SymCacheSlot) -> R) -> Option<R> {
    s.with_state(|st| {
        let tok = sym_cache_token_class().get(st.infer_type())?;
        let (slot, pid) = (tok.slot as usize, tok.pool_id);
        SYM_CACHE_POOL.with(|cell| {
            let mut k = cell.borrow_mut();
            let pool = k.get_mut()?;
            if pool.pool_id != pid {
                return None;
            }
            let c = pool.slots.get(slot)?.as_ref()?;
            Some(f(c))
        })
    })
}

fn with_sym_cache_mut<R>(s: &mut SymM<'_>, f: impl FnOnce(&mut SymCacheSlot) -> R) -> R {
    let mut dropped_old_tok: Option<Obj> = None;
    let mut out: Option<R> = None;
    s.state().update(|st| {
        crate::core::rt::fields::modify_field(
            st,
            SYM_STATE_INFER_TYPE_FIELD,
            <SymState as SymStateApi>::infer_type,
            |mut v| {
                if sym_cache_token_class().get(&v).is_none() {
                    let old = std::mem::replace(&mut v, new_sym_cache_token());
                    dropped_old_tok = Some(old);
                }
                let (slot, pid) = {
                    let tok = sym_cache_token_class().get(&v).expect("installed above");
                    (tok.slot as usize, tok.pool_id)
                };
                if v.is_exclusive() {
                    SYM_CACHE_POOL.with(|cell| {
                        let mut k = cell.borrow_mut();
                        let pool = k.get_mut().expect("live SymCacheToken pool");
                        assert_eq!(
                            pool.pool_id, pid,
                            "SymCacheToken used on wrong thread or after pool reset"
                        );
                        let c = pool.slots[slot].as_mut().expect("live SymCacheSlot");
                        out = Some(f(c));
                    });
                    v
                } else {
                    drain_sym_cache_frees();
                    let (new_slot, new_pid, pf) = SYM_CACHE_POOL.with(|cell| {
                        let mut k = cell.borrow_mut();
                        let pool = k.get_mut().expect("live SymCacheToken pool");
                        assert_eq!(
                            pool.pool_id, pid,
                            "SymCacheToken used on wrong thread or after pool reset"
                        );
                        let mut cloned = pool.slots[slot]
                            .as_ref()
                            .expect("live SymCacheSlot")
                            .clone();
                        out = Some(f(&mut cloned));
                        pool.alloc(cloned)
                    });
                    dropped_old_tok = Some(v);
                    sym_cache_token_class().wrap(SymCacheToken {
                        slot: new_slot,
                        pool_id: new_pid,
                        pending_frees: pf,
                    })
                }
            },
        )
    });
    drop(dropped_old_tok);
    out.expect("populated")
}

/// Fast flat-arena `Sym.inferType` cache lookup.
#[inline]
pub(crate) fn infer_type_get(s: &mut SymM<'_>, e: &Expr) -> Option<Expr> {
    let addr = e.as_obj().addr();
    with_sym_cache_ref(s, |c| c.infer_type.get(&addr).cloned()).flatten()
}

/// Fast flat-arena `Sym.inferType` cache insert.
#[inline]
pub(crate) fn infer_type_insert(s: &mut SymM<'_>, e: Expr, ty: Expr) {
    let addr = e.as_obj().addr();
    let mut old = None;
    with_sym_cache_mut(s, |c| {
        if let Some(prev) = c.infer_type.insert(addr, ty) {
            old = Some(prev);
        } else {
            c.kept_keys.push(e.into_obj());
        }
    });
    drop(old);
}

/// Fast flat-arena `Sym.getLevel` cache lookup.
#[inline]
pub(crate) fn get_level_get(s: &mut SymM<'_>, ty: &Expr) -> Option<Level> {
    let addr = ty.as_obj().addr();
    with_sym_cache_ref(s, |c| c.get_level.get(&addr).cloned()).flatten()
}

/// Fast flat-arena `Sym.getLevel` cache insert.
#[inline]
pub(crate) fn get_level_insert(s: &mut SymM<'_>, ty: Expr, u: Level) {
    let addr = ty.as_obj().addr();
    let mut old = None;
    with_sym_cache_mut(s, |c| {
        if let Some(prev) = c.get_level.insert(addr, u) {
            old = Some(prev);
        } else {
            c.kept_keys.push(ty.into_obj());
        }
    });
    drop(old);
}

/// Fast flat-arena `Sym.isDefEqI` cache lookup.
#[inline]
pub(crate) fn def_eq_i_get(s: &mut SymM<'_>, a: &Expr, b: &Expr) -> Option<bool> {
    let k = (a.as_obj().addr(), b.as_obj().addr());
    with_sym_cache_ref(s, |c| c.def_eq_i.get(&k).copied()).flatten()
}

/// Fast flat-arena `Sym.isDefEqI` cache insert.
#[inline]
pub(crate) fn def_eq_i_insert(s: &mut SymM<'_>, a: Expr, b: Expr, r: bool) {
    let k = (a.as_obj().addr(), b.as_obj().addr());
    with_sym_cache_mut(s, |c| {
        if c.def_eq_i.insert(k, r).is_none() {
            c.kept_keys.push(a.into_obj());
            c.kept_keys.push(b.into_obj());
        }
    });
}

/// Fast flat-arena `Sym.canon` L1 (address) + L2 (structural `Expr.eqv`) cache lookup.
#[inline]
pub(crate) fn canon_get(s: &mut SymM<'_>, inside_type: bool, e: &Expr) -> Option<Expr> {
    let addr = e.as_obj().addr();
    with_sym_cache_ref(s, |c| {
        if inside_type {
            if let Some(r) = c.canon_in_type_addr.get(&addr) {
                return Some(r.clone());
            }
            c.canon_in_type.get(&EqvExprKey::new(e.clone())).cloned()
        } else {
            if let Some(r) = c.canon_addr.get(&addr) {
                return Some(r.clone());
            }
            c.canon.get(&EqvExprKey::new(e.clone())).cloned()
        }
    })
    .flatten()
}

/// Fast flat-arena `Sym.canon` cache insert.
#[inline]
pub(crate) fn canon_insert(s: &mut SymM<'_>, inside_type: bool, e: Expr, r: Expr) {
    let addr = e.as_obj().addr();
    let mut old1 = None;
    let mut old2 = None;
    with_sym_cache_mut(s, |c| {
        let key = EqvExprKey::new(e.clone());
        if inside_type {
            if let Some(prev) = c.canon_in_type_addr.insert(addr, r.clone()) {
                old1 = Some(prev);
            } else {
                c.kept_keys.push(e.into_obj());
            }
            old2 = c.canon_in_type.insert(key, r);
        } else {
            if let Some(prev) = c.canon_addr.insert(addr, r.clone()) {
                old1 = Some(prev);
            } else {
                c.kept_keys.push(e.into_obj());
            }
            old2 = c.canon.insert(key, r);
        }
    });
    drop(old1);
    drop(old2);
}
