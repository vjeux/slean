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
use lean_obj::external::{ManagedClass, ManagedValue};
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
use slean_base::sync::OnceLock;
use slean_rt::containers::HashMapExt as _;
use smallvec::SmallVec;
use std::hash::{Hash, Hasher};

/// Field index of `infer_type` in `SymState` (`ports/lean-types/src/lean/meta/sym/sym_m.rs`;
/// slot 3 on Lean v4.35.0, which has no `proof_inst_info_f_var` field).
pub(crate) const SYM_STATE_INFER_TYPE_FIELD: usize = 3;

// -----------------------------------------------------------------------------
// AlphaShareCommon flat-arena store (ManagedClass, zero TLS pools: spec 003 FR22)
// -----------------------------------------------------------------------------

fn alpha_class() -> ManagedClass<AlphaShareSlot> {
    static CLASS: OnceLock<ManagedClass<AlphaShareSlot>> = OnceLock::new();
    *CLASS.get_or_init(ManagedClass::<AlphaShareSlot>::of)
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

impl ManagedValue for AlphaShareSlot {
    fn visit_objs(&self, f: &mut dyn FnMut(&Obj)) {
        for bucket in self.buckets.values() {
            for e in bucket {
                f(e.as_obj());
            }
        }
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

fn sym_cache_class() -> ManagedClass<SymCacheSlot> {
    static CLASS: OnceLock<ManagedClass<SymCacheSlot>> = OnceLock::new();
    *CLASS.get_or_init(ManagedClass::<SymCacheSlot>::of)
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

impl ManagedValue for SymCacheSlot {
    fn visit_objs(&self, f: &mut dyn FnMut(&Obj)) {
        for v in self.infer_type.values() {
            f(v.as_obj());
        }
        for v in self.get_level.values() {
            f(v.as_obj());
        }
        for v in self.canon_addr.values() {
            f(v.as_obj());
        }
        for (k, v) in &self.canon {
            f(k.expr.as_obj());
            f(v.as_obj());
        }
        for v in self.canon_in_type_addr.values() {
            f(v.as_obj());
        }
        for (k, v) in &self.canon_in_type {
            f(k.expr.as_obj());
            f(v.as_obj());
        }
        for o in &self.kept_keys {
            f(o);
        }
    }
}

/// Test probe verifying `AlphaShareSlot` and `SymCacheSlot` owned directly by `ManagedClass` mark
/// every held `Obj` multi-threaded through `m_foreach`, survive `run_idle_hooks`, COW-clone cleanly
/// across threads without mutating originals, and drop safely on another thread (`spec 003 FR22`,
/// `spec 027 FR26`, `spec 044 FR3`).
#[doc(hidden)]
pub fn assert_managed_sym_stores_mark_mt_and_cow_across_threads() {
    use lean_types::lean::expr::LiteralApi as _;
    let mut a = new_alpha_share_token();
    let mut c = new_sym_cache_token();
    let e1 = Expr::lit(lean_types::lean::expr::Literal::str_val(
        lean_obj::LString::new("sym-alpha-1"),
    ));
    let ty1 = Expr::lit(lean_types::lean::expr::Literal::str_val(
        lean_obj::LString::new("sym-ty-1"),
    ));
    let k1 = lean_obj::LString::new("sym-kept-1").into_obj();
    assert!(e1.as_obj().rc() > 0 && ty1.as_obj().rc() > 0 && k1.rc() > 0);
    let _ = alpha_save_inc_obj(&mut a, e1.clone());
    {
        let slot = sym_cache_class().make_mut(&mut c).expect("SymCacheSlot");
        slot.infer_type.insert(e1.as_obj().addr(), ty1.clone());
        slot.kept_keys.push(k1.clone());
    }
    slean_rt::task::run_idle_hooks();
    assert!(alpha_find_obj(&a, &e1).is_some());
    assert!(
        sym_cache_class()
            .get(&c)
            .unwrap()
            .infer_type
            .contains_key(&e1.as_obj().addr())
    );
    let sa = lean_obj::Shared::new(a);
    let sc = lean_obj::Shared::new(c);
    assert!(sa.get().rc() < 0 && sc.get().rc() < 0);
    assert!(e1.as_obj().rc() < 0, "AlphaShareSlot Expr marked MT");
    assert!(
        ty1.as_obj().rc() < 0,
        "SymCacheSlot infer_type Expr marked MT"
    );
    assert!(k1.rc() < 0, "SymCacheSlot kept_keys Obj marked MT");
    let (ra, rc) = (sa.clone(), sc.clone());
    std::thread::spawn(move || {
        let mut la = ra.into_inner();
        let mut lc = rc.into_inner();
        let oa = la.addr();
        let oc = lc.addr();
        let e2 = Expr::lit(lean_types::lean::expr::Literal::str_val(
            lean_obj::LString::new("sym-alpha-2"),
        ));
        let _ = alpha_save_inc_obj(&mut la, e2.clone());
        sym_cache_class()
            .make_mut(&mut lc)
            .unwrap()
            .kept_keys
            .push(e2.into_obj());
        assert_ne!(la.addr(), oa, "MT AlphaShareSlot COW-clones on make_mut");
        assert_ne!(lc.addr(), oc, "MT SymCacheSlot COW-clones on make_mut");
        assert_eq!(sym_cache_class().get(&lc).unwrap().kept_keys.len(), 2);
        drop(la);
        drop(lc);
    })
    .join()
    .unwrap();
    assert_eq!(sym_cache_class().get(sc.get()).unwrap().kept_keys.len(), 1);
    drop(sa);
    drop(sc);
}

// -----------------------------------------------------------------------------
// AlphaShareCommon public API
// -----------------------------------------------------------------------------

/// Allocates a fresh empty flat-arena `AlphaShareSlot` external object.
pub(crate) fn new_alpha_share_token() -> Obj {
    alpha_class().wrap(AlphaShareSlot::default())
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
    alpha_class().get(set_obj)?.find(e)
}

/// Checks whether `e` is its own canonical representative in `set_obj`.
#[inline]
pub(crate) fn alpha_contains_exact_obj(set_obj: &Obj, e: &Expr) -> bool {
    alpha_class()
        .get(set_obj)
        .is_some_and(|s| s.contains_exact(e))
}

/// Mutates an `AlphaShareSlot` managed external in place when ST-exclusive, COW-clones it when
/// shared or MT, or lazily installs a fresh empty `AlphaShareSlot` when `*set_obj` came from a
/// default empty state.
fn with_alpha_obj_mut<R>(set_obj: &mut Obj, f: impl FnOnce(&mut AlphaShareSlot) -> R) -> R {
    if alpha_class().get(set_obj).is_none() {
        let old = std::mem::replace(set_obj, new_alpha_share_token());
        drop(old);
    }
    let s = alpha_class().make_mut(set_obj).expect("installed above");
    f(s)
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

/// Allocates a fresh empty `SymCacheSlot` external object to store in `SymState.infer_type`
/// (field 4).
pub(crate) fn new_sym_cache_token() -> Obj {
    sym_cache_class().wrap(SymCacheSlot::default())
}

#[inline]
fn with_sym_cache_ref<R>(s: &mut SymM<'_>, f: impl FnOnce(&SymCacheSlot) -> R) -> Option<R> {
    s.with_state(|st| sym_cache_class().get(st.infer_type()).map(f))
}

fn with_sym_cache_mut<R>(s: &mut SymM<'_>, f: impl FnOnce(&mut SymCacheSlot) -> R) -> R {
    let mut dropped_old: Option<Obj> = None;
    let mut out: Option<R> = None;
    s.state().update(|st| {
        crate::core::rt::fields::modify_field(
            st,
            SYM_STATE_INFER_TYPE_FIELD,
            <SymState as SymStateApi>::infer_type,
            |mut v| {
                if sym_cache_class().get(&v).is_none() {
                    dropped_old = Some(std::mem::replace(&mut v, new_sym_cache_token()));
                }
                let c = sym_cache_class().make_mut(&mut v).expect("installed above");
                out = Some(f(c));
                v
            },
        )
    });
    drop(dropped_old);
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
