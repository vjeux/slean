//! `SymM`'s hash-consed terms (`AlphaShareCommon.State.set`) and the caches of `Sym.State`
//! (`inferType`, `getLevel`, `defEqI`, `canon`), in the maps Lean has for them, which any code can read
//! and make (spec 003 FR27).

use crate::core::rt::fields::modify_field;
use crate::sym::alpha_share_common_safe::{alpha_eq, alpha_hash, is_reducible_ref};
use crate::sym::expr_ptr::is_same_expr;
use lean_obj::{Obj, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::alpha_share_common::{
    AlphaKey, AlphaShareCommonState, AlphaShareCommonStateApi as _, Context as ShareCtx,
    ContextApi as _,
};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi as _};
use lean_types::lean::meta::sym::sym_m::{CanonState, SymState, SymStateApi as _};
use lean_types::lean_std::data::hash_map::basic::HashMap as LeanHashMap;
use lean_types::monad::SymM;
<<<<<<< branch
use rustc_hash::{FxHashMap, FxHashSet};
use slean_rt::containers::HashMapExt as _;
use smallvec::SmallVec;
use std::hash::{Hash, Hasher};
use std::sync::OnceLock;

/// Field index of `infer_type` in `SymState` (`ports/lean-types/src/lean/meta/sym/sym_m.rs`;
/// slot 5 on Lean v4.37.0, after `proof_inst_info_f_var` and `let_value`).
pub(crate) const SYM_STATE_INFER_TYPE_FIELD: usize = 5;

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
||||||| base
use rustc_hash::{FxHashMap, FxHashSet};
use slean_rt::containers::HashMapExt as _;
use smallvec::SmallVec;
use std::hash::{Hash, Hasher};
use std::sync::OnceLock;

/// Field index of `infer_type` in `SymState` (`ports/lean-types/src/lean/meta/sym/sym_m.rs`).
pub(crate) const SYM_STATE_INFER_TYPE_FIELD: usize = 4;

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
=======
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use rustc_hash::FxHashMap;
use slean_rt::containers::key::KeyOps;
use slean_rt::containers::phash_map::raw;
use slean_rt::containers::{HashMapExt as _, PersistentHashMapExt as _, PersistentHashSetExt as _};
>>>>>>> main

/// The fields of `Sym.State` this module changes in place.
mod field {
    pub const INFER_TYPE: usize = 4;
    pub const GET_LEVEL: usize = 5;
    pub const DEF_EQ_I: usize = 7;
    pub const CANON: usize = 10;
}

// ----- The hash-consed terms: a `PHashSet AlphaKey`, whose keys are their terms -----

/// `AlphaKey`'s `Hashable` and `BEq`.
struct AlphaOps;

impl KeyOps for AlphaOps {
    fn hash(&self, k: &Obj) -> u64 {
        alpha_hash(Expr::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        alpha_eq(Expr::cast_ref(a), Expr::cast_ref(b))
    }
}

/// An empty `AlphaShareCommon.State`.
pub(crate) fn new_alpha_share_state() -> AlphaShareCommonState {
    AlphaShareCommonState::mk(PersistentHashSet::<AlphaKey>::empty().into_obj())
}

/// What stands for the state's terms while they are taken out of it.
#[inline(always)]
pub(crate) fn dummy_share_state() -> AlphaShareCommonState {
    AlphaShareCommonState::mk(Obj::boxed(0))
}

/// The term of `set` that is `e` up to the names of its bound variables.
pub(crate) fn alpha_find_obj(set: &Obj, e: &Expr) -> Option<Expr> {
    find(set, alpha_hash(e), e)
}

fn find(set: &Obj, hash: u64, e: &Expr) -> Option<Expr> {
    let (k, _) = raw::find_entry_aux(&AlphaOps, set, hash, e.as_obj())?;
    Some(Expr::cast_ref(k).clone())
}

/// Whether `e` itself is in `set`.
pub(crate) fn alpha_contains_exact_obj(set: &Obj, e: &Expr) -> bool {
    alpha_find_obj(set, e).is_some_and(|prev| is_same_expr(&prev, e))
}

/// The term of `set` that is `e`, `e` itself put there if there is none; and whether it was.
fn save(set: &mut Obj, e: Expr) -> (Expr, bool) {
    let hash = alpha_hash(&e);
    if let Some(prev) = find(set, hash, &e) {
        return (prev, false);
    }
    let s = std::mem::replace(set, Obj::boxed(0));
    *set = raw::insert_aux(&AlphaOps, s, hash, 1, e.clone().into_obj(), Obj::boxed(0));
    (e, true)
}

/// `saveInc e`.
pub(crate) fn alpha_save_inc_obj(set: &mut Obj, e: Expr) -> Expr {
    save(set, e).0
}

/// `save e r`: `r`'s representative, noted for `e` in `cache`, and for itself where it's new.
pub(crate) fn alpha_save_st_obj(
    set: &mut Obj,
    mut cache: LeanHashMap<ExprPtr, Expr>,
    e: &Expr,
    r: Expr,
) -> (Expr, LeanHashMap<ExprPtr, Expr>) {
    let (r, new) = save(set, r);
    cache = cache.insert(ExprPtr::mk(e.clone()), r.clone());
    if new {
        cache = cache.insert(ExprPtr::mk(r.clone()), r.clone());
    }
    (r, cache)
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

/// What `shareCommonAlpha` noted of the terms it went through, by address and in order.
#[derive(Default)]
struct Seen {
    by_addr: FxHashMap<usize, Expr>,
    /// The pairs that Lean's code puts in its map, which hold the terms the addresses are of.
    noted: Vec<(Expr, Expr)>,
}

impl Seen {
    fn note(&mut self, e: Expr, r: &Expr) {
        self.by_addr.insert(e.as_obj().addr(), r.clone());
        self.noted.push((e, r.clone()));
    }

    /// `cache` with what was noted.
    fn into_cache(self, cache: LeanHashMap<ExprPtr, Expr>) -> LeanHashMap<ExprPtr, Expr> {
        let noted = self.noted.into_iter();
        noted.fold(cache, |c, (e, r)| c.insert(ExprPtr::mk(e), r))
    }
}

/// Hash-consing one term: `shareCommonAlpha.go` and `shareCommonAlphaInc.go`, which goes without the
/// map of the terms seen.
struct Sharing<'a> {
    ctx: &'a ShareCtx,
    set: &'a mut Obj,
    seen: Option<(Seen, &'a LeanHashMap<ExprPtr, Expr>)>,
}

impl Sharing<'_> {
    /// `e` maximally shared; `None` where a check fails.
    fn go(&mut self, e: &Expr) -> Option<Expr> {
        let atom = matches!(
            e.view(),
            ExprView::Bvar { .. }
                | ExprView::Mvar { .. }
                | ExprView::Fvar { .. }
                | ExprView::Sort { .. }
                | ExprView::Lit { .. }
        );
        if atom {
            return Some(alpha_save_inc_obj(self.set, e.clone()));
        }
        if let ExprView::Const { decl_name, .. } = e.view() {
            if let Some(prev) = alpha_find_obj(self.set, e) {
                return Some(prev);
            }
            if is_reducible_ref(self.ctx, decl_name) {
                return None;
            }
            return Some(alpha_save_inc_obj(self.set, e.clone()));
        }
        if let Some((seen, given)) = &self.seen {
            if let Some(r) = seen.by_addr.get(&e.as_obj().addr()) {
                return Some(r.clone());
            }
            if !given.is_empty()
                && let Some(r) = given.get(ExprPtr::cast_ref(e.as_obj()))
            {
                return Some(r.clone());
            }
        }
        if let Some(prev) = alpha_find_obj(self.set, e) {
            return Some(prev);
        }
        let shared = match e.view() {
            ExprView::App { r#fn, arg } => {
                let f = self.go(r#fn)?;
                update_app(e, f, self.go(arg)?)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let (t, v) = (self.go(r#type)?, self.go(value)?);
                update_let(e, t, v, self.go(body)?)
            }
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.go(binder_type)?;
                update_binder(e, d, self.go(body)?)
            }
            ExprView::Mdata { expr, .. } => update_mdata(e, self.go(expr)?),
            ExprView::Proj { r#struct, .. } => {
                if self.ctx.check_proj() {
                    return None;
                }
                update_proj(e, self.go(r#struct)?)
            }
            _ => unreachable!("an atom"),
        };
        let (r, new) = save(self.set, shared);
        if let Some((seen, _)) = &mut self.seen {
            seen.note(e.clone(), &r);
            if new {
                seen.note(r.clone(), &r);
            }
        }
        Some(r)
    }
}

/// `shareCommonAlphaInc e`; `None` where a check fails.
pub(crate) fn alpha_share_inc_obj(set: &mut Obj, ctx: &ShareCtx, e: &Expr) -> Option<Expr> {
    let seen = None;
    Sharing { ctx, set, seen }.go(e)
}

/// `shareCommonAlpha e cache`; where a check fails, `cache` with what was noted until there.
pub(crate) fn alpha_share_full_obj(
    set: &mut Obj,
    ctx: &ShareCtx,
    cache: LeanHashMap<ExprPtr, Expr>,
    e: &Expr,
) -> Result<Expr, LeanHashMap<ExprPtr, Expr>> {
    if let Some(prev) = alpha_find_obj(set, e) {
        return Ok(prev);
    }
    let (r, seen) = share(set, ctx, &cache, e);
    r.ok_or_else(|| seen.into_cache(cache))
}

/// `shareCommonAlpha.go e`, with `cache` and what was noted.
pub(crate) fn alpha_share_go_obj(
    set: &mut Obj,
    ctx: &ShareCtx,
    cache: LeanHashMap<ExprPtr, Expr>,
    e: &Expr,
) -> (Option<Expr>, LeanHashMap<ExprPtr, Expr>) {
    let (r, seen) = share(set, ctx, &cache, e);
    (r, seen.into_cache(cache))
}

fn share(
    set: &mut Obj,
    ctx: &ShareCtx,
    cache: &LeanHashMap<ExprPtr, Expr>,
    e: &Expr,
) -> (Option<Expr>, Seen) {
    let seen = Some((Seen::default(), cache));
    let mut s = Sharing { ctx, set, seen };
    let r = s.go(e);
    let (seen, _) = s.seen.expect("set above");
    (r, seen)
}

// ----- The caches of `Sym.State` -----

type TypeCache = PersistentHashMap<ExprPtr, Expr>;
type LevelCache = PersistentHashMap<ExprPtr, Level>;
type DefEqKey = Prod<ExprPtr, ExprPtr>;
type DefEqCache = PersistentHashMap<DefEqKey, Boxed<bool>>;

/// `f` on the map in the field `i` of the state, taken out of it.
fn modify_cache<M: Value>(
    s: &mut SymM<'_>,
    i: usize,
    get: fn(&SymState) -> &Obj,
    f: impl FnOnce(M) -> M,
) {
    s.state()
        .update(|st| modify_field(st, i, get, |m| f(M::from_obj(m)).into_obj()));
}

/// `s.inferType.find? { expr := e }`.
pub(crate) fn infer_type_get(s: &mut SymM<'_>, e: &Expr) -> Option<Expr> {
    let key = ExprPtr::mk(e.clone());
    s.with_state(|st| TypeCache::cast_ref(st.infer_type()).find(&key).cloned())
}

/// `s.inferType.insert { expr := e } ty`.
pub(crate) fn infer_type_insert(s: &mut SymM<'_>, e: Expr, ty: Expr) {
    let insert = |c: TypeCache| c.insert(ExprPtr::mk(e), ty);
    modify_cache(s, field::INFER_TYPE, SymState::infer_type, insert);
}

/// `s.getLevel.find? { expr := ty }`.
pub(crate) fn get_level_get(s: &mut SymM<'_>, ty: &Expr) -> Option<Level> {
    let key = ExprPtr::mk(ty.clone());
    s.with_state(|st| LevelCache::cast_ref(st.get_level()).find(&key).cloned())
}

/// `s.getLevel.insert { expr := ty } u`.
pub(crate) fn get_level_insert(s: &mut SymM<'_>, ty: Expr, u: Level) {
    let insert = |c: LevelCache| c.insert(ExprPtr::mk(ty), u);
    modify_cache(s, field::GET_LEVEL, SymState::get_level, insert);
}

fn def_eq_key(a: &Expr, b: &Expr) -> DefEqKey {
    DefEqKey::new(ExprPtr::mk(a.clone()), ExprPtr::mk(b.clone()))
}

/// `s.defEqI.find? ({ expr := a }, { expr := b })`.
pub(crate) fn def_eq_i_get(s: &mut SymM<'_>, a: &Expr, b: &Expr) -> Option<bool> {
    let key = def_eq_key(a, b);
    s.with_state(|st| {
        let r = DefEqCache::cast_ref(st.def_eq_i()).find(&key);
        r.map(|r| r.get())
    })
}

/// `s.defEqI.insert ({ expr := a }, { expr := b }) r`.
pub(crate) fn def_eq_i_insert(s: &mut SymM<'_>, a: Expr, b: Expr, r: bool) {
    let insert = |c: DefEqCache| c.insert(def_eq_key(&a, &b), Boxed::new(r));
    modify_cache(s, field::DEF_EQ_I, SymState::def_eq_i, insert);
}

/// `s.canon.cache.get? e`, or `cacheInType`'s.
pub(crate) fn canon_get(s: &mut SymM<'_>, inside_type: bool, e: &Expr) -> Option<Expr> {
    s.with_state(|st| canon_cache(st.canon(), inside_type).get(e).cloned())
}

fn canon_cache(c: &CanonState, inside_type: bool) -> &LeanHashMap<Expr, Expr> {
    if inside_type {
        c.cache_in_type()
    } else {
        c.cache()
    }
}

/// `s.canon.cache.insert e r`, or `cacheInType`'s.
pub(crate) fn canon_insert(s: &mut SymM<'_>, inside_type: bool, e: Expr, r: Expr) {
    let insert = |m: Obj| {
        let m = LeanHashMap::<Expr, Expr>::from_obj(m);
        m.insert(e, r).into_obj()
    };
    s.state().update(|st| {
        modify_field(
            st,
            field::CANON,
            |st| st.canon().as_obj(),
            |c| {
                let c = CanonState::from_obj(c);
                let c = if inside_type {
                    modify_field(c, 1, |c| c.cache_in_type().as_obj(), insert)
                } else {
                    modify_field(c, 0, |c| c.cache().as_obj(), insert)
                };
                c.into_obj()
            },
        )
    });
}
