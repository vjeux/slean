//! Lean/MetavarContext.lean, `MkBinding` and `DependsOn`: abstracting free variables out of
//! expressions whose metavariables may depend on them (`elimMVarDeps`, `revert`, `mkBinding`
//! behind `mkLambdaFVars`/`mkForallFVars`), with the auxiliary metavariables and delayed
//! assignments that requires, and the dependency test `collectForwardDeps` runs. The
//! `ExprStructEq` cache of `MkBinding` lives in Rust for each `withFreshCache` scope (the state's
//! own cache is restored around every entry point, as Lean's `withFreshCache` does).

use super::expr::{get_app_args, get_app_fn, has_fvar, has_mvar, hash as expr_hash, mk_app_n};
use super::expr2::{beta_rev, head_beta};
use super::expr3::{update_forall_e_bang, update_lambda_e_bang, update_let_e_bang};
use super::local_context::{
    contains as lctx_contains, fvar_id as decl_fvar_id, index as decl_index, is_let as decl_is_let,
    user_name as decl_user_name,
};
use super::metavar_context::add_expr_mvar_decl;
use crate::data::data::persistent_array as pa;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi};
use lean_types::init::prelude::{Name, NameApi, NameView, Result as EResult, ResultApi};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalContext, LocalContextApi, LocalDecl, LocalDeclView};
use lean_types::lean::metavar_context::{
    DelayedMetavarAssignment, DelayedMetavarAssignmentApi, Exception, ExceptionApi,
    LocalInstanceApi, MetavarContext, MetavarContextApi, MetavarDecl, MetavarDeclApi, MetavarKind,
    MkBindingMContext, MkBindingMContextApi, MkBindingState, MkBindingStateApi,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_leanobj::fx::FxHashMap;
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{PersistentHashMapExt, TreeSetExt};

type LOption<T> = lean_types::Option<T>;
type Res<T> = EResult<Exception, MkBindingState, T>;
type R<T> = std::result::Result<T, Exception>;

/// The parts of `MkBinding.State` the algorithm threads (its cache stays where it is).
struct St {
    mctx: MetavarContext,
    next_macro_scope: Nat,
    ngen: NameGenerator,
}
/// `MkBinding.Context`.
struct Ctx<'a> {
    quot_context: &'a Name,
    preserve_order: bool,
    binder_info_for_mvars: BinderInfo,
    mvar_ids_to_abstract: Option<&'a TreeSet<MVarId>>,
}
/// An `ExprStructEq`-keyed map: `Expr.equal` on equal hashes. A hash's first entry is stored in
/// place (distinct expressions rarely share a 64-bit hash), so an insert allocates no list.
///
/// spec 001 FR5: Lean keeps this cache in a `Std.HashMap ExprStructEq Expr`, whose insert of a new
/// key allocates at least the bucket's `AssocList.cons`; this one allocates no Lean object, so each
/// new key charges 1 heartbeat when the cache is dropped.
#[derive(Default)]
pub(super) struct StructCache(FxHashMap<u64, Bucket>, usize);
impl Drop for StructCache {
    fn drop(&mut self) {
        slean_leanobj::abi::add_heartbeats(self.1 as u64);
    }
}
/// The entries of one hash: one, or (on a hash collision) several.
pub(super) enum Bucket {
    One(Expr, Expr),
    Many(Vec<(Expr, Expr)>),
}
impl StructCache {
    pub(super) fn find(&self, e: &Expr) -> Option<Expr> {
        match self.0.get(&expr_hash(e))? {
            Bucket::One(k, v) => slean_leanobj::expr_eq::expr_equal(k, e).then(|| v.clone()),
            Bucket::Many(b) => b
                .iter()
                .find(|(k, _)| slean_leanobj::expr_eq::expr_equal(k, e))
                .map(|(_, v)| v.clone()),
        }
    }
    pub(super) fn insert(&mut self, e: Expr, v: Expr) {
        use std::collections::hash_map::Entry;
        match self.0.entry(expr_hash(&e)) {
            Entry::Vacant(slot) => {
                slot.insert(Bucket::One(e, v));
                self.1 += 1;
            }
            Entry::Occupied(mut slot) => match slot.get_mut() {
                Bucket::One(k, val) if slean_leanobj::expr_eq::expr_equal(k, &e) => *val = v,
                Bucket::Many(b) => match b
                    .iter_mut()
                    .find(|(k, _)| slean_leanobj::expr_eq::expr_equal(k, &e))
                {
                    Some(entry) => entry.1 = v,
                    None => {
                        b.push((e, v));
                        self.1 += 1;
                    }
                },
                Bucket::One(..) => {
                    let Bucket::One(k, val) = slot.insert(Bucket::Many(Vec::new())) else {
                        unreachable!("matched One above")
                    };
                    *slot.get_mut() = Bucket::Many(vec![(k, val), (e, v)]);
                    self.1 += 1;
                }
            },
        }
    }
}
/// `ExprStructEq`'s `Hashable`/`BEq` over the expression it wraps (a trivial structure):
/// `Expr.hash`, and pointer equality or `Expr.equal`.
pub struct ExprStructEqOps;
impl slean_rt::containers::key::KeyOps for ExprStructEqOps {
    fn hash(&self, k: &Obj) -> u64 {
        expr_hash(Expr::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        a.addr() == b.addr()
            || slean_leanobj::expr_eq::expr_equal(Expr::cast_ref(a), Expr::cast_ref(b))
    }
}
/// The cache `visit` reads: Rust's inside a `withFreshCache` scope the machine opened, or the
/// state's own `Std.HashMap ExprStructEq Expr` for the entries Lean calls at its top scope
/// (`visit`, `elimApp`, `mkAuxMVarType`), whose cache Lean's `checkCache` reads and extends.
enum Cache {
    Rust(StructCache),
    Lean(Obj),
}
impl Default for Cache {
    fn default() -> Self {
        Cache::Rust(StructCache::default())
    }
}
impl Cache {
    fn find(&self, e: &Expr) -> Option<Expr> {
        match self {
            Cache::Rust(c) => c.find(e),
            Cache::Lean(m) => {
                slean_rt::containers::hash_map::raw::find_entry(&ExprStructEqOps, m, e.as_obj())
                    .map(|(_, v)| Expr::cast_ref(v).clone())
            }
        }
    }
    fn insert(&mut self, e: Expr, v: Expr) {
        match self {
            Cache::Rust(c) => c.insert(e, v),
            Cache::Lean(m) => {
                let map = std::mem::replace(m, Obj::boxed(0));
                *m = slean_rt::containers::hash_map::raw::insert(
                    &ExprStructEqOps,
                    map,
                    e.into_obj(),
                    v.into_obj(),
                    true,
                );
            }
        }
    }
    /// The empty cache a `withFreshCache` scope starts with, in the same representation.
    fn fresh(&self) -> Cache {
        match self {
            Cache::Rust(_) => Cache::Rust(StructCache::default()),
            Cache::Lean(_) => Cache::Lean(slean_rt::containers::hash_map::raw::empty(
                slean_rt::containers::hash_map::DEFAULT_CAPACITY,
            )),
        }
    }
}
/// Flat generation-stamped open-addressed `ExprSet` pooled per thread (matching `ReplaceCache`):
/// keeps exact `expr_eqv` distinct-node count for spec 001 FR5 heartbeats while eliminating
/// per-call `FxHashMap` allocations and `RawTable::drop` overhead.
struct ExprSetTable {
    slots: Vec<ExprSetSlot>,
    shift: u32,
    generation: u32,
    vals: Vec<(u64, Expr)>,
}

#[derive(Clone, Copy, Default)]
struct ExprSetSlot {
    hash: u64,
    generation: u32,
    val_idx: u32,
}

impl ExprSetTable {
    const MIN_SLOTS: usize = 64;

    fn new() -> Self {
        ExprSetTable {
            slots: vec![ExprSetSlot::default(); Self::MIN_SLOTS],
            shift: 64 - Self::MIN_SLOTS.trailing_zeros(),
            generation: 1,
            vals: Vec::with_capacity(32),
        }
    }

    #[inline]
    fn index(&self, h: u64) -> usize {
        (h.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.shift) as usize
    }

    #[inline]
    fn insert(&mut self, h: u64, e: &Expr) -> bool {
        if 4 * (self.vals.len() + 1) > 3 * self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let live = self.generation;
        let mut i = self.index(h);
        loop {
            let s = &mut self.slots[i];
            if s.generation != live {
                let val_idx = self.vals.len() as u32;
                self.vals.push((h, e.clone()));
                *s = ExprSetSlot {
                    hash: h,
                    generation: live,
                    val_idx,
                };
                return true;
            }
            if s.hash == h {
                let k = &self.vals[s.val_idx as usize].1;
                if k.ptr_eq(e) || slean_leanobj::expr_eq::expr_eqv(k, e) {
                    return false;
                }
            }
            i = (i + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let n = self.slots.len() * 2;
        self.slots = vec![ExprSetSlot::default(); n];
        self.shift = 64 - n.trailing_zeros();
        self.generation = 1;
        let mask = n - 1;
        for (idx, &(h, _)) in self.vals.iter().enumerate() {
            let mut i = self.index(h);
            while self.slots[i].generation == 1 {
                i = (i + 1) & mask;
            }
            self.slots[i] = ExprSetSlot {
                hash: h,
                generation: 1,
                val_idx: idx as u32,
            };
        }
    }

    #[inline]
    fn clear(&mut self) {
        if !self.vals.is_empty() {
            self.vals.clear();
        }
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill(ExprSetSlot::default());
            self.generation = 1;
        }
    }
}

std::thread_local! {
    static EXPR_SET_POOL: std::cell::RefCell<Vec<ExprSetTable>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

const POOLED_EXPR_SET_SLOTS: usize = 1 << 16;

#[cold]
#[inline(never)]
fn take_expr_set_table() -> ExprSetTable {
    EXPR_SET_POOL
        .try_with(|p| p.borrow_mut().pop())
        .ok()
        .flatten()
        .unwrap_or_else(ExprSetTable::new)
}

#[cold]
#[inline(never)]
fn return_expr_set_table(mut t: ExprSetTable) {
    if t.slots.len() <= POOLED_EXPR_SET_SLOTS {
        t.clear();
        let _ = EXPR_SET_POOL.try_with(|p| p.borrow_mut().push(t));
    }
}

/// An `ExprSet`: `Expr` equality (`eqv`) on equal hashes. Tiny visits (<= 4 nodes) stay on the
/// stack; larger visits spill into a pooled generation-stamped table.
///
/// spec 001 FR5: charges 2 heartbeats per distinct visited node on drop, matching Lean's `DependsOn`.
struct ExprSet {
    small_len: usize,
    small: [(u64, Option<Expr>); 4],
    table: Option<ExprSetTable>,
    count: usize,
}

impl Default for ExprSet {
    #[inline]
    fn default() -> Self {
        ExprSet {
            small_len: 0,
            small: [(0, None), (0, None), (0, None), (0, None)],
            table: None,
            count: 0,
        }
    }
}

impl Drop for ExprSet {
    #[inline]
    fn drop(&mut self) {
        if let Some(t) = self.table.take() {
            return_expr_set_table(t);
        }
        if self.count != 0 {
            slean_leanobj::abi::add_heartbeats(2 * self.count as u64);
        }
    }
}

impl ExprSet {
    /// Inserts `e`; `false` when it was already there.
    #[inline]
    fn insert(&mut self, e: &Expr) -> bool {
        let h = expr_hash(e);
        if let Some(table) = &mut self.table {
            let inserted = table.insert(h, e);
            if inserted {
                self.count += 1;
            }
            return inserted;
        }
        for i in 0..self.small_len {
            let (sh, ref se) = self.small[i];
            if sh == h {
                let k = se.as_ref().expect("populated small slot");
                if k.ptr_eq(e) || slean_leanobj::expr_eq::expr_eqv(k, e) {
                    return false;
                }
            }
        }
        if self.small_len < self.small.len() {
            self.small[self.small_len] = (h, Some(e.clone()));
            self.small_len += 1;
            self.count += 1;
            return true;
        }
        let mut table = take_expr_set_table();
        for i in 0..self.small_len {
            let (sh, se) = (self.small[i].0, self.small[i].1.take().expect("populated"));
            let _ = table.insert(sh, &se);
        }
        self.small_len = 0;
        let inserted = table.insert(h, e);
        if inserted {
            self.count += 1;
        }
        self.table = Some(table);
        inserted
    }
}

fn nat(n: usize) -> Nat {
    Nat::small(n)
}
fn is_fvar(e: &Expr) -> Option<&FVarId> {
    match e.view() {
        ExprView::Fvar { fvar_id } => Some(fvar_id),
        _ => None,
    }
}
fn is_mvar(e: &Expr) -> Option<&MVarId> {
    match e.view() {
        ExprView::Mvar { mvar_id } => Some(mvar_id),
        _ => None,
    }
}
fn get_decl(mctx: &MetavarContext, m: &MVarId) -> MetavarDecl {
    match mctx.decls().find(m) {
        Some(d) => d.clone(),
        // `getDecl`'s panic, with its message.
        None => crate::data::vocab::metavar_context::mctx_get_decl(mctx, m.clone()),
    }
}
fn get_fvar(lctx: &LocalContext, x: &Expr) -> LocalDecl {
    super::local_context::get_fvar_bang(lctx.clone(), x)
}
fn is_anonymous(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}

// ----- DependsOn -----

/// `DependsOn.main pf pm e` on a shared visited set; `instantiateMVars` updates `mctx`.
struct Dep<'a> {
    pf: &'a dyn Fn(&FVarId) -> bool,
    pm: &'a dyn Fn(&MVarId) -> bool,
    visited: ExprSet,
    mctx: MetavarContext,
}
impl Dep<'_> {
    fn should_visit(&mut self, e: &Expr) -> bool {
        if !has_mvar(e) && !has_fvar(e) {
            false
        } else {
            self.visited.insert(e)
        }
    }
    fn visit(&mut self, e: &Expr) -> bool {
        self.should_visit(e) && self.visit_main(e)
    }
    fn visit_app(&mut self, e: &Expr) -> bool {
        match e.view() {
            ExprView::App { r#fn, arg } => self.visit_app(r#fn) || self.visit(arg),
            _ => self.visit(e),
        }
    }
    fn visit_main(&mut self, e: &Expr) -> bool {
        match e.view() {
            ExprView::Proj { r#struct, .. } => self.visit(r#struct),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => self.visit(binder_type) || self.visit(body),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => self.visit(r#type) || self.visit(value) || self.visit(body),
            ExprView::Mdata { expr, .. } => self.visit(expr),
            ExprView::App { .. } => {
                if !has_mvar(e) {
                    return self.visit_app(e);
                }
                let f = get_app_fn(e);
                if let Some(fm) = is_mvar(&f) {
                    let e2 = self.instantiate(e);
                    if !slean_leanobj::expr_eq::expr_eqv(&get_app_fn(&e2), &f) {
                        self.visit_main(&e2)
                    } else if (self.pm)(fm) {
                        true
                    } else {
                        self.visit_app(e)
                    }
                } else {
                    self.visit_app(e)
                }
            }
            ExprView::Mvar { mvar_id } => match self.mctx.e_assignment().find(mvar_id).cloned() {
                Some(a) => self.visit(&a),
                None => {
                    if (self.pm)(mvar_id) {
                        true
                    } else {
                        let lctx = get_decl(&self.mctx, mvar_id).lctx().clone();
                        lctx_any(&lctx, |d| (self.pf)(&decl_fvar_id(d)))
                    }
                }
            },
            ExprView::Fvar { fvar_id } => (self.pf)(fvar_id),
            _ => false,
        }
    }
    /// `instantiateMVars e` in `DependsOn.M`.
    fn instantiate(&mut self, e: &Expr) -> Expr {
        if !has_mvar(e) {
            return e.clone();
        }
        let mctx = std::mem::replace(&mut self.mctx, MetavarContext::from_obj(Obj::boxed(0)));
        let r = lean_types::externs::lean::metavar_context::instantiate_expr_m_vars_imp(
            mctx,
            e.clone(),
        );
        self.mctx = r.fst().clone();
        r.snd().clone()
    }
    fn main(&mut self, e: &Expr) -> bool {
        (has_fvar(e) || has_mvar(e)) && self.visit(e)
    }
}
/// `LocalContext.any lctx p` over the declarations present.
fn lctx_any(lctx: &LocalContext, mut p: impl FnMut(&LocalDecl) -> bool) -> bool {
    let decls = pa::elems(&pa_of(lctx));
    decls
        .iter()
        .any(|d| match LOption::<LocalDecl>::cast_ref(d).get() {
            Some(d) => p(d),
            None => false,
        })
}
fn pa_of(lctx: &LocalContext) -> PersistentArrayObj {
    PersistentArrayObj::from_obj(lctx.decls().clone().into_obj())
}
type PersistentArrayObj = lean_types::lean::data::persistent_array::PersistentArray<Obj>;

/// `findLocalDeclDependsOn localDecl pf pm generalizeNondepLet` in a monad over `mctx`.
fn find_local_decl_depends_on(
    mctx: &mut MetavarContext,
    decl: &LocalDecl,
    pf: &dyn Fn(&FVarId) -> bool,
    generalize_nondep_let: bool,
) -> bool {
    let pm = |_: &MVarId| false;
    let mut dep = Dep {
        pf,
        pm: &pm,
        visited: ExprSet::default(),
        mctx: take_mctx(mctx),
    };
    let r = match decl.view() {
        LocalDeclView::Cdecl { r#type, .. } => dep.main(r#type),
        LocalDeclView::Ldecl {
            r#type,
            value,
            nondep,
            ..
        } => {
            if generalize_nondep_let && nondep {
                dep.main(r#type)
            } else {
                dep.main(r#type) || dep.main(value)
            }
        }
        _ => false,
    };
    *mctx = dep.mctx;
    r
}
/// `localDeclDependsOn localDecl fvarId generalizeNondepLet` over a metavariable context, which
/// it updates as Lean's `setMCtx` does: for Rust callers in a monad that holds one, where the
/// monad-generic entry (`metavar_context::local_decl_depends_on`) builds and runs a monadic action
/// through the `Monad` dictionary on every call.
pub fn local_decl_depends_on_in(
    mctx: &mut MetavarContext,
    decl: &LocalDecl,
    fvar_id: &FVarId,
    generalize_nondep_let: bool,
) -> bool {
    find_local_decl_depends_on(
        mctx,
        decl,
        &|f: &FVarId| f == fvar_id,
        generalize_nondep_let,
    )
}

/// `findLocalDeclDependsOn localDecl pf (pm := fun _ => false) generalizeNondepLet` over a
/// metavariable context (see [`local_decl_depends_on_in`]).
pub fn find_local_decl_depends_on_in(
    mctx: &mut MetavarContext,
    decl: &LocalDecl,
    pf: &dyn Fn(&FVarId) -> bool,
    generalize_nondep_let: bool,
) -> bool {
    find_local_decl_depends_on(mctx, decl, pf, generalize_nondep_let)
}

/// `findExprDependsOn e pf (pm := fun _ => false)` over a metavariable context, which it updates
/// as Lean's `setMCtx` does (see [`local_decl_depends_on_in`]).
pub fn find_expr_depends_on_in(
    mctx: &mut MetavarContext,
    e: &Expr,
    pf: &dyn Fn(&FVarId) -> bool,
) -> bool {
    let pm = |_: &MVarId| false;
    let mut dep = Dep {
        pf,
        pm: &pm,
        visited: ExprSet::default(),
        mctx: take_mctx(mctx),
    };
    let r = dep.main(e);
    *mctx = dep.mctx;
    r
}

fn take_mctx(m: &mut MetavarContext) -> MetavarContext {
    std::mem::replace(m, MetavarContext::from_obj(Obj::boxed(0)))
}

// ----- MkBinding -----

struct Mk<'a> {
    st: St,
    ctx: Ctx<'a>,
    cache: Cache,
    /// The array last passed to `Expr.abstractRange`: `mkBinding` and `mkAuxMVarType` abstract over
    /// the same `xs` once per binder, and Lean passes the same array object each time.
    xs_arr: Option<LArray<Expr>>,
}
impl Mk<'_> {
    /// `xs` as a Lean array, reusing the last one built when it holds the same objects.
    fn xs_array(&mut self, xs: &[Expr]) -> LArray<Expr> {
        if let Some(a) = &self.xs_arr
            && a.len() == xs.len()
            && a.iter().zip(xs).all(|(p, q)| p.ptr_eq(q))
        {
            return a.clone();
        }
        let a = LArray::from_vec(xs.to_vec());
        self.xs_arr = Some(a.clone());
        a
    }
    fn mk_fresh_binder_name(&mut self) -> Name {
        let fresh = self.st.next_macro_scope.clone();
        self.st.next_macro_scope = fresh.add(&nat(1));
        slean_init::core_data::init::prelude::add_macro_scope(
            self.ctx.quot_context.clone(),
            X.get().clone(),
            fresh,
        )
    }
    /// `withFreshCache x`: `x` with an empty cache, the outer one restored after it returns. On an
    /// exception Lean's state keeps the inner cache, which matters when it is the state's own.
    fn with_fresh_cache<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let fresh = self.cache.fresh();
        let saved = std::mem::replace(&mut self.cache, fresh);
        let r = f(self);
        if r.is_ok() || matches!(saved, Cache::Rust(_)) {
            self.cache = saved;
        }
        r
    }
    fn collect_forward_deps(
        &mut self,
        lctx: &LocalContext,
        to_revert: &[Expr],
        generalize_nondep_let: bool,
    ) -> R<Vec<Expr>> {
        if to_revert.is_empty() {
            return Ok(Vec::new());
        }
        if self.ctx.preserve_order {
            for i in 0..to_revert.len() {
                let fvar_id = fvar_id_bang(&to_revert[i]);
                for prev in &to_revert[..i] {
                    let prev_decl = get_fvar(lctx, prev);
                    let pf = |f: &FVarId| *f == fvar_id;
                    if find_local_decl_depends_on(
                        &mut self.st.mctx,
                        &prev_decl,
                        &pf,
                        generalize_nondep_let,
                    ) {
                        let var_name =
                            slean_init::core_data::init::data::to_string::name::name_to_string(
                                decl_user_name(&prev_decl),
                                true,
                            );
                        return Err(Exception::mk(
                            self.st.mctx.clone(),
                            lctx.clone(),
                            LArray::from_vec(to_revert.to_vec()),
                            var_name,
                        ));
                    }
                }
            }
        }
        let mut new_to_revert: Vec<Expr> = if self.ctx.preserve_order {
            to_revert.to_vec()
        } else {
            Vec::new()
        };
        let mut init_set: rustc_hash::FxHashSet<FVarId> = rustc_hash::FxHashSet::default();
        let mut revert_set: rustc_hash::FxHashSet<FVarId> = rustc_hash::FxHashSet::default();
        if self.ctx.preserve_order {
            init_set.reserve(to_revert.len());
            revert_set.reserve(to_revert.len());
            for x in to_revert {
                let fid = fvar_id_bang(x);
                init_set.insert(fid.clone());
                revert_set.insert(fid);
            }
        }
        let orig_set: rustc_hash::FxHashSet<FVarId> = if self.ctx.preserve_order {
            rustc_hash::FxHashSet::default()
        } else {
            to_revert.iter().map(fvar_id_bang).collect()
        };
        let first = smallest_idx_decl(lctx, to_revert);
        // An index past every array starts after the last declaration.
        let start = decl_index(&first)
            .to_u64()
            .map_or(usize::MAX, |i| i as usize);
        let decls = pa::elems(&pa_of(lctx));
        for d in decls.iter().skip(start) {
            let Some(decl) = LOption::<LocalDecl>::cast_ref(d).get() else {
                continue;
            };
            let fid = decl_fvar_id(decl);
            if !init_set.is_empty() && init_set.contains(&fid) {
                continue;
            } else if orig_set.contains(&fid) {
                new_to_revert.push(Expr::fvar(fid.clone()));
                revert_set.insert(fid);
            } else if !revert_set.is_empty() {
                let pf = |f: &FVarId| revert_set.contains(f);
                if find_local_decl_depends_on(&mut self.st.mctx, decl, &pf, generalize_nondep_let) {
                    new_to_revert.push(Expr::fvar(fid.clone()));
                    revert_set.insert(fid);
                }
            }
        }
        Ok(new_to_revert)
    }
    fn visit(&mut self, xs: &[Expr], e: &Expr) -> R<Expr> {
        if !has_mvar(e) {
            return Ok(e.clone());
        }
        if let Some(v) = self.cache.find(e) {
            return Ok(v);
        }
        let v = self.elim(xs, e)?;
        self.cache.insert(e.clone(), v.clone());
        Ok(v)
    }
    fn visit_args(&mut self, xs: &[Expr], args: &[Expr]) -> R<Vec<Expr>> {
        args.iter().map(|a| self.visit(xs, a)).collect()
    }
    fn elim(&mut self, xs: &[Expr], e: &Expr) -> R<Expr> {
        Ok(match e.view() {
            ExprView::Proj { r#struct, .. } => {
                let s = self.visit(xs, r#struct)?;
                crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(e.clone(), s)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.visit(xs, binder_type)?;
                let b = self.visit(xs, body)?;
                update_forall_e_bang(e.clone(), d, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.visit(xs, binder_type)?;
                let b = self.visit(xs, body)?;
                update_lambda_e_bang(e.clone(), d, b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = self.visit(xs, r#type)?;
                let v = self.visit(xs, value)?;
                let b = self.visit(xs, body)?;
                update_let_e_bang(e.clone(), t, v, b)
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.visit(xs, expr)?;
                crate::data::vocab::expr_odb::more_entries::update_mdata_bang_impl(e.clone(), b)
            }
            ExprView::App { .. } => {
                let f = get_app_fn(e);
                let args: Vec<Expr> = get_app_args(e.clone()).iter().cloned().collect();
                return self.elim_app(xs, f, args);
            }
            ExprView::Mvar { .. } => return self.elim_app(xs, e.clone(), Vec::new()),
            _ => e.clone(),
        })
    }
    /// `abstractRangeAux xs i e`: `elim` then `abstractRange`, with `xs` already as the Lean array
    /// `arr` (the binder loops build it once: checking it against `xs` for each binder was
    /// quadratic).
    fn abstract_range_aux_arr(
        &mut self,
        xs: &[Expr],
        arr: &LArray<Expr>,
        i: usize,
        e: &Expr,
    ) -> R<Expr> {
        let e = self.elim(xs, e)?;
        Ok(slean_leanobj::abstract_::abstract_range(&e, &nat(i), arr))
    }
    fn mk_aux_mvar_type(
        &mut self,
        lctx: &LocalContext,
        xs: &[Expr],
        kind: MetavarKind,
        e: &Expr,
        used_let_only: bool,
    ) -> R<Expr> {
        let arr = self.xs_array(xs);
        let mut e = self.abstract_range_aux_arr(xs, &arr, xs.len(), e)?;
        for i in (0..xs.len()).rev() {
            let x = &xs[i];
            if is_fvar(x).is_some() {
                let decl = get_fvar(lctx, x);
                e = match decl.view() {
                    LocalDeclView::Cdecl {
                        user_name,
                        r#type,
                        bi,
                        ..
                    } => {
                        let ty = head_beta(r#type.clone());
                        let ty = self.abstract_range_aux_arr(xs, &arr, i, &ty)?;
                        Expr::forall_e(user_name.clone(), ty, e, bi)
                    }
                    LocalDeclView::Ldecl {
                        user_name,
                        r#type,
                        nondep: true,
                        ..
                    } => {
                        let ty = head_beta(r#type.clone());
                        let ty = self.abstract_range_aux_arr(xs, &arr, i, &ty)?;
                        Expr::forall_e(user_name.clone(), ty, e, BinderInfo::Default)
                    }
                    LocalDeclView::Ldecl {
                        user_name,
                        r#type,
                        value,
                        ..
                    } => {
                        if !used_let_only
                            || slean_leanobj::loose_bvars::has_loose_bvar_at(&e, &nat(0))
                        {
                            let ty = head_beta(r#type.clone());
                            let ty = self.abstract_range_aux_arr(xs, &arr, i, &ty)?;
                            let v = self.abstract_range_aux_arr(xs, &arr, i, value)?;
                            let e2 = Expr::let_e(user_name.clone(), ty.clone(), v, e, false);
                            match kind {
                                MetavarKind::SyntheticOpaque => {
                                    let e3 =
                                        slean_leanobj::loose_bvars::lift(&e2, &nat(0), &nat(1));
                                    Expr::forall_e(user_name.clone(), ty, e3, BinderInfo::Default)
                                }
                                _ => e2,
                            }
                        } else {
                            match kind {
                                MetavarKind::SyntheticOpaque => {
                                    let ty = head_beta(r#type.clone());
                                    let ty = self.abstract_range_aux_arr(xs, &arr, i, &ty)?;
                                    Expr::forall_e(user_name.clone(), ty, e, BinderInfo::Default)
                                }
                                _ => slean_leanobj::loose_bvars::lower(&e, &nat(1), &nat(1)),
                            }
                        }
                    }
                    _ => e,
                };
            } else {
                let m = mvar_id_bang(x);
                let mdecl = get_decl(&self.st.mctx, &m);
                let ty = head_beta(mdecl.r#type().clone());
                let ty = self.abstract_range_aux_arr(xs, &arr, i, &ty)?;
                let id = if is_anonymous(mdecl.user_name()) {
                    self.mk_fresh_binder_name()
                } else {
                    mdecl.user_name().clone()
                };
                e = Expr::forall_e(id, ty, e, self.ctx.binder_info_for_mvars);
            }
        }
        Ok(e)
    }
    fn elim_mvar(
        &mut self,
        xs: &[Expr],
        m: &MVarId,
        args: &[Expr],
        used_let_only: bool,
    ) -> R<(Expr, Vec<Expr>)> {
        let mdecl = get_decl(&self.st.mctx, m);
        let mlctx = mdecl.lctx().clone();
        let to_revert = get_in_scope(&mlctx, xs);
        if to_revert.is_empty() {
            let args = self.visit_args(xs, args)?;
            return Ok((
                mk_app_n(Expr::mvar(m.clone()), &LArray::from_vec(args)),
                Vec::new(),
            ));
        }
        let assignable = *mdecl.depth() == *self.st.mctx.depth();
        let new_kind = if !assignable {
            MetavarKind::SyntheticOpaque
        } else {
            mdecl.kind()
        };
        let args = self.visit_args(xs, args)?;
        let to_revert = self.collect_forward_deps(&mlctx, &to_revert, true)?;
        let new_lctx = reduce_local_context(&mlctx, &to_revert);
        let new_local_insts: Vec<_> = mdecl
            .local_instances()
            .iter()
            .filter(|inst| {
                to_revert
                    .iter()
                    .all(|x| !slean_leanobj::expr_eq::expr_eqv(inst.fvar(), x))
            })
            .cloned()
            .collect();
        let new_type = self.with_fresh_cache(|s| {
            s.mk_aux_mvar_type(&mlctx, &to_revert, new_kind, mdecl.r#type(), used_let_only)
        })?;
        let new_id = MVarId::mk(Name::num(
            self.st.ngen.name_prefix().clone(),
            self.st.ngen.idx().clone(),
        ));
        let new_mvar = Expr::mvar(new_id.clone());
        let result = mk_mvar_app(&mlctx, new_mvar, &to_revert, new_kind);
        let num_scope_args = mdecl
            .num_scope_args()
            .add(&super::expr::get_app_num_args(&result));
        let mctx = take_mctx(&mut self.st.mctx);
        self.st.mctx = add_expr_mvar_decl(
            mctx,
            new_id.clone(),
            Name::anonymous(),
            new_lctx,
            LArray::from_vec(new_local_insts),
            new_type,
            new_kind,
            num_scope_args,
        );
        self.st.ngen =
            slean_init::core_data::init::meta::defs::name_generator_next(self.st.ngen.clone());
        if mdecl.kind() != MetavarKind::SyntheticOpaque {
            let mctx = take_mctx(&mut self.st.mctx);
            self.st.mctx =
                crate::data::vocab::metavar_context::assign_exp(mctx, m.clone(), result.clone());
        } else {
            let (pending, nested): (MVarId, Vec<Expr>) = match self.st.mctx.d_assignment().find(m) {
                None => (m.clone(), Vec::new()),
                Some(d) => (
                    d.mvar_id_pending().clone(),
                    d.fvars().iter().cloned().collect(),
                ),
            };
            let mut fvars = to_revert.clone();
            fvars.extend(nested);
            let mctx = take_mctx(&mut self.st.mctx);
            self.st.mctx = assign_delayed(mctx, new_id, LArray::from_vec(fvars), pending);
        }
        Ok((mk_app_n(result, &LArray::from_vec(args)), to_revert))
    }
    fn elim_app(&mut self, xs: &[Expr], f: Expr, args: Vec<Expr>) -> R<Expr> {
        match f.view() {
            ExprView::Mvar { mvar_id } => {
                match self.st.mctx.e_assignment().find(mvar_id).cloned() {
                    Some(new_f) => {
                        if matches!(new_f.view(), ExprView::Lam { .. }) {
                            let args = self.visit_args(xs, &args)?;
                            let rev: Vec<Expr> = args.into_iter().rev().collect();
                            let b = beta_rev(new_f, &LArray::from_vec(rev), false, false);
                            self.elim(xs, &b)
                        } else {
                            self.elim_app(xs, new_f, args)
                        }
                    }
                    None => {
                        let abstracted = self.ctx.mvar_ids_to_abstract.is_some_and(|s| {
                            s.contains(
                                |a: &MVarId, b: &MVarId| quick_cmp(a.name(), b.name()),
                                mvar_id,
                            )
                        });
                        if abstracted {
                            let args = self.visit_args(xs, &args)?;
                            Ok(mk_app_n(f.clone(), &LArray::from_vec(args)))
                        } else {
                            let m = mvar_id.clone();
                            Ok(self.elim_mvar(xs, &m, &args, true)?.0)
                        }
                    }
                }
            }
            _ => {
                let f = self.visit(xs, &f)?;
                let args = self.visit_args(xs, &args)?;
                Ok(mk_app_n(f, &LArray::from_vec(args)))
            }
        }
    }
    fn elim_mvar_deps(&mut self, xs: &[Expr], e: &Expr) -> R<Expr> {
        if !has_mvar(e) {
            return Ok(e.clone());
        }
        self.with_fresh_cache(|s| s.elim(xs, e))
    }
    fn revert(&mut self, xs: &[Expr], m: &MVarId) -> R<(Expr, Vec<Expr>)> {
        self.with_fresh_cache(|s| s.elim_mvar(xs, m, &[], false))
    }
    fn abstract_range(&mut self, xs: &[Expr], i: usize, e: &Expr) -> R<Expr> {
        let arr = self.xs_array(xs);
        self.abstract_range_arr(xs, &arr, i, e)
    }
    /// [`Self::abstract_range`] with `xs` already as the Lean array `arr` (see
    /// [`Self::abstract_range_aux_arr`]).
    fn abstract_range_arr(
        &mut self,
        xs: &[Expr],
        arr: &LArray<Expr>,
        i: usize,
        e: &Expr,
    ) -> R<Expr> {
        let e = self.elim_mvar_deps(xs, e)?;
        Ok(slean_leanobj::abstract_::abstract_range(&e, &nat(i), arr))
    }
    #[allow(clippy::too_many_arguments)]
    fn mk_binding(
        &mut self,
        is_lambda: bool,
        lctx: &LocalContext,
        xs: &[Expr],
        e: &Expr,
        used_only: bool,
        used_let_only: bool,
        eta_reduce: bool,
        generalize_nondep_let: bool,
    ) -> R<Expr> {
        let arr = self.xs_array(xs);
        let mut e = self.abstract_range_arr(xs, &arr, xs.len(), e)?;
        for i in (0..xs.len()).rev() {
            let x = &xs[i];
            if is_fvar(x).is_some() {
                let decl = get_fvar(lctx, x);
                let cdecl =
                    |this: &mut Self, e: Expr, n: &Name, ty: &Expr, bi: BinderInfo| -> R<Expr> {
                        if !used_only || slean_leanobj::loose_bvars::has_loose_bvar_at(&e, &nat(0))
                        {
                            let ty = head_beta(ty.clone());
                            let ty = this.abstract_range_arr(xs, &arr, i, &ty)?;
                            Ok(if is_lambda {
                                mk_lambda_prime(n.clone(), bi, ty, e, eta_reduce)
                            } else {
                                Expr::forall_e(n.clone(), ty, e, bi)
                            })
                        } else {
                            Ok(slean_leanobj::loose_bvars::lower(&e, &nat(1), &nat(1)))
                        }
                    };
                e = match decl.view() {
                    LocalDeclView::Cdecl {
                        user_name,
                        r#type,
                        bi,
                        ..
                    } => cdecl(self, e, user_name, r#type, bi)?,
                    LocalDeclView::Ldecl {
                        user_name,
                        r#type,
                        value,
                        nondep,
                        ..
                    } => {
                        if generalize_nondep_let && nondep {
                            cdecl(self, e, user_name, r#type, BinderInfo::Default)?
                        } else if !used_let_only
                            || slean_leanobj::loose_bvars::has_loose_bvar_at(&e, &nat(0))
                        {
                            let ty = self.abstract_range_arr(xs, &arr, i, r#type)?;
                            let v = self.abstract_range_arr(xs, &arr, i, value)?;
                            Expr::let_e(user_name.clone(), ty, v, e, nondep)
                        } else {
                            slean_leanobj::loose_bvars::lower(&e, &nat(1), &nat(1))
                        }
                    }
                    _ => e,
                };
            } else {
                let m = mvar_id_bang(x);
                let mdecl = get_decl(&self.st.mctx, &m);
                let ty = head_beta(mdecl.r#type().clone());
                let ty = self.abstract_range_arr(xs, &arr, i, &ty)?;
                let id = if is_anonymous(mdecl.user_name()) {
                    self.mk_fresh_binder_name()
                } else {
                    mdecl.user_name().clone()
                };
                let bi = self.ctx.binder_info_for_mvars;
                e = if is_lambda {
                    mk_lambda_prime(id, bi, ty, e, eta_reduce)
                } else {
                    Expr::forall_e(id, ty, e, bi)
                };
            }
        }
        Ok(e)
    }
}

static X: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("x")));

fn fvar_id_bang(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => crate::data::vocab::expr::fvar_id_bang(e),
    }
}
fn mvar_id_bang(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => crate::data::vocab::expr::mvar_id_bang(e),
    }
}
/// `getLocalDeclWithSmallestIdx lctx xs`.
fn smallest_idx_decl(lctx: &LocalContext, xs: &[Expr]) -> LocalDecl {
    let mut d = get_fvar(lctx, &xs[0]);
    for x in &xs[1..] {
        if is_fvar(x).is_some() {
            let curr = get_fvar(lctx, x);
            if decl_index(&curr) < decl_index(&d) {
                d = curr;
            }
        }
    }
    d
}
/// `reduceLocalContext lctx toRevert`.
fn reduce_local_context(lctx: &LocalContext, to_revert: &[Expr]) -> LocalContext {
    to_revert
        .iter()
        .rev()
        .fold(lctx.clone(), |l, x| match is_fvar(x) {
            Some(f) => crate::data::vocab::local_context::erase_ref(l, f),
            None => l,
        })
}
/// `getInScope lctx xs`.
fn get_in_scope(lctx: &LocalContext, xs: &[Expr]) -> Vec<Expr> {
    xs.iter()
        .filter(|x| is_fvar(x).is_some_and(|f| lctx_contains(lctx, f)))
        .cloned()
        .collect()
}
/// `mkMVarApp lctx mvar xs kind`.
fn mk_mvar_app(lctx: &LocalContext, mvar: Expr, xs: &[Expr], kind: MetavarKind) -> Expr {
    xs.iter().fold(mvar, |e, x| {
        if is_fvar(x).is_none() {
            e
        } else if kind == MetavarKind::SyntheticOpaque || !decl_is_let(&get_fvar(lctx, x), false) {
            Expr::app(e, x.clone())
        } else {
            e
        }
    })
}
/// `mkLambda' x bi t b etaReduce`.
fn mk_lambda_prime(x: Name, bi: BinderInfo, t: Expr, b: Expr, eta_reduce: bool) -> Expr {
    if eta_reduce
        && let ExprView::App { r#fn, arg } = b.view()
        && matches!(arg.view(), ExprView::Bvar { de_bruijn_index } if de_bruijn_index.is_zero())
        && !slean_leanobj::loose_bvars::has_loose_bvar_at(r#fn, &nat(0))
    {
        return slean_leanobj::loose_bvars::lower(r#fn, &nat(1), &nat(1));
    }
    Expr::lam(x, t, b, bi)
}
/// `assignDelayedMVar mvarId fvars mvarIdPending` on the context.
fn assign_delayed(
    mctx: MetavarContext,
    m: MVarId,
    fvars: LArray<Expr>,
    pending: MVarId,
) -> MetavarContext {
    const D_ASSIGNMENT: usize = 9;
    let mut o = mctx.into_obj();
    let d = o.make_mut().expect("a constructor").take(D_ASSIGNMENT);
    let d = PersistentHashMap::<MVarId, DelayedMetavarAssignment>::from_obj(d)
        .insert(m, DelayedMetavarAssignment::mk(fvars, pending));
    MetavarContext::from_obj(o).with_d_assignment(d)
}

// ----- Entry points -----

fn run<T>(
    s: MkBindingState,
    quot_context: &Name,
    preserve_order: bool,
    binder_info_for_mvars: BinderInfo,
    to_abstract: Option<&TreeSet<MVarId>>,
    f: impl FnOnce(&mut Mk<'_>) -> R<T>,
) -> Res<T>
where
    T: Value,
{
    let cache = s.cache().clone();
    let st = St {
        mctx: s.mctx().clone(),
        next_macro_scope: s.next_macro_scope().clone(),
        ngen: s.ngen().clone(),
    };
    drop(s);
    let mut mk = Mk {
        st,
        ctx: Ctx {
            quot_context,
            preserve_order,
            binder_info_for_mvars,
            mvar_ids_to_abstract: to_abstract,
        },
        cache: Cache::default(),
        xs_arr: None,
    };
    let r = f(&mut mk);
    let s = MkBindingState::mk(mk.st.mctx, mk.st.next_macro_scope, mk.st.ngen, cache);
    match r {
        Ok(v) => EResult::ok(v, s),
        Err(e) => EResult::error(e, s),
    }
}
/// [`run`] for the entries Lean calls inside a cache scope (`visit`, `elimApp`, `mkAuxMVarType`):
/// the machine reads and extends the state's own cache, and the state keeps what it holds after.
fn run_state_cache<T>(
    s: MkBindingState,
    ctx: &lean_types::lean::metavar_context::MkBindingContext,
    f: impl FnOnce(&mut Mk<'_>) -> R<T>,
) -> Res<T>
where
    T: Value,
{
    use lean_types::lean::metavar_context::MkBindingContextApi;
    let cache = s.cache().clone().into_obj();
    let st = St {
        mctx: s.mctx().clone(),
        next_macro_scope: s.next_macro_scope().clone(),
        ngen: s.ngen().clone(),
    };
    drop(s);
    let mut mk = Mk {
        st,
        ctx: Ctx {
            quot_context: ctx.quot_context(),
            preserve_order: ctx.preserve_order(),
            binder_info_for_mvars: ctx.binder_info_for_m_vars(),
            mvar_ids_to_abstract: Some(abstracted(ctx)),
        },
        cache: Cache::Lean(cache),
        xs_arr: None,
    };
    let r = f(&mut mk);
    let Cache::Lean(cache) = mk.cache else {
        unreachable!("a scope restores the state's cache before it returns")
    };
    let s = MkBindingState::mk(
        mk.st.mctx,
        mk.st.next_macro_scope,
        mk.st.ngen,
        Value::from_obj(cache),
    );
    match r {
        Ok(v) => EResult::ok(v, s),
        Err(e) => EResult::error(e, s),
    }
}

/// `MetavarContext.elimMVarDeps xs e preserveOrder` (an `MkBindingM` action).
#[lean_obj::lean_export("Lean.MetavarContext.elimMVarDeps", boxed)]
pub fn mctx_elim_mvar_deps(
    xs: &LArray<Expr>,
    e: Expr,
    preserve_order: bool,
    ctx: &MkBindingMContext,
    s: MkBindingState,
) -> Res<Expr> {
    let xs: Vec<Expr> = xs.iter().cloned().collect();
    run(
        s,
        ctx.quot_context(),
        preserve_order,
        BinderInfo::Implicit,
        None,
        |m| m.elim_mvar_deps(&xs, &e),
    )
}
/// `MetavarContext.revert xs mvarId preserveOrder`.
#[lean_obj::lean_export("Lean.MetavarContext.revert", boxed)]
pub fn mctx_revert(
    xs: &LArray<Expr>,
    m: MVarId,
    preserve_order: bool,
    ctx: &MkBindingMContext,
    s: MkBindingState,
) -> Res<lean_types::Prod<Expr, LArray<Expr>>> {
    let xs: Vec<Expr> = xs.iter().cloned().collect();
    run(
        s,
        ctx.quot_context(),
        preserve_order,
        BinderInfo::Implicit,
        None,
        |mk| {
            let (e, r) = mk.revert(&xs, &m)?;
            Ok(lean_types::Prod::new(e, LArray::from_vec(r)))
        },
    )
}
/// `MetavarContext.mkBinding isLambda xs e usedOnly usedLetOnly etaReduce generalizeNondepLet
/// binderInfoForMVars`: the metavariables among `xs` are the ones abstracted.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.MetavarContext.mkBinding", boxed, repr(x7 = u8))]
pub fn mctx_mk_binding(
    is_lambda: bool,
    xs: &LArray<Expr>,
    e: Expr,
    used_only: bool,
    used_let_only: bool,
    eta_reduce: bool,
    generalize_nondep_let: bool,
    binder_info_for_mvars: BinderInfo,
    ctx: &MkBindingMContext,
    s: MkBindingState,
) -> Res<Expr> {
    let to_abstract = xs
        .iter()
        .fold(TreeSet::<MVarId>::empty(), |acc, x| match is_mvar(x) {
            Some(m) => acc.insert(
                |a: &MVarId, b: &MVarId| quick_cmp(a.name(), b.name()),
                m.clone(),
            ),
            None => acc,
        });
    let xv: Vec<Expr> = xs.iter().cloned().collect();
    let lctx = ctx.lctx().clone();
    run(
        s,
        ctx.quot_context(),
        false,
        binder_info_for_mvars,
        Some(&to_abstract),
        |m| {
            m.mk_binding(
                is_lambda,
                &lctx,
                &xv,
                &e,
                used_only,
                used_let_only,
                eta_reduce,
                generalize_nondep_let,
            )
        },
    )
}

// ----- `MkBinding`'s own entry points (`MkBinding.M` actions) -----

fn abstracted(ctx: &lean_types::lean::metavar_context::MkBindingContext) -> &TreeSet<MVarId> {
    use lean_types::lean::metavar_context::MkBindingContextApi;
    ctx.mvar_ids_to_abstract()
}

/// `MkBinding.elimMVarDeps xs e`.
#[lean_obj::lean_export("Lean.MetavarContext.MkBinding.elimMVarDeps", boxed)]
pub fn mk_binding_elim_mvar_deps(
    xs: &LArray<Expr>,
    e: Expr,
    ctx: &lean_types::lean::metavar_context::MkBindingContext,
    s: MkBindingState,
) -> Res<Expr> {
    use lean_types::lean::metavar_context::MkBindingContextApi;
    let xs: Vec<Expr> = xs.iter().cloned().collect();
    run(
        s,
        ctx.quot_context(),
        ctx.preserve_order(),
        ctx.binder_info_for_m_vars(),
        Some(abstracted(ctx)),
        |m| m.elim_mvar_deps(&xs, &e),
    )
}

/// `MkBinding.collectForwardDeps lctx toRevert generalizeNondepLet`.
#[lean_obj::lean_export("Lean.MetavarContext.MkBinding.collectForwardDeps", boxed)]
pub fn mk_binding_collect_forward_deps(
    lctx: LocalContext,
    to_revert: LArray<Expr>,
    generalize_nondep_let: bool,
    ctx: &lean_types::lean::metavar_context::MkBindingContext,
    s: MkBindingState,
) -> Res<LArray<Expr>> {
    use lean_types::lean::metavar_context::MkBindingContextApi;
    let tr: Vec<Expr> = to_revert.iter().cloned().collect();
    run(
        s,
        ctx.quot_context(),
        ctx.preserve_order(),
        ctx.binder_info_for_m_vars(),
        Some(abstracted(ctx)),
        |m| {
            m.collect_forward_deps(&lctx, &tr, generalize_nondep_let)
                .map(LArray::from_vec)
        },
    )
}

/// `MkBinding.preserveOrder`: the context's flag.
#[lean_obj::lean_export("Lean.MetavarContext.MkBinding.preserveOrder", boxed)]
pub fn mk_binding_preserve_order(
    ctx: &lean_types::lean::metavar_context::MkBindingContext,
    s: MkBindingState,
) -> Res<lean_types::Boxed<bool>> {
    use lean_types::BoxedApi;
    use lean_types::lean::metavar_context::MkBindingContextApi;
    EResult::ok(lean_types::Boxed::new(ctx.preserve_order()), s)
}

/// `MkBinding.revert xs mvarId`.
#[lean_obj::lean_export("Lean.MetavarContext.MkBinding.revert", boxed)]
pub fn mk_binding_revert(
    xs: &LArray<Expr>,
    m: MVarId,
    ctx: &lean_types::lean::metavar_context::MkBindingContext,
    s: MkBindingState,
) -> Res<lean_types::Prod<Expr, LArray<Expr>>> {
    use lean_types::lean::metavar_context::MkBindingContextApi;
    let xs: Vec<Expr> = xs.iter().cloned().collect();
    run(
        s,
        ctx.quot_context(),
        ctx.preserve_order(),
        ctx.binder_info_for_m_vars(),
        Some(abstracted(ctx)),
        |mk| {
            let (e, r) = mk.revert(&xs, &m)?;
            Ok(lean_types::Prod::new(e, LArray::from_vec(r)))
        },
    )
}

/// `MkBinding.abstractRange xs i e`: `e` with its metavariables' dependencies on `xs` eliminated,
/// then `xs[:i]` abstracted.
#[lean_obj::lean_export("Lean.MetavarContext.MkBinding.abstractRange", boxed)]
pub fn mk_binding_abstract_range(
    xs: &LArray<Expr>,
    i: &Nat,
    e: Expr,
    ctx: &lean_types::lean::metavar_context::MkBindingContext,
    s: MkBindingState,
) -> Res<Expr> {
    use lean_types::lean::metavar_context::MkBindingContextApi;
    let xv: Vec<Expr> = xs.iter().cloned().collect();
    let i = i.to_small().unwrap_or(usize::MAX);
    run(
        s,
        ctx.quot_context(),
        ctx.preserve_order(),
        ctx.binder_info_for_m_vars(),
        Some(abstracted(ctx)),
        |m| m.abstract_range(&xv, i, &e),
    )
}

/// `MkBinding.mkBinding isLambda lctx xs e usedOnly usedLetOnly etaReduce generalizeNondepLet`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.MetavarContext.MkBinding.mkBinding", boxed)]
pub fn mk_binding_mk_binding(
    is_lambda: bool,
    lctx: LocalContext,
    xs: &LArray<Expr>,
    e: Expr,
    used_only: bool,
    used_let_only: bool,
    eta_reduce: bool,
    generalize_nondep_let: bool,
    ctx: &lean_types::lean::metavar_context::MkBindingContext,
    s: MkBindingState,
) -> Res<Expr> {
    use lean_types::lean::metavar_context::MkBindingContextApi;
    let xv: Vec<Expr> = xs.iter().cloned().collect();
    run(
        s,
        ctx.quot_context(),
        ctx.preserve_order(),
        ctx.binder_info_for_m_vars(),
        Some(abstracted(ctx)),
        |m| {
            m.mk_binding(
                is_lambda,
                &lctx,
                &xv,
                &e,
                used_only,
                used_let_only,
                eta_reduce,
                generalize_nondep_let,
            )
        },
    )
}

/// `MetavarContext.mkLambda xs e usedOnly usedLetOnly etaReduce generalizeNondepLet
/// binderInfoForMVars`: `mkBinding (isLambda := true) …`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.MetavarContext.mkLambda", boxed, repr(x6 = u8))]
pub fn mctx_mk_lambda(
    xs: &LArray<Expr>,
    e: Expr,
    used_only: bool,
    used_let_only: bool,
    eta_reduce: bool,
    generalize_nondep_let: bool,
    binder_info_for_mvars: BinderInfo,
    ctx: &MkBindingMContext,
    s: MkBindingState,
) -> Res<Expr> {
    mctx_mk_binding(
        true,
        xs,
        e,
        used_only,
        used_let_only,
        eta_reduce,
        generalize_nondep_let,
        binder_info_for_mvars,
        ctx,
        s,
    )
}

/// `MetavarContext.mkForall xs e usedOnly usedLetOnly generalizeNondepLet binderInfoForMVars`:
/// `mkBinding (isLambda := false) … (etaReduce := false) …`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.MetavarContext.mkForall", boxed, repr(x5 = u8))]
pub fn mctx_mk_forall(
    xs: &LArray<Expr>,
    e: Expr,
    used_only: bool,
    used_let_only: bool,
    generalize_nondep_let: bool,
    binder_info_for_mvars: BinderInfo,
    ctx: &MkBindingMContext,
    s: MkBindingState,
) -> Res<Expr> {
    mctx_mk_binding(
        false,
        xs,
        e,
        used_only,
        used_let_only,
        false,
        generalize_nondep_let,
        binder_info_for_mvars,
        ctx,
        s,
    )
}

/// `MetavarContext.abstractRange e n xs`: `MkBinding.abstractRange xs n e` with
/// `{ preserveOrder := false, quotContext := ctx.quotContext }`.
#[lean_obj::lean_export("Lean.MetavarContext.abstractRange", boxed)]
pub fn mctx_abstract_range(
    e: Expr,
    n: &Nat,
    xs: &LArray<Expr>,
    ctx: &MkBindingMContext,
    s: MkBindingState,
) -> Res<Expr> {
    let xv: Vec<Expr> = xs.iter().cloned().collect();
    let n = n.to_small().unwrap_or(usize::MAX);
    run(
        s,
        ctx.quot_context(),
        false,
        BinderInfo::Implicit,
        None,
        |m| m.abstract_range(&xv, n, &e),
    )
}

/// `MetavarContext.collectForwardDeps toRevert preserveOrder generalizeNondepLet`:
/// `MkBinding.collectForwardDeps ctx.lctx toRevert generalizeNondepLet` with
/// `{ preserveOrder, quotContext := ctx.quotContext }`.
#[lean_obj::lean_export("Lean.MetavarContext.collectForwardDeps", boxed)]
pub fn mctx_collect_forward_deps(
    to_revert: LArray<Expr>,
    preserve_order: bool,
    generalize_nondep_let: bool,
    ctx: &MkBindingMContext,
    s: MkBindingState,
) -> Res<LArray<Expr>> {
    let tr: Vec<Expr> = to_revert.iter().cloned().collect();
    let lctx = ctx.lctx().clone();
    run(
        s,
        ctx.quot_context(),
        preserve_order,
        BinderInfo::Implicit,
        None,
        |m| {
            m.collect_forward_deps(&lctx, &tr, generalize_nondep_let)
                .map(LArray::from_vec)
        },
    )
}

/// `MkBinding`'s private helpers as entries: compiled code outside Lean core calls them by symbol
/// (the oracle's refscan with Mathlib's references, Dec 12). Each is the helper the Rust
/// `MkBinding` already runs. Ported by elaborator core.
pub mod helpers {
    use super::*;

    /// `MkBinding.mkAuxMVarType lctx xs kind e usedLetOnly` (private; Mathlib's compiled code
    /// calls it).
    #[lean_obj::lean_export("_private.Lean.MetavarContext.0.Lean.MetavarContext.MkBinding.mkAuxMVarType", boxed, repr(x2 = u8))]
    pub fn mk_aux_mvar_type_entry(
        lctx: LocalContext,
        xs: &LArray<Expr>,
        kind: MetavarKind,
        e: Expr,
        used_let_only: bool,
        ctx: &lean_types::lean::metavar_context::MkBindingContext,
        s: MkBindingState,
    ) -> Res<Expr> {
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        run_state_cache(s, ctx, |m| {
            m.mk_aux_mvar_type(&lctx, &xs, kind, &e, used_let_only)
        })
    }

    /// `getInScope lctx xs` (both borrowed): the free variables of `xs` the context declares.
    #[lean_obj::lean_export(
        "_private.Lean.MetavarContext.0.Lean.MetavarContext.MkBinding.getInScope",
        boxed
    )]
    pub fn get_in_scope_entry(lctx: &LocalContext, xs: &LArray<Expr>) -> LArray<Expr> {
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        LArray::from_vec(super::get_in_scope(lctx, &xs))
    }

    /// `mkMVarApp lctx mvar xs kind` (`xs` borrowed).
    #[lean_obj::lean_export("_private.Lean.MetavarContext.0.Lean.MetavarContext.MkBinding.mkMVarApp", boxed, repr(x3 = u8))]
    pub fn mk_mvar_app_entry(
        lctx: LocalContext,
        mvar: Expr,
        xs: &LArray<Expr>,
        kind: MetavarKind,
    ) -> Expr {
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        super::mk_mvar_app(&lctx, mvar, &xs, kind)
    }

    /// `mkFreshBinderName (n := `x)`: the state's next macro scope, then
    /// `addMacroScope (← read).mainModule n fresh` (the context's `quotContext`).
    #[lean_obj::lean_export(
        "_private.Lean.MetavarContext.0.Lean.MetavarContext.MkBinding.mkFreshBinderName",
        boxed
    )]
    pub fn mk_fresh_binder_name_entry(
        n: Name,
        ctx: &lean_types::lean::metavar_context::MkBindingContext,
        s: MkBindingState,
    ) -> Res<Name> {
        let fresh = s.next_macro_scope().clone();
        let s = s.with_next_macro_scope(fresh.add(&nat(1)));
        EResult::ok(
            slean_init::core_data::init::prelude::add_macro_scope(
                ctx.quot_context().clone(),
                n,
                fresh,
            ),
            s,
        )
    }
}
