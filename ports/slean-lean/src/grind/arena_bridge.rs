//! Bridge between `grind` / `Sym` (`GoalM`, `SymM`, `MetaM`) and `slean-meta-arena`'s native
//! flat-arena engine (`slean_meta_arena::grind`, spec 027 FR26).
//!
//! - [`synth_instance_cached`]: O(1) L1 (by address) + L2 (closed `Expr.eqv` and
//!   alpha-normalized `(ty, localInstances)` parametric telescope queries) cache for
//!   `Sym.synthInstance?`, validated with Lean's exact environment dependency stamp
//!   (`trackedGen` + `checkDeclChangeLog`) and released on worker idle / thread exit
//!   (spec 003 FR17, spec 010 FR24).
//! - [`scan_obj_preprocess_flags`]: single borrowed DAG walk computing all five structural
//!   preprocessing flags (`MData` outside `Lam`/`Let`, `Proj`, unnormalized `Level`,
//!   `PreMatchCond`, `simpMatchDiscrsOnly`) so `preprocessImpl` and `preprocessLight` skip
//!   untouched passes in O(1).
//! - [`has_same_type`]: O(1) pointer/structural equality fast paths before `isDefEqD`.

use crate::core::rt::core_m::CoreOps as _;
use crate::grind::handles::Res;
use crate::meta::basic::MetaOps as _;
use lean_obj::{HashEq, LArray, Nat, Obj, Value};
use lean_types::ListApi as _;
use lean_types::expr_data::ExprDataApi as _;
use lean_types::init::prelude::Name;
use lean_types::lean::core_m::ContextApi as CoreContextApi;
use lean_types::lean::data::options::OptionsApi as _;
use lean_types::lean::environment::{
    DeclChangeLogApi as _, LeanEnvironment, LeanEnvironmentApi as _,
};
use lean_types::lean::expr::{Expr, ExprApi as _, ExprView, FVarId};
use lean_types::lean::local_context::{LocalContextApi as _, LocalDeclView};
use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi as _};
use lean_types::monad::MetaM;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_meta_arena::grind::preprocess::{
    FLAG_MDATA_OUTSIDE_BINDER, FLAG_PRE_MATCH_COND, FLAG_PROJ, FLAG_SIMP_MATCH_DISCRS,
    FLAG_UNNORM_LEVEL,
};
use slean_rt::containers::PersistentHashMapExt as _;
use slean_rt::containers::regions::Kept;
use std::cell::{Cell, RefCell};
use std::hash::{Hash, Hasher};
use std::mem::ManuallyDrop;

crate::name! {
    PRE_MATCH_COND = "Lean.Grind.PreMatchCond",
    SIMP_MATCH_DISCRS_ONLY = "Lean.Grind.simpMatchDiscrsOnly",
}

/// Maximum cached entries per thread before [`SymSynthCache`] resets.
const MAX_SYNTH_ENTRIES: usize = 16_384;

/// Maximum distinct `cdecl` free variables normalized for L2 parametric TC caching.
const MAX_NORM_FVARS: usize = 16;

/// Maximum number of `LocalInstance` entries normalized into [`NormQueryKey`].
const MAX_NORM_LOCAL_INSTS: usize = 8;

/// Expression key hashed by Lean's cached 32-bit `Expr.hash` and compared by `Expr.eqv`
/// (with pointer-equality fast path).
#[derive(Clone)]
struct EqvExprKey {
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

/// Lean `Name` wrapper with fast `Hash` + `Eq` via `HashEq`.
#[derive(Clone)]
struct NameKey {
    name: Name,
    hash: u64,
}

impl NameKey {
    #[inline(always)]
    fn new(name: Name) -> Self {
        let hash = <lean_types::init::prelude::kinds::Name as HashEq>::lean_hash(name.as_obj());
        Self { name, hash }
    }
}

impl PartialEq for NameKey {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.name.as_obj().addr() == other.name.as_obj().addr()
            || (self.hash == other.hash
                && <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(
                    self.name.as_obj(),
                    other.name.as_obj(),
                ))
    }
}

impl Eq for NameKey {}

impl Hash for NameKey {
    #[inline(always)]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.hash.hash(state);
    }
}

/// Normalized key for a typeclass query `(ty, localInstances)` whose reachable free variables are
/// a topological telescope of pure `cdecl`s without metavariables (e.g. `{α : Type u} [BEq α]`
/// querying `CommRing (List α)` or `CommRing Nat`).
#[derive(Clone, PartialEq, Eq, Hash)]
struct NormQueryKey {
    norm_ty: EqvExprKey,
    fvar_types: Vec<EqvExprKey>,
    li_specs: Vec<(NameKey, u16)>,
}

/// Per-thread `Sym.synthInstance?` fast cache (spec 027 FR26).
struct SymSynthCache {
    session_id: u64,
    /// Whose reads its answers were found with ([`slean_record::reader`]).
    reader: u64,
    header_addr: usize,
    header_obj: Option<Obj>,
    tracked_gen: u64,
    base_change_log_pos: Nat,
    base_const_gen: Nat,
    last_env_addr: usize,
    last_env_obj: Option<Obj>,
    opts_addr: usize,
    opts_obj: Option<Obj>,
    config_key: u64,
    is_exporting: bool,
    synth_pending_depth: u64,
    /// L1 by address: `(lctx_key, li_key, eassign_key, lassign_key, dassign_key, ty_addr)`.
    by_addr: FxHashMap<(usize, usize, usize, usize, usize, usize), Option<Expr>>,
    /// L2 by structural equality for closed types with empty `localInstances`.
    by_closed: FxHashMap<EqvExprKey, Option<Expr>>,
    /// L2 by alpha-normalized `(ty, cdecl telescope, localInstances)` -> `Option<abstracted inst>`.
    by_norm: FxHashMap<NormQueryKey, Option<Expr>>,
    /// Objects held alive so addresses in `by_addr` cannot be reused.
    kept_objs: Vec<Obj>,
}

impl Default for SymSynthCache {
    fn default() -> Self {
        Self {
            session_id: 0,
            reader: 0,
            header_addr: 0,
            header_obj: None,
            tracked_gen: 0,
            base_change_log_pos: Nat::small(0),
            base_const_gen: Nat::small(0),
            last_env_addr: 0,
            last_env_obj: None,
            opts_addr: 0,
            opts_obj: None,
            config_key: 0,
            is_exporting: false,
            synth_pending_depth: 0,
            by_addr: FxHashMap::default(),
            by_closed: FxHashMap::default(),
            by_norm: FxHashMap::default(),
            kept_objs: Vec::new(),
        }
    }
}

impl SymSynthCache {
    fn reset_for(
        &mut self,
        env: &LeanEnvironment,
        opts: &Obj,
        config_key: u64,
        is_exporting: bool,
        synth_pending_depth: u64,
    ) {
        self.by_addr.clear();
        self.by_closed.clear();
        self.by_norm.clear();
        self.kept_objs.clear();
        self.session_id = slean_rt::session::bound_session_id();
        self.reader = slean_record::reader();
        let header = crate::env::environment::header(env).into_obj();
        self.header_addr = header.addr();
        self.header_obj = Some(header);
        self.tracked_gen = crate::env::environment::tracked_gen(env)
            .to_u64()
            .unwrap_or(u64::MAX);
        self.base_change_log_pos = env.decl_change_log().size().clone();
        self.base_const_gen = env.const_gen().clone();
        self.last_env_addr = env.as_obj().addr();
        self.last_env_obj = Some(env.as_obj().clone());
        self.opts_addr = opts.addr();
        self.opts_obj = Some(opts.clone());
        self.config_key = config_key;
        self.is_exporting = is_exporting;
        self.synth_pending_depth = synth_pending_depth;
    }

    fn validate_or_reset(
        &mut self,
        env: &LeanEnvironment,
        opts: &Obj,
        config_key: u64,
        is_exporting: bool,
        synth_pending_depth: u64,
    ) {
        let env_addr = env.as_obj().addr();
        let opts_addr = opts.addr();
        let sid = slean_rt::session::bound_session_id();
        let same_reader = self.session_id == sid && self.reader == slean_record::reader();
        if same_reader
            && self.last_env_addr == env_addr
            && self.opts_addr == opts_addr
            && self.config_key == config_key
            && self.is_exporting == is_exporting
            && self.synth_pending_depth == synth_pending_depth
        {
            return;
        }
        let header_addr = crate::env::environment::header(env).as_obj().addr();
        let tracked_gen = crate::env::environment::tracked_gen(env)
            .to_u64()
            .unwrap_or(u64::MAX);
        let log_ok = same_reader
            && self.header_addr == header_addr
            && self.tracked_gen == tracked_gen
            && self.opts_addr == opts_addr
            && self.config_key == config_key
            && self.is_exporting == is_exporting
            && self.synth_pending_depth == synth_pending_depth
            && (env.decl_change_log().size() == &self.base_change_log_pos
                || crate::env::environment::check_decl_change_log(
                    env.clone(),
                    &self.base_change_log_pos,
                    self.base_const_gen.clone(),
                ));
        if log_ok {
            self.last_env_addr = env_addr;
            self.last_env_obj = Some(env.as_obj().clone());
        } else {
            self.reset_for(env, opts, config_key, is_exporting, synth_pending_depth);
        }
    }
}

thread_local! {
    static AT_THREAD_END: Cell<bool> = const { Cell::new(false) };
}
use slean_base::session_cache::Fresh as _;
slean_base::session_cache! {
    static SYNTH_CACHE: ManuallyDrop<RefCell<Kept<SymSynthCache>>> =
        const { ManuallyDrop::new(RefCell::new(Kept::empty())) };
}

/// spec 010 FR24: releases this thread's `Sym.synthInstance?` cache (worker idle / thread exit).
pub fn release() {
    let taken = SYNTH_CACHE
        .try_with_fresh(|cell| {
            cell.try_borrow_mut()
                .map(|mut k| std::mem::take(&mut *k))
                .unwrap_or_default()
        })
        .unwrap_or_default();
    drop(taken);
}

extern "C" fn release_at_thread_end(_: *mut core::ffi::c_void) {
    release();
}

fn ensure_cleanup_registered() {
    static IDLE: crate::sync::Once = crate::sync::Once::new();
    IDLE.call_once(|| slean_rt::task::on_worker_idle(release));
    if let Ok(false) = AT_THREAD_END.try_with(|c| c.replace(true)) {
        slean_rt::init::register_thread_finalizer(release_at_thread_end, std::ptr::null_mut());
    }
}

/// Recursively collects every `cdecl` free variable reachable from `root` in topological order
/// (every dependency of `f`'s type is appended before `f`). Rejects any `let`-decl, missing decl,
/// or mvar in a collected type.
fn collect_cdecl_telescope(
    root: &Expr,
    decls: &lean_types::lean::data::persistent_hash_map::PersistentHashMap<
        FVarId,
        lean_types::lean::local_context::LocalDecl,
    >,
    fvars: &mut Vec<Expr>,
    fvar_ids: &mut Vec<FVarId>,
    raw_types: &mut Vec<Expr>,
    visiting: &mut Vec<FVarId>,
) -> Option<()> {
    if !root.has_fvar() {
        return Some(());
    }
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut stack: Vec<&Expr> = vec![root];
    while let Some(cur) = stack.pop() {
        if !cur.has_fvar() {
            continue;
        }
        if !cur.as_obj().is_likely_unshared() && !seen.insert(cur.as_obj().addr()) {
            continue;
        }
        match cur.view() {
            ExprView::Fvar { fvar_id } => {
                if fvar_ids.iter().any(|x| x == fvar_id) {
                    continue;
                }
                if visiting.iter().any(|x| x == fvar_id) {
                    return None;
                }
                let d = decls.find(fvar_id)?;
                let LocalDeclView::Cdecl { r#type, .. } = d.view() else {
                    return None;
                };
                if r#type.has_expr_mvar() || r#type.has_level_mvar() {
                    return None;
                }
                visiting.push(fvar_id.clone());
                collect_cdecl_telescope(r#type, decls, fvars, fvar_ids, raw_types, visiting)?;
                visiting.pop();
                if fvar_ids.len() >= MAX_NORM_FVARS {
                    return None;
                }
                fvar_ids.push(fvar_id.clone());
                fvars.push(cur.clone());
                raw_types.push(r#type.clone());
            }
            ExprView::App { r#fn, arg } => {
                stack.push(arg);
                stack.push(r#fn);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body);
                stack.push(binder_type);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body);
                stack.push(value);
                stack.push(r#type);
            }
            ExprView::Mdata { expr, .. } => stack.push(expr),
            ExprView::Proj { r#struct, .. } => stack.push(r#struct),
            _ => {}
        }
    }
    Some(())
}

/// Normalizes `(ty, local_insts)` into an alpha-invariant [`NormQueryKey`] together with the
/// ordered telescope `fvars` for abstracting / re-instantiating any synthesized instance.
fn normalize_query_with_insts(
    m: &MetaM<'_>,
    ty: &Expr,
    local_insts: &LArray<LocalInstance>,
) -> Option<(NormQueryKey, Vec<Expr>)> {
    if local_insts.len() > MAX_NORM_LOCAL_INSTS {
        return None;
    }
    let lctx = m.lctx();
    let decls = lctx.fvar_id_to_decl();
    let mut fvars: Vec<Expr> = Vec::new();
    let mut fvar_ids: Vec<FVarId> = Vec::new();
    let mut raw_types: Vec<Expr> = Vec::new();
    let mut visiting: Vec<FVarId> = Vec::new();

    collect_cdecl_telescope(
        ty,
        decls,
        &mut fvars,
        &mut fvar_ids,
        &mut raw_types,
        &mut visiting,
    )?;

    let mut li_specs: Vec<(NameKey, u16)> = Vec::with_capacity(local_insts.len());
    for li in local_insts.iter() {
        let li_fvar = li.fvar();
        let ExprView::Fvar { fvar_id } = li_fvar.view() else {
            return None;
        };
        collect_cdecl_telescope(
            li_fvar,
            decls,
            &mut fvars,
            &mut fvar_ids,
            &mut raw_types,
            &mut visiting,
        )?;
        let idx = fvar_ids.iter().position(|x| x == fvar_id)?;
        li_specs.push((NameKey::new(li.class_name().clone()), idx as u16));
    }

    if fvars.is_empty() && li_specs.is_empty() {
        return None;
    }
    let arr = LArray::from_vec(fvars.clone());
    let norm_ty = if ty.has_fvar() {
        slean_leanobj::abstract_::abstract_(ty, &arr)
    } else {
        ty.clone()
    };
    let fvar_types = raw_types
        .iter()
        .map(|t| {
            let nt = if t.has_fvar() {
                slean_leanobj::abstract_::abstract_(t, &arr)
            } else {
                t.clone()
            };
            EqvExprKey::new(nt)
        })
        .collect();
    Some((
        NormQueryKey {
            norm_ty: EqvExprKey::new(norm_ty),
            fvar_types,
            li_specs,
        },
        fvars,
    ))
}

/// Returns `true` iff every free variable occurring in `e` is present in `allowed`.
fn only_fvars_in(e: &Expr, allowed: &[Expr]) -> bool {
    if !e.has_fvar() {
        return true;
    }
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut stack: Vec<&Expr> = vec![e];
    while let Some(cur) = stack.pop() {
        if !cur.has_fvar() {
            continue;
        }
        if !cur.as_obj().is_likely_unshared() && !seen.insert(cur.as_obj().addr()) {
            continue;
        }
        match cur.view() {
            ExprView::Fvar { fvar_id } => {
                if !allowed.iter().any(|a| match a.view() {
                    ExprView::Fvar { fvar_id: id } => id == fvar_id,
                    _ => false,
                }) {
                    return false;
                }
            }
            ExprView::App { r#fn, arg } => {
                stack.push(arg);
                stack.push(r#fn);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body);
                stack.push(binder_type);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body);
                stack.push(value);
                stack.push(r#type);
            }
            ExprView::Mdata { expr, .. } => stack.push(expr),
            ExprView::Proj { r#struct, .. } => stack.push(r#struct),
            _ => {}
        }
    }
    true
}

/// Fast-cached `Sym.synthInstanceMeta?` body (spec 027 FR26).
pub fn synth_instance_cached(
    m: &mut MetaM<'_>,
    ty: Expr,
    compute: impl FnOnce(&mut MetaM<'_>, Expr) -> Res<Option<Expr>>,
) -> Res<Option<Expr>> {
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    if ty.has_expr_mvar()
        || ty.has_level_mvar()
        || m.inner().ctx().is_recording_deps()
        || m.inner().options().has_trace()
        || m.inner().is_diagnostics_enabled()
    {
        return compute(m, ty);
    }

    let env = m.inner().env();
    let opts = m.options().clone();
    let config_key = lean_types::lean::meta::basic::ConfigWithKeyApi::key(m.ctx().keyed_config());
    let is_exporting = env.is_exporting();
    let synth_pending_depth = m.ctx().synth_pending_depth().to_u64().unwrap_or(u64::MAX);
    let local_insts = m.local_instances();
    let has_fvar = ty.has_fvar();
    let empty_li = local_insts.is_empty();
    let needs_ctx = has_fvar || !empty_li;
    let (lctx_key, li_key, eassign_key, lassign_key, dassign_key) = if needs_ctx {
        let mctx = m.mctx();
        (
            m.lctx().as_obj().addr(),
            local_insts.as_obj().addr(),
            mctx.e_assignment().as_obj().addr(),
            mctx.l_assignment().as_obj().addr(),
            mctx.d_assignment().as_obj().addr(),
        )
    } else {
        (0, 0, 0, 0, 0)
    };
    let ty_addr = ty.as_obj().addr();

    ensure_cleanup_registered();
    // L1 (by address) and closed-empty-li L2 lookup.
    let cached: Option<Option<Expr>> = SYNTH_CACHE
        .try_with_fresh(|cell| {
            let Ok(mut k) = cell.try_borrow_mut() else {
                return None;
            };
            let cache = match k.get_mut() {
                Some(c) => c,
                None => {
                    let mut c = SymSynthCache::default();
                    c.reset_for(
                        &env,
                        opts.as_obj(),
                        config_key,
                        is_exporting,
                        synth_pending_depth,
                    );
                    let _ = k.replace(c);
                    k.get_mut().expect("just set")
                }
            };
            cache.validate_or_reset(
                &env,
                opts.as_obj(),
                config_key,
                is_exporting,
                synth_pending_depth,
            );
            if let Some(hit) = cache.by_addr.get(&(
                lctx_key,
                li_key,
                eassign_key,
                lassign_key,
                dassign_key,
                ty_addr,
            )) {
                return Some(hit.clone());
            }
            if !needs_ctx {
                let ckey = EqvExprKey::new(ty.clone());
                if let Some(hit) = cache.by_closed.get(&ckey).cloned() {
                    if cache.by_addr.len() < MAX_SYNTH_ENTRIES {
                        cache.kept_objs.push(ty.as_obj().clone());
                        cache.by_addr.insert((0, 0, 0, 0, 0, ty_addr), hit.clone());
                    }
                    return Some(hit);
                }
            }
            None
        })
        .ok()
        .flatten();

    // L2 alpha-normalized `(ty, cdecl telescope, localInstances)` lookup whenever open or
    // `localInstances` is non-empty.
    let norm_info = if cached.is_none() && needs_ctx {
        normalize_query_with_insts(m, &ty, local_insts)
    } else {
        None
    };
    let cached = if cached.is_some() {
        cached
    } else if let Some((ref nkey, ref fvars)) = norm_info {
        let hit_abs: Option<Option<Expr>> = SYNTH_CACHE
            .try_with_fresh(|cell| {
                let Ok(mut k) = cell.try_borrow_mut() else {
                    return None;
                };
                let cache = k.get_mut()?;
                cache.by_norm.get(nkey).cloned()
            })
            .ok()
            .flatten();
        hit_abs.map(|opt| {
            opt.map(|abs_inst| {
                if fvars.is_empty() {
                    abs_inst
                } else {
                    let arr = LArray::from_vec(fvars.clone());
                    slean_leanobj::instantiate::instantiate_rev(&abs_inst, &arr)
                }
            })
        })
    } else {
        None
    };

    if let Some(hit) = cached {
        return Ok(hit);
    }

    let result = compute(m, ty.clone())?;
    let norm_insert = norm_info.and_then(|(nkey, fvars)| {
        let abs_res = match &result {
            None => Some(None),
            Some(inst) => {
                if !inst.has_expr_mvar() && !inst.has_level_mvar() && only_fvars_in(inst, &fvars) {
                    let abs_inst = if fvars.is_empty() {
                        inst.clone()
                    } else {
                        let arr = LArray::from_vec(fvars);
                        slean_leanobj::abstract_::abstract_(inst, &arr)
                    };
                    Some(Some(abs_inst))
                } else {
                    None
                }
            }
        }?;
        Some((nkey, abs_res))
    });
    let mctx_after = needs_ctx.then(|| m.mctx());
    let lctx_obj = needs_ctx.then(|| m.lctx().as_obj().clone());
    let li_obj = needs_ctx.then(|| m.local_instances().as_obj().clone());
    let env_after = m.inner().env();
    let opts_after = m.options().clone();
    let stale: Option<SymSynthCache> = SYNTH_CACHE
        .try_with_fresh(|cell| {
            let Ok(mut k) = cell.try_borrow_mut() else {
                return None;
            };
            let cache = k.get_mut()?;
            cache.validate_or_reset(
                &env_after,
                opts_after.as_obj(),
                config_key,
                env_after.is_exporting(),
                synth_pending_depth,
            );
            let mut old = None;
            if cache.by_addr.len() >= MAX_SYNTH_ENTRIES
                || cache.by_closed.len() >= MAX_SYNTH_ENTRIES
                || cache.by_norm.len() >= MAX_SYNTH_ENTRIES
            {
                let mut fresh = SymSynthCache::default();
                fresh.reset_for(
                    &env_after,
                    opts_after.as_obj(),
                    config_key,
                    env_after.is_exporting(),
                    synth_pending_depth,
                );
                old = Some(std::mem::replace(cache, fresh));
            }
            cache.kept_objs.push(ty.as_obj().clone());
            if let (Some(lc), Some(li), Some(mc)) = (lctx_obj, li_obj, mctx_after) {
                cache.kept_objs.push(lc);
                cache.kept_objs.push(li);
                cache.kept_objs.push(mc.e_assignment().as_obj().clone());
                cache.kept_objs.push(mc.l_assignment().as_obj().clone());
                cache.kept_objs.push(mc.d_assignment().as_obj().clone());
            }
            cache.by_addr.insert(
                (
                    lctx_key,
                    li_key,
                    eassign_key,
                    lassign_key,
                    dassign_key,
                    ty_addr,
                ),
                result.clone(),
            );
            if !needs_ctx {
                cache.by_closed.insert(EqvExprKey::new(ty), result.clone());
            }
            if let Some((nkey, abs_res)) = norm_insert {
                cache.by_norm.insert(nkey, abs_res);
            }
            old
        })
        .ok()
        .flatten();
    drop(stale);
    Ok(result)
}

/// Fast `Lean.Meta.Grind.hasSameType a b`: O(1) pointer equality on inputs and inferred types
/// before calling `isDefEqD` (spec 027 FR26).
pub fn has_same_type(m: &mut MetaM<'_>, a: Expr, b: Expr) -> Res<bool> {
    let tracing = m.inner().options().has_trace();
    if !tracing && a.as_obj().addr() == b.as_obj().addr() {
        return Ok(true);
    }
    let ta = crate::grind::meta_calls::infer_type(m, a)?;
    let tb = crate::grind::meta_calls::infer_type(m, b)?;
    if !tracing
        && (ta.as_obj().addr() == tb.as_obj().addr()
            || (!ta.has_expr_mvar()
                && !ta.has_level_mvar()
                && !tb.has_expr_mvar()
                && !tb.has_level_mvar()
                && slean_leanobj::expr_eq::expr_eqv(&ta, &tb)))
    {
        return Ok(true);
    }
    crate::grind::meta_calls::is_def_eq_d(m, ta, tb)
}

/// Single borrowed DAG walk computing all five structural preprocessing flags on an `Obj` `Expr`
/// (zero cloning, zero arena crossing):
/// - [`FLAG_MDATA_OUTSIDE_BINDER`]: `MData` reachable outside `Lam`/`Let` bodies
/// - [`FLAG_PROJ`]: any `Proj`
/// - [`FLAG_UNNORM_LEVEL`]: any `Sort`/`Const` with a non-cheaply-normalized universe level
/// - [`FLAG_PRE_MATCH_COND`]: any `Lean.Grind.PreMatchCond _` application
/// - [`FLAG_SIMP_MATCH_DISCRS`]: any `Lean.Grind.simpMatchDiscrsOnly _ _` application
pub fn scan_obj_preprocess_flags(root: &Expr) -> u8 {
    let mut flags = 0u8;
    const ALL: u8 = FLAG_MDATA_OUTSIDE_BINDER
        | FLAG_PROJ
        | FLAG_UNNORM_LEVEL
        | FLAG_PRE_MATCH_COND
        | FLAG_SIMP_MATCH_DISCRS;
    let pmc = PRE_MATCH_COND.get();
    let smd = SIMP_MATCH_DISCRS_ONLY.get();
    let mut seen_out: FxHashSet<usize> = FxHashSet::default();
    let mut seen_in: FxHashSet<usize> = FxHashSet::default();
    let mut stack: Vec<(&Expr, bool)> = vec![(root, false)];
    while let Some((e, inside)) = stack.pop() {
        if flags == ALL {
            return flags;
        }
        if !e.as_obj().is_likely_unshared() {
            let addr = e.as_obj().addr();
            if inside {
                if !seen_in.insert(addr) || seen_out.contains(&addr) {
                    continue;
                }
            } else if !seen_out.insert(addr) {
                continue;
            }
        }
        match e.view() {
            ExprView::Sort { u } => {
                if flags & FLAG_UNNORM_LEVEL == 0
                    && !crate::data::vocab::level::is_already_normalized_cheap(u)
                {
                    flags |= FLAG_UNNORM_LEVEL;
                }
            }
            ExprView::Const { us, .. } => {
                if flags & FLAG_UNNORM_LEVEL == 0
                    && us
                        .iter()
                        .any(|u| !crate::data::vocab::level::is_already_normalized_cheap(u))
                {
                    flags |= FLAG_UNNORM_LEVEL;
                }
            }
            ExprView::Mdata { expr, .. } => {
                if !inside {
                    flags |= FLAG_MDATA_OUTSIDE_BINDER;
                }
                stack.push((expr, inside));
            }
            ExprView::Proj { r#struct, .. } => {
                flags |= FLAG_PROJ;
                stack.push((r#struct, inside));
            }
            ExprView::App { r#fn, arg } => {
                if flags & (FLAG_PRE_MATCH_COND | FLAG_SIMP_MATCH_DISCRS)
                    != (FLAG_PRE_MATCH_COND | FLAG_SIMP_MATCH_DISCRS)
                {
                    let mut f = r#fn;
                    while let ExprView::Mdata { expr, .. } = f.view() {
                        f = expr;
                    }
                    match f.view() {
                        ExprView::Const { decl_name, .. } if decl_name == pmc => {
                            flags |= FLAG_PRE_MATCH_COND;
                        }
                        ExprView::App { r#fn: ff, .. } => {
                            let mut ff = ff;
                            while let ExprView::Mdata { expr, .. } = ff.view() {
                                ff = expr;
                            }
                            if let ExprView::Const { decl_name, .. } = ff.view()
                                && decl_name == smd
                            {
                                flags |= FLAG_SIMP_MATCH_DISCRS;
                            }
                        }
                        _ => {}
                    }
                }
                stack.push((arg, inside));
                stack.push((r#fn, inside));
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push((body, inside));
                stack.push((binder_type, inside));
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                stack.push((body, true));
                stack.push((binder_type, true));
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push((body, true));
                stack.push((value, true));
                stack.push((r#type, true));
            }
            _ => {}
        }
    }
    flags
}
