//! Bridge between `grind` / `Sym` (`GoalM`, `SymM`, `MetaM`) and `slean-meta-arena`'s native
//! flat-arena engine (`slean_meta_arena::grind`, spec 027 FR26).
//!
//! Slice 1 (`spec 027 FR26`):
//! 1. [`synth_instance_cached`]: O(1) L1 (by address) + L2 (structural `Expr.eqv` for closed
//!    queries and alpha-normalized `cdecl`-parametric queries when `localInstances` is empty) cache
//!    for `Sym.synthInstance?`, validated with Lean's exact environment dependency stamp
//!    (`trackedGen` + `checkDeclChangeLog`) and released on worker idle / thread exit
//!    (spec 003 FR17, spec 010 FR24).
//! 2. [`scan_obj_preprocess_flags`]: single borrowed DAG walk computing all five structural
//!    preprocessing flags (`MData` outside `Lam`/`Let`, `Proj`, unnormalized `Level`,
//!    `PreMatchCond`, `simpMatchDiscrsOnly`) so `preprocessImpl` and `preprocessLight` skip
//!    untouched passes in O(1) without five separate `FxHashSet` traversals.
//! 3. [`has_same_type`]: O(1) pointer/structural equality fast paths before `isDefEqD`.

use crate::core::rt::core_m::CoreOps as _;
use crate::grind::handles::Res;
use crate::meta::basic::MetaOps as _;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::ListApi as _;
use lean_types::expr_data::ExprDataApi as _;
use lean_types::lean::core_m::ContextApi as CoreContextApi;
use lean_types::lean::data::options::OptionsApi as _;
use lean_types::lean::environment::{
    DeclChangeLogApi as _, LeanEnvironment, LeanEnvironmentApi as _,
};
use lean_types::lean::expr::{Expr, ExprApi as _, ExprView, FVarId};
use lean_types::lean::local_context::{LocalContextApi as _, LocalDeclView};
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
const MAX_NORM_FVARS: usize = 8;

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

/// Normalized key for an open typeclass query whose free variables are pure `cdecl`s with closed
/// types (e.g. `CommRing (List α)` for `{α : Type u}`) under empty `localInstances`.
#[derive(Clone, PartialEq, Eq, Hash)]
struct NormQueryKey {
    norm_ty: EqvExprKey,
    fvar_types: Vec<EqvExprKey>,
}

/// Per-thread `Sym.synthInstance?` fast cache (spec 027 FR26).
struct SymSynthCache {
    header_addr: usize,
    header_obj: Option<Obj>,
    tracked_gen: u64,
    base_change_log_pos: Nat,
    base_const_gen: Nat,
    last_env_addr: usize,
    last_env_obj: Option<Obj>,
    opts_addr: usize,
    opts_obj: Option<Obj>,
    is_exporting: bool,
    synth_pending_depth: u64,
    /// L1 by address: `(lctx_key, li_key, eassign_key, lassign_key, ty_addr)`.
    by_addr: FxHashMap<(usize, usize, usize, usize, usize), Option<Expr>>,
    /// L2 by structural equality for closed types: `(lctx_key, li_key, eassign_key, lassign_key, ty)`.
    by_closed: FxHashMap<(usize, usize, usize, usize, EqvExprKey), Option<Expr>>,
    /// L2 by alpha-normalized `cdecl` free variables (only when `localInstances` is empty):
    /// maps `(abstracted ty, closed fvar types)` -> `Option<abstracted inst>`.
    by_norm: FxHashMap<NormQueryKey, Option<Expr>>,
    /// Objects held alive so addresses in `by_addr` cannot be reused.
    kept_objs: Vec<Obj>,
}

impl Default for SymSynthCache {
    fn default() -> Self {
        Self {
            header_addr: 0,
            header_obj: None,
            tracked_gen: 0,
            base_change_log_pos: Nat::small(0),
            base_const_gen: Nat::small(0),
            last_env_addr: 0,
            last_env_obj: None,
            opts_addr: 0,
            opts_obj: None,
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
        is_exporting: bool,
        synth_pending_depth: u64,
    ) {
        self.by_addr.clear();
        self.by_closed.clear();
        self.by_norm.clear();
        self.kept_objs.clear();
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
        self.is_exporting = is_exporting;
        self.synth_pending_depth = synth_pending_depth;
    }

    fn validate_or_reset(
        &mut self,
        env: &LeanEnvironment,
        opts: &Obj,
        is_exporting: bool,
        synth_pending_depth: u64,
    ) {
        let env_addr = env.as_obj().addr();
        let opts_addr = opts.addr();
        if self.last_env_addr == env_addr
            && self.opts_addr == opts_addr
            && self.is_exporting == is_exporting
            && self.synth_pending_depth == synth_pending_depth
        {
            return;
        }
        let header_addr = crate::env::environment::header(env).as_obj().addr();
        let tracked_gen = crate::env::environment::tracked_gen(env)
            .to_u64()
            .unwrap_or(u64::MAX);
        let log_ok = self.header_addr == header_addr
            && self.tracked_gen == tracked_gen
            && self.opts_addr == opts_addr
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
            self.reset_for(env, opts, is_exporting, synth_pending_depth);
        }
    }
}

thread_local! {
    static SYNTH_CACHE: ManuallyDrop<RefCell<Kept<SymSynthCache>>> =
        const { ManuallyDrop::new(RefCell::new(Kept::empty())) };
    static AT_THREAD_END: Cell<bool> = const { Cell::new(false) };
}

/// spec 010 FR24: releases this thread's `Sym.synthInstance?` cache (worker idle / thread exit).
pub fn release() {
    let taken = SYNTH_CACHE
        .try_with(|cell| {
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
    static IDLE: std::sync::Once = std::sync::Once::new();
    IDLE.call_once(|| slean_rt::task::on_worker_idle(release));
    if let Ok(false) = AT_THREAD_END.try_with(|c| c.replace(true)) {
        slean_rt::init::register_thread_finalizer(release_at_thread_end, std::ptr::null_mut());
    }
}

/// Collects the distinct free variables of `e` in deterministic left-to-right pre-order.
/// Returns `None` if `e` has more than [`MAX_NORM_FVARS`] distinct free variables or if any free
/// variable is missing, is a `let`-decl, or has a non-closed type (contains fvars or mvars).
fn normalize_open_query(m: &MetaM<'_>, ty: &Expr) -> Option<(NormQueryKey, Vec<Expr>)> {
    let lctx = m.lctx();
    let decls = lctx.fvar_id_to_decl();
    let mut fvars: Vec<Expr> = Vec::new();
    let mut fvar_ids: Vec<FVarId> = Vec::new();
    let mut fvar_types: Vec<EqvExprKey> = Vec::new();
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut stack: Vec<&Expr> = vec![ty];
    while let Some(cur) = stack.pop() {
        if !cur.has_fvar() {
            continue;
        }
        if !cur.as_obj().is_likely_unshared() && !seen.insert(cur.as_obj().addr()) {
            continue;
        }
        match cur.view() {
            ExprView::Fvar { fvar_id } => {
                if !fvar_ids.iter().any(|x| x == fvar_id) {
                    if fvar_ids.len() >= MAX_NORM_FVARS {
                        return None;
                    }
                    let d = decls.find(fvar_id)?;
                    let LocalDeclView::Cdecl { r#type, .. } = d.view() else {
                        return None;
                    };
                    if r#type.has_fvar() || r#type.has_expr_mvar() || r#type.has_level_mvar() {
                        return None;
                    }
                    fvar_ids.push(fvar_id.clone());
                    fvars.push(cur.clone());
                    fvar_types.push(EqvExprKey::new(r#type.clone()));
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
    if fvars.is_empty() {
        return None;
    }
    let arr = LArray::from_vec(fvars.clone());
    let norm_ty = slean_leanobj::abstract_::abstract_(ty, &arr);
    Some((
        NormQueryKey {
            norm_ty: EqvExprKey::new(norm_ty),
            fvar_types,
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
    let is_exporting = env.is_exporting();
    let synth_pending_depth = m.ctx().synth_pending_depth().to_u64().unwrap_or(u64::MAX);
    let local_insts = m.local_instances();
    let has_fvar = ty.has_fvar();
    let empty_li = local_insts.is_empty();
    let needs_ctx = has_fvar || !empty_li;
    let (lctx_key, li_key, eassign_key, lassign_key) = if needs_ctx {
        let mctx = m.mctx();
        (
            m.lctx().as_obj().addr(),
            local_insts.as_obj().addr(),
            mctx.e_assignment().as_obj().addr(),
            mctx.l_assignment().as_obj().addr(),
        )
    } else {
        (0, 0, 0, 0)
    };
    let ty_addr = ty.as_obj().addr();

    ensure_cleanup_registered();
    // L1 (by address) and closed L2 lookup.
    let cached: Option<Option<Expr>> = SYNTH_CACHE
        .try_with(|cell| {
            let Ok(mut k) = cell.try_borrow_mut() else {
                return None;
            };
            let cache = match k.get_mut() {
                Some(c) => c,
                None => {
                    let mut c = SymSynthCache::default();
                    c.reset_for(&env, opts.as_obj(), is_exporting, synth_pending_depth);
                    let _ = k.replace(c);
                    k.get_mut().expect("just set")
                }
            };
            cache.validate_or_reset(&env, opts.as_obj(), is_exporting, synth_pending_depth);
            if let Some(hit) =
                cache
                    .by_addr
                    .get(&(lctx_key, li_key, eassign_key, lassign_key, ty_addr))
            {
                return Some(hit.clone());
            }
            if !has_fvar {
                let ckey = (
                    lctx_key,
                    li_key,
                    eassign_key,
                    lassign_key,
                    EqvExprKey::new(ty.clone()),
                );
                if let Some(hit) = cache.by_closed.get(&ckey).cloned() {
                    if cache.by_addr.len() < MAX_SYNTH_ENTRIES {
                        cache.kept_objs.push(ty.as_obj().clone());
                        if needs_ctx {
                            let mctx = m.mctx();
                            cache.kept_objs.push(m.lctx().as_obj().clone());
                            cache.kept_objs.push(local_insts.as_obj().clone());
                            cache.kept_objs.push(mctx.e_assignment().as_obj().clone());
                            cache.kept_objs.push(mctx.l_assignment().as_obj().clone());
                        }
                        cache.by_addr.insert(
                            (lctx_key, li_key, eassign_key, lassign_key, ty_addr),
                            hit.clone(),
                        );
                    }
                    return Some(hit);
                }
            }
            None
        })
        .ok()
        .flatten();

    // L2 alpha-normalized lookup for open `cdecl`-parametric queries when `localInstances` is empty.
    let norm_info = if cached.is_none() && has_fvar && empty_li {
        normalize_open_query(m, &ty)
    } else {
        None
    };
    let cached = if cached.is_some() {
        cached
    } else if let Some((ref nkey, ref fvars)) = norm_info {
        let hit_abs: Option<Option<Expr>> = SYNTH_CACHE
            .try_with(|cell| {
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
                let arr = LArray::from_vec(fvars.clone());
                slean_leanobj::instantiate::instantiate_rev(&abs_inst, &arr)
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
                    let arr = LArray::from_vec(fvars);
                    Some(Some(slean_leanobj::abstract_::abstract_(inst, &arr)))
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
        .try_with(|cell| {
            let Ok(mut k) = cell.try_borrow_mut() else {
                return None;
            };
            let cache = k.get_mut()?;
            cache.validate_or_reset(
                &env_after,
                opts_after.as_obj(),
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
            }
            cache.by_addr.insert(
                (lctx_key, li_key, eassign_key, lassign_key, ty_addr),
                result.clone(),
            );
            if !has_fvar {
                cache.by_closed.insert(
                    (
                        lctx_key,
                        li_key,
                        eassign_key,
                        lassign_key,
                        EqvExprKey::new(ty),
                    ),
                    result.clone(),
                );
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
    if a.as_obj().addr() == b.as_obj().addr() {
        return Ok(true);
    }
    let ta = crate::grind::meta_calls::infer_type(m, a)?;
    let tb = crate::grind::meta_calls::infer_type(m, b)?;
    if ta.as_obj().addr() == tb.as_obj().addr()
        || (!ta.has_expr_mvar()
            && !ta.has_level_mvar()
            && !tb.has_expr_mvar()
            && !tb.has_level_mvar()
            && slean_leanobj::expr_eq::expr_eqv(&ta, &tb))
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
    // Each stack entry carries `(expr, inside_lam_or_let)`.
    // Separate visited sets for `outside` vs `inside` so a shared subterm visited first inside a
    // `Lam`/`Let` is still checked for `FLAG_MDATA_OUTSIDE_BINDER` if also reachable outside.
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
                    // Check `PreMatchCond p` (arity 1) and `simpMatchDiscrsOnly α e` (arity 2),
                    // stripping annotations as `app_args` / `is_pre_match_cond` do.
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
