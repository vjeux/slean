//! Meta's own caches as a promoted question finds them, and what the question leaves there (spec
//! 027 FR17): `Meta.Cache.inferType` (`checkInferTypeCache`, Lean v4.36.0
//! `src/Lean/Meta/InferType.lean`) and `Meta.Cache.funInfo` (`checkFunInfoCache`,
//! `src/Lean/Meta/FunInfo.lean`). A telescope takes the generator's names (`mkFreshFVarId`) when
//! Meta computes it, on a miss of those caches: the engine takes them exactly there, so that the
//! names after a native answer are the ones Meta's would leave, and files what Meta would have
//! filed. Under `diagnostics`, also `Meta.Cache.whnf` (`cached?` and `cache`, `whnfImp` in
//! `src/Lean/Meta/WHNF.lean`): a result it holds is not reduced again, whose unfoldings would
//! count again (spec 027 FR43).

use super::*;
use lean_types::lean::meta::basic::{ExprConfigCacheKey, FunInfo, InfoCacheKey};

/// Meta's inference cache at the question's start, and the entries the question adds.
pub(crate) struct MetaTiers {
    infer: lean_types::lean::data::budgeted_cache::BudgetedCache<ExprConfigCacheKey, Expr>,
    /// `modifyInferTypeCache` with each inference Meta's cache missed whose type has no
    /// metavariables, in order.
    pending_infer: Vec<(ExprConfigCacheKey, Expr)>,
    fun_info: lean_types::lean::data::persistent_hash_map::PersistentHashMap<InfoCacheKey, FunInfo>,
    /// `checkFunInfoCache`'s insertion of each function Meta's cache missed, in order.
    pending_fun_info: Vec<(InfoCacheKey, FunInfo)>,
    /// Whether the question follows the inference caches ([`ArenaCtx::follows_lean_caches`]):
    /// an inference question's telescopes take their names on those caches' misses.
    pub(crate) infer_follow: bool,
    /// Under `diagnostics`, Meta's `whnf` cache as the question found it, with the entries the
    /// question filed since; and those entries, in order.
    whnf: Option<
        lean_types::lean::data::persistent_hash_map::PersistentHashMap<ExprConfigCacheKey, Expr>,
    >,
    pending_whnf: Vec<(ExprConfigCacheKey, Expr)>,
    /// Lean's terms for the engine's ([`encode`]).
    memo: FxHashMap<ExprId, Expr>,
}

thread_local! {
    /// The caches' entries of a promoted question whose answer stands, until Meta's state is
    /// writable again ([`MetaTiers::flush_kept`]).
    static KEPT: RefCell<Option<Box<MetaTiers>>> = const { RefCell::new(None) };
}

impl MetaTiers {
    /// Meta's caches as a question in `m` finds them: the inference caches, followed when
    /// `infer_follow`; the `whnf` cache, followed when `whnf`.
    pub(crate) fn of(m: &MetaM<'_>, infer_follow: bool, whnf: bool) -> Box<MetaTiers> {
        use lean_types::lean::meta::basic::{CacheApi as _, StateApi as _};
        Box::new(MetaTiers {
            infer: m.with_state(|s| s.cache().infer_type().clone()),
            pending_infer: Vec::new(),
            fun_info: m.with_state(|s| s.cache().fun_info().clone()),
            pending_fun_info: Vec::new(),
            infer_follow,
            whnf: whnf.then(|| m.with_state(|s| s.cache().whnf().clone())),
            pending_whnf: Vec::new(),
            memo: FxHashMap::default(),
        })
    }

    /// Keeps `self` for [`MetaTiers::flush_kept`].
    pub(crate) fn keep(self: Box<Self>) {
        KEPT.with(|k| *k.borrow_mut() = Some(self));
    }

    /// Drops what an earlier question kept and did not flush.
    pub(crate) fn drop_kept() {
        KEPT.with(|k| k.borrow_mut().take());
    }

    /// Files in Meta's caches, in `m`, what the kept question's inferences filed: Lean keeps
    /// them whatever the answer (`SavedState.restore` restores no cache).
    pub(crate) fn flush_kept(m: &mut MetaM<'_>) {
        if let Some(t) = KEPT.with(|k| k.borrow_mut().take()) {
            t.flush(m);
        }
    }

    /// Files in Meta's caches, in `m`, what the question's inferences filed.
    pub(crate) fn flush(self: Box<Self>, m: &mut MetaM<'_>) {
        let t = *self;
        for (key, info) in t.pending_fun_info {
            crate::meta::imports::modify_meta_cache_field(
                m,
                crate::meta::imports::CACHE_FUN_INFO,
                |c: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
                    InfoCacheKey,
                    FunInfo,
                >| c.insert(key, info),
            );
        }
        for (key, ty) in t.pending_infer {
            crate::meta::imports::modify_meta_cache_field(
                m,
                crate::meta::imports::CACHE_INFER_TYPE,
                |c: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
                    ExprConfigCacheKey,
                    Expr,
                >| c.insert(key, ty),
            );
        }
        for (key, r) in t.pending_whnf {
            crate::meta::imports::modify_meta_cache_field(
                m,
                crate::meta::imports::CACHE_WHNF,
                |c: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
                    ExprConfigCacheKey,
                    Expr,
                >| c.insert(key, r),
            );
        }
    }
}

/// The key Meta's caches file a result under in the current configuration (`configKey`, a
/// matcher's reduction marked by its `canUnfold` predicate).
pub(super) fn config_key(ctx: &MetaCtx<'_>) -> u64 {
    use slean_meta_arena::ArenaCtx as _;
    ctx.config().lean_key() | (ctx.at_matcher as u64) << 23
}

/// Lean's term for `e` (the question's decoder lent to the resolutions' tiers while the engine
/// runs: a decoded term is its object), `None` for one with the checker's own variables.
fn lean_term(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Expr> {
    encode(chk, e, memo)
}

/// `checkInferTypeCache e`'s lookup: whether Meta's cache, as the question found it, holds `e`
/// in the current configuration. A term with the checker's own variables is not there (Meta's
/// telescopes make fresh ones).
pub(super) fn lean_infer_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> bool {
    let Some(mut t) = chk.ctx.meta_tiers.take() else {
        return false;
    };
    let found = lean_term(chk, e, &mut t.memo).is_some_and(|x| {
        matches!(
            crate::data::data::budgeted_cache::find(
                &t.infer,
                &ExprConfigCacheKey::mk(x, config_key(&chk.ctx)),
                crate::data::data::budgeted_cache::DEFAULT_BUDGET,
            ),
            crate::data::data::budgeted_cache::Found::Hit(_)
        )
    });
    chk.ctx.meta_tiers = Some(t);
    found
}

/// `modifyInferTypeCache (·.insert key ty)`: filed with the question's answer.
pub(super) fn lean_infer_insert(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    ty: ExprId,
) {
    let Some(mut t) = chk.ctx.meta_tiers.take() else {
        return;
    };
    if let (Some(x), Some(y)) = (
        lean_term(chk, e, &mut t.memo),
        lean_term(chk, ty, &mut t.memo),
    ) {
        t.pending_infer
            .push((ExprConfigCacheKey::mk(x, config_key(&chk.ctx)), y));
    }
    chk.ctx.meta_tiers = Some(t);
}

/// `cached? useCache e` (spec 027 FR43): Meta's `whnf` result for the closed term `e` in the
/// current configuration, from its cache as the question found it plus the question's own
/// entries, as the engine's term. `None` where no unfolding is counted (outside `diagnostics`, or
/// in what `realizeValue` works out in a cache of its own), under a custom `canUnfold?`
/// (`useWHNFCache` keeps nothing then), and for a result the decoder cannot express.
pub(super) fn lean_whnf_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<ExprId> {
    if chk.ctx.custom_can_unfold.is_some() || chk.unfolds.is_none() {
        return None;
    }
    let mut t = chk.ctx.meta_tiers.take()?;
    let found = match &t.whnf {
        Some(cache) => lean_term(chk, e, &mut t.memo).and_then(|x| {
            cache
                .find(&ExprConfigCacheKey::mk(x, config_key(&chk.ctx)))
                .cloned()
        }),
        None => None,
    };
    chk.ctx.meta_tiers = Some(t);
    let r = found?;
    chk.ctx.dec.expr(&mut chk.st, r.as_obj())
}

/// `cache useCache e r` (spec 027 FR43): Meta's `whnf` cache gets `e ↦ r` in the current
/// configuration, filed with the question's answer.
pub(super) fn lean_whnf_insert(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    r: ExprId,
) {
    if chk.ctx.custom_can_unfold.is_some() || chk.unfolds.is_none() {
        return;
    }
    let Some(mut t) = chk.ctx.meta_tiers.take() else {
        return;
    };
    if t.whnf.is_some()
        && let (Some(x), Some(y)) = (
            lean_term(chk, e, &mut t.memo),
            lean_term(chk, r, &mut t.memo),
        )
    {
        let key = ExprConfigCacheKey::mk(x, config_key(&chk.ctx));
        t.whnf = t.whnf.take().map(|c| c.insert(key.clone(), y.clone()));
        t.pending_whnf.push((key, y));
    }
    chk.ctx.meta_tiers = Some(t);
}

/// `checkFunInfoCache`'s lookup: whether Meta's cache, as the question found it, holds `f` with
/// `n` arguments in the current configuration.
pub(super) fn lean_fun_info_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: ExprId,
    n: usize,
) -> bool {
    use lean_types::lean::meta::basic::InfoCacheKeyApi as _;
    let Some(mut t) = chk.ctx.meta_tiers.take() else {
        return false;
    };
    let found = lean_term(chk, f, &mut t.memo).is_some_and(|x| {
        t.fun_info
            .contains(&InfoCacheKey::mk(config_key(&chk.ctx), x, nargs(n)))
    });
    chk.ctx.meta_tiers = Some(t);
    found
}

/// `checkFunInfoCache`'s insertion of Meta's `FunInfo` for `f` with `n` arguments: filed with the
/// question's answer.
pub(super) fn lean_fun_info_insert(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: ExprId,
    n: usize,
    info: &slean_meta_arena::funinfo::FullFunInfo,
) {
    use lean_types::lean::meta::basic::{FunInfoApi as _, InfoCacheKeyApi as _, ParamInfoApi as _};
    let Some(mut t) = chk.ctx.meta_tiers.take() else {
        return;
    };
    if let Some(x) = lean_term(chk, f, &mut t.memo) {
        let nats = |v: &[u32]| {
            lean_obj::LArray::from_vec(
                v.iter()
                    .map(|&i| lean_obj::Nat::small(i as usize))
                    .collect(),
            )
        };
        let params = info
            .params
            .iter()
            .map(|p| {
                lean_types::lean::meta::basic::ParamInfo::mk(
                    match p.info.bi {
                        TBinderInfo::Default => lean_types::lean::expr::BinderInfo::Default,
                        TBinderInfo::Implicit => lean_types::lean::expr::BinderInfo::Implicit,
                        TBinderInfo::StrictImplicit => {
                            lean_types::lean::expr::BinderInfo::StrictImplicit
                        }
                        TBinderInfo::InstImplicit => {
                            lean_types::lean::expr::BinderInfo::InstImplicit
                        }
                    },
                    p.has_fwd_deps,
                    nats(&p.back_deps),
                    p.info.is_prop,
                    p.is_dec_inst,
                    p.info.is_instance,
                    p.info.ho_out,
                    p.info.dep_ho_out,
                )
            })
            .collect();
        t.pending_fun_info.push((
            InfoCacheKey::mk(config_key(&chk.ctx), x, nargs(n)),
            FunInfo::mk(lean_obj::LArray::from_vec(params), nats(&info.result_deps)),
        ));
    }
    chk.ctx.meta_tiers = Some(t);
}

/// `maxArgs?`: `getFunInfo`'s `none` for `usize::MAX`.
fn nargs(n: usize) -> lean_types::Option<lean_obj::Nat> {
    if n == usize::MAX {
        lean_types::Option::none()
    } else {
        lean_types::Option::some(lean_obj::Nat::small(n))
    }
}
