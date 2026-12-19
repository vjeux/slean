//! Meta's own caches as a promoted question finds them, and what the question leaves there (spec
//! 027 FR17): `Meta.Cache.inferType` (`checkInferTypeCache`, Lean v4.36.0
//! `src/Lean/Meta/InferType.lean`) and `Meta.Cache.funInfo` (`checkFunInfoCache`,
//! `src/Lean/Meta/FunInfo.lean`). A telescope takes the generator's names (`mkFreshFVarId`) when
//! Meta computes it, on a miss of those caches: the engine takes them exactly there, so that the
//! names after a native answer are the ones Meta's would leave, and files what Meta would have
//! filed.

use super::*;
use lean_types::lean::meta::basic::{ExprConfigCacheKey, FunInfo, InfoCacheKey};

/// Meta's inference cache at the question's start, and the entries the question adds.
pub(crate) struct MetaTiers {
    infer: lean_types::lean::data::persistent_hash_map::PersistentHashMap<ExprConfigCacheKey, Expr>,
    /// `modifyInferTypeCache` with each inference Meta's cache missed whose type has no
    /// metavariables, in order.
    pending_infer: Vec<(ExprConfigCacheKey, Expr)>,
    fun_info: lean_types::lean::data::persistent_hash_map::PersistentHashMap<InfoCacheKey, FunInfo>,
    /// `checkFunInfoCache`'s insertion of each function Meta's cache missed, in order.
    pending_fun_info: Vec<(InfoCacheKey, FunInfo)>,
    /// Lean's terms for the engine's ([`encode`]).
    memo: FxHashMap<ExprId, Expr>,
}

thread_local! {
    /// The caches' entries of a promoted question whose answer stands, until Meta's state is
    /// writable again ([`MetaTiers::flush_kept`]).
    static KEPT: RefCell<Option<Box<MetaTiers>>> = const { RefCell::new(None) };
    /// The caches before Meta answered the question the shadow redoes ([`MetaTiers::redo`]).
    static BEFORE: RefCell<Option<Box<MetaTiers>>> = const { RefCell::new(None) };
}

impl MetaTiers {
    /// Meta's caches as a question in `m` finds them.
    pub(crate) fn of(m: &MetaM<'_>) -> Box<MetaTiers> {
        use lean_types::lean::meta::basic::{CacheApi as _, StateApi as _};
        Box::new(MetaTiers {
            infer: m.with_state(|s| s.cache().infer_type().clone()),
            pending_infer: Vec::new(),
            fun_info: m.with_state(|s| s.cache().fun_info().clone()),
            pending_fun_info: Vec::new(),
            memo: FxHashMap::default(),
        })
    }

    /// Runs `f`, the shadow redoing a question, from `before`, Meta's caches before Meta answered
    /// it ([`MetaTiers::question`]): the engine's names are compared with Meta's from there. The
    /// questions Meta's answer asked have redone theirs by then.
    pub(crate) fn redo<T>(before: Box<MetaTiers>, f: impl FnOnce() -> T) -> T {
        BEFORE.with(|b| *b.borrow_mut() = Some(before));
        let r = f();
        BEFORE.with(|b| b.borrow_mut().take());
        r
    }

    /// The caches a question starts from: as Meta's were before it answered a question the shadow
    /// redoes, else as they are.
    pub(crate) fn question(m: &MetaM<'_>) -> Box<MetaTiers> {
        BEFORE
            .with(|b| b.borrow_mut().take())
            .unwrap_or_else(|| MetaTiers::of(m))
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
            crate::meta::whnf_memo::log_insert(
                crate::meta::imports::CACHE_FUN_INFO,
                key.as_obj(),
                info.as_obj(),
            );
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
            crate::meta::whnf_memo::log_insert(
                crate::meta::imports::CACHE_INFER_TYPE,
                key.as_obj(),
                ty.as_obj(),
            );
            crate::meta::imports::modify_meta_cache_field(
                m,
                crate::meta::imports::CACHE_INFER_TYPE,
                |c: lean_types::lean::data::persistent_hash_map::PersistentHashMap<
                    ExprConfigCacheKey,
                    Expr,
                >| c.insert(key, ty),
            );
        }
    }
}

/// The key Meta's caches file a result under in the current configuration (`configKey`, a
/// matcher's reduction marked by its `canUnfold` predicate).
pub(super) fn config_key(ctx: &MetaCtx) -> u64 {
    use slean_meta_arena::ArenaCtx as _;
    ctx.config().lean_key() | (ctx.at_matcher as u64) << 23
}

/// Lean's term for `e` (the question's decoder lent to the resolutions' tiers while the engine
/// runs: a decoded term is its object), `None` for one with the checker's own variables.
fn lean_term(
    chk: &slean_meta_arena::Checker<'_, MetaCtx>,
    e: ExprId,
    memo: &mut FxHashMap<ExprId, Expr>,
) -> Option<Expr> {
    let dec = chk
        .ctx
        .synth_seed
        .as_ref()
        .and_then(|s| s.lean.as_ref())
        .and_then(|l| l.dec.as_ref());
    encode(chk, dec, e, memo)
}

/// `checkInferTypeCache e`'s lookup: whether Meta's cache, as the question found it, holds `e`
/// in the current configuration. A term with the checker's own variables is not there (Meta's
/// telescopes make fresh ones).
pub(super) fn lean_infer_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx>,
    e: ExprId,
) -> bool {
    let Some(mut t) = chk.ctx.meta_tiers.take() else {
        return false;
    };
    let found = lean_term(chk, e, &mut t.memo).is_some_and(|x| {
        t.infer
            .contains(&ExprConfigCacheKey::mk(x, config_key(&chk.ctx)))
    });
    chk.ctx.meta_tiers = Some(t);
    found
}

/// `modifyInferTypeCache (·.insert key ty)`: filed with the question's answer.
pub(super) fn lean_infer_insert(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx>,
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

/// `checkFunInfoCache`'s lookup: whether Meta's cache, as the question found it, holds `f` with
/// `n` arguments in the current configuration.
pub(super) fn lean_fun_info_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx>,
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
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx>,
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
