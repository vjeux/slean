//! Meta's own caches as a promoted question finds them, and what the question adds to them (spec
//! 027 FR17, FR43): `Meta.Cache.inferType` (`checkInferTypeCache`, Lean v4.37.0
//! `src/Lean/Meta/InferType.lean`; a `BudgetedCache`), `Meta.Cache.funInfo` (`checkFunInfoCache`,
//! `src/Lean/Meta/FunInfo.lean`) and `Meta.Cache.whnf` (`cached?` and `cache`, `whnfImp` in
//! `src/Lean/Meta/WHNF.lean`). The engine goes by them where its own answer could be another:
//! - a telescope takes the generator's names (`mkFreshFVarId`) when Meta computes it, on a miss of
//!   those caches, and so does the engine's, in an inference question;
//! - a closed term with universe metavariables keeps its first `whnf` whatever is assigned since;
//! - an answer that read what no key holds, an option or a custom `canUnfold?` predicate, stays
//!   whatever that is since ([`UnkeyedReads`](slean_meta_arena::ctx::UnkeyedReads));
//! - under `diagnostics`, an unfolding is counted once, on a miss.

use super::*;
use crate::data::data::budgeted_cache::{self as budgeted, BudgetedBEq, Found};
use lean_types::lean::data::budgeted_cache::BudgetedCache;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::meta::basic::{ExprConfigCacheKey, FunInfo, InfoCacheKey};
use slean_leanobj::abi::{heartbeats, set_heartbeats};
use slean_rt::containers::PersistentHashMapExt;
use slean_rt::containers::key::{Key, KeyOps, Static};
use slean_rt::containers::phash_map::raw;
use std::rc::Rc;

/// One of Meta's caches.
trait MetaCache<K, V>: Value {
    /// The entry for `k`, and whether the lookup took one out (`BudgetedCache.find?`'s `onEvict`).
    fn find(&mut self, k: &K) -> (Option<V>, bool);
    /// `insert k v`, its comparisons counted by `filing`.
    fn insert(self, filing: &Filing<'_, K>, k: K, v: V) -> Self;
}

impl<K: Key, V: Value + Clone> MetaCache<K, V> for PersistentHashMap<K, V> {
    fn find(&mut self, k: &K) -> (Option<V>, bool) {
        (PersistentHashMapExt::find(self, k).cloned(), false)
    }

    fn insert(self, filing: &Filing<'_, K>, k: K, v: V) -> Self {
        let h = filing.hash(k.as_obj());
        let c = raw::insert_aux(filing, self.into_obj(), h, 1, k.into_obj(), v.into_obj());
        PersistentHashMap::from_obj(c)
    }
}

impl<K: Key + BudgetedBEq, V: Value + Clone> MetaCache<K, V> for BudgetedCache<K, V> {
    fn find(&mut self, k: &K) -> (Option<V>, bool) {
        match budgeted::find(self, k, budgeted::DEFAULT_BUDGET) {
            Found::Hit(v) => (Some(v), false),
            Found::Miss => (None, false),
            Found::Evicted(c) => {
                *self = c;
                (None, true)
            }
        }
    }

    /// The keys are compared by their hashes alone.
    fn insert(self, _filing: &Filing<'_, K>, k: K, v: V) -> Self {
        budgeted::insert(self, k, v)
    }
}

/// One of Meta's caches as the question found it, and the entries the question adds, in order. The
/// engine finds both by its own key `E`, as its own answer `R`.
struct Tier<C, K, V, E, R> {
    meta: C,
    /// The keys whose lookup took an entry out of `meta`.
    evicting: Vec<K>,
    filed: Vec<(K, V, E)>,
    known: FxHashMap<E, R>,
}

impl<C: MetaCache<K, V>, K: Key, V: Value, E: Eq + std::hash::Hash + Copy, R: Clone>
    Tier<C, K, V, E, R>
{
    fn of(meta: C) -> Self {
        Tier {
            meta,
            evicting: Vec::new(),
            filed: Vec::new(),
            known: FxHashMap::default(),
        }
    }

    /// Meta's entry for `k`.
    fn find(&mut self, k: K) -> Option<V> {
        let (v, evicts) = self.meta.find(&k);
        if evicts {
            self.evicting.push(k);
        }
        v
    }

    fn file(&mut self, k: K, v: V, e: E, r: R) {
        self.filed.push((k, v, e));
        self.known.insert(e, r);
    }

    /// Forgets the entries added past the first `n`.
    fn truncate(&mut self, n: u32) {
        for (_, _, e) in self.filed.drain(n as usize..) {
            self.known.remove(&e);
        }
    }

    /// Files the entries in Meta's cache, the field `field` of `Meta.Cache`: the question's
    /// reference to it goes first, or each insertion would copy.
    fn flush(self, m: &mut MetaM<'_>, field: usize, room: &Cell<u64>) {
        let Tier {
            meta,
            evicting,
            filed,
            ..
        } = self;
        drop(meta);
        if filed.is_empty() && evicting.is_empty() {
            return;
        }
        let filing = Filing::<K>(room, std::marker::PhantomData);
        crate::meta::imports::modify_meta_cache_field(m, field, |mut c: C| {
            for k in &evicting {
                c.find(k);
            }
            for (k, v, _) in filed {
                if room.get() == 0 {
                    break;
                }
                c = c.insert(&filing, k, v);
            }
            c
        });
    }
}

/// The keys of a question's entries where they are filed. The heartbeats `Expr.eqv` counts while it
/// compares them come out of the room given, not of the thread's: Lean counts them in the question,
/// which they stop at its limit, and slean files after it. A loop whose terms grow by one symbol at
/// each step makes them many, since the 32-bit hashes of such terms repeat after some 30,000 steps.
struct Filing<'a, K>(&'a Cell<u64>, std::marker::PhantomData<fn() -> K>);

impl<K: Key> KeyOps for Filing<'_, K> {
    fn hash(&self, k: &Obj) -> u64 {
        Static::<K>::OPS.hash(k)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        let before = heartbeats();
        let r = Static::<K>::OPS.eq(a, b);
        let took = heartbeats().saturating_sub(before);
        self.0.set(self.0.get().saturating_sub(took));
        set_heartbeats(before);
        r
    }
}

/// The heartbeats a question in `m` may spend: the lower of its limit and a search's.
fn heartbeats_allowed(m: &MetaM<'_>) -> u64 {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let question = m.inner().ctx().to_cold().max_heartbeats().to_u64();
    let search = synth_shadow::synth_options(&m.inner().options()).max_heartbeats;
    [question, search]
        .into_iter()
        .flatten()
        .filter(|&n| n != 0)
        .min()
        .unwrap_or(u64::MAX)
}

/// The tier of the cache of terms `C`: by the configuration and the term.
type TermTier<C> = Tier<C, ExprConfigCacheKey, Expr, (u64, ExprId), ExprId>;

/// Meta's caches at the question's start, and the entries the question adds.
pub(crate) struct MetaTiers {
    /// `Meta.Cache.inferType`: each inference Meta's cache missed whose type has no metavariables.
    infer: TermTier<BudgetedCache<ExprConfigCacheKey, Expr>>,
    whnf: TermTier<PersistentHashMap<ExprConfigCacheKey, Expr>>,
    fun_info: Tier<
        PersistentHashMap<InfoCacheKey, FunInfo>,
        InfoCacheKey,
        FunInfo,
        (u64, ExprId, usize),
        Rc<slean_meta_arena::funinfo::FunInfo>,
    >,
    /// Whether the question follows the inference caches ([`ArenaCtx::follows_lean_caches`]):
    /// an inference question's telescopes take their names on those caches' misses.
    pub(crate) infer_follow: bool,
    /// Whether it follows the `funInfo` cache ([`ArenaCtx::follows_lean_fun_info`]).
    pub(crate) fun_info_follow: bool,
    /// Lean's terms for the engine's ([`encode`]).
    memo: FxHashMap<ExprId, Expr>,
}

thread_local! {
    /// The caches' entries of a promoted question whose answer stands, until Meta's state is
    /// writable again ([`MetaTiers::flush_kept`]).
    static KEPT: RefCell<Option<Box<MetaTiers>>> = const { RefCell::new(None) };
}

impl MetaTiers {
    /// Meta's caches as a question in `m` finds them, the inference caches followed when
    /// `infer_follow`, the `funInfo` cache when `fun_info_follow`.
    pub(crate) fn of(m: &MetaM<'_>, infer_follow: bool, fun_info_follow: bool) -> Box<MetaTiers> {
        use lean_types::lean::meta::basic::{CacheApi as _, StateApi as _};
        m.with_state(|s| {
            Box::new(MetaTiers {
                infer: Tier::of(s.cache().infer_type().clone()),
                whnf: Tier::of(s.cache().whnf().clone()),
                fun_info: Tier::of(s.cache().fun_info().clone()),
                infer_follow,
                fun_info_follow,
                memo: FxHashMap::default(),
            })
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
        use crate::meta::imports as im;
        let t = *self;
        let room = Cell::new(heartbeats_allowed(m));
        t.fun_info.flush(m, im::CACHE_FUN_INFO, &room);
        t.infer.flush(m, im::CACHE_INFER_TYPE, &room);
        t.whnf.flush(m, im::CACHE_WHNF, &room);
    }
}

/// The key Meta's caches file a result under in the current configuration (`configKey`, a
/// matcher's reduction marked by its `canUnfold` predicate).
pub(super) fn config_key(ctx: &MetaCtx<'_>) -> u64 {
    use slean_meta_arena::ArenaCtx as _;
    ctx.config().lean_key()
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

/// The entry for `e` in the current configuration of one of Meta's caches of terms, or the
/// question's own, as the engine's term: `None` for a term with the checker's own variables, which
/// is not there (Meta's telescopes make fresh ones), and for a result the decoder cannot express.
fn cached<C: MetaCache<ExprConfigCacheKey, Expr>>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    tier: fn(&mut MetaTiers) -> &mut TermTier<C>,
) -> Option<ExprId> {
    let mut t = chk.ctx.meta_tiers.take()?;
    let key = (config_key(&chk.ctx), e);
    let known = tier(&mut t).known.get(&key).copied();
    let r = known.or_else(|| {
        let x = lean_term(chk, e, &mut t.memo)?;
        let k = ExprConfigCacheKey::mk(x, key.0);
        let r = tier(&mut t).find(k)?;
        let r = chk.ctx.dec.expr(&mut chk.st, r.as_obj());
        tier(&mut t).known.insert(key, r);
        Some(r)
    });
    chk.ctx.meta_tiers = Some(t);
    r
}

/// Adds `e ↦ r` in the current configuration to one of Meta's caches of terms, with the question's
/// answer.
fn file<C: MetaCache<ExprConfigCacheKey, Expr>>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    r: ExprId,
    tier: fn(&mut MetaTiers) -> &mut TermTier<C>,
) {
    let Some(mut t) = chk.ctx.meta_tiers.take() else {
        return;
    };
    if let (Some(x), Some(y)) = (
        lean_term(chk, e, &mut t.memo),
        lean_term(chk, r, &mut t.memo),
    ) {
        let cfg = config_key(&chk.ctx);
        tier(&mut t).file(ExprConfigCacheKey::mk(x, cfg), y, (cfg, e), r);
    }
    chk.ctx.meta_tiers = Some(t);
}

/// `checkInferTypeCache e`'s lookup.
pub(super) fn lean_infer_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<ExprId> {
    cached(chk, e, |t| &mut t.infer)
}

/// `modifyInferTypeCache (·.insert key ty)`
pub(super) fn lean_infer_insert(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    ty: ExprId,
) {
    file(chk, e, ty, |t| &mut t.infer);
}

/// `cached? useCache e` (spec 027 FR43), for the closed term `e`; `None` under a custom
/// `canUnfold?` (`useWHNFCache` keeps nothing then; a matcher's discriminant is reduced without it).
pub(super) fn lean_whnf_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<ExprId> {
    if chk.ctx.custom_can_unfold() {
        return None;
    }
    cached(chk, e, |t| &mut t.whnf)
}

/// `cache useCache e r` (spec 027 FR43)
pub(super) fn lean_whnf_insert(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    r: ExprId,
) {
    if !chk.ctx.custom_can_unfold() {
        file(chk, e, r, |t| &mut t.whnf);
    }
}

/// Where what the question notes for Meta stands.
pub(super) fn lean_mark(
    chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
) -> slean_meta_arena::ctx::LeanMark {
    let (names, misses, _) = chk.ctx.arena.name_counter();
    slean_meta_arena::ctx::LeanMark {
        filed: chk.ctx.meta_tiers.as_ref().map_or([0; 3], |t| {
            [
                t.infer.filed.len() as u32,
                t.whnf.filed.len() as u32,
                t.fun_info.filed.len() as u32,
            ]
        }),
        noted: [
            chk.ctx.refused.borrow().len() as u32,
            chk.ctx.unfold_axioms.borrow().len() as u32,
        ],
        names: [names, misses],
        heartbeats: slean_leanobj::abi::heartbeats(),
    }
}

/// Drops what the question noted for Meta since `mark`, and a limit it ran into.
pub(super) fn lean_forget_since(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    mark: slean_meta_arena::ctx::LeanMark,
) {
    if let Some(t) = &mut chk.ctx.meta_tiers {
        t.infer.truncate(mark.filed[0]);
        t.whnf.truncate(mark.filed[1]);
        t.fun_info.truncate(mark.filed[2]);
    }
    let [warned, axioms] = mark.noted.map(|n| n as usize);
    chk.ctx.refused.borrow_mut().truncate(warned);
    chk.ctx.unfold_axioms.borrow_mut().truncate(axioms);
    chk.ctx.defeq_stop.set(None);
    chk.ctx.arena.rewind_names(mark.names);
    slean_leanobj::abi::set_heartbeats(mark.heartbeats);
    for (_, c) in &mut chk.ctx.cache_sets {
        c.forget_unkeyed();
    }
}

/// `checkFunInfoCache`'s lookup: Meta's information about `f` with `n` arguments in the current
/// configuration, as the engine's.
pub(super) fn lean_fun_info_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: ExprId,
    n: usize,
) -> Option<Rc<slean_meta_arena::funinfo::FunInfo>> {
    use lean_types::lean::meta::basic::InfoCacheKeyApi as _;
    let mut t = chk.ctx.meta_tiers.take()?;
    let key = (config_key(&chk.ctx), f, n);
    let known = t.fun_info.known.get(&key).cloned();
    let r = known.or_else(|| {
        let x = lean_term(chk, f, &mut t.memo)?;
        let k = InfoCacheKey::mk(key.0, x, nargs(n));
        let info = Rc::new(dec_fun_info(&t.fun_info.find(k)?)?);
        t.fun_info.known.insert(key, info.clone());
        Some(info)
    });
    chk.ctx.meta_tiers = Some(t);
    r
}

/// Meta's `FunInfo` as the engine's.
fn dec_fun_info(i: &FunInfo) -> Option<slean_meta_arena::funinfo::FunInfo> {
    use lean_types::lean::expr::BinderInfo as B;
    use lean_types::lean::meta::basic::{FunInfoApi as _, ParamInfoApi as _};
    let nats = |a: &lean_obj::LArray<lean_obj::Nat>| {
        a.iter()
            .map(|n| u32::try_from(n.to_u64()?).ok())
            .collect::<Option<Vec<u32>>>()
    };
    let params = i.param_info().iter().map(|p| {
        Some(slean_meta_arena::funinfo::FullParamInfo {
            info: slean_meta_arena::funinfo::ParamInfo {
                bi: match p.binder_info() {
                    B::Default => TBinderInfo::Default,
                    B::Implicit => TBinderInfo::Implicit,
                    B::StrictImplicit => TBinderInfo::StrictImplicit,
                    B::InstImplicit => TBinderInfo::InstImplicit,
                },
                is_prop: p.is_prop(),
                is_instance: p.is_instance(),
                ho_out: p.higher_order_out_param(),
                dep_ho_out: p.depends_on_higher_order_out_param(),
            },
            has_fwd_deps: p.has_fwd_deps(),
            back_deps: nats(p.back_deps())?,
            is_dec_inst: p.is_dec_inst(),
        })
    });
    Some(slean_meta_arena::funinfo::FunInfo {
        params: params.collect::<Option<_>>()?,
        result_deps: nats(i.result_deps())?,
        full: true,
        reads: slean_meta_arena::ctx::UnkeyedReads::ANY,
    })
}

/// `checkFunInfoCache`'s insertion of Meta's `FunInfo` for `f` with `n` arguments: filed with the
/// question's answer.
pub(super) fn lean_fun_info_insert(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: ExprId,
    n: usize,
    info: &Rc<slean_meta_arena::funinfo::FunInfo>,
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
        let cfg = config_key(&chk.ctx);
        t.fun_info.file(
            InfoCacheKey::mk(cfg, x, nargs(n)),
            FunInfo::mk(lean_obj::LArray::from_vec(params), nats(&info.result_deps)),
            (cfg, f, n),
            info.clone(),
        );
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
