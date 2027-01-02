//! Meta's own caches as a promoted question finds them, and what the question adds to them (spec
//! 027 FR17, FR43): `Meta.Cache.inferType` (`checkInferTypeCache`, Lean v4.36.0
//! `src/Lean/Meta/InferType.lean`), `Meta.Cache.funInfo` (`checkFunInfoCache`,
//! `src/Lean/Meta/FunInfo.lean`) and `Meta.Cache.whnf` (`cached?` and `cache`, `whnfImp` in
//! `src/Lean/Meta/WHNF.lean`). The engine goes by them where its own answer could be another:
//! - a telescope takes the generator's names (`mkFreshFVarId`) when Meta computes it, on a miss of
//!   those caches, and so does the engine's, in an inference question;
//! - a closed term with universe metavariables keeps its first `whnf` whatever is assigned since;
//! - an answer that read what no key holds, an option or a custom `canUnfold?` predicate, stays
//!   whatever that is since ([`UnkeyedReads`](slean_meta_arena::ctx::UnkeyedReads));
//! - under `diagnostics`, an unfolding is counted once, on a miss.

use super::*;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::meta::basic::{
    ExprConfigCacheKey, ExprConfigCacheKeyApi, FunInfo, InfoCacheKey,
};
use slean_base::regions::Kept;
use slean_leanobj::abi::{heartbeats, set_heartbeats};
use slean_rt::containers::key::{Key, KeyOps, Static};
use slean_rt::containers::phash_map::raw;
use slean_term::IdTable;
use std::rc::Rc;

/// One of Meta's caches as the question found it, and the entries the question adds, in order. (What the
/// question has asked of it, the engine knows: [`slean_meta_arena::Facts`].)
struct Tier<K, V> {
    meta: PersistentHashMap<K, V>,
    filed: Vec<(K, V)>,
    /// The places in `filed` by the keys' hashes, once there's one.
    places: Option<IdTable>,
}

impl<K: Key, V: Value> Tier<K, V> {
    fn of(meta: PersistentHashMap<K, V>) -> Self {
        Tier {
            meta,
            filed: Vec::new(),
            places: None,
        }
    }

    /// The entry for `k`: one that the question added, else Meta's.
    fn find(&self, k: &K) -> Option<&V> {
        looked_up(|| self.compared(k))
    }

    fn compared(&self, k: &K) -> Option<&V> {
        let ops = Static::<K>::OPS;
        let added = self.places.as_ref().and_then(|places| {
            let hash = ops.hash(k.as_obj());
            let is = |i: u32| {
                let known = self.filed[i as usize].0.as_obj();
                ops.hash(known) == hash && ops.eq(known, k.as_obj())
            };
            places.find_or_vacant(hash as u32, is).ok()
        });
        match added {
            Some(i) => Some(&self.filed[i as usize].1),
            None => self.meta.find(k),
        }
    }

    /// The question adds `k ↦ v`, which [`Tier::find`] didn't find.
    fn add(&mut self, k: K, v: V) {
        let hash = Static::<K>::OPS.hash(k.as_obj()) as u32;
        let places = self.places.get_or_insert_default();
        places.insert(hash, self.filed.len() as u32);
        self.filed.push((k, v));
    }

    /// Files the entries in Meta's cache, the field `field` of `Meta.Cache`: the question's
    /// reference to it goes first, or each insertion would copy.
    fn flush(&mut self, m: &mut MetaM<'_>, field: usize, room: &Cell<u64>) {
        if self.filed.is_empty() {
            return;
        }
        self.meta = PersistentHashMap::empty();
        self.places = None;
        let filed = std::mem::take(&mut self.filed);
        let ops = Filing::<K>(room, std::marker::PhantomData);
        crate::meta::imports::modify_meta_cache_field(m, field, |c: PersistentHashMap<K, V>| {
            let mut c = c.into_obj();
            for (k, v) in filed {
                if room.get() == 0 {
                    break;
                }
                let h = ops.hash(k.as_obj());
                c = raw::insert_aux(&ops, c, h, 1, k.into_obj(), v.into_obj());
            }
            self.meta = PersistentHashMap::from_obj(c);
            self.meta.clone()
        });
    }

    /// Goes by `meta`, Meta's cache as code of Lean's left it: whether that is another one.
    fn take_up(&mut self, meta: &PersistentHashMap<K, V>) -> bool {
        let other = !self.meta.as_obj().ptr_eq(meta.as_obj());
        if other {
            self.meta = meta.clone();
        }
        other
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
    let limits = question.into_iter().chain([search]);
    limits.filter(|&n| n != 0).min().unwrap_or(u64::MAX)
}

/// The tier of a cache of terms: by the configuration and the term.
type TermTier = Tier<ExprConfigCacheKey, Expr>;

/// Meta's caches at the question's start, and the entries the question adds.
pub(crate) struct MetaTiers {
    /// `Meta.Cache.inferType`: each inference Meta's cache missed whose type has no metavariables.
    infer: TermTier,
    whnf: TermTier,
    fun_info: Tier<InfoCacheKey, FunInfo>,
    /// What Meta's `isDefEq` caches had when the question started, and what it left there
    /// ([`def_eq_answers`]).
    pub(super) def_eq_had: [Option<u64>; 2],
    def_eq_left: [Option<Option<u64>>; 2],
    /// Meta's numbers after the question. An entry can have a variable that it opened: with the entries filed and its name
    /// free, another variable would get the name, and the entry would answer for that one.
    numbers: Numbers,
    /// Lean's terms that only keys are compared with ([`arena_codec::encode_key`]).
    keys: FxHashMap<ExprId, Expr>,
}

thread_local! {
    /// The caches' entries of a promoted question whose answer stands, until Meta's state is
    /// writable again ([`MetaTiers::flush_kept`]).
    static KEPT: RefCell<Option<Kept<Box<MetaTiers>>>> = const { RefCell::new(None) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { kept: none(KEPT) }
}

impl MetaTiers {
    /// Meta's caches as a question in `m` finds them.
    pub(crate) fn of(m: &MetaM<'_>) -> Box<MetaTiers> {
        use lean_types::lean::meta::basic::{CacheApi as _, StateApi as _};
        m.with_state(|s| {
            Box::new(MetaTiers {
                infer: Tier::of(s.cache().infer_type().clone()),
                whnf: Tier::of(s.cache().whnf().clone()),
                fun_info: Tier::of(s.cache().fun_info().clone()),
                def_eq_had: def_eq_answers::numbers(s),
                ..MetaTiers::empty()
            })
        })
    }

    /// Caches with nothing in them, whose entries go nowhere (`withFreshCache`).
    pub(super) fn empty() -> MetaTiers {
        use lean_types::lean::meta::basic::CacheApi as _;
        let none = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT.get();
        MetaTiers {
            infer: Tier::of(none.infer_type().clone()),
            whnf: Tier::of(none.whnf().clone()),
            fun_info: Tier::of(none.fun_info().clone()),
            def_eq_had: [None; 2],
            def_eq_left: [None; 2],
            numbers: Numbers::default(),
            keys: FxHashMap::default(),
        }
    }

    /// The question on `chk` ends: its tiers, with what it left in Meta's `isDefEq` caches, and Meta's numbers after it.
    pub(super) fn leave(
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    ) -> Option<Box<MetaTiers>> {
        let left = def_eq_answers::end(chk);
        let mut t = chk.ctx.meta_tiers.take()?;
        t.def_eq_left = left;
        t.numbers = Numbers::of(&chk.ctx.arena);
        Some(t)
    }

    /// Keeps `self` for [`MetaTiers::flush_kept`].
    pub(crate) fn keep(self: Box<Self>) {
        KEPT.with(|k| *k.borrow_mut() = Some(Kept::new(self)));
    }

    /// Drops what an earlier question kept and did not flush.
    pub(crate) fn drop_kept() {
        KEPT.with(|k| k.borrow_mut().take());
    }

    /// Files in Meta's caches, in `m`, what the kept question's inferences filed, and moves Meta's numbers past those it
    /// took: Lean keeps both whatever the answer (`SavedState.restore` restores no cache, `Core.restore` no name).
    pub(crate) fn flush_kept(m: &mut MetaM<'_>) {
        let kept = KEPT.with(|k| k.borrow_mut().take());
        if let Some(mut t) = kept.and_then(Kept::into_held) {
            advance(m, t.numbers.clone());
            t.file(m);
        }
    }

    /// Files in Meta's caches, in `m`, what the question's inferences filed: at its end, and before
    /// code of Lean's runs in the middle of it.
    pub(crate) fn file(&mut self, m: &mut MetaM<'_>) {
        use crate::meta::imports as im;
        let room = Cell::new(heartbeats_allowed(m));
        self.fun_info.flush(m, im::CACHE_FUN_INFO, &room);
        self.infer.flush(m, im::CACHE_INFER_TYPE, &room);
        self.whnf.flush(m, im::CACHE_WHNF, &room);
        def_eq_answers::write(m, std::mem::take(&mut self.def_eq_left));
    }

    /// Meta's caches as code of Lean's that the question ran left them, in `st`.
    pub(super) fn take_up(
        chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        st: &lean_types::lean::meta::basic::State,
    ) {
        use lean_types::lean::meta::basic::{CacheApi as _, StateApi as _};
        let Some(t) = &mut chk.ctx.meta_tiers else {
            return;
        };
        let infer = t.infer.take_up(st.cache().infer_type());
        let fun_info = t.fun_info.take_up(st.cache().fun_info());
        let whnf = t.whnf.take_up(st.cache().whnf());
        if infer || fun_info || whnf {
            chk.metas_changed();
        }
    }
}

/// The key Meta's caches file a result under in the current configuration (`configKey`, which in
/// v4.33.1 does not name a matcher's reduction: `canUnfold?` is the context's).
pub(super) fn config_key(ctx: &MetaCtx<'_>) -> u64 {
    use slean_meta_arena::ArenaCtx as _;
    let mut config = ctx.config();
    config.can_unfold_at_matcher = false;
    config.lean_key()
}

/// The entry for `e` in the current configuration of one of Meta's caches of terms, as the engine's term, whoever made it: the
/// question, one before it, or code of Lean's that it ran. A variable that the engine opened has the name there that Meta's has.
fn cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    tier: fn(&MetaTiers) -> &TermTier,
) -> Option<ExprId> {
    let mut t = chk.ctx.meta_tiers.take()?;
    let found = arena_codec::encode_key(chk, e, &mut t.keys).and_then(|x| {
        let k = ExprConfigCacheKey::mk(x, config_key(&chk.ctx));
        tier(&t).find(&k)
    });
    let found = found.map(|r| super::simp_native::foreign::under_binders(chk, r));
    chk.ctx.meta_tiers = Some(t);
    found
}

/// Adds `e ↦ r` in the current configuration to one of Meta's caches of terms, with the question's
/// answer: `false` for a term Lean has no object for, but for one of a variable of the checker's own.
fn file(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    r: ExprId,
    tier: fn(&mut MetaTiers) -> &mut TermTier,
) -> bool {
    let Some(mut t) = chk.ctx.meta_tiers.take() else {
        return false;
    };
    let key = arena_codec::encode_key(chk, e, &mut t.keys);
    let entry = key.zip(encode(chk, r));
    let filed = entry.is_some();
    if let Some((x, y)) = entry {
        let k = ExprConfigCacheKey::mk(x, config_key(&chk.ctx));
        tier(&mut t).add(k, y);
    }
    chk.ctx.meta_tiers = Some(t);
    filed || chk.st.expr(e).has_own_fvar()
}

/// `checkInferTypeCache e`'s lookup.
pub(super) fn lean_infer_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<ExprId> {
    cached(chk, e, |t| &t.infer)
}

/// `modifyInferTypeCache (·.insert key ty)`
pub(super) fn lean_infer_insert(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    ty: ExprId,
) -> bool {
    file(chk, e, ty, |t| &mut t.infer)
}

/// `useWHNFCache`'s test of the context: no `canUnfold?`, a matcher's reduction having one too
/// (`canUnfoldAtMatcher`).
pub(super) fn keeps_whnf(ctx: &MetaCtx<'_>) -> bool {
    !(ctx.custom_can_unfold() || ctx.acfg.can_unfold_at_matcher)
}

/// `cached? useCache e` (spec 027 FR43), for the closed term `e` where Meta keeps it ([`keeps_whnf`]).
pub(super) fn lean_whnf_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<ExprId> {
    cached(chk, e, |t| &t.whnf)
}

/// `cache useCache e r` (spec 027 FR43)
pub(super) fn lean_whnf_insert(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    r: ExprId,
) -> bool {
    file(chk, e, r, |t| &mut t.whnf)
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
    let found = arena_codec::encode_key(chk, f, &mut t.keys).and_then(|x| {
        let k = InfoCacheKey::mk(config_key(&chk.ctx), x, nargs(n));
        Some(Rc::new(dec_fun_info(t.fun_info.find(&k)?)))
    });
    chk.ctx.meta_tiers = Some(t);
    found
}

/// Meta's `FunInfo` as the engine's. (A position past a machine number, which a program can write, is no parameter's.)
pub(super) fn dec_fun_info(i: &FunInfo) -> slean_meta_arena::funinfo::FunInfo {
    use lean_types::lean::meta::basic::{FunInfoApi as _, ParamInfoApi as _};
    let nats = |a: &lean_obj::LArray<lean_obj::Nat>| {
        a.iter()
            .map(|n| {
                n.to_u64()
                    .map_or(u32::MAX, |n| u32::try_from(n).unwrap_or(u32::MAX))
            })
            .collect::<Vec<u32>>()
    };
    let params = i
        .param_info()
        .iter()
        .map(|p| slean_meta_arena::funinfo::FullParamInfo {
            info: slean_meta_arena::funinfo::ParamInfo {
                bi: slean_leanobj::form::binder_info(p.binder_info()),
                is_prop: p.is_prop(),
                is_instance: p.is_instance(),
                ho_out: p.higher_order_out_param(),
                dep_ho_out: p.depends_on_higher_order_out_param(),
            },
            has_fwd_deps: p.has_fwd_deps(),
            back_deps: nats(p.back_deps()),
            is_dec_inst: p.is_dec_inst(),
        });
    slean_meta_arena::funinfo::FunInfo {
        params: params.collect(),
        result_deps: nats(i.result_deps()),
        full: true,
    }
}

/// The engine's `FunInfo` as Meta's.
pub(super) fn enc_fun_info(info: &slean_meta_arena::funinfo::FunInfo) -> FunInfo {
    use lean_types::lean::expr::BinderInfo as B;
    use lean_types::lean::meta::basic::{FunInfoApi as _, ParamInfoApi as _};
    let nats = |v: &[u32]| {
        let nats = v.iter().map(|&i| lean_obj::Nat::small(i as usize));
        lean_obj::LArray::from_vec(nats.collect())
    };
    let params = info.params.iter().map(|p| {
        lean_types::lean::meta::basic::ParamInfo::mk(
            match p.info.bi {
                TBinderInfo::Default => B::Default,
                TBinderInfo::Implicit => B::Implicit,
                TBinderInfo::StrictImplicit => B::StrictImplicit,
                TBinderInfo::InstImplicit => B::InstImplicit,
            },
            p.has_fwd_deps,
            nats(&p.back_deps),
            p.info.is_prop,
            p.is_dec_inst,
            p.info.is_instance,
            p.info.ho_out,
            p.info.dep_ho_out,
        )
    });
    FunInfo::mk(
        lean_obj::LArray::from_vec(params.collect()),
        nats(&info.result_deps),
    )
}

/// `checkFunInfoCache`'s insertion of Meta's `FunInfo` for `f` with `n` arguments: filed with the
/// question's answer (`false`: Lean has no object for `f`, but for a variable of the checker's own).
pub(super) fn lean_fun_info_insert(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    f: ExprId,
    n: usize,
    info: &slean_meta_arena::funinfo::FunInfo,
) -> bool {
    use lean_types::lean::meta::basic::InfoCacheKeyApi as _;
    let Some(mut t) = chk.ctx.meta_tiers.take() else {
        return false;
    };
    let x = arena_codec::encode_key(chk, f, &mut t.keys);
    let filed = x.is_some();
    if let Some(x) = x {
        let k = InfoCacheKey::mk(config_key(&chk.ctx), x, nargs(n));
        t.fun_info.add(k, enc_fun_info(info));
    }
    chk.ctx.meta_tiers = Some(t);
    filed || chk.st.expr(f).has_own_fvar()
}

/// `maxArgs?`: `getFunInfo`'s `none` for `usize::MAX`.
fn nargs(n: usize) -> lean_types::Option<lean_obj::Nat> {
    if n == usize::MAX {
        lean_types::Option::none()
    } else {
        lean_types::Option::some(lean_obj::Nat::small(n))
    }
}
