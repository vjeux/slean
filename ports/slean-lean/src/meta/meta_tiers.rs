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
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::meta::basic::{
    ExprConfigCacheKey, ExprConfigCacheKeyApi, FunInfo, InfoCacheKey,
};
use slean_base::regions::Kept;
use slean_leanobj::abi::{heartbeats, set_heartbeats};
use slean_rt::containers::PersistentHashMapExt;
use slean_rt::containers::key::{Key, KeyOps, Static};
use slean_rt::containers::phash_map::raw;
use std::rc::Rc;

/// One of Meta's caches.
trait MetaCache<K, V>: Value + Clone {
    /// It holds one entry for each hash of a key: an insertion replaces the one that was there.
    const ONE_FOR_A_HASH: bool;
    /// What a look-up finds goes by the objects that a key is made of, too, not only by what it says.
    const BY_OBJECTS: bool;
    /// `{}`
    fn empty() -> Self;
    /// Whether the entry of `known`, a key with the hash of `k`, is the one for `k`; undefined where the lookup takes it out.
    /// `made`: whether `k` is a term that the question doesn't have ([`with_budget`]).
    fn answers(k: &K, known: &K, made: &dyn Fn() -> bool) -> LBool;
    /// The entry for `k`, and whether the lookup took one out (`BudgetedCache.find?`'s `onEvict`).
    fn find(&mut self, k: &K, made: &dyn Fn() -> bool) -> (Option<V>, bool);
    /// `insert k v`, its comparisons counted by `filing`.
    fn insert(self, filing: &Filing<'_, K>, k: K, v: V) -> Self;
    /// Whether that takes another key's entry out.
    fn replaces(&self, k: &K) -> bool;
}

impl<K: Key, V: Value + Clone> MetaCache<K, V> for PersistentHashMap<K, V> {
    const ONE_FOR_A_HASH: bool = false;
    const BY_OBJECTS: bool = false;

    fn empty() -> Self {
        PersistentHashMapExt::empty()
    }

    fn answers(k: &K, known: &K, _: &dyn Fn() -> bool) -> LBool {
        match Static::<K>::OPS.eq(known.as_obj(), k.as_obj()) {
            true => LBool::True,
            false => LBool::False,
        }
    }

    fn find(&mut self, k: &K, _: &dyn Fn() -> bool) -> (Option<V>, bool) {
        (PersistentHashMapExt::find(self, k).cloned(), false)
    }

    fn insert(self, filing: &Filing<'_, K>, k: K, v: V) -> Self {
        let h = filing.hash(k.as_obj());
        let c = raw::insert_aux(filing, self.into_obj(), h, 1, k.into_obj(), v.into_obj());
        PersistentHashMap::from_obj(c)
    }

    fn replaces(&self, _: &K) -> bool {
        false
    }
}

/// The steps that a comparison may take of a key that the question doesn't have with the cache's.
const STEPS_FOR_ONE_MADE: usize = 1024;

/// `compare` with the cache's budget. Where that runs out for a term that the question doesn't have (`made`), it's compared
/// further: Lean has such a term from a constant's type or value, whose parts are one object in the key and in the cache's, and
/// take nothing of the budget; the engine's are two. (Nor do they count: Lean doesn't take these steps.)
fn with_budget<T>(
    compare: impl Fn(usize) -> T,
    runs_out: impl Fn(&T) -> bool,
    made: &dyn Fn() -> bool,
) -> T {
    let r = compare(budgeted::DEFAULT_BUDGET);
    if !runs_out(&r) || !made() {
        return r;
    }
    let counted = heartbeats();
    let r = compare(STEPS_FOR_ONE_MADE);
    set_heartbeats(counted);
    r
}

impl<K: Key + BudgetedBEq, V: Value + Clone> MetaCache<K, V> for BudgetedCache<K, V> {
    const ONE_FOR_A_HASH: bool = true;
    /// (A comparison has a budget, and takes nothing of it for a part that's one object in both.)
    const BY_OBJECTS: bool = true;

    fn empty() -> Self {
        budgeted::empty()
    }

    fn answers(k: &K, known: &K, made: &dyn Fn() -> bool) -> LBool {
        let compare = |budget| k.budgeted_beq(known, budget);
        with_budget(compare, |r| *r == LBool::Undef, made)
    }

    fn find(&mut self, k: &K, made: &dyn Fn() -> bool) -> (Option<V>, bool) {
        let look = |budget| budgeted::find(self, k, budget);
        match with_budget(look, |r| matches!(r, Found::Evicted(_)), made) {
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

    fn replaces(&self, k: &K) -> bool {
        budgeted::has_hash(self, k)
    }
}

/// What a question does to one of Meta's caches.
enum Change<K, V> {
    /// `insert k v`
    Add(K, V),
    /// The lookup of `k` takes an entry out (`BudgetedCache.find?`'s `onEvict`).
    Evict(K),
}

/// One of Meta's caches as the question found it, and what the question does to it, in order. (What the
/// question has asked of it, the engine knows: [`slean_meta_arena::Facts`].)
struct Tier<C, K, V> {
    meta: C,
    changes: Vec<Change<K, V>>,
    /// The places in `changes` of the entries whose keys have a hash, where the question added some.
    places: FxHashMap<u64, Vec<u32>>,
    /// Whether an entry was lost since anybody asked ([`Tier::lost_one`]). (Only the `inferType` cache loses any.)
    lost: bool,
}

impl<C: MetaCache<K, V>, K: Key, V: Value + Clone> Tier<C, K, V> {
    fn of(meta: C) -> Self {
        Tier {
            meta,
            changes: Vec::new(),
            places: FxHashMap::default(),
            lost: false,
        }
    }

    /// Whether an entry went since this was asked last: for one with the same hash, or as a comparison used its budget up.
    fn lost_one(&mut self) -> bool {
        std::mem::take(&mut self.lost)
    }

    /// The entry for `k`: one that the question added, else Meta's. (`made`: [`MetaCache::answers`].)
    fn find(&mut self, k: K, made: &dyn Fn() -> bool) -> Option<V> {
        looked_up(|| self.compared(k, made))
    }

    fn compared(&mut self, k: K, made: &dyn Fn() -> bool) -> Option<V> {
        let added = match self.places.is_empty() {
            true => None,
            false => self.places.get_mut(&Static::<K>::OPS.hash(k.as_obj())),
        };
        if let Some(places) = added {
            for &i in places.iter() {
                let Change::Add(known, v) = &self.changes[i as usize] else {
                    unreachable!("an entry that was added")
                };
                match C::answers(&k, known, made) {
                    LBool::True => return Some(v.clone()),
                    LBool::False => {}
                    LBool::Undef => {
                        places.clear();
                        self.lost = true;
                        self.changes.push(Change::Evict(k));
                        return None;
                    }
                }
            }
            // (Meta's entry with this hash, if it had one, is replaced.)
            if C::ONE_FOR_A_HASH {
                return None;
            }
        }
        let (v, evicts) = self.meta.find(&k, made);
        if evicts {
            self.lost = true;
            self.changes.push(Change::Evict(k));
        }
        v
    }

    /// The question adds `k ↦ v`, which [`Tier::find`] didn't find.
    fn add(&mut self, k: K, v: V) {
        let hash = Static::<K>::OPS.hash(k.as_obj());
        let places = self.places.entry(hash).or_default();
        if C::ONE_FOR_A_HASH {
            self.lost |= !places.is_empty() || self.meta.replaces(&k);
            places.clear();
        }
        places.push(self.changes.len() as u32);
        self.changes.push(Change::Add(k, v));
    }

    /// Files the entries in Meta's cache, the field `field` of `Meta.Cache`: the question's
    /// reference to it goes first, or each insertion would copy.
    fn flush(&mut self, m: &mut MetaM<'_>, field: usize, room: &Cell<u64>) {
        if self.changes.is_empty() {
            return;
        }
        self.meta = C::empty();
        self.places.clear();
        let changes = std::mem::take(&mut self.changes);
        let filing = Filing::<K>(room, std::marker::PhantomData);
        crate::meta::imports::modify_meta_cache_field(m, field, |mut c: C| {
            for change in changes {
                if room.get() == 0 {
                    break;
                }
                match change {
                    Change::Add(k, v) => c = c.insert(&filing, k, v),
                    // (It ran out where the question asked, so it does here.)
                    Change::Evict(k) => _ = c.find(&k, &|| false),
                }
            }
            self.meta = c.clone();
            c
        });
    }

    /// Goes by `meta`, Meta's cache as code of Lean's left it: whether that is another one.
    fn take_up(&mut self, meta: &C) -> bool {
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

/// The tier of the cache of terms `C`: by the configuration and the term.
type TermTier<C> = Tier<C, ExprConfigCacheKey, Expr>;

/// Meta's caches at the question's start, and the entries the question adds.
pub(crate) struct MetaTiers {
    /// `Meta.Cache.inferType`: each inference Meta's cache missed whose type has no metavariables.
    infer: TermTier<BudgetedCache<ExprConfigCacheKey, Expr>>,
    whnf: TermTier<PersistentHashMap<ExprConfigCacheKey, Expr>>,
    fun_info: Tier<PersistentHashMap<InfoCacheKey, FunInfo>, InfoCacheKey, FunInfo>,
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

impl MetaTiers {
    /// The object to look `e` up by in a `C`, or to file its entry under: `None` for a term with the checker's own variables.
    fn key<C: MetaCache<ExprConfigCacheKey, Expr>>(
        &mut self,
        chk: &slean_meta_arena::Checker<'_, MetaCtx<'_>>,
        e: ExprId,
    ) -> Option<Expr> {
        match C::BY_OBJECTS {
            true => arena_codec::encode_own_key(chk, e),
            false => arena_codec::encode_key(chk, e, &mut self.keys),
        }
    }
}

/// The key Meta's caches file a result under in the current configuration (`configKey`, a
/// matcher's reduction marked by its `canUnfold` predicate).
pub(super) fn config_key(ctx: &MetaCtx<'_>) -> u64 {
    use slean_meta_arena::ArenaCtx as _;
    ctx.config().lean_key()
}

/// The entry for `e` in the current configuration of one of Meta's caches of terms, as the engine's term, whoever made it: the
/// question, one before it, or code of Lean's that it ran. A variable that the engine opened has the name there that Meta's has.
fn cached<C: MetaCache<ExprConfigCacheKey, Expr>>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    tier: fn(&mut MetaTiers) -> &mut TermTier<C>,
) -> Option<ExprId> {
    let mut t = chk.ctx.meta_tiers.take()?;
    let found = t.key::<C>(chk, e).and_then(|x| {
        let k = ExprConfigCacheKey::mk(x, config_key(&chk.ctx));
        let made = || !chk.ctx.dec.asked.borrow_mut().may_have(chk, e);
        tier(&mut t).find(k, &made)
    });
    let found = found.map(|r| super::simp_native::foreign::under_binders(chk, &r));
    if tier(&mut t).lost_one() {
        chk.type_lost();
    }
    chk.ctx.meta_tiers = Some(t);
    found
}

/// Adds `e ↦ r` in the current configuration to one of Meta's caches of terms, with the question's
/// answer: `false` for a term Lean has no object for, but for one of a variable of the checker's own.
fn file<C: MetaCache<ExprConfigCacheKey, Expr>>(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
    r: ExprId,
    tier: fn(&mut MetaTiers) -> &mut TermTier<C>,
) -> bool {
    let Some(mut t) = chk.ctx.meta_tiers.take() else {
        return false;
    };
    let key = t.key::<C>(chk, e);
    let entry = key.zip(encode(chk, r));
    let filed = entry.is_some();
    if let Some((x, y)) = entry {
        let k = ExprConfigCacheKey::mk(x, config_key(&chk.ctx));
        tier(&mut t).add(k, y);
        if tier(&mut t).lost_one() {
            chk.type_lost();
        }
    }
    chk.ctx.meta_tiers = Some(t);
    filed || chk.st.expr(e).has_own_fvar()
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
) -> bool {
    file(chk, e, ty, |t| &mut t.infer)
}

/// `useWHNFCache`'s test of the context: no predicate of the caller's for what unfolds (a matcher's discriminant is
/// reduced without it).
pub(super) fn keeps_whnf(ctx: &MetaCtx<'_>) -> bool {
    !ctx.custom_can_unfold()
}

/// `cached? useCache e` (spec 027 FR43), for the closed term `e` where Meta keeps it ([`keeps_whnf`]).
pub(super) fn lean_whnf_cached(
    chk: &mut slean_meta_arena::Checker<'_, MetaCtx<'_>>,
    e: ExprId,
) -> Option<ExprId> {
    cached(chk, e, |t| &mut t.whnf)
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
        // (This cache compares by what the terms say, whoever has them.)
        Some(Rc::new(dec_fun_info(&t.fun_info.find(k, &|| true)?)))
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
