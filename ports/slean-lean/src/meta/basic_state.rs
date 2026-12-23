//! Port of part of Lean v4.37.0's `src/Lean/Meta/Basic.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the state helpers of `MetaM` (the cache and its parts,
//! the diagnostics counters, the postponed universe constraints), the cache keys and the
//! configuration keys.

#![forbid(unsafe_code)]

use crate::core::rt::core_m::CoreOps as _;
use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::basic::{
    Cache, CacheApi as _, ConfigWithKeyApi as _, ContextApi as _, Diagnostics, DiagnosticsApi as _,
    InfoCacheKey, InfoCacheKeyApi as _, PostponedEntry, State, StateApi as _,
};
use lean_types::prelude::*;
use slean_meta_arena::Counted;
use slean_rt::containers::PersistentHashMapExt as _;

type Counter = PersistentHashMap<Name, Nat>;

/// `(← read).configKey` (`Context.configKey`: the keyed configuration's key).
fn config_key(m: &MetaM<'_>) -> u64 {
    m.ctx().keyed_config().key()
}

/// `modifyCache f`.
pub fn modify_cache(m: &mut MetaM<'_>, f: impl FnOnce(Cache) -> Cache) {
    m.state().update(|s: State| s.update_cache(f));
}

/// `resetSynthInstanceCache`: the environment's cached synthesis results go, then the cache's.
pub fn reset_synth_instance_cache(m: &mut MetaM<'_>) {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    m.inner_mut().state().update(|s| {
        let env = lean_types::lean::core_m::StateApi::env(&s)
            .clone()
            .with_synth_cache_raw_q(lean_types::Option::none());
        s.with_env(env)
    });

    // `{}` of the cache's `synthInstance` field: an empty map up to v4.36, a `SynthInstanceCache`
    // structure (`raw`, `shared`) in v4.37, so it is read off the compiled `default : Cache`. An empty
    // map there crashed compiled `findCachedResult?` after `#eval`'s Repr-deriving retry.
    let empty = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT // spec 036 FR4 (v4.37 empty cache)
        .get()
        .synth_instance()
        .clone();
    modify_cache(m, |c| c.with_synth_instance(empty));
}

/// `modifyDiag f`: only when diagnostics are enabled.
pub fn modify_diag(m: &mut MetaM<'_>, f: impl FnOnce(Diagnostics) -> Diagnostics) {
    if !m.inner().is_diagnostics_enabled() {
        return;
    }
    m.state().update(|s: State| s.update_diag(f));
}

/// `counter.insert declName (counter.find? declName + 1, or 1)`.
fn bump(counter: &Obj, decl_name: Name) -> Obj {
    let c: Counter = Value::from_obj(counter.clone());
    let n = match c.find(&decl_name) {
        Some(n) => n.add(&Nat::small(1)),
        None => Nat::small(1),
    };
    c.insert(decl_name, n).into_obj()
}

/// `recordUnfold declName`.
pub fn record_unfold(m: &mut MetaM<'_>, decl_name: Name) {
    modify_diag(m, |d| {
        let c = bump(d.unfold_counter(), decl_name);
        d.with_unfold_counter(c)
    });
}

/// `recordUnfoldAxiom declName`.
pub fn record_unfold_axiom(m: &mut MetaM<'_>, decl_name: Name) {
    modify_diag(m, |d| {
        let c = bump(d.unfold_axiom_counter(), decl_name);
        d.with_unfold_axiom_counter(c)
    });
}

/// `recordDefEqHeuristic declName`.
fn record_def_eq_heuristic(m: &mut MetaM<'_>, decl_name: Name) {
    modify_diag(m, |d| {
        let c = bump(d.heuristic_counter(), decl_name);
        d.with_heuristic_counter(c)
    });
}

/// Adds what a native question counted to Meta's counters.
pub(crate) fn record_counts(m: &mut MetaM<'_>, counts: Vec<(Counted, Name, u64)>) {
    for (what, n, count) in counts {
        for _ in 0..count {
            match what {
                Counted::Unfold => record_unfold(m, n.clone()),
                Counted::DefEqHeuristic => record_def_eq_heuristic(m, n.clone()),
            }
        }
    }
}

/// `recordSynthPendingFailure ty`: with diagnostics on, the type's message (with its full context,
/// since type class resolution changes metavariable and local contexts) recorded once. `shown` is
/// what the message prints: `ty`, or for a failure the native engine met, `ty` as the search's
/// metavariable context instantiated it then (spec 023 FR105).
pub fn record_synth_pending_failure(m: &mut MetaM<'_>, ty: Expr, shown: &Expr) -> MetaResult<()> {
    use lean_types::lean::message::MessageData;
    if !m.inner().is_diagnostics_enabled() {
        return Ok(());
    }
    let failures: PersistentHashMap<Expr, MessageData> = {
        use lean_types::lean::meta::basic::StateApi as _;
        let d = m.state().diag().clone();
        Value::from_obj(d.synth_pending_failures().clone())
    };
    if failures.contains(&ty) {
        return Ok(());
    }
    let msg = crate::core::rt::trace::TraceM::add_message_context(
        m,
        crate::m!(crate::core::rt::message::of_expr(shown)),
    )?;
    modify_diag(m, |d| {
        let f: PersistentHashMap<Expr, MessageData> =
            Value::from_obj(d.synth_pending_failures().clone());
        d.with_synth_pending_failures(f.insert(ty, msg).into_obj())
    });
    Ok(())
}

/// `recordInstance declName`.
pub fn record_instance(m: &mut MetaM<'_>, decl_name: Name) {
    modify_diag(m, |d| {
        let c = bump(d.instance_counter(), decl_name);
        d.with_instance_counter(c)
    });
}

/// `setPostponed postponed`.
pub fn set_postponed(m: &mut MetaM<'_>, postponed: PersistentArray<PostponedEntry>) {
    m.state().update(|s: State| s.with_postponed(postponed));
}

/// `mkInfoCacheKey expr nargs?`.
pub fn mk_info_cache_key(
    m: &MetaM<'_>,
    expr: Expr,
    nargs_q: lean_types::Option<Nat>,
) -> InfoCacheKey {
    InfoCacheKey::mk(config_key(m), expr, nargs_q)
}

// ---------------------------------------------------------------------------------------------
// Saved states

use lean_types::lean::meta::basic::SavedState;

/// `saveState`: `{ core := ← Core.saveState, meta := ← get }`.
pub fn save_state(m: &mut MetaM<'_>) -> MetaResult<SavedState> {
    let core = crate::env::core_m_ops::save_state(m.core_mut())?;
    let meta = m.with_state(|s: &State| s.clone());
    Ok(SavedState::mk(core, meta))
}

/// `SynthInstanceCache.rollBack c env`: entries whose recorded stamps are past `env`'s
/// (`baseTrackedGen > env.trackedGen`, `baseChangeLogPos > env.declChangeLog.size`, or
/// `baseConstGen > env.constGen`) dropped from both tiers of `c` (`raw` and `shared`). The buckets
/// are filtered in place: a key left with none is erased, and an unchanged key is not rewritten.
pub fn synth_instance_cache_roll_back(
    c: lean_types::lean::meta::basic::SynthInstanceCache,
    env: &lean_types::lean::environment::LeanEnvironment,
) -> lean_types::lean::meta::basic::SynthInstanceCache {
    use lean_types::lean::core_m::{RecordedDeps, RecordedDepsApi as _};
    use lean_types::lean::environment::{DeclChangeLogApi as _, LeanEnvironmentApi as _};
    use lean_types::lean::meta::basic::{
        SynthInstanceCacheApi as _, SynthInstanceCacheEntryApi as _,
        SynthInstanceSharedEntryApi as _,
    };
    let tracked_gen = crate::env::environment::tracked_gen(env);
    let change_log_size = env.decl_change_log().size().clone();
    let const_gen = env.const_gen().clone();
    let valid = |d: &RecordedDeps| {
        *d.base_tracked_gen() <= tracked_gen
            && *d.base_change_log_pos() <= change_log_size
            && *d.base_const_gen() <= const_gen
    };
    fn roll_back_entries<E: lean_obj::Value + Clone>(
        m: PersistentHashMap<
            lean_types::lean::meta::basic::SynthInstanceCacheKey,
            lean_types::List<E>,
        >,
        keep: impl Fn(&E) -> bool,
    ) -> PersistentHashMap<lean_types::lean::meta::basic::SynthInstanceCacheKey, lean_types::List<E>>
    {
        m.foldl(m.clone(), |acc, key, entries| {
            let kept: Vec<E> = entries.iter().filter(|e| keep(e)).cloned().collect();
            if kept.is_empty() {
                acc.erase(key)
            } else if kept.len() == entries.iter().count() {
                acc
            } else {
                acc.insert(key.clone(), lean_types::List::from_vec(kept))
            }
        })
    }
    let raw = roll_back_entries(c.raw().clone(), |e| valid(e.deps()));
    let shared = roll_back_entries(c.shared().clone(), |e| {
        valid(e.to_synth_instance_cache_entry().deps())
    });
    lean_types::lean::meta::basic::SynthInstanceCache::mk(raw, shared)
}

/// `SavedState.restore b`: the core state, then the metavariable context, zeta-delta set and
/// postponed constraints. The cache stays, except type class resolution's: taken back from `b`
/// when the restored environment is newer, rolled back when the environment's stamps went back.
pub fn saved_state_restore(m: &mut MetaM<'_>, b: &SavedState) -> MetaResult<()> {
    {
        use lean_types::lean::core_m::SavedStateApi as CoreSavedStateApi;
        use lean_types::lean::core_m::StateApi as _;
        use lean_types::lean::environment::{DeclChangeLogApi as _, LeanEnvironmentApi as _};
        let env = m.env();
        let restored =
            lean_types::lean::core_m::StateApi::env(CoreSavedStateApi::to_state(b.core())).clone();
        let stamps_rolled_back = crate::env::environment::tracked_gen(&env)
            != crate::env::environment::tracked_gen(&restored)
            || env.decl_change_log().size() != restored.decl_change_log().size()
            || env.const_gen() != restored.const_gen();
        crate::env::core_m_ops::saved_state_restore(m.core_mut(), b.core())?;
        let recording = env.recording_const_gen().clone();
        m.core_mut().state().update(|s| {
            let e = crate::env::environment::raise_recording_const_gen(
                lean_types::lean::core_m::StateApi::env(&s).clone(),
                recording,
            );
            s.with_env(e)
        });
        let bm = b.meta().clone();
        let newer = restored.const_gen() > env.const_gen();
        m.state().update(|s: State| {
            let cache = if newer {
                s.cache()
                    .clone()
                    .with_synth_instance(bm.cache().synth_instance().clone())
            } else if stamps_rolled_back {
                let rolled =
                    synth_instance_cache_roll_back(s.cache().synth_instance().clone(), &restored);
                s.cache().clone().with_synth_instance(rolled)
            } else {
                s.cache().clone()
            };
            s.with_mctx(bm.mctx().clone())
                .with_zeta_delta_f_var_ids(bm.zeta_delta_f_var_ids().clone())
                .with_postponed(bm.postponed().clone())
                .with_cache(cache)
        });
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------
// The unfolding cache

/// `unfoldCacheLimit`: the entries of each generation of `UnfoldCache`.
pub const UNFOLD_CACHE_LIMIT: usize = 1024;

type PersistentExprStructMap = PersistentHashMap<lean_types::lean::expr::ExprStructEq, Expr>;

/// `UnfoldCache.insert c k v`: into `new`; a full `new` becomes `old` (the previous `old`
/// dropped) and a new generation starts with the entry.
pub fn unfold_cache_insert(
    c: lean_types::lean::meta::basic::UnfoldCache,
    k: lean_types::lean::expr::ExprStructEq,
    v: Expr,
) -> lean_types::lean::meta::basic::UnfoldCache {
    use lean_types::lean::meta::basic::{UnfoldCache, UnfoldCacheApi as _};
    let size = c.new_size().to_u64().map_or(usize::MAX, |n| n as usize);
    if size < UNFOLD_CACHE_LIMIT {
        let new = PersistentExprStructMap::from_obj(c.new().clone()).insert(k, v);
        c.with_new(new.into_obj())
            .with_new_size(Nat::small(size + 1))
    } else {
        let new = PersistentExprStructMap::empty().insert(k, v);
        UnfoldCache::mk(new.into_obj(), c.new().clone(), Nat::small(1))
    }
}

/// `UnfoldCache` lookups: `new`'s entry, else `old`'s (`deltaBetaCached`).
pub fn unfold_cache_find(
    c: &lean_types::lean::meta::basic::UnfoldCache,
    k: &lean_types::lean::expr::ExprStructEq,
) -> (Option<Expr>, Option<Expr>) {
    use lean_types::lean::meta::basic::UnfoldCacheApi as _;
    let new = PersistentExprStructMap::cast_ref(c.new()).find(k).cloned();
    if new.is_some() {
        return (new, None);
    }
    (
        None,
        PersistentExprStructMap::cast_ref(c.old()).find(k).cloned(),
    )
}

// ---------------------------------------------------------------------------------------------
// Configuration keys

use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::meta::basic::{Config, ConfigWithKey};

/// `Config.toKey c`: the configuration's flags packed into a `UInt64`.
pub fn config_to_key(c: &Config) -> u64 {
    let b = |v: bool| v as u64;
    let key = (c.transparency() as u64)
        | (b(c.fo_approx()) << 3)
        | (b(c.ctx_approx()) << 4)
        | (b(c.quasi_pattern_approx()) << 5)
        | (b(c.const_approx()) << 6)
        | (b(c.is_def_eq_stuck_ex()) << 7)
        | (b(c.unification_hints()) << 8)
        | (b(c.proof_irrelevance()) << 9)
        | (b(c.assign_synthetic_opaque()) << 10)
        | (b(c.offset_cnstrs()) << 11)
        | (b(c.iota()) << 12)
        | (b(c.beta()) << 13)
        | (b(c.zeta()) << 14)
        | (b(c.zeta_delta()) << 15)
        | (b(c.univ_approx()) << 16)
        | ((c.eta_struct() as u64) << 17)
        | ((c.proj() as u64) << 19)
        | (b(c.zeta_have()) << 21)
        | (b(c.zeta_unused()) << 22)
        | (b(c.string_lit_to_ctor()) << 24)
        | b(c.can_unfold_predicate_config()) << 23;
    key
}

/// `c.setTransparency transparency` on a keyed configuration: the low three bits of the key.
pub fn config_with_key_set_transparency(
    transparency: TransparencyMode,
    c: &ConfigWithKey,
) -> ConfigWithKey {
    ConfigWithKey::mk(
        c.config().clone().with_transparency(transparency),
        ((c.key() >> 3) << 3) | transparency as u64,
    )
}

/// The compiled entries.
pub mod exports {
    #[lean_obj::lean_export("Lean.Meta.UnfoldCache.insert")]
    pub fn unfold_cache_insert(
        c: lean_types::lean::meta::basic::UnfoldCache,
        k: lean_types::lean::expr::ExprStructEq,
        v: lean_types::lean::expr::Expr,
    ) -> lean_types::lean::meta::basic::UnfoldCache {
        super::unfold_cache_insert(c, k, v)
    }
    #[lean_obj::lean_export("Lean.Meta.unfoldCacheLimit", module = "Lean.Meta.Basic")]
    pub fn unfold_cache_limit() -> lean_obj::Nat {
        lean_obj::Nat::small(super::UNFOLD_CACHE_LIMIT)
    }

    pub fn record_synth_pending_failure(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<()> {
        super::record_synth_pending_failure(m, ty.clone(), &ty)
    }

    #[lean_obj::lean_export("Lean.Meta.saveState", boxed, red_arg(x1 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn save_state(m: &mut MetaM<'_>) -> MetaResult<SavedState> {
        super::save_state(m)
    }
    #[lean_obj::lean_export("Lean.Meta.SavedState.restore", boxed, red_arg(x0, x2 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn saved_state_restore(m: &mut MetaM<'_>, b: SavedState) -> MetaResult<()> {
        super::saved_state_restore(m, &b)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.Config.toKey", boxed)]
    pub fn config_to_key(c: &Config) -> u64 {
        super::config_to_key(c)
    }
    /// `{ config := c }`, the key its default `c.toKey`.
    #[lean_obj::lean_export("Lean.Meta.Config.toConfigWithKey")]
    pub fn config_to_config_with_key(c: Config) -> ConfigWithKey {
        let k = super::config_to_key(&c);
        ConfigWithKey::mk(c, k)
    }
    #[lean_obj::lean_export("Lean.Meta.ConfigWithKey.setTransparency", boxed, repr(x0 = u8))]
    pub fn config_with_key_set_transparency(
        transparency: TransparencyMode,
        c: ConfigWithKey,
    ) -> ConfigWithKey {
        super::config_with_key_set_transparency(transparency, &c)
    }
    #[lean_obj::lean_export("Lean.Meta.Context.config", boxed)]
    pub fn context_config(c: &lean_types::lean::meta::basic::Context) -> Config {
        c.keyed_config().config().clone()
    }
    pub fn param_info_is_implicit(p: &lean_types::lean::meta::basic::ParamInfo) -> bool {
        use lean_types::lean::meta::basic::ParamInfoApi as _;
        p.binder_info() == lean_types::lean::expr::BinderInfo::Implicit
    }
    #[lean_obj::lean_export("Lean.Meta.ParamInfo.isInstImplicit", boxed)]
    pub fn param_info_is_inst_implicit(p: &lean_types::lean::meta::basic::ParamInfo) -> bool {
        use lean_types::lean::meta::basic::ParamInfoApi as _;
        p.binder_info() == lean_types::lean::expr::BinderInfo::InstImplicit
    }
    #[lean_obj::lean_export("Lean.Meta.ParamInfo.isExplicit", boxed)]
    pub fn param_info_is_explicit(p: &lean_types::lean::meta::basic::ParamInfo) -> bool {
        use lean_types::lean::meta::basic::ParamInfoApi as _;
        p.binder_info() == lean_types::lean::expr::BinderInfo::Default
    }
    #[lean_obj::lean_export("Lean.Meta.AbstractMVarsResult.numMVars", boxed)]
    pub fn abstract_mvars_result_num_mvars(
        r: &lean_types::lean::meta::basic::AbstractMVarsResult,
    ) -> Nat {
        use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
        Nat::from_u64(r.mvars().len() as u64)
    }
    use super::*;

    fn apply(f: &Obj, x: Obj) -> Obj {
        Closure::from_obj(f.clone()).into_apply(vec![x])
    }

    pub fn modify_cache(m: &mut MetaM<'_>, f: Obj) -> MetaResult<()> {
        super::modify_cache(m, |c| Cache::from_obj(apply(&f, c.into_obj())));
        Ok(())
    }
    #[lean_obj::lean_export("Lean.Meta.resetSynthInstanceCache", boxed, red_arg(x1 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn reset_synth_instance_cache(m: &mut MetaM<'_>) -> MetaResult<()> {
        super::reset_synth_instance_cache(m);
        Ok(())
    }
    pub fn record_unfold(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
        super::record_unfold(m, decl_name);
        Ok(())
    }
    pub fn record_instance(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
        super::record_instance(m, decl_name);
        Ok(())
    }
    pub fn set_postponed(
        m: &mut MetaM<'_>,
        postponed: PersistentArray<PostponedEntry>,
    ) -> MetaResult<()> {
        super::set_postponed(m, postponed);
        Ok(())
    }
}
