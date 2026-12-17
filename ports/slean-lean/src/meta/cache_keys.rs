//! Lean/Meta/Basic.lean: the type class resolution state stored outside `Meta.State`:
//! `Environment.synthCache`/`setSynthCache` (the cache's persistent tier, tagged with the
//! environment's `trackedGen`) and `MetavarContext.synthNormMemo?`/`setSynthNormMemo` (the
//! free-variable normalization memo). The cache keys' derived `BEq`/`Hashable` instances stay with
//! lean-derive (never hand-port a derived instance).

use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::environment::{LeanEnvironment, LeanEnvironmentApi as _};
use lean_types::lean::meta::basic::{
    PersistentSynthInstanceCache, PersistentSynthInstanceCacheApi as _, SynthInstanceCacheEntry,
    SynthInstanceCacheKey, SynthNormClosureMemo,
};
use lean_types::lean::metavar_context::{
    MetavarContext, MetavarContextApi as _, SynthNormMemoSlot, SynthNormMemoSlotApi as _,
};
use lean_types::prelude::*;

type SynthInstanceCache =
    PersistentHashMap<SynthInstanceCacheKey, lean_types::List<SynthInstanceCacheEntry>>;

/// `Environment.synthCache env`: the persistent tier while it was recorded at the environment's
/// `trackedGen`, else empty.
pub fn environment_synth_cache(env: &LeanEnvironment) -> SynthInstanceCache {
    if let Some(v) = env.synth_cache_raw_q().get() {
        let c = PersistentSynthInstanceCache::from_obj(v.clone().into_obj());
        if *c.r#gen() == crate::env::environment::tracked_gen(env) {
            return c.entries().clone();
        }
    }
    slean_rt::containers::PersistentHashMapExt::empty()
}

/// `Environment.setSynthCache env c`: `c` tagged with the environment's `trackedGen`.
pub fn environment_set_synth_cache(env: LeanEnvironment, c: SynthInstanceCache) -> LeanEnvironment {
    let p = PersistentSynthInstanceCache::mk(crate::env::environment::tracked_gen(&env), c);
    let raw = lean_types::init::core::NonScalar::from_obj(p.into_obj());
    env.with_synth_cache_raw_q(lean_types::Option::from_option(Some(raw)))
}

/// `MetavarContext.synthNormMemo? mctx`.
pub fn metavar_context_synth_norm_memo_q(
    mctx: &MetavarContext,
) -> lean_types::Option<SynthNormClosureMemo> {
    lean_types::Option::from_option(
        mctx.synth_norm_memo()
            .raw_q()
            .get()
            .map(|v| SynthNormClosureMemo::from_obj(v.clone().into_obj())),
    )
}

/// `MetavarContext.setSynthNormMemo mctx memo`.
pub fn metavar_context_set_synth_norm_memo(
    mctx: MetavarContext,
    memo: SynthNormClosureMemo,
) -> MetavarContext {
    let raw = lean_types::init::core::NonScalar::from_obj(memo.into_obj());
    mctx.with_synth_norm_memo(SynthNormMemoSlot::mk(lean_types::Option::from_option(
        Some(raw),
    )))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Environment.synthCache", boxed)]
    pub fn environment_synth_cache(env: &LeanEnvironment) -> SynthInstanceCache {
        super::environment_synth_cache(env)
    }
    #[lean_obj::lean_export("Lean.Environment.setSynthCache")]
    pub fn environment_set_synth_cache(
        env: LeanEnvironment,
        c: SynthInstanceCache,
    ) -> LeanEnvironment {
        super::environment_set_synth_cache(env, c)
    }
    #[lean_obj::lean_export("Lean.MetavarContext.synthNormMemo?", boxed)]
    pub fn metavar_context_synth_norm_memo_q(
        mctx: &MetavarContext,
    ) -> lean_types::Option<SynthNormClosureMemo> {
        super::metavar_context_synth_norm_memo_q(mctx)
    }
    #[lean_obj::lean_export("Lean.MetavarContext.setSynthNormMemo")]
    pub fn metavar_context_set_synth_norm_memo(
        mctx: MetavarContext,
        memo: SynthNormClosureMemo,
    ) -> MetavarContext {
        super::metavar_context_set_synth_norm_memo(mctx, memo)
    }
}
