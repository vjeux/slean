//! Lean/Meta/Basic.lean: the type class resolution state stored outside `Meta.State`:
//! `Environment.synthCache`/`setSynthCache` (the cache's persistent tier, tagged with the
//! environment's `trackedGen`). The cache keys' derived `BEq`/`Hashable` instances stay with
//! lean-derive (never hand-port a derived instance).

use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::meta::basic::{
    PersistentSynthInstanceCache, PersistentSynthInstanceCacheApi as _, SynthInstanceCacheEntry,
    SynthInstanceCacheKey,
};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt as _;

type SynthInstanceCache =
    PersistentHashMap<SynthInstanceCacheKey, lean_types::List<SynthInstanceCacheEntry>>;

/// `Environment.synthCache env`: the persistent tier while it was recorded at the environment's
/// `trackedGen`, else empty. (Whoever looks for one entry says so himself, and which: spec 027 FR75.)
pub fn environment_synth_cache(env: &LeanEnvironment) -> SynthInstanceCache {
    slean_base::step::spoils("all instances that were found before");
    kept_in(env)
}

/// [`environment_synth_cache`], whose caller lists what he's looking for.
pub fn kept_in(env: &LeanEnvironment) -> SynthInstanceCache {
    if let Some(v) = env.synth_cache_raw_q().get() {
        let c = PersistentSynthInstanceCache::from_obj(v.clone().into_obj());
        if *c.r#gen() == crate::env::environment::tracked_gen(env) {
            return c.entries().clone();
        }
    }
    PersistentHashMap::empty()
}

/// `Environment.setSynthCache env c`, called by a program: a step by itself (spec 043 FR41).
#[lean_obj::lean_export("Lean.Environment.setSynthCache")]
pub fn set_synth_cache_by_itself(env: LeanEnvironment, c: SynthInstanceCache) -> LeanEnvironment {
    crate::env::journal::by_itself(env, "setSynthCache", |env| {
        environment_set_synth_cache(env, c)
    })
}

/// `Environment.setSynthCache env c`: `c` tagged with the environment's `trackedGen`.
pub fn environment_set_synth_cache(env: LeanEnvironment, c: SynthInstanceCache) -> LeanEnvironment {
    let p = PersistentSynthInstanceCache::mk(crate::env::environment::tracked_gen(&env), c);
    let raw = lean_types::init::core::NonScalar::from_obj(p.into_obj());
    env.with_synth_cache_raw_q(lean_types::Option::from_option(Some(raw)))
}
