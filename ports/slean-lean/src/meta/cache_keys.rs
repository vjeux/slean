//! Lean/Meta/Basic.lean: the persistent tier of the type class resolution cache, stored in the
//! environment (`Environment.synthCache`/`setSynthCache`). The cache keys' derived
//! `BEq`/`Hashable` instances stay with lean-derive (never hand-port a derived instance).

use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::meta::basic::{SynthInstanceCache, SynthInstanceCacheApi as _};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt as _;

/// `Environment.synthCache env`: the persistent tier (only `setSynthCache` stores a value), else
/// empty. A change of the instances in effect only invalidates the entries whose search consulted
/// the class it affects (`RecordedDeps.instClassChanges`): such an entry is rejected when it is
/// looked up, and replaced when its query is stored again.
#[lean_obj::lean_export("Lean.Environment.synthCache", boxed)]
pub fn environment_synth_cache(env: &LeanEnvironment) -> SynthInstanceCache {
    slean_base::step::spoils("all instances that were found before");
    kept_in(env)
}

/// The same, for whoever makes no step of it.
pub fn kept_in(env: &LeanEnvironment) -> SynthInstanceCache {
    match env.synth_cache_raw_q().get() {
        Some(v) => SynthInstanceCache::from_obj(v.clone().into_obj()),
        None => SynthInstanceCache::mk(PersistentHashMap::empty(), PersistentHashMap::empty()),
    }
}

/// `Environment.setSynthCache env c`, called by a program: a step by itself (spec 043 FR41).
#[lean_obj::lean_export("Lean.Environment.setSynthCache")]
pub fn set_synth_cache_by_itself(env: LeanEnvironment, c: SynthInstanceCache) -> LeanEnvironment {
    crate::env::journal::by_itself(env, "setSynthCache", |env| {
        environment_set_synth_cache(env, c)
    })
}

/// `Environment.setSynthCache env c`: replaces the persistent tier.
pub fn environment_set_synth_cache(env: LeanEnvironment, c: SynthInstanceCache) -> LeanEnvironment {
    let raw = lean_types::init::core::NonScalar::from_obj(c.into_obj());
    env.with_synth_cache_raw_q(lean_types::Option::from_option(Some(raw)))
}
