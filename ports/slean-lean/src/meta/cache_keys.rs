//! Lean/Meta/Basic.lean: the persistent tier of the type class resolution cache, stored in the
//! environment (`Environment.synthCache`/`setSynthCache`). The cache keys' derived
//! `BEq`/`Hashable` instances stay with lean-derive (never hand-port a derived instance).

use lean_types::lean::environment::{LeanEnvironment, LeanEnvironmentApi as _};
use lean_types::lean::meta::basic::{SynthInstanceCache, SynthInstanceCacheApi as _};
use lean_types::prelude::*;

/// `Environment.synthCache env`: the persistent tier (only `setSynthCache` stores a value), else
/// empty. A change of the instances in effect only invalidates the entries whose search consulted
/// the class it affects (`RecordedDeps.instClassChanges`): such an entry is rejected when it is
/// looked up, and replaced when its query is stored again.
pub fn environment_synth_cache(env: &LeanEnvironment) -> SynthInstanceCache {
    match env.synth_cache_raw_q().get() {
        Some(v) => SynthInstanceCache::from_obj(v.clone().into_obj()),
        None => SynthInstanceCache::mk(
            slean_rt::containers::PersistentHashMapExt::empty(),
            slean_rt::containers::PersistentHashMapExt::empty(),
        ),
    }
}

/// `Environment.setSynthCache env c`: replaces the persistent tier.
pub fn environment_set_synth_cache(env: LeanEnvironment, c: SynthInstanceCache) -> LeanEnvironment {
    let raw = lean_types::init::core::NonScalar::from_obj(c.into_obj());
    env.with_synth_cache_raw_q(lean_types::Option::from_option(Some(raw)))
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
}
