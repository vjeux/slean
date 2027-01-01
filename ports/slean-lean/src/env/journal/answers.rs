//! The type class answers that an environment keeps (`Environment.synthCache`), as steps of its journal (spec 043 FR41): one that's kept, and how it's told of another environment.

use crate::meta::cache_keys;
use crate::meta::synth_instance::cache::NewEntry;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::lean::core_m::RecordedDepsApi as _;
use lean_types::lean::environment::{DeclChangeLogApi as _, EnvExtensionApi, LeanEnvironment};
use lean_types::lean::meta::basic::{
    SynthInstanceCacheApi as _, SynthInstanceCacheEntry, SynthInstanceCacheEntryApi as _,
    SynthInstanceCacheKey, SynthInstanceSharedEntry, SynthInstanceSharedEntryApi as _,
};
use lean_types::prelude::*;
use slean_record::Fp;
use slean_rt::containers::{Key as _, PersistentHashMapExt as _};

/// Which answer a step keeps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(usize)]
pub enum Kept {
    /// A new one, by its question (`SynthInstanceCache.raw`).
    New,
    /// One of these that was there, put back as of now.
    PutBack,
    /// A new one by its question's type alone (`SynthInstanceCache.shared`).
    Shared,
}

impl Kept {
    /// The one that a step's word says.
    pub fn numbered(word: &Obj) -> Option<Kept> {
        let all = [Kept::New, Kept::PutBack, Kept::Shared];
        all.get(word.unbox()?).copied()
    }
}

/// `env.setSynthCache` of what `env.synthCache` is with `new`.
pub fn with_answer(env: LeanEnvironment, new: &NewEntry) -> LeanEnvironment {
    let answers = cache_keys::environment_synth_cache(&env);
    let before = super::Before::of(&env).map(|before| {
        let (which, key, told) = match new {
            NewEntry::Raw(key, entry) => {
                // (one that was there and is put back as of now is an earlier command's, maybe: what it depends on is known where it lies)
                let its = answers.raw().find(key);
                let was_there =
                    its.is_some_and(|its| its.iter().any(|e| is_put_back(e, entry, &env)));
                let which = match was_there {
                    true => Kept::PutBack,
                    false => Kept::New,
                };
                (which, key, told(&env, entry))
            }
            NewEntry::Shared(key, entry) => (Kept::Shared, key, shared_told(&env, entry)),
        };
        (before, which, [key.as_obj().clone(), told])
    });
    let now = cache_keys::environment_set_synth_cache(env, new.insert(answers));
    match before {
        Some((before, which, told)) => before.answered(now, which, told),
        None => now,
    }
}

/// Whether `now` is what's made of `was` where that is put back into `env` ([`stamped`](crate::meta::synth_instance::cache::stamped)). (That both have the same result says nothing: every question without
/// an instance has.)
fn is_put_back(
    was: &SynthInstanceCacheEntry,
    now: &SynthInstanceCacheEntry,
    env: &LeanEnvironment,
) -> bool {
    let of = |e: &SynthInstanceCacheEntry| {
        let deps = e.deps();
        let parts = [
            e.result_q().as_obj(),
            deps.options().as_obj(),
            deps.base().as_obj(),
            deps.ext_gens().as_obj(),
            deps.inst_class_changes().as_obj(),
        ];
        parts.map(Obj::clone)
    };
    let deps = now.deps();
    of(was).iter().zip(&of(now)).all(|(a, b)| a.ptr_eq(b))
        && was.deps().base_const_gen() == deps.base_const_gen()
        && *deps.base_tracked_gen() == crate::env::environment::tracked_gen(env)
        && deps.base_change_log_pos() == env.decl_change_log().size()
}

/// The answer `entry`, kept in `env`, as it's told of another environment in which the same was done: what it depends on is told by how many changes and constants there
/// have been since, not by how many there were before, and a table by itself, not by its number among those that count their changes. (How a class's instances have changed since the import is
/// told as it is: another list is another answer's.)
pub fn told(env: &LeanEnvironment, entry: &SynthInstanceCacheEntry) -> Obj {
    entry_told(env, entry).into_obj()
}

/// The same of one that's kept by its question's type.
pub fn shared_told(env: &LeanEnvironment, entry: &SynthInstanceSharedEntry) -> Obj {
    let its = entry_told(env, entry.to_synth_instance_cache_entry());
    entry
        .clone()
        .with_to_synth_instance_cache_entry(its)
        .into_obj()
}

fn entry_told(env: &LeanEnvironment, entry: &SynthInstanceCacheEntry) -> SynthInstanceCacheEntry {
    let deps = entry.deps();
    let since = |now: &Nat, then: &Nat| now.sub(then);
    let tables = crate::env::environment::env_extensions();
    let table = |d: &Prod<Nat, Nat>| {
        let is = |e: &&_| EnvExtensionApi::gen_idx_q(*e).get() == Some(d.fst());
        let table = tables
            .iter()
            .find(is)
            .map_or_else(|| d.fst().as_obj().clone(), |e| e.as_obj().clone());
        let now = crate::env::environment::env_ext_get_gen_at(env, d.fst());
        Prod::new(table, since(&now, d.snd()))
    };
    let tables: LArray<Prod<Obj, Nat>> = deps.ext_gens().iter().map(table).collect();
    let deps = deps
        .clone()
        .with_ext_gens(lean_obj::retype(tables))
        .with_base_tracked_gen(since(
            &crate::env::environment::tracked_gen(env),
            deps.base_tracked_gen(),
        ))
        .with_base_change_log_pos(since(
            env.decl_change_log().size(),
            deps.base_change_log_pos(),
        ))
        .with_base_const_gen(since(env.const_gen(), deps.base_const_gen()));
    entry.clone().with_deps(deps)
}

/// What a question is known by in a command's recording ([`slean_record::Read::TcCache`]): two of one hash count as one.
pub fn question(key: &SynthInstanceCacheKey) -> Fp {
    key.key_hash().into()
}

/// The command being elaborated looks for the answers of `key` that are kept in its environment.
pub(crate) fn asked_for(key: &SynthInstanceCacheKey) {
    if slean_record::active() {
        slean_record::record(slean_record::Read::TcCache { key: question(key) }, 0);
    }
}

/// `{ env with synthCacheRaw? := none }`.
pub fn without_answers(env: LeanEnvironment) -> LeanEnvironment {
    let before = super::Before::of(&env);
    let now = env.with_synth_cache_raw_q(lean_types::Option::none());
    match before {
        Some(before) => before.forgot(now),
        None => now,
    }
}
