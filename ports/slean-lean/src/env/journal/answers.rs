//! The type class answers that an environment keeps (`Environment.synthCache`), as steps of its journal (spec 043 FR41): one that's kept, and how it's told of another environment.

use crate::meta::cache_keys;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::lean::core_m::RecordedDepsApi as _;
use lean_types::lean::environment::{DeclChangeLogApi as _, EnvExtensionApi, LeanEnvironment};
use lean_types::lean::meta::basic::{
    SynthInstanceCacheEntry, SynthInstanceCacheEntryApi as _, SynthInstanceCacheKey,
};
use lean_types::prelude::*;
use slean_record::Fp;
use slean_rt::containers::{Key as _, PersistentHashMapExt as _};

/// `env.setSynthCache (env.synthCache.insertEntry key entry)`.
pub fn with_answer(
    env: LeanEnvironment,
    key: SynthInstanceCacheKey,
    entry: SynthInstanceCacheEntry,
) -> LeanEnvironment {
    use crate::meta::synth_instance::cache::insert_entry;
    let answers = cache_keys::environment_synth_cache(&env);
    let before = super::Before::of(&env).map(|before| {
        // (one that was there and is put back as of now is an earlier command's, maybe: what it depends on is known where it lies)
        let its = answers.find(&key);
        let was_there = its.is_some_and(|its| its.iter().any(|e| is_put_back(e, &entry, &env)));
        (
            before,
            was_there,
            [key.as_obj().clone(), told(&env, &entry)],
        )
    });
    let now = cache_keys::environment_set_synth_cache(env, insert_entry(answers, key, entry));
    match before {
        Some((before, was_there, told)) => before.answered(now, was_there, told),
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
            deps.options().as_obj(),
            deps.base().as_obj(),
            deps.ext_gens().as_obj(),
        ];
        [e.result_q().as_obj(), parts[0], parts[1], parts[2]].map(Obj::clone)
    };
    let deps = now.deps();
    of(was).iter().zip(&of(now)).all(|(a, b)| a.ptr_eq(b))
        && was.deps().base_const_gen() == deps.base_const_gen()
        && *deps.base_tracked_gen() == crate::env::environment::tracked_gen(env)
        && deps.base_change_log_pos() == env.decl_change_log().size()
}

/// The answer `entry`, kept in `env`, as it's told of another environment in which the same was done: what it depends on is told by how many changes and constants there
/// have been since, not by how many there were before, and a table by itself, not by its number among those that count their changes.
pub fn told(env: &LeanEnvironment, entry: &SynthInstanceCacheEntry) -> Obj {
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
    entry.clone().with_deps(deps).into_obj()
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

/// Whether no snapshot of `tree` says anything. This waits for its tasks.
pub fn is_silent(tree: &lean_types::lean::language::basic::SnapshotTree) -> bool {
    use lean_types::lean::language::basic::{
        DiagnosticsApi as _, SnapshotApi as _, SnapshotTaskApi as _, SnapshotTreeApi as _,
    };
    use lean_types::lean::message::MessageLogApi as _;
    use lean_types::lean::util::trace::TraceStateApi as _;
    use slean_rt::containers::PersistentArrayExt;
    let its = tree.element();
    let log = its.diagnostics().msg_log();
    let messages = [log.reported(), log.unreported()];
    messages
        .iter()
        .all(|m| PersistentArrayExt::size(*m).is_zero())
        && PersistentArrayExt::size(its.traces().traces()).is_zero()
        && !its.is_fatal()
        && tree.children().iter().all(|c| is_silent(c.task().get()))
}
