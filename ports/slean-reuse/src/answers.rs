//! spec 043 FR41: the type class answers that an environment keeps ([`slean_lean::meta::cache_keys`]) as they're told of another one, and what `realizeConst` says.

use lean_obj::{Nat, Obj, Value};
use lean_types::Prod;
use lean_types::lean::core_m::RecordedDepsApi as _;
use lean_types::lean::environment::{
    DeclChangeLogApi as _, EnvExtension, EnvExtensionApi as _, LeanEnvironment,
};
use lean_types::lean::meta::basic::{
    SynthInstanceCacheEntry, SynthInstanceCacheEntryApi as _, SynthInstanceCacheKey,
};
use lean_types::prelude::*;
use slean_lean::env::journal::answers::is_silent;
use slean_lean::env::journal::answers::with_answer;
use slean_lean::meta::cache_keys::kept_in;
use slean_rt::containers::PersistentHashMapExt as _;

/// `env`, in which the answer of `key` that says the same as `told` ([`told`]) is put back as of now ([`stamped`](slean_lean::meta::synth_instance::cache::stamped)): none where
/// there's no such one.
pub(crate) fn put_back(
    env: LeanEnvironment,
    key: SynthInstanceCacheKey,
    told: Obj,
) -> Option<LeanEnvironment> {
    use slean_lean::meta::synth_instance::cache::{same_question, stamped};
    let told = SynthInstanceCacheEntry::from_obj(told);
    let its = kept_in(&env).find(&key)?.clone();
    let is = |e: &&SynthInstanceCacheEntry| {
        same_question(e, &told)
            && slean_lean::reuse::kept::same(e.result_q().as_obj(), told.result_q().as_obj())
    };
    let there = its.iter().find(is)?.clone();
    let entry = stamped(&there, &env).unwrap_or(there);
    Some(with_answer(env, key, entry))
}

/// The answer that was [`told`], for `env`, where the same was done.
pub(crate) fn told_in(env: &LeanEnvironment, entry: Obj) -> SynthInstanceCacheEntry {
    let entry = SynthInstanceCacheEntry::from_obj(entry);
    let deps = entry.deps();
    let then = |now: &Nat, since: &Nat| now.sub(since);
    let table = |d: &Prod<Nat, Nat>| {
        let at = match d.fst().as_obj().ctor() {
            Some(_) => {
                let table = EnvExtension::<Obj>::cast_ref(d.fst().as_obj());
                table
                    .gen_idx_q()
                    .get()
                    .cloned()
                    .unwrap_or_else(|| Nat::small(0))
            }
            None => d.fst().clone(),
        };
        let now = slean_lean::env::environment::env_ext_get_gen_at(env, &at);
        Prod::new(at, then(&now, d.snd()))
    };
    let deps = deps
        .clone()
        .with_ext_gens(deps.ext_gens().iter().map(table).collect())
        .with_base_tracked_gen(then(
            &slean_lean::env::environment::tracked_gen(env),
            deps.base_tracked_gen(),
        ))
        .with_base_change_log_pos(then(
            env.decl_change_log().size(),
            deps.base_change_log_pos(),
        ))
        .with_base_const_gen(then(env.const_gen(), deps.base_const_gen()));
    entry.with_deps(deps)
}

/// Whether what `realizeConst` answers says nothing: no message, no trace and no error, and neither does any of its tasks, for which this waits.
pub(crate) fn says_nothing(answer: &Obj) -> bool {
    use lean_types::lean::meta::basic::{RealizeConstantResult, RealizeConstantResultApi as _};
    let both = lean_types::Prod::<Obj, Obj>::cast_ref(answer);
    let result = RealizeConstantResult::cast_ref(both.snd());
    result.error_q().get().is_none() && result.snap_q().get().is_none_or(is_silent)
}

/// Such an answer.
pub(crate) fn nothing_said() -> Obj {
    use lean_types::lean::meta::basic::{RealizeConstantResult, RealizeConstantResultApi as _};
    let none = RealizeConstantResult::mk(lean_types::Option::none(), lean_types::Option::none());
    slean_init::system::init::dynamic::mk_impl(
        ::lean_obj::retype(
            slean_lean::lean_globals::lean::meta::basic::INST_TYPE_NAME_REALIZE_CONSTANT_RESULT
                .get()
                .clone(),
        ),
        ::lean_obj::retype(none),
    )
}
