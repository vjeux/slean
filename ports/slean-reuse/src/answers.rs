//! spec 043 FR41: the type class answers that an environment keeps ([`slean_lean::meta::cache_keys`]) as they're told of another one, and what `realizeConst` says.

use lean_obj::{Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::lean::core_m::RecordedDepsApi as _;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::environment::{
    DeclChangeLogApi as _, EnvExtension, EnvExtensionApi as _, LeanEnvironment,
};
use lean_types::lean::meta::basic::{
    SynthInstanceCacheEntry, SynthInstanceCacheEntryApi as _, SynthInstanceCacheKey,
};
use lean_types::prelude::*;
use slean_lean::env::journal::answers::{question, with_answer};
use slean_lean::meta::cache_keys::kept_in;
use slean_lean::meta::synth_instance::cache::{same_question, stamped, valid_env_deps};
use slean_lean::reuse::beside::is_silent;
use slean_lean::reuse::kept::same;
use slean_record::Fp;
use slean_rt::containers::PersistentHashMapExt as _;
use std::collections::HashSet;

/// `env`, in which the answer of `key` that says the same as `told` ([`told`](slean_lean::env::journal::answers::told)) is put back as of now ([`stamped`](slean_lean::meta::synth_instance::cache::stamped)): none where
/// there's no such one.
pub(crate) fn put_back(
    env: LeanEnvironment,
    key: SynthInstanceCacheKey,
    told: Obj,
) -> Option<LeanEnvironment> {
    let told = SynthInstanceCacheEntry::from_obj(told);
    let its = kept_in(&env).find(&key)?.clone();
    let is = |e: &&SynthInstanceCacheEntry| {
        same_question(e, &told) && same(e.result_q().as_obj(), told.result_q().as_obj())
    };
    let there = its.iter().find(is)?.clone();
    let entry = stamped(&there, &env).unwrap_or(there);
    Some(with_answer(env, key, entry))
}

/// The answer that was [`told`](slean_lean::env::journal::answers::told), for `env`, where the same was done.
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

/// The questions of which `env` keeps an answer.
pub(crate) fn kept_questions(env: &LeanEnvironment) -> HashSet<Fp> {
    // order: a set is made of them
    kept_in(env).foldl_in_any_order(HashSet::new(), |mut all, key, _| {
        all.insert(question(key));
        all
    })
}

/// The constants that two runs both made: when each came, as Lean counts.
struct Came {
    /// What was counted before them.
    began: Nat,
    /// Of either run, in order.
    at: [Vec<Nat>; 2],
    /// Whether the first so many of them are the same ones in both.
    alike: Vec<bool>,
}

impl Came {
    fn of(before: &LeanEnvironment, ends: [&LeanEnvironment; 2]) -> Came {
        let began = before.const_gen().clone();
        let counted =
            ends.map(|env| PersistentHashMap::<Name, Nat>::cast_ref(env.const_added_gens()));
        let made = super::lean::added_after(ends[0], &began);
        let when = |n: &Name| Some([counted[0].find(n)?.clone(), counted[1].find(n)?.clone()]);
        let mut both: Vec<[Nat; 2]> = made.iter().filter_map(when).collect();
        // order: by when each came
        both.sort();
        let [first, mut second]: [Vec<Nat>; 2] =
            [0, 1].map(|i| both.iter().map(|came| came[i].clone()).collect());
        // order: the same
        second.sort();
        let mut last = Nat::small(0);
        let mut alike = vec![true];
        for ([_, came], nth) in both.iter().zip(&second) {
            last = last.max(came.clone());
            alike.push(last == *nth);
        }
        Came {
            began,
            at: [first, second],
            alike,
        }
    }

    /// Whether the same ones are older than what the first run made when it counted `first`, and the second one when it counted `second`.
    fn are_alike(&self, first: &Nat, second: &Nat) -> bool {
        let older = |i: usize, at: &Nat| self.at[i].partition_point(|came| came <= at);
        let (a, b) = (older(0, first), older(1, second));
        // (what stands between an answer from before and one from now came before either run began)
        (first == second || *first >= self.began && *second >= self.began)
            && a == b
            && self.alike[a]
    }
}

/// The answers that two runs left otherwise which began with `before`, by [`question`]: of those that still hold, for nobody is given another one. That as much has happened since an answer says nothing of
/// that: it's `attribute [reducible] A` in one and `attribute [reducible] B` in the other, and the answer goes by `A`. And one is another where not the same constants are older than it: whoever changes
/// one of these further down spoils it.
pub(crate) fn answers_changed(
    before: &LeanEnvironment,
    ends: [&LeanEnvironment; 2],
) -> HashSet<Fp> {
    let kept = ends.map(kept_in);
    // What's one object in both, which was there before, holds in both or in neither if they have the same changes of the same constants.
    let [was, now] = ends.map(|env| {
        let counted = env.base().private();
        [
            env.decl_change_log().as_obj(),
            counted.tracked_gen().as_obj(),
            counted.ext_gens().as_obj(),
        ]
    });
    let is_as_old = |name: &Name| {
        let [a, b] = ends.map(|env| slean_lean::env::environment::const_added_gen(env, name));
        a == b || a.min(b) > *before.const_gen()
    };
    let holds_alike = was.iter().zip(&now).all(|(a, b)| same(a, b))
        && ends[0].decl_change_log().entries().iter().all(is_as_old);
    let mut asked: Vec<SynthInstanceCacheKey> = Vec::new();
    for (its, others) in [(&kept[0], &kept[1]), (&kept[1], &kept[0])] {
        // order: which question is asked about first makes no difference
        match holds_alike {
            true => its.added_since_in_any_order(others, |key, _| asked.push(key.clone())),
            // order: the same
            false => its.foldl_in_any_order((), |(), key, _| asked.push(key.clone())),
        }
    }
    if asked.is_empty() {
        return HashSet::new();
    }
    let came = Came::of(before, ends);
    let hold = |i: usize, key: &SynthInstanceCacheKey| {
        let all = kept[i].find(key).into_iter().flat_map(|all| all.iter());
        let all = all.filter(|e| valid_env_deps(ends[i], e.deps()));
        all.cloned().collect::<Vec<_>>()
    };
    // (the tables whose changes spoil it)
    let tables = |e: &SynthInstanceCacheEntry| -> Vec<Nat> {
        e.deps()
            .ext_gens()
            .iter()
            .map(|d| d.fst().clone())
            .collect()
    };
    let alike = |(a, b): (&SynthInstanceCacheEntry, &SynthInstanceCacheEntry)| {
        same_question(a, b)
            && same(a.result_q().as_obj(), b.result_q().as_obj())
            && tables(a) == tables(b)
            && came.are_alike(a.deps().base_const_gen(), b.deps().base_const_gen())
    };
    asked.retain(|key| {
        let (was, now) = (hold(0, key), hold(1, key));
        was.len() != now.len() || !was.iter().zip(&now).all(alike)
    });
    asked.iter().map(question).collect()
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
