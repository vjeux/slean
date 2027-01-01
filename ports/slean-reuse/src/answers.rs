//! spec 043 FR41: the type class answers that an environment keeps ([`slean_lean::meta::cache_keys`]) as they're told of another one, and what `realizeConst` says.

use lean_obj::{Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::lean::core_m::{InstanceChange, RecordedDeps, RecordedDepsApi as _};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::environment::{
    DeclChangeLogApi as _, EnvExtension, EnvExtensionApi as _, LeanEnvironment,
};
use lean_types::lean::meta::basic::{
    SynthInstanceCacheApi as _, SynthInstanceCacheEntry, SynthInstanceCacheEntryApi as _,
    SynthInstanceCacheKey, SynthInstanceSharedEntry, SynthInstanceSharedEntryApi as _,
};
use lean_types::lean::meta::instances::InstancesApi as _;
use lean_types::prelude::*;
use slean_lean::env::journal::answers::{question, with_answer};
use slean_lean::meta::cache_keys::kept_in;
use slean_lean::meta::synth_instance::cache::{
    NewEntry, relevant_beq, same_option_accesses, stamped, valid_env_deps,
};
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
    let its = kept_in(&env).raw().find(&key)?.clone();
    let is = |e: &&SynthInstanceCacheEntry| {
        same_option_accesses(e, &told) && same(e.result_q().as_obj(), told.result_q().as_obj())
    };
    let there = its.iter().find(is)?.clone();
    let entry = stamped(&there, &env).unwrap_or(there);
    Some(with_answer(env, &NewEntry::Raw(key, entry)))
}

/// The answer that was [`shared_told`], for `env`, where the same was done.
pub(crate) fn shared_told_in(env: &LeanEnvironment, entry: Obj) -> SynthInstanceSharedEntry {
    let entry = SynthInstanceSharedEntry::from_obj(entry);
    let its = told_in(
        env,
        entry.to_synth_instance_cache_entry().clone().into_obj(),
    );
    entry.with_to_synth_instance_cache_entry(its)
}

/// The answer that was [`told`](slean_lean::env::journal::answers::told), for `env`, where the same was done.
pub(crate) fn told_in(env: &LeanEnvironment, entry: Obj) -> SynthInstanceCacheEntry {
    let entry = SynthInstanceCacheEntry::from_obj(entry);
    let deps = entry.deps();
    // (the very list that's there, if it says the same: whoever asks whether the answer still holds looks for that first)
    let changes = |d: &Prod<Name, lean_types::List<InstanceChange>>| {
        let here = slean_record::unrecorded(|| {
            slean_lean::meta::instances::get_instance_class_changes(env, d.fst())
        });
        match same(here.as_obj(), d.snd().as_obj()) {
            true => Prod::new(d.fst().clone(), here),
            false => d.clone(),
        }
    };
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
        .with_base_const_gen(then(env.const_gen(), deps.base_const_gen()))
        .with_inst_class_changes(deps.inst_class_changes().iter().map(changes).collect());
    entry.with_deps(deps)
}

/// The questions of which `env` keeps an answer.
pub(crate) fn kept_questions(env: &LeanEnvironment) -> HashSet<Fp> {
    let kept = kept_in(env);
    let mut all = HashSet::new();
    // order: a set is made of them
    kept.raw()
        .foldl_in_any_order((), |(), key, _| _ = all.insert(question(key)));
    // order: the same
    kept.shared()
        .foldl_in_any_order((), |(), key, _| _ = all.insert(question(key)));
    all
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
/// one of these further down spoils it. (Where it's the instances of a class that changed since, the end of a section can bring back those of before. So an answer that doesn't hold for that alone is there, too.)
pub(crate) fn answers_changed(
    before: &LeanEnvironment,
    ends: [&LeanEnvironment; 2],
) -> HashSet<Fp> {
    let kept = ends.map(kept_in);
    let raw = [kept[0].raw(), kept[1].raw()];
    let shared = [kept[0].shared(), kept[1].shared()];
    // What's one object in both, which was there before, holds in both or in neither if they have the same changes of the same constants, and of the same classes' instances.
    let classes = ends.map(|env| {
        let instances = slean_lean::meta::instances::instances_state(env);
        instances.class_changes().clone()
    });
    let counted = ends.map(|env| {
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
    let holds_alike = counted[0].iter().zip(&counted[1]).all(|(a, b)| same(a, b))
        && same(&classes[0], &classes[1])
        && ends[0].decl_change_log().entries().iter().all(is_as_old);
    let asked = [asked_in(raw, holds_alike), asked_in(shared, holds_alike)];
    if asked.iter().all(Vec::is_empty) {
        return HashSet::new();
    }
    let came = Came::of(before, ends);
    let alike = |[a, b]: [&SynthInstanceCacheEntry; 2]| {
        // (the tables whose changes spoil it)
        let tables = |e: &SynthInstanceCacheEntry| -> Vec<Nat> {
            let its = e.deps().ext_gens().iter();
            its.map(|d| d.fst().clone()).collect()
        };
        let classes = |e: &SynthInstanceCacheEntry| {
            let deps = e.deps();
            [
                deps.local_inst_classes().as_obj().clone(),
                deps.inst_class_changes().as_obj().clone(),
            ]
        };
        same_option_accesses(a, b)
            && same(a.result_q().as_obj(), b.result_q().as_obj())
            && tables(a) == tables(b)
            && classes(a).iter().zip(&classes(b)).all(|(a, b)| same(a, b))
            && came.are_alike(a.deps().base_const_gen(), b.deps().base_const_gen())
            && valid_env_deps(ends[0], a.deps()) == valid_env_deps(ends[1], b.deps())
    };
    let [mut of_raw, mut of_shared] = asked;
    of_raw.retain(|key| {
        let its = [0, 1].map(|i| list(raw[i], key));
        let its = [0, 1].map(|i| -> Vec<_> {
            let all = its[i].iter();
            all.filter(|e| can_hold(ends[i], e.deps())).collect()
        });
        its[0].len() != its[1].len() || !its[0].iter().zip(&its[1]).all(|(a, b)| alike([a, b]))
    });
    // (only so many of them are kept, the newest, whether they hold or not: so it counts as well where those stand that don't)
    of_shared.retain(|key| {
        let its = [0, 1].map(|i| list(shared[i], key));
        let is_one = |(a, b): (&SynthInstanceSharedEntry, &SynthInstanceSharedEntry)| {
            let both = [a, b].map(|e| e.to_synth_instance_cache_entry());
            // (by these two a new one takes the place of an old one)
            let is_for_the_same =
                relevant_beq(a.relevant(), b.relevant()) && same_option_accesses(both[0], both[1]);
            is_for_the_same
                && match [0, 1].map(|i| can_hold(ends[i], both[i].deps())) {
                    [true, true] => alike(both),
                    holds => holds == [false, false],
                }
        };
        its[0].len() != its[1].len() || !its[0].iter().zip(&its[1]).all(is_one)
    });
    of_raw.iter().chain(&of_shared).map(question).collect()
}

type Answers<E> = PersistentHashMap<SynthInstanceCacheKey, lean_types::List<E>>;

/// The questions to ask about: those of which not one object is there in both of `maps`, or all where such a one may hold in one of them alone.
fn asked_in<E: Value + Clone>(
    maps: [&Answers<E>; 2],
    holds_alike: bool,
) -> Vec<SynthInstanceCacheKey> {
    let mut asked = Vec::new();
    for (its, others) in [(maps[0], maps[1]), (maps[1], maps[0])] {
        // order: which question is asked about first makes no difference
        match holds_alike {
            true => its.added_since_in_any_order(others, |key, _| asked.push(key.clone())),
            // order: the same
            false => its.foldl_in_any_order((), |(), key, _| asked.push(key.clone())),
        }
    }
    asked
}

/// The answers to `key`, the newest first.
fn list<E: Value + Clone>(map: &Answers<E>, key: &SynthInstanceCacheKey) -> Vec<E> {
    let its = map.find(key).into_iter().flat_map(|all| all.iter());
    its.cloned().collect()
}

/// Whether an answer with the dependencies `deps` holds in `env`, or would if the instances of its classes were those of before.
fn can_hold(env: &LeanEnvironment, deps: &RecordedDeps) -> bool {
    use slean_lean::env::environment::{check_decl_change_log, env_ext_get_gen_at};
    let mut tables = deps.ext_gens().iter();
    valid_env_deps(env, deps)
        || tables.all(|d| env_ext_get_gen_at(env, d.fst()) == *d.snd())
            && check_decl_change_log(
                env.clone(),
                deps.base_change_log_pos(),
                deps.base_const_gen().clone(),
            )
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
