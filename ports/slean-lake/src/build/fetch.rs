//! Ports of Lake's `Lake.Build.Fetch` (`src/lake/Lake/Build/Fetch.lean`), `Lake.Build.Index`
//! (`src/lake/Lake/Build/Index.lean`) and `BuildInfo.key` (`src/lake/Lake/Build/Info.lean`):
//! fetching a build info through the index, and the index itself. The index guards cycles with
//! the call stack and memoizes jobs in the build store, then dispatches each info to its
//! target's or facet's fetch function.
//!
//! A `BuildInfo` is `target` (tag 0) `[package, target]` or `facet` (tag 1) `[target key, kind,
//! data, facet]`. A `ConfigDecl` holds `[pkg, name, kind, config]`. A `TargetConfig` holds
//! `[fetchFn, format]`. A `FacetConfig` holds `[kind, fetchFn, outKind, format]`, then the
//! bytes `buildable` and `memoize`. The build store is a `BuildStoreRef` (v4.37: a `Std.Mutex`
//! of a `DTreeMap` ordered by `BuildKey.quickCmp`, [`crate::build::store`]).
//!
//! `FetchM` ports take the index build function, the current package, the call stack, the store
//! and the build context, then the `Log`, and return an `EResult`. `RecBuildM` ones take the
//! same without the index build function.

use crate::build::ahead::{self, Known};
use crate::build::job_m::Store;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::ListApi as _;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::{Name, NameApi};
use std::cmp::Ordering;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn eresult(tag: u8, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(tag, [a, s], 0).finish()
}

/// `error msg` in a log monad: the message logged at error level, failing at its position.
fn error(log: Obj, msg: &str) -> Obj {
    let mut log = crate::util::elog::Log::of(log);
    let failed = log.error(msg);
    log.finish(Err(failed))
}

/// `Lake.BuildInfo.key`: a target's `packageTarget` key (the package's key name), a facet's
/// `facet` key.
pub fn build_info_key(info: &Obj) -> Obj {
    let c = info.ctor().expect("a BuildInfo");
    if c.tag() == 0 {
        let pkg_key = field(c.field(0), 2).clone();
        Obj::new_ctor(3, [pkg_key, c.field(1).clone()], 0).finish()
    } else {
        Obj::new_ctor(4, [c.field(0).clone(), c.field(3).clone()], 0).finish()
    }
}

/// `Lake.BuildInfo.key` (owned).
#[lean_obj::lean_export("Lake.BuildInfo.key")]
pub fn build_info_key_port(info: Obj) -> Obj {
    build_info_key(&info)
}

/// `Lake.buildCycleError cycle`: `build cycle detected:` and each key on its own indented line.
#[lean_obj::lean_export("Lake.buildCycleError")]
pub fn build_cycle_error(cycle: Obj) -> LString {
    let cycle = lean_types::List::<Obj>::from_obj(cycle);
    let lines: Vec<String> = cycle
        .iter()
        .map(|k| {
            format!(
                "  {}",
                crate::build::key::to_string_port(k.clone()).as_str()
            )
        })
        .collect();
    LString::new(&format!("build cycle detected:\n{}", lines.join("\n")))
}

/// `Lake.FetchM.ofFn f`: `f` applied to the context and the log.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.FetchM.ofFn", erased = [0], world, boxed)]
pub fn fetch_m_of_fn(
    f: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    Closure::from_obj(f).into_apply(vec![
        fetch,
        pkg.as_obj().clone(),
        stack.clone(),
        store.as_obj().clone(),
        ctx.clone(),
        log,
        Obj::boxed(0),
    ])
}

/// `Lake.FetchM.toFn self`: the action applied to the context and the log.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.FetchM.toFn", erased = [0], world, boxed)]
pub fn fetch_m_to_fn(
    x: Obj,
    fetch: Obj,
    pkg: LOption<Obj>,
    stack: Obj,
    store: Obj,
    ctx: Obj,
    log: Obj,
) -> Obj {
    Closure::from_obj(x).into_apply(vec![
        fetch,
        pkg.into_obj(),
        stack,
        store,
        ctx,
        log,
        Obj::boxed(0),
    ])
}

/// `Lake.BuildInfo.fetch self`: the index build function applied to the info (a `RecBuildM`
/// action of the package, stack, store, context and log).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.BuildInfo.fetch", erased = [0, 2], world, boxed)]
pub fn build_info_fetch(
    info: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    Closure::from_obj(fetch).into_apply(vec![
        info,
        pkg.as_obj().clone(),
        stack.clone(),
        store.as_obj().clone(),
        ctx.clone(),
        log,
        Obj::boxed(0),
    ])
}

/// `Lake.ModuleFacet.fetch self mod`: the module's facet (`mod.facetCore self.name`; a
/// `ModuleFacet` is its name) fetched.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.ModuleFacet.fetch", erased = [0], world, boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8, void), red_arg_boxed)]
pub fn module_facet_fetch(
    facet: Obj,
    m: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let info = crate::build::infos::module_facet_core(Name::from_obj(facet), m);
    build_info_fetch(info, fetch, pkg, stack, store, ctx, log)
}

fn key_cmp(a: &Obj, b: &Obj) -> Ordering {
    crate::build::key::quick_cmp_ord(a, b)
}

/// The keys on the call stack `stack`, the last one first.
pub(crate) fn keys_of(stack: &Obj) -> &lean_types::List<Obj> {
    lean_types::List::<Obj>::cast_ref(stack)
}

/// What [`CREATING`] knows the job of `key` in `store` by.
fn created_as(store: &Store, key: &Obj) -> (usize, u64) {
    (store.as_obj().addr(), crate::build::key::hash_port(key))
}

/// The keys whose jobs fetches are creating, by the address of their build store and the key's
/// hash (spec 031 FR121: no key written out for each fetch; keys of one hash wait for each other's
/// creations, each still finding its own job).
static CREATING: crate::build::creating::Creating<(usize, u64)> =
    crate::build::creating::Creating::new();

/// The target whose making asks for the one on top of `stack`: the one below it.
fn asked_by(stack: &Obj) -> Option<&Obj> {
    keys_of(stack).iter().nth(1)
}

/// Notes that the making of a target asks for another one, the last two on `stack`, for whoever would wait for either ([`fetch_or_create`]).
fn note_asked(stack: &Obj, store: &Store) {
    if let (Some(key), Some(by)) = (keys_of(stack).iter().next(), asked_by(stack)) {
        CREATING.asks(created_as(store, by), created_as(store, key));
    }
}

/// Whether the facet `facet` is Lake's own: the workspace's table `here` has it as Lake's own, `lakes`, has it. (A lakefile's facet can take
/// one's name.)
fn is_lakes_own(facet: &Name, here: &Obj, lakes: &Obj) -> bool {
    let of = |table| crate::config::config_target::name_map_get(table, facet);
    of(here).zip(of(lakes)).is_some_and(|(a, b)| a.ptr_eq(b))
}

/// [`is_lakes_own`] in the workspace of the build context `ctx`.
pub(crate) fn is_lakes(facet: &Name, ctx: &Obj) -> bool {
    let lakes = crate::build::init_facets::init_facet_configs();
    is_lakes_own(facet, field(field(ctx, 1), 6), &lakes)
}

/// Whether the target on top of `stack` and the one whose making asks for it are both facets of Lake's own, by `is_own`.
///
/// What such a facet gives has no job in it (`no_facet_of_lakes_own_gives_a_job`), and its making waits for no job but those that it began or
/// fetched. So where the first one's job is done, the second one's making waits for nothing more of it, whatever is left of the first one's
/// making (spec 031 FR142); and who would wait for the first one's making has nothing to wait for.
fn is_among_lakes_own(stack: &Obj, is_own: impl Fn(&Name) -> bool) -> bool {
    let is_own = |key: &Obj| {
        let c = key.ctor().expect("a BuildKey");
        c.tag() == 4 && is_own(Name::cast_ref(c.field(1)))
    };
    let mut last = keys_of(stack).iter();
    let mut next_is = || last.next().is_some_and(is_own);
    next_is() && next_is()
}

/// The map that `store` has now.
pub(crate) fn map_of(store: &Store) -> Obj {
    crate::build::store::get(store).into_obj()
}

/// What the store's map `map` has for `key`.
pub(crate) fn entry_of<'a>(map: &'a Obj, key: &Obj) -> Option<&'a Obj> {
    let found = slean_rt::containers::tree_map::raw::get_entry(&key_cmp, map, key);
    found.map(|(_, job)| job)
}

pub(crate) fn job_of(map: &Obj, key: &Obj) -> Option<Obj> {
    entry_of(map, key).cloned()
}

/// The job of `key` that `store` has: in its map, or made ahead of Lake's walk ([`ahead`]), whose jobs come into the map all at once.
fn job_in(store: &Store, key: &Obj) -> Option<Obj> {
    ahead::job_in(store, key).unwrap_or_else(|| {
        let map = map_of(store);
        job_of(&map, key).or_else(|| Known::in_map(&map)?.job(key))
    })
}

/// The job of `info` that `store` has.
pub(crate) fn job_for(store: &Store, info: &Obj) -> Option<Obj> {
    job_in(store, &build_info_key(info))
}

/// Whether `store` has the job of `info`.
pub(crate) fn has(store: &Store, info: &Obj) -> bool {
    job_for(store, info).is_some()
}

/// Puts `job`, which was made by itself, into `store` as the one of `info`, unless that has one or somebody is making it: that one is it, then.
pub(crate) fn gives(store: &Store, info: &Obj, job: &Obj) {
    let key = build_info_key(info);
    let puts = |(): &()| _ = put_job(store, key.clone(), job.clone());
    let find = || job_in(store, &key);
    CREATING.find_or_create(created_as(store, &key), None, find, || (), puts);
}

/// Puts `job` into `store` as the one of `key`, unless that has one: gives the one that's there then (`BuildStoreRef.storeAndReturn`).
fn put_job(store: &Store, key: Obj, job: Obj) -> Obj {
    if ahead::puts(store, &key, &job) {
        return job;
    }
    let mut there = None;
    crate::build::store::modify(store, |map| {
        there = job_of(&map, &key);
        match there {
            Some(_) => map,
            None => with_all(map, [(key, job.clone())], false),
        }
    });
    there.unwrap_or(job)
}

/// Puts each of `jobs` into the map of `store` as the one of its key, unless that has one. `are_known`: whoever makes some ahead of Lake's walk finds them already
/// ([`ahead::puts`]).
pub(crate) fn put_all(store: &Store, jobs: impl IntoIterator<Item = (Obj, Obj)>, are_known: bool) {
    crate::build::store::modify(store, |map| with_all(map, jobs, are_known));
}

/// The store's map `map` with each of `jobs` as the one of its key, but where it has one. (With the map in hand it's looked for who makes some ahead: whoever begins that now
/// goes by the next map, which has these.)
fn with_all(map: Obj, jobs: impl IntoIterator<Item = (Obj, Obj)>, are_known: bool) -> Obj {
    let known = Known::in_map(&map).filter(|_| !are_known);
    let put = |map, (key, job): (Obj, Obj)| {
        if entry_of(&map, &key).is_some() {
            return map;
        }
        if let Some(known) = &known {
            known.put(&[&key, &job].map(|o| lean_obj::Shared::new(o.clone())));
        }
        slean_rt::containers::tree_map::raw::insert(&key_cmp, map, key, job)
    };
    jobs.into_iter().fold(map, put)
}

/// `fetchOrCreate' key create` (v4.37, `(← readThe BuildStoreRef).fetchOrCreate key create`) in
/// `FetchM`: the store's job of the key, else `create` run (over the log) and its job stored,
/// unless a racing create stored one meanwhile, whose job is returned instead
/// (`BuildStoreRef.storeAndReturn`). A fetch of a key another fetch is creating waits for that
/// job, then takes it from the store (spec 031 FR103): Lake looks the key up, then creates and
/// stores the job, and two fetches between the two built the target twice, at once (Arklib's
/// plugin's shared library, linked three times over itself while a module loaded it). `stack` is the call stack with the
/// key on it: a fetch that the job being created waits for doesn't wait, but creates the job too, as Lake does, which
/// finds the cycle.
///
/// A job that's done is taken without [`CREATING`], and among Lake's own facets nobody notes who asked for it ([`is_among_lakes_own`]): each
/// module asks for two jobs of each module below it, millions of questions in a large build, and one lock for all of them stopped most of its
/// modules.
fn fetch_or_create(
    key: Obj,
    create: impl FnOnce(Obj) -> Obj,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use crate::build::creating::Got;
    let find = || job_in(store, &key);
    let done = find().filter(crate::build::job_monad::is_done);
    if done.is_none() || !is_among_lakes_own(stack, |facet| is_lakes(facet, ctx)) {
        note_asked(stack, store);
    }
    if let Some(job) = done {
        return eresult(0, job, log);
    }
    let me = created_as(store, &key);
    let by = asked_by(stack).map(|k| created_as(store, k));
    let log = std::cell::Cell::new(Some(log));
    // The job `storeAndReturn` returned: the created one, or a racing create's.
    let stored = std::cell::Cell::new(None);
    let got = CREATING.find_or_create(
        me,
        by.as_ref(),
        find,
        || create(log.take().expect("the log")),
        |res| {
            let c = res.ctor().expect("an EResult");
            if c.tag() == 0 {
                let job = c.field(0).clone();
                stored.set(Some(put_job(store, key.clone(), job)));
            }
        },
    );
    match got {
        Got::Found(job) => eresult(0, job, log.take().expect("the log")),
        Got::Created(res) => match stored.take() {
            Some(job) => {
                let log = res.ctor().expect("an EResult").field(1).clone();
                eresult(0, job, log)
            }
            None => res,
        },
    }
}

/// `Lake.fetchOrCreate' key create` (private, Lake.Build.Index, new in v4.37).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Index.0.Lake.fetchOrCreate'", world, boxed)]
pub fn fetch_or_create_prime(
    key: Obj,
    create: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let run = |log: Obj| {
        Closure::cast_ref(&create).apply(vec![
            fetch,
            pkg.as_obj().clone(),
            stack.clone(),
            store.as_obj().clone(),
            ctx.clone(),
            log,
            Obj::boxed(0),
        ])
    };
    fetch_or_create(key, run, stack, store, ctx, log)
}

/// `recBuildWithIndex info`: a target's declaration (an opaque target's fetch function,
/// memoized under its `packageTarget` key, or the configuration target itself as a pure job of
/// its kind) or a facet's configuration (its fetch function on the data, memoized under the
/// `facet` key unless the facet opts out), with Lake's errors for unknown targets, facets and
/// mismatched kinds.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Index.0.Lake.recBuildWithIndex", world, boxed)]
pub fn rec_build_with_index(
    info: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let info_s = || crate::build::key::to_string_port(build_info_key(&info));
    let c = info.ctor().expect("a BuildInfo");
    let run = |f: &Obj, log: Obj| {
        Closure::cast_ref(f).apply(vec![
            fetch.clone(),
            pkg.as_obj().clone(),
            stack.clone(),
            store.as_obj().clone(),
            ctx.clone(),
            log,
            Obj::boxed(0),
        ])
    };
    if c.tag() == 0 {
        let (p, target) = (c.field(0).clone(), Name::cast_ref(c.field(1)).clone());
        let Some(decl) = crate::config::config_target::find_target_decl_q(&target, &p)
            .get()
            .cloned()
        else {
            let msg = format!(
                "invalid target '{}': target not found in package",
                info_s().as_str()
            );
            return error(log, &msg);
        };
        let kind = Name::cast_ref(field(&decl, 2));
        if kind.as_obj().unbox() == Some(0) {
            let key = Obj::new_ctor(3, [field(&p, 2).clone(), target.into_obj()], 0).finish();
            let fetch_fn = field(field(&decl, 3), 0).clone();
            fetch_or_create(
                key,
                |log| {
                    let act = Closure::from_obj(fetch_fn).into_apply1(p.clone());
                    run(&act, log)
                },
                stack,
                store,
                ctx,
                log,
            )
        } else {
            let target = crate::config::config_target::mk_config_target(p.clone(), &decl);
            let job = job_pure(kind.as_obj().clone(), target);
            eresult(0, job, log)
        }
    } else {
        let (target, kind, data, facet) = (
            c.field(0).clone(),
            Name::cast_ref(c.field(1)).clone(),
            c.field(2).clone(),
            Name::cast_ref(c.field(3)).clone(),
        );
        let ws = field(ctx, 1);
        let Some(config) = crate::config::config_target::find_facet_config_q(&facet, ws)
            .get()
            .cloned()
        else {
            let msg = format!(
                "invalid target '{}': unknown facet '{}'",
                info_s().as_str(),
                facet
            );
            return error(log, &msg);
        };
        let ck = Name::cast_ref(field(&config, 0));
        if !lean_types::externs::init::prelude::name_beq(ck, &kind) {
            let msg = format!(
                "invalid target '{}': input target is of kind '{}', but facet expects '{}'",
                info_s().as_str(),
                kind,
                ck
            );
            return error(log, &msg);
        }
        let fetch_fn = field(&config, 1).clone();
        let act = Closure::from_obj(fetch_fn).into_apply1(data);
        let memoize = config.ctor().expect("a FacetConfig").u8(1) != 0;
        if memoize {
            let key = Obj::new_ctor(4, [target, facet.into_obj()], 0).finish();
            fetch_or_create(key, |log| run(&act, log), stack, store, ctx, log)
        } else {
            note_asked(stack, store);
            run(&act, log)
        }
    }
}

/// `recFetchWithIndex info` (`recFetchAcyclic BuildInfo.key recBuildWithIndex`): a key already
/// on the call stack is a cycle error (the key, the stack's other keys up to it, the key again);
/// otherwise the info is built with the key pushed, and its fetches recurse with that stack
/// whatever stack they are given.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Index.0.Lake.recFetchWithIndex", world, boxed)]
pub fn rec_fetch_with_index(
    info: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let key = build_info_key(&info);
    fetch_acyclic(key, stack, store, log, |recurse, stack, log| {
        rec_build_with_index(info, recurse, pkg, stack, store, ctx, log)
    })
}

/// The component that names what slean keeps in the store beside a facet ([`fetch_beside`]).
const BESIDE: &str = "slean";

/// spec 015 FR77: the job of what slean makes beside the facet of `info`, a shared library it does not
/// link, named `what`: created by `create` (given the index's build function, the call stack and the
/// log) unless the store has it. A cycle through it names the facet, which stock Lake fetches there.
#[allow(clippy::too_many_arguments)]
pub(crate) fn fetch_beside(
    info: &Obj,
    what: &str,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
    create: impl FnOnce(Obj, &Obj, Obj) -> Obj,
) -> Obj {
    let of = build_info_key(info);
    let c = of.ctor().expect("a facet's key");
    let facet = [BESIDE, what]
        .iter()
        .fold(Name::cast_ref(c.field(1)).clone(), |n, s| {
            Name::str(n, LString::new(s))
        });
    let key = Obj::new_ctor(4, [c.field(0).clone(), facet.into_obj()], 0).finish();
    fetch_acyclic(key.clone(), stack, store, log, |recurse, stack, log| {
        let create = |log| create(recurse, stack, log);
        fetch_or_create(key, create, stack, store, ctx, log)
    })
}

/// The job of the content of the file `file`, whose hash its trace has: read once, whoever of a build asks.
pub(crate) fn fetch_content(
    file: &lean_types::init::system::file_path::FilePath,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use lean_types::init::system::file_path::FilePathApi;
    // (a target of no package's, which no other key is)
    let name = [file.to_string().as_str(), BESIDE]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)));
    let of = Name::anonymous().into_obj();
    let key = Obj::new_ctor(3, [of, name.into_obj()], 0).finish();
    fetch_acyclic(key.clone(), stack, store, log, |fetch, stack, log| {
        let create = |log| {
            let nil = crate::build::trace::build_trace_nil(LString::new("<nil>"));
            let pkg = LOption::none();
            let job = crate::build::job_monad::input_bin_file(
                file.clone(),
                fetch,
                &pkg,
                stack,
                store,
                ctx,
                &nil,
            );
            eresult(0, job, log)
        };
        fetch_or_create(key, create, stack, store, ctx, log)
    })
}

/// What slean keeps in `store`, named `what`, and what goes with it: `make`'s, the first time that somebody asks. (The value of a job that's
/// done, of no package's.)
pub(crate) fn kept_in(store: &Store, what: &str, make: impl FnOnce() -> Obj) -> Obj {
    use crate::build::creating::Got;
    let key = kept_as(what);
    let find = || job_in(store, &key);
    let job = find().unwrap_or_else(|| {
        let made = || job_pure(Obj::boxed(0), make());
        let put = |job: &Obj| _ = put_job(store, key.clone(), job.clone());
        match CREATING.find_or_create(created_as(store, &key), None, find, made, put) {
            Got::Found(job) | Got::Created(job) => job,
        }
    });
    kept_by(&job).clone()
}

/// The key of what slean keeps in a store, named `what` ([`kept_in`]).
pub(crate) fn kept_as(what: &str) -> Obj {
    let name = [BESIDE, what]
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)));
    let of = Name::anonymous().into_obj();
    Obj::new_ctor(3, [of, name.into_obj()], 0).finish()
}

/// What the job `job` has that [`kept_in`] made.
pub(crate) fn kept_by(job: &Obj) -> &Obj {
    let task = lean_types::Task::<Obj>::cast_ref(field(job, 0));
    field(task.try_get().expect("a job that's done"), 0)
}

/// The key as a cycle's message names it: the facet, for one [`fetch_beside`] keeps beside it.
fn shown(key: Obj) -> Obj {
    use lean_types::init::prelude::NameView;
    let Some(c) = key.ctor().filter(|c| c.tag() == 4) else {
        return key;
    };
    if let NameView::Str { pre, .. } = Name::cast_ref(c.field(1)).view()
        && let NameView::Str { pre: facet, str } = pre.view()
        && str.as_str() == BESIDE
    {
        let fields = [c.field(0).clone(), facet.clone().into_obj()];
        return Obj::new_ctor(4, fields, 0).finish();
    }
    key
}

/// `recFetchAcyclic`: `build` run with `key` on the call stack, unless it is there already.
fn fetch_acyclic(
    key: Obj,
    stack: &Obj,
    store: &Store,
    log: Obj,
    build: impl FnOnce(Obj, &Obj, Obj) -> Obj,
) -> Obj {
    let parents = keys_of(stack);
    let on_stack = parents.iter().any(|k| key_cmp(k, &key) == Ordering::Equal);
    if on_stack {
        let mut cycle = vec![key.clone()];
        cycle.extend(
            parents
                .iter()
                .filter(|k| key_cmp(k, &key) != Ordering::Equal)
                .cloned(),
        );
        cycle.push(key);
        crate::build::beyond::note_circle(store, cycle.iter());
        let cycle = cycle.into_iter().map(shown).collect();
        let msg = build_cycle_error(lean_types::List::from_vec(cycle).into_obj());
        return error(log, msg.as_str());
    }
    let new_stack = Obj::new_ctor(1, [key, stack.clone()], 0).finish();
    let captured = lean_obj::Shared::new(new_stack.clone());
    let recurse = Closure::from_fn(7, move |args| {
        let pkg = LOption::<Obj>::cast_ref(&args[1]);
        let store = Store::cast_ref(&args[3]);
        rec_fetch_with_index(
            args[0].clone(),
            pkg,
            captured.get(),
            store,
            &args[4],
            args[5].clone(),
        )
    })
    .into_obj();
    let r = build(recurse, &new_stack, log);
    r
}

/// `Job.pure (kind := kind) a`: a finished job of the value in a new state (`{}`), with no
/// caption.
fn job_pure(kind: Obj, a: Obj) -> Obj {
    let s = crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        crate::build::trace::build_trace_nil(LString::new("<nil>")),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let task = lean_obj::LTask::pure(eresult(0, a, s)).into_obj();
    Obj::new_ctor(0, [task, kind, LString::new("").into_obj()], 1)
        .u8(0, 0)
        .finish()
}

/// The index's fetch function (`recFetchWithIndex`) as a closure.
pub(crate) fn rec_fetch_closure() -> Obj {
    Closure::from_fn(7, |args| {
        let pkg = LOption::<Obj>::cast_ref(&args[1]);
        let store = Store::cast_ref(&args[3]);
        rec_fetch_with_index(
            args[0].clone(),
            pkg,
            &args[2],
            store,
            &args[4],
            args[5].clone(),
        )
    })
    .into_obj()
}

/// `Lake.FetchT.run x`: `x` with the index's fetch function, over the readers.
#[lean_obj::lean_export(
    "Lake.FetchT.run._redArg",
    boxed,
    types(
        x1 = "&lean_obj::Obj",
        x2 = "&lean_obj::Obj",
        x3 = "&lean_obj::Obj",
        x4 = "&lean_obj::Obj"
    )
)]
#[lean_obj::lean_export("Lake.FetchT.run", erased = [0, 1], boxed, types(x3 = "&lean_types::Option<lean_obj::Obj>", x4 = "&lean_obj::Obj", x5 = "&lean_types::lean_std::sync::mutex::Mutex<lean_types::lean_std::data::d_tree_map::basic::DTreeMap<lean_obj::Obj, lean_obj::Obj>>", x6 = "&lean_obj::Obj"))]
pub fn fetch_t_run(
    x: Obj,
    pkg: &impl Value,
    stack: &impl Value,
    store: &impl Value,
    ctx: &impl Value,
) -> Obj {
    Closure::from_obj(x).into_apply(vec![
        rec_fetch_closure(),
        pkg.as_obj().clone(),
        stack.as_obj().clone(),
        store.as_obj().clone(),
        ctx.as_obj().clone(),
    ])
}

// ----- `RecBuildT.run` and `run'` in any monad with a lift of `BaseIO` (v4.37; the Monad
// instance is `[toApplicative, toBind]`).

/// `Lake.RecBuildT.run stack store build`: `build none stack |>.run store` (v4.37's
/// `BuildStoreT.run`): a `BuildStoreRef` made with the store, the build run over it, then the
/// store read back: `(a, store')`.
#[lean_obj::lean_export("Lake.RecBuildT.run", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6, x7 borrowed), red_arg_boxed, types(x2 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x3 = "lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>", x4 = "lean_obj::Obj", x5 = "lean_types::lean_std::data::d_tree_map::basic::DTreeMap<lean_obj::Obj, lean_obj::Obj>"))]
pub fn rec_build_t_run(
    monad: impl Value,
    lift: impl Value,
    stack: impl Value,
    store: impl Value,
    build: Obj,
    ctx: &Obj,
) -> Obj {
    let m = monad.as_obj().ctor().expect("a Monad");
    let (bind, pure) = (
        m.field(1).clone(),
        m.field(0).ctor().expect("an Applicative").field(1).clone(),
    );
    // `fun ref => build none stack ref ctx`.
    let x = Closure::from_fn_with([build, stack.into_obj(), ctx.clone()], 1, |c, a| {
        Closure::from_obj(c[0].take()).into_apply(vec![
            Obj::boxed(0),
            c[1].take(),
            a[0].clone(),
            c[2].take(),
        ])
    })
    .into_obj();
    let store = crate::build::store::BuildStore::from_obj(store.into_obj());
    crate::build::store::run_over_new_ref(&bind, pure, lift.as_obj(), store, x)
}

/// `Lake.RecBuildT.run' build`: `(·.1) <$> build.run {} {}`.
#[lean_obj::lean_export("Lake.RecBuildT.run'", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5 borrowed), red_arg_boxed, types(x2 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x3 = "lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>"))]
pub fn rec_build_t_run_p(monad: impl Value, lift: impl Value, build: Obj, ctx: &Obj) -> Obj {
    let monad = monad.into_obj();
    let map = monad
        .ctor()
        .expect("a Monad")
        .field(0)
        .ctor()
        .expect("an Applicative")
        .field(0)
        .ctor()
        .expect("a Functor")
        .field(0)
        .clone();
    let r = rec_build_t_run(monad, lift, Obj::boxed(0), Obj::boxed(1), build, ctx);
    let fst =
        Closure::from_fn(1, |args| args[0].ctor().expect("a pair").field(0).clone()).into_obj();
    Closure::from_obj(map).into_apply(vec![Obj::boxed(0), Obj::boxed(0), fst, r])
}

// ----- `MonadCycleOf BuildKey (RecBuildT m)`, built from the transformers' instances.

lean_obj::import! {
    /// `ReaderT.instMonad`.
    fn reader_t_inst_monad(m: Obj) -> Obj = "l_ReaderT_instMonad___redArg";
    /// `Lake.instMonadCallStackOfCallStackTOfMonad`.
    fn call_stack_t_inst(m: Obj) -> Obj = "l_Lake_instMonadCallStackOfCallStackTOfMonad___redArg";
    /// `Lake.instMonadCallStackOfOfMonadLiftOfMonadFunctor`.
    fn lifted_call_stack_inst(lift: Obj, functor: Obj, inst: Obj) -> Obj = "l_Lake_instMonadCallStackOfOfMonadLiftOfMonadFunctor___redArg";
    /// `ReaderT`'s `MonadLift` (its lambda).
    pap fn reader_t_monad_lift_pap() -> Closure = "l_ReaderT_instMonadLift___redArg___lam__0___boxed" / 3;
    /// `ReaderT`'s `MonadFunctor` (its lambda).
    pap fn reader_t_monad_functor_pap() -> Closure = "l_ReaderT_instMonadFunctor___redArg___lam__0" / 4;
}

/// `Lake.instMonadCycleOfBuildKeyRecBuildT…`: the call stack of `RecBuildT m` (through
/// `ReaderT`, v4.37's `BuildStoreT` (a `ReaderT`) and `CallStackT`), and `throwCycle cycle :=
/// error (buildCycleError cycle)` through the `MonadError` instance (the readers unused).
#[lean_obj::lean_export("Lake.instMonadCycleOfBuildKeyRecBuildTOfMonadOfMonadError", erased = [0], red_arg(x1, x2), types(x1 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x2 = "lean_obj::Obj"))]
pub fn inst_monad_cycle_rec_build_t(monad: impl Value, err: impl Value) -> Obj {
    let stack = lifted_call_stack_inst(
        reader_t_monad_lift_pap().into_obj(),
        reader_t_monad_functor_pap().into_obj(),
        call_stack_t_inst(reader_t_inst_monad(reader_t_inst_monad(monad.into_obj()))),
    );
    let e = lean_obj::Shared::new(err.into_obj());
    // `(α, cycle, pkg, stack, store, ctx)`.
    let throw = Closure::from_fn(6, move |args| {
        let msg = build_cycle_error(args[1].clone());
        Closure::cast_ref(e.get()).apply2(Obj::boxed(0), msg.into_obj())
    })
    .into_obj();
    Obj::new_ctor(0, [stack, throw], 0).finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::init_facets::dname_map_insert;
    use std::sync::mpsc::channel;
    use std::time::Duration;

    fn name(s: &str) -> Obj {
        Name::str(Name::anonymous(), LString::new(s)).into_obj()
    }

    /// The key of a package's target, and of a facet of it.
    fn target(s: &str) -> Obj {
        Obj::new_ctor(3, [name("pkg"), name(s)], 0).finish()
    }
    fn facet(of: &str, facet: &str) -> Obj {
        Obj::new_ctor(4, [target(of), name(facet)], 0).finish()
    }

    fn stack(keys: &[Obj]) -> Obj {
        lean_types::List::from_vec(keys.to_vec()).into_obj()
    }

    /// spec 031 FR142: whoever asks for a job that's done has it, though another fetch holds what tells who makes which target.
    #[test]
    fn a_job_that_is_done_waits_for_nobody() {
        let key = target("t");
        let task = lean_obj::LTask::pure(eresult(0, Obj::boxed(0), Obj::boxed(0))).into_obj();
        let job = Obj::new_ctor(0, [task, Obj::boxed(0), name("")], 1).finish();
        let none = Obj::boxed(1);
        let jobs = slean_rt::containers::tree_map::raw::insert(&key_cmp, none, key.clone(), job);
        // (a `Std.Mutex`: the cell, and what it's locked by)
        let jobs = lean_obj::monad::LeanRef::alloc(jobs).as_obj().clone();
        let lock = lean_types::externs::lean_std::sync::mutex::base_mutex_new();
        let store = Obj::new_ctor(0, [jobs, lock], 0).finish();
        let (holds, is_held) = channel();
        let (found, is_found) = channel();
        let other = slean_base::thread::spawn(move || {
            let find = || {
                holds.send(()).unwrap();
                Some(is_found.recv_timeout(Duration::from_secs(20)).is_ok())
            };
            CREATING.find_or_create((0, 0), None, find, || (), |()| ())
        });
        is_held.recv().unwrap();
        let make = |_| panic!("it's there");
        let store = Store::cast_ref(&store);
        let on = stack(&[key.clone()]);
        let got = fetch_or_create(key, make, &on, store, &Obj::boxed(0), Obj::boxed(0));
        found.send(()).unwrap();
        assert_eq!(got.ctor().unwrap().tag(), 0);
        let waited = !matches!(
            other.join().unwrap(),
            crate::build::creating::Got::Found(true)
        );
        assert!(!waited, "until the other fetch was done");
    }

    /// spec 031 FR143: what slean keeps in a build's store is one for all who ask there, however many at once, and each store has its
    /// own. No job of that key is a target's: a lakefile can't write its name.
    #[test]
    fn what_is_kept_in_a_store_is_one() {
        use crate::build::store::{build_store_empty, build_store_ref_new};
        let new = || lean_obj::Shared::new(build_store_ref_new(build_store_empty()).into_obj());
        let made = std::sync::atomic::AtomicUsize::new(0);
        let kept = |store: &Obj, what: &str| {
            let make = || {
                made.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                name("kept")
            };
            kept_in(Store::cast_ref(store), what, make).addr()
        };
        let (one, other) = (new(), new());
        let at = slean_base::sync::scope(|s| {
            let all: Vec<_> = (0..8).map(|_| s.spawn(|| kept(one.get(), "a"))).collect();
            all.into_iter()
                .map(|t| t.join().unwrap())
                .collect::<Vec<_>>()
        });
        assert!(at.iter().all(|a| *a == at[0]));
        assert_eq!(made.load(std::sync::atomic::Ordering::Relaxed), 1);
        assert_ne!(kept(one.get(), "b"), at[0]);
        assert_ne!(kept(other.get(), "a"), at[0]);
        assert_eq!(kept(one.get(), "a"), at[0]);
    }

    /// spec 031 FR142: that nobody notes who asks is for Lake's own facets alone: neither for a target, nor for a facet of a lakefile's, whether
    /// it has a name of its own or takes one of Lake's; and only where both are, the one that's asked for and the one that asks.
    #[test]
    fn a_lakefile_s_facet_is_none_of_lakes_own() {
        let config = |n: usize| Obj::new_ctor(0, [Obj::boxed(n)], 0).finish();
        let with = |table: Obj, facet: &str, n| dname_map_insert(name(facet), config(n), table);
        let lakes = with(with(Obj::boxed(1), "olean", 1), "input", 2);
        let here = with(with(lakes.clone(), "input", 3), "docs", 4);
        let is_own = |facet: &Name| is_lakes_own(facet, &here, &lakes);
        let own = |keys: &[Obj]| is_among_lakes_own(&stack(keys), is_own);
        let olean = || facet("a", "olean");
        assert!(own(&[olean(), facet("b", "olean")]));
        assert!(own(&[olean(), facet("b", "olean"), target("t")]));
        for other in [
            facet("a", "input"),
            facet("a", "docs"),
            facet("a", "none"),
            target("a"),
        ] {
            assert!(!own(&[olean(), other.clone()]));
            assert!(!own(&[other, olean()]));
        }
        assert!(!own(&[olean()]), "asked by nobody's making");
    }

    /// spec 031 FR142: what Lake's own facets give, by Lean's sources: types that were looked through, all that they're made of, for a job, a task
    /// or a promise. (`Opaque` is one that nobody can take anything out of.) A Lean version that brings another one has to have it looked
    /// through, and put here.
    #[test]
    fn no_facet_of_lakes_own_gives_a_job() {
        const WITHOUT: &[&str] = &[
            "Array FilePath",
            "Array Module",
            "Array Package",
            "Bool",
            "BuildTrace",
            "Dynlib",
            "FilePath",
            "Hash",
            "ImportArtifacts",
            "ModuleExportInfo",
            "ModuleHeader",
            "ModuleImportInfo",
            "ModuleInput",
            "ModuleLinkInfo",
            "ModuleMetaExportInfo",
            "ModuleOutputArtifacts",
            "ModulePreSetup",
            "ModuleSetup",
            "Opaque",
            "Unit",
        ];
        fn lean_files(dir: &std::path::Path, all: &mut Vec<String>) {
            for e in std::fs::read_dir(dir).unwrap().map(Result::unwrap) {
                match e.path() {
                    p if p.is_dir() => lean_files(&p, all),
                    p if p.extension().is_some_and(|x| x == "lean") => {
                        all.push(std::fs::read_to_string(p).unwrap())
                    }
                    _ => {}
                }
            }
        }
        let lake = concat!(env!("CARGO_MANIFEST_DIR"), "/../../stdlib/src/lake/Lake");
        let mut sources = Vec::new();
        lean_files(lake.as_ref(), &mut sources);
        let lines = sources.iter().flat_map(|s| s.lines());
        let lines = lines.map(|l| l.strip_prefix("public ").unwrap_or(l));
        let facets = lines.filter(|l| l.starts_with("builtin_facet "));
        let mut many = 0;
        for f in facets {
            let (_, gives) = f.split_once(" => ").expect("its type");
            assert!(WITHOUT.contains(&gives), "{f}");
            many += 1;
        }
        // (Lean v4.33.1 has 57)
        assert!(many > 50, "{many}: they're declared in another way");
    }
}
