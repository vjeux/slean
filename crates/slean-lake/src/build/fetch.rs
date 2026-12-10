//! Ports of Lake's `Lake.Build.Fetch` (`src/lake/Lake/Build/Fetch.lean`), `Lake.Build.Index`
//! (`src/lake/Lake/Build/Index.lean`) and `BuildInfo.key` (`src/lake/Lake/Build/Info.lean`):
//! fetching a build info through the index, and the index itself. The index guards cycles with
//! the call stack and memoizes jobs in the build store, then dispatches each info to its
//! target's or facet's fetch function.
//!
//! A `BuildInfo` is `target` (tag 0) `[package, target]` or `facet` (tag 1) `[target key, kind,
//! data, facet]`. A `ConfigDecl` holds `[pkg, name, kind, config]`. A `TargetConfig` holds
//! `[fetchFn, format]`. A `FacetConfig` holds `[kind, fetchFn, outKind, format]`, then the
//! bytes `buildable` and `memoize`. The build store is an `IO.Ref` of a `DTreeMap` ordered by
//! `BuildKey.quickCmp`.
//!
//! `FetchM` ports take the index build function, the current package, the call stack, the store
//! and the build context, then the `Log`, and return an `EResult`. `RecBuildM` ones take the
//! same without the index build function.

use crate::build::job_m::Store;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use std::cmp::Ordering;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn eresult(tag: u8, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(tag, [a, s], 0).finish()
}

lean_obj::import! {
    /// `ST.Prim.Ref.take`.
    fn st_ref_take_f(r: &Obj) -> Obj = "lean_st_ref_take";
    /// `ST.Prim.Ref.set` (the runtime's `lean_st_ref_put`).
    fn st_ref_put_f(r: &Obj, a: Obj) -> Obj = "lean_st_ref_put";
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
pub fn build_info_key_port(info: Obj) -> Obj {
    build_info_key(&info)
}

/// `Lake.buildCycleError cycle`: `build cycle detected:` and each key on its own indented line.
pub fn build_cycle_error(cycle: Obj) -> LString {
    let cycle = lean_types::List::<Obj>::from_obj(cycle);
    use lean_types::containers::ListApi;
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
pub fn fetch_m_of_fn(
    f: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    Closure::cast_ref(&f).apply(vec![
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
pub fn fetch_m_to_fn(
    x: Obj,
    fetch: Obj,
    pkg: LOption<Obj>,
    stack: Obj,
    store: Obj,
    ctx: Obj,
    log: Obj,
) -> Obj {
    Closure::cast_ref(&x).apply(vec![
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
pub fn build_info_fetch(
    info: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    Closure::cast_ref(&fetch).apply(vec![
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

/// `fetchOrCreate key create` in `FetchM`: the store's job of the key, else `create` run and its
/// job stored. Both store accesses take the reference and put it back (`modifyGet`, `modify`).
#[allow(clippy::too_many_arguments)]
fn fetch_or_create(key: Obj, create: impl FnOnce(Obj) -> Obj, store: &Store, log: Obj) -> Obj {
    let r = store.as_obj();
    let map = st_ref_take_f(r);
    let found =
        lean_containers::tree_map::raw::get_entry(&key_cmp, &map, &key).map(|(_, v)| v.clone());
    let _ = st_ref_put_f(r, map);
    if let Some(job) = found {
        return eresult(0, job, log);
    }
    let res = create(log);
    let c = res.ctor().expect("an EResult");
    if c.tag() != 0 {
        return res;
    }
    let job = c.field(0).clone();
    let map = st_ref_take_f(r);
    let map = lean_containers::tree_map::raw::insert(&key_cmp, map, key, job);
    let _ = st_ref_put_f(r, map);
    res
}

/// `recBuildWithIndex info`: a target's declaration (an opaque target's fetch function,
/// memoized under its `packageTarget` key, or the configuration target itself as a pure job of
/// its kind) or a facet's configuration (its fetch function on the data, memoized under the
/// `facet` key unless the facet opts out), with Lake's errors for unknown targets, facets and
/// mismatched kinds.
#[allow(clippy::too_many_arguments)]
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
                    let act = Closure::cast_ref(&fetch_fn).apply1(p.clone());
                    run(&act, log)
                },
                store,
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
                name_str(&facet).as_str()
            );
            return error(log, &msg);
        };
        let ck = Name::cast_ref(field(&config, 0));
        if !lean_calls::init::prelude::name_beq(ck, &kind) {
            let msg = format!(
                "invalid target '{}': input target is of kind '{}', but facet expects '{}'",
                info_s().as_str(),
                name_str(&kind).as_str(),
                name_str(ck).as_str()
            );
            return error(log, &msg);
        }
        let fetch_fn = field(&config, 1).clone();
        let act = Closure::cast_ref(&fetch_fn).apply1(data);
        let memoize = config.ctor().expect("a FacetConfig").u8(1) != 0;
        if memoize {
            let key = Obj::new_ctor(4, [target, facet.into_obj()], 0).finish();
            fetch_or_create(key, |log| run(&act, log), store, log)
        } else {
            run(&act, log)
        }
    }
}

/// `recFetchWithIndex info` (`recFetchAcyclic BuildInfo.key recBuildWithIndex`): a key already
/// on the call stack is a cycle error (the key, the stack's other keys up to it, the key again);
/// otherwise the info is built with the key pushed, and its fetches recurse with that stack
/// whatever stack they are given.
#[allow(clippy::too_many_arguments)]
pub fn rec_fetch_with_index(
    info: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use lean_types::containers::ListApi;
    let key = build_info_key(&info);
    let parents = lean_types::List::<Obj>::cast_ref(stack);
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
    rec_build_with_index(info, recurse, pkg, &new_stack, store, ctx, log)
}

/// `toString n` of a name (`Name.toString`, escaped).
fn name_str(n: &Name) -> LString {
    lean_calls::init::data::to_string::name::to_string(n.clone(), true)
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
pub fn fetch_t_run(
    x: Obj,
    pkg: &impl Value,
    stack: &impl Value,
    store: &impl Value,
    ctx: &impl Value,
) -> Obj {
    Closure::cast_ref(&x).apply(vec![
        rec_fetch_closure(),
        pkg.as_obj().clone(),
        stack.as_obj().clone(),
        store.as_obj().clone(),
        ctx.as_obj().clone(),
    ])
}
