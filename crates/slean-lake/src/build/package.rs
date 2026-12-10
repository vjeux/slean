//! Port of the dependency and module facets of Lake's `Lake.Build.Package`
//! (`src/lake/Lake/Build/Package.lean`): a package's direct and transitive dependencies and its
//! default targets' modules. The build-cache, Reservoir and release facets stay compiled.
//!
//! A `Package` holds `depPkgs` at field 14 and `defaultTargets` at 17. Packages are equal when
//! their workspace indices (field 0) are; modules when their names (field 1) are.

use crate::build::fetch::build_info_fetch;
use crate::build::infos;
use crate::build::job_m::Store;
use crate::build::register::ensure_job_rs;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn eresult(tag: u8, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(tag, [a, s], 0).finish()
}

/// `Job.pure a` of an anonymous data kind, in a new state, without a caption.
fn job_pure(a: Obj) -> Obj {
    let s = crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        crate::build::trace::build_trace_nil(LString::new("<nil>")),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let task = lean_obj::LTask::pure(eresult(0, a, s)).into_obj();
    Obj::new_ctor(0, [task, Obj::boxed(0), LString::new("").into_obj()], 1)
        .u8(0, 0)
        .finish()
}

/// An `EResult`'s value and log, or the failure itself.
fn parts(r: Obj) -> Result<(Obj, Obj), Obj> {
    let c = r.ctor().expect("an EResult");
    if c.tag() == 0 {
        Ok((c.field(0).clone(), c.field(1).clone()))
    } else {
        Err(r)
    }
}

/// `Package.recFetchDeps self`: the package's direct dependencies, as a finished job.
#[allow(clippy::too_many_arguments)]
pub fn package_rec_fetch_deps(
    this: &Obj,
    _fetch: &Obj,
    _pkg: &LOption<Obj>,
    _stack: &Obj,
    _store: &Store,
    _ctx: &Obj,
    log: Obj,
) -> Obj {
    eresult(0, job_pure(field(this, 14).clone()), log)
}

/// `(← (← fetch info).await)` in `FetchM`.
#[allow(clippy::too_many_arguments)]
fn fetch_await(
    info: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Result<(Obj, Obj), Obj> {
    let (job, log) = parts(build_info_fetch(
        info,
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        log,
    ))?;
    parts(crate::build::job_monad::job_await(job, log))
}

/// `Package.recComputeTransDeps self`: the dependencies' transitive dependencies, then each
/// dependency, in first-insertion order without repeats (`OrdPackageSet`, by workspace index).
#[allow(clippy::too_many_arguments)]
pub fn package_rec_compute_trans_deps(
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    ensure_job_rs(Obj::boxed(0), log, |log| {
        let mut seen = std::collections::BTreeSet::new();
        let mut deps = Vec::new();
        let mut insert = |p: &Obj| {
            let idx = Nat::cast_ref(field(p, 0)).to_u64().unwrap_or(u64::MAX);
            if seen.insert(idx) {
                deps.push(p.clone());
            }
        };
        let mut log = log;
        for dep in LArray::<Obj>::cast_ref(field(&this, 14)).iter() {
            match fetch_await(
                infos::trans_deps(dep.clone()),
                &fetch,
                pkg,
                stack,
                store,
                ctx,
                log,
            ) {
                Ok((dd, l)) => {
                    for d in LArray::<Obj>::cast_ref(&dd).iter() {
                        insert(d);
                    }
                    insert(dep);
                    log = l;
                }
                Err(r) => return r,
            }
        }
        eresult(0, job_pure(LArray::from_vec(deps).into_obj()), log)
    })
}

/// A module's name, ordered by `Name.quickCmp` (equal exactly when the names are).
struct ModName(Name);

impl PartialEq for ModName {
    fn eq(&self, o: &Self) -> bool {
        lean_containers::name::quick_cmp(&self.0, &o.0) == std::cmp::Ordering::Equal
    }
}
impl Eq for ModName {}
impl PartialOrd for ModName {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for ModName {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        lean_containers::name::quick_cmp(&self.0, &o.0)
    }
}

/// `Package.recCollectDefaultModules self`: the modules of the default targets (a library's
/// modules; an executable's root's transitive imports, then the root), each once, in order.
#[allow(clippy::too_many_arguments)]
pub fn package_rec_collect_default_modules(
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    ensure_job_rs(Obj::boxed(0), log, |log| {
        let mut seen = std::collections::BTreeSet::new();
        let mut mods = Vec::new();
        let mut log = log;
        for target in LArray::<Name>::cast_ref(field(&this, 17)).iter() {
            let target_mods: Vec<Obj> = if let Some(lib) =
                crate::config::config_target::find_lean_lib_q(target, this.clone())
                    .get()
                    .cloned()
            {
                match fetch_await(infos::modules(lib), &fetch, pkg, stack, store, ctx, log) {
                    Ok((ms, l)) => {
                        log = l;
                        LArray::<Obj>::cast_ref(&ms).iter().cloned().collect()
                    }
                    Err(r) => return r,
                }
            } else if let Some(exe) =
                crate::config::config_target::find_lean_exe_q(target, this.clone())
                    .get()
                    .cloned()
            {
                let root = crate::config::config_target::root(exe);
                match fetch_await(
                    infos::trans_imports(root.clone()),
                    &fetch,
                    pkg,
                    stack,
                    store,
                    ctx,
                    log,
                ) {
                    Ok((ms, l)) => {
                        log = l;
                        let mut v: Vec<Obj> =
                            LArray::<Obj>::cast_ref(&ms).iter().cloned().collect();
                        v.push(root);
                        v
                    }
                    Err(r) => return r,
                }
            } else {
                Vec::new()
            };
            for m in target_mods {
                if seen.insert(ModName(Name::cast_ref(field(&m, 1)).clone())) {
                    mods.push(m);
                }
            }
        }
        eresult(0, job_pure(LArray::from_vec(mods).into_obj()), log)
    })
}

fn name_s(n: &Obj) -> String {
    lean_calls::init::data::to_string::name::to_string(Name::cast_ref(n).clone(), true)
        .as_str()
        .to_string()
}

/// The workspace's Lake environment (`BuildContext` field 1, `Workspace` field 0).
fn lake_env(ctx: &Obj) -> Obj {
    field(field(ctx, 1), 0).clone()
}

/// `getIsVerbose`: the build configuration's verbosity byte (offset 4) is `verbose` (2).
fn is_verbose(ctx: &Obj) -> bool {
    field(ctx, 0).ctor().expect("a BuildConfig").u8(4) == 2
}

lean_obj::global! {
    pub static DATA_KIND_BOOL: Obj = "l_Lake_instDataKindBool";
    pub static DATA_KIND_UNIT_P: Obj = "l_Lake_instDataKindUnit";
}

/// `Package.fetchOptBuildCacheCore self`: the GitHub release when the package prefers it, else
/// the Reservoir barrel.
#[allow(clippy::too_many_arguments)]
pub fn package_fetch_opt_build_cache_core(
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let info = if crate::config::package::prefer_release_build(&this) {
        infos::package_opt_git_hub_release(this)
    } else {
        infos::package_opt_reservoir_barrel(this)
    };
    build_info_fetch(info, fetch, pkg, stack, store, ctx, log)
}

/// `Package.maybeFetchBuildCache self`: the package's optional build cache when the cache is on,
/// its build directory is missing, and it prefers a release build or is a `leanprover`
/// (-community) package under a known Elan toolchain; else a finished `true`.
#[allow(clippy::too_many_arguments)]
pub fn package_maybe_fetch_build_cache(
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let env = lake_env(ctx);
    let try_cache = env.ctor().expect("an Env").u8(0) == 0;
    let should = try_cache
        && !lean_calls::init::system::io::path_exists(&crate::config::package::build_dir(
            this.clone(),
        ))
        && (crate::config::package::prefer_release_build(&this) || {
            let scope = LString::cast_ref(field(&this, 10)).as_str().to_string();
            (scope == "leanprover" || scope == "leanprover-community")
                && !LString::cast_ref(field(&env, 19)).as_str().is_empty()
        });
    if should {
        build_info_fetch(
            infos::package_opt_build_cache(this),
            fetch,
            pkg,
            stack,
            store,
            ctx,
            log,
        )
    } else {
        let s = crate::build::job_basic::job_state(
            LArray::<Obj>::new().into_obj(),
            crate::build::trace::build_trace_nil(LString::new("<nil>")),
            Nat::from_u64(0).into_obj(),
            0,
            false,
            false,
        );
        let task = lean_obj::LTask::pure(eresult(0, Obj::boxed(1), s)).into_obj();
        let job = Obj::new_ctor(
            0,
            [
                task,
                DATA_KIND_BOOL.get().clone(),
                LString::new("").into_obj(),
            ],
            1,
        )
        .u8(0, 0)
        .finish();
        eresult(0, job, log)
    }
}

/// `Package.optFacetDetails self facet` (as text).
fn opt_facet_details(this: &Obj, facet: &Name, ctx: &Obj) -> String {
    if is_verbose(ctx) {
        format!(
            " (see '{}:{}' for details)",
            name_s(field(this, 1)),
            name_s(crate::util::name::erase_head(facet.clone()).as_obj())
        )
    } else {
        " (run with '-v' for details)".to_string()
    }
}

lean_obj::global! {
    pub static OPT_GIT_HUB_RELEASE_FACET: Name = "l_Lake_Package_optGitHubReleaseFacet";
    pub static OPT_RESERVOIR_BARREL_FACET: Name = "l_Lake_Package_optReservoirBarrelFacet";
}

/// `Package.maybeFetchBuildCacheWithWarning self`: the build cache job, mapped to a warning (a
/// GitHub release) or a verbose entry (a Reservoir build) when it failed.
#[allow(clippy::too_many_arguments)]
pub fn package_maybe_fetch_build_cache_with_warning(
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let r =
        package_maybe_fetch_build_cache(this.clone(), fetch.clone(), pkg, stack, store, ctx, log);
    let (job, log) = match parts(r) {
        Ok(p) => p,
        Err(r) => return r,
    };
    let p = lean_obj::Shared::new(this);
    let body = move |m: &mut crate::build::job_m::JobM<'_>, ok: Obj, _: &LOption<Obj>| {
        if ok.unbox() == Some(0) {
            let this = p.get();
            if crate::config::package::prefer_release_build(this) {
                let d = opt_facet_details(this, OPT_GIT_HUB_RELEASE_FACET.get(), m.ctx);
                m.log.push(
                    2,
                    &format!("building from source; failed to fetch GitHub release{d}"),
                );
            } else {
                let d = opt_facet_details(this, OPT_RESERVOIR_BARREL_FACET.get(), m.ctx);
                m.log.push(
                    crate::util::elog::TRACE,
                    &format!("building from source; failed to fetch Reservoir build{d}"),
                );
            }
        }
        Ok(Obj::boxed(0))
    };
    let trace = crate::build::trace::build_trace_nil(LString::new("<nil>"));
    let j = crate::build::common::map_job_kind(
        DATA_KIND_UNIT_P.get().clone(),
        job,
        body,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        &trace,
    );
    eresult(0, j, log)
}

/// `Package.recBuildExtraDepTargets self`: `Job.nil "@<package>:extraDep"`, after the build cache
/// (unless the root package), mixed with the extra dependency targets; registered as
/// `<package>:extraDep`.
#[allow(clippy::too_many_arguments)]
pub fn package_rec_build_extra_dep_targets(
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let base = name_s(field(&this, 1));
    let caption = LString::new(&format!("{base}:extraDep"));
    crate::build::register::with_register_job_rs(
        DATA_KIND_UNIT_P.get().clone(),
        caption,
        false,
        ctx,
        log,
        |log| {
            let run = || -> Result<Obj, Obj> {
                let mut job =
                    crate::build::job_basic::nil(LString::new(&format!("@{base}:extraDep")));
                let mut log = log;
                if !crate::config::package::is_root(&this) {
                    let r = package_maybe_fetch_build_cache_with_warning(
                        this.clone(),
                        fetch.clone(),
                        pkg,
                        stack,
                        store,
                        ctx,
                        log,
                    );
                    let (j, l) = parts(r)?;
                    job = crate::build::job_monad::add(job, j);
                    log = l;
                }
                for target in crate::config::package::extra_dep_targets(&this).iter() {
                    let r = crate::build::targets_fetch::fetch_target_job(
                        this.clone(),
                        target.clone(),
                        fetch.clone(),
                        pkg,
                        stack,
                        store,
                        ctx,
                        log,
                    );
                    let (j, l) = parts(r)?;
                    job = crate::build::job_monad::mix(job, j);
                    log = l;
                }
                Ok(eresult(0, job, log))
            };
            run().unwrap_or_else(|r| r)
        },
    )
}
