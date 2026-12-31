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
use crate::util::elog::parts;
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

/// `Package.recFetchDeps self`: the package's direct dependencies, as a finished job.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Package.0.Lake.Package.recFetchDeps", world, boxed, red_arg(x0 borrowed, x6, void), red_arg_boxed)]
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
#[lean_obj::lean_export(
    "_private.Lake.Build.Package.0.Lake.Package.recComputeTransDeps",
    world,
    boxed
)]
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
        slean_rt::containers::name::quick_cmp(&self.0, &o.0) == std::cmp::Ordering::Equal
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
        slean_rt::containers::name::quick_cmp(&self.0, &o.0)
    }
}

/// `Package.recCollectDefaultModules self`: the modules of the default targets (a library's
/// modules; an executable's root's transitive imports, then the root), each once, in order.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Package.0.Lake.Package.recCollectDefaultModules",
    world,
    boxed
)]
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
/// its artifact cache when it names a download cache service (v4.37), else the Reservoir barrel.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Package.0.Lake.Package.fetchOptBuildCacheCore",
    world,
    boxed
)]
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
    } else if crate::config::package::download_cache_service_q(this.clone())
        .get()
        .is_some()
    {
        infos::package_opt_artifact_cache(this)
    } else {
        infos::package_opt_reservoir_barrel(this)
    };
    build_info_fetch(info, fetch, pkg, stack, store, ctx, log)
}

/// Whether Lake looks for a build of the package `this` to download, before it builds a module of it.
pub(crate) fn may_fetch_build_cache(this: &Obj, ctx: &Obj) -> bool {
    use crate::config::package::{build_dir, download_cache_service_q, prefer_release_build};
    let env = lake_env(ctx);
    let try_cache = env.ctor().expect("an Env").u8(0) == 0;
    try_cache
        && !slean_init::system::init::system::io::path_exists(&build_dir(this.clone()))
        && ((download_cache_service_q(this.clone()).get().is_some()
            && crate::config::monad::package_is_artifact_cache_writable_lam_0(this, field(ctx, 1))
                != 0)
            || prefer_release_build(this)
            || {
                let scope = LString::cast_ref(field(this, 10)).as_str().to_string();
                (scope == "leanprover" || scope == "leanprover-community")
                    && !LString::cast_ref(field(&env, 19)).as_str().is_empty()
            })
}

/// `Package.maybeFetchBuildCache self`: the package's optional build cache when the cache is on,
/// its build directory is missing, and it names a download cache service under a writable
/// artifact cache (v4.37), prefers a release build, or is a `leanprover` (-community) package
/// under a known Elan toolchain; else a finished `true`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Package.0.Lake.Package.maybeFetchBuildCache",
    world,
    boxed
)]
pub fn package_maybe_fetch_build_cache(
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    if may_fetch_build_cache(&this, ctx) {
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
            Name::cast_ref(field(this, 1)),
            Name::cast_ref(crate::util::name::erase_head(facet.clone()).as_obj())
        )
    } else {
        " (run with '-v' for details)".to_string()
    }
}

lean_obj::global! {
    pub static OPT_GIT_HUB_RELEASE_FACET: Name = "l_Lake_Package_optGitHubReleaseFacet";
    pub static OPT_ARTIFACT_CACHE_FACET: Name = "l_Lake_Package_optArtifactCacheFacet";
    pub static OPT_RESERVOIR_BARREL_FACET: Name = "l_Lake_Package_optReservoirBarrelFacet";
}

/// `Package.maybeFetchBuildCacheWithWarning self`: the build cache job, mapped to a warning (a
/// GitHub release) or a verbose entry (an artifact cache, v4.37, or a Reservoir build) when it
/// failed.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Package.0.Lake.Package.maybeFetchBuildCacheWithWarning",
    world,
    boxed
)]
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
            } else if crate::config::package::download_cache_service_q(this.clone())
                .get()
                .is_some()
            {
                let d = opt_facet_details(this, OPT_ARTIFACT_CACHE_FACET.get(), m.ctx);
                m.log.push(
                    crate::util::elog::TRACE,
                    &format!("building from source; failed to fetch artifact cache{d}"),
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
    let is_here = crate::build::ahead::goes_on_here(&job);
    let j = crate::build::common::map_job_kind_sync(
        DATA_KIND_UNIT_P.get().clone(),
        job,
        body,
        is_here,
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
#[lean_obj::lean_export(
    "_private.Lake.Build.Package.0.Lake.Package.recBuildExtraDepTargets",
    world,
    boxed
)]
pub fn package_rec_build_extra_dep_targets(
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let base = Name::cast_ref(field(&this, 1)).to_string();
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

// ----- Build archives: Reservoir barrels and GitHub releases.

fn pkg_field(p: &Obj, i: usize) -> &Obj {
    p.ctor().expect("a Package").field(i)
}

/// `Package.optFacetDetails self facet`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Package.0.Lake.Package.optFacetDetails", world, boxed, red_arg(x0, x1, x6 borrowed, x7, void), red_arg_boxed)]
pub fn package_opt_facet_details(
    p: Obj,
    facet: Name,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
    let s = opt_facet_details(&p, &facet, ctx);
    jm.finish(Ok(LString::new(&s).into_obj()))
}

fn git_repo(p: &Obj) -> Obj {
    // `GitRepo.mk self.dir`: a trivial structure (the directory).
    pkg_field(p, 4).clone()
}

/// `Package.getBarrelUrl self` within a job: the Reservoir barrel URL of the package's HEAD
/// revision for the toolchain. (Reservoir has builds by official Lean, so slean asks for its own Lean's: spec 031 FR145.)
fn barrel_url_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    p: &Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    let scope = LString::cast_ref(pkg_field(p, 10)).clone();
    if scope.as_str().is_empty() {
        return Err(jm.log.error("package has no Reservoir scope"));
    }
    let Some(rev) = crate::util::git::get_head_revision_q(git_repo(p))
        .get()
        .cloned()
    else {
        return Err(jm.log.error("failed to resolve HEAD revision"));
    };
    let env = field(field(jm.ctx, 1), 0).clone();
    let api = LString::cast_ref(field(&env, 3)).clone();
    let name = crate::config::package::reservoir_name(p.clone());
    let enc = |s: &LString| {
        crate::util::url::uri_encode(s, LString::new(""))
            .as_str()
            .to_string()
    };
    let url = format!("{}/packages/{}/{}", api.as_str(), enc(&scope), enc(&name));
    let toolchain = LString::cast_ref(field(&env, 19)).clone();
    if toolchain.as_str().is_empty() {
        return Err(jm
            .log
            .error("Lean toolchain not known; Reservoir only hosts builds for known toolchains"));
    }
    let toolchain = slean_base::releases::as_its_lean(toolchain.as_str());
    Ok(LString::new(&format!(
        "{url}/barrel?rev={}&toolchain={}",
        rev.as_str(),
        enc(&LString::new(&toolchain))
    ))
    .into_obj())
}

/// `Package.getBarrelUrl self`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Package.0.Lake.Package.getBarrelUrl", world, boxed, red_arg(x0, x5 borrowed, x6, void), red_arg_boxed)]
pub fn package_get_barrel_url(
    p: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = barrel_url_in(&mut jm, &p);
    jm.finish(r)
}

/// `Package.fetchArtifactCache pkg` within a job (v4.37): the package's output mappings for its
/// HEAD revision, else the latest of its recent revisions (up to the build's `maxRevs`) that has
/// them, downloaded from its `downloadCacheService` (an unscoped S3 service, or a Reservoir
/// service under the package's Reservoir scope) and written to the Lake cache, overwriting
/// nothing.
fn fetch_artifact_cache_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    p: &Obj,
) -> Result<(), crate::util::elog::Failed> {
    use crate::config::cache;
    // (`curl` goes on where the build starts over, and a second one would write into the same files: spec 044 FR51)
    let _whole = slean_rt::runs::to_its_end();
    let Some(service_name) = crate::config::package::download_cache_service_q(p.clone())
        .get()
        .cloned()
    else {
        return Err(jm.log.error(
            "package has no associated cache service; if you are the maintainer, set `downloadCacheService` on the package",
        ));
    };
    let ws = field(jm.ctx, 1).clone();
    let Some(service) =
        crate::config::config_target::find_cache_service_q(&ws, service_name.clone())
            .get()
            .cloned()
    else {
        return Err(jm.log.error(&format!(
            "package's cache service not found `{}`; check with the maintainer about how to configure the service",
            service_name.as_str()
        )));
    };
    let pretty = crate::config::package::pretty_name(p.clone());
    if cache::cache_service_has_package_scopes(&service)
        && !cache::cache_service_is_reservoir(&service)
    {
        let msg = cache::internal_package_service_requires_scope(pretty, &service_name);
        return Err(jm.log.error(msg.as_str()));
    }
    // `getLakeCache`: the workspace's `lakeCache` (field 2).
    let lake_cache = field(&ws, 2).clone();
    let platform =
        crate::config::package::internal_cache_platform(p.clone(), &cache::cache_platform_system());
    let toolchain = crate::config::package::internal_cache_toolchain(
        p,
        &crate::config::workspace::own_cache_toolchain(&ws),
    );
    let remote_scope = if cache::cache_service_is_reservoir(&service) {
        match crate::config::package::reservoir_scope_q(p.clone()).get() {
            Some(s) => s.clone(),
            None => {
                let msg = cache::internal_package_not_reservoir(pretty);
                return Err(jm.log.error(msg.as_str()));
            }
        }
    } else {
        cache::scope_none()
    };
    let repo = git_repo(p);
    if crate::util::git::has_diff(repo.clone()) {
        let msg = cache::internal_package_has_changes(pretty);
        jm.log.push(2, msg.as_str());
    }
    // `getMaxRevs`: the build configuration's `maxRevs` (object 5).
    let max_revs = Nat::cast_ref(field(field(jm.ctx, 0), 5)).clone();
    let r = crate::util::git::get_head_revisions(repo, max_revs.clone(), jm.log.take());
    let revs = LArray::<LString>::from_obj(jm.log.adopt(r)?);
    let scope = crate::config::package::cache_scope(p.clone());
    // `LoggerIO.toLogIO <| revs.findSomeM? fun rev => service.downloadRevisionOutputs? rev cache
    // pkg.cacheScope remoteScope platform toolchain`
    let r = crate::util::log::to_log_io_with(jm.log.take(), |logger| {
        for rev in revs.iter() {
            let map = cache::download_revision_outputs_q(
                rev.clone(),
                lake_cache.clone(),
                service.clone(),
                scope.clone(),
                remote_scope.clone(),
                &platform,
                &toolchain,
                false,
                logger,
            )?;
            if map.get().is_some() {
                return Ok(map.into_obj());
            }
        }
        Ok(LOption::<Obj>::none().into_obj())
    });
    let map = jm.log.adopt(r)?;
    let Some(map) = LOption::<Obj>::cast_ref(&map).get().cloned() else {
        let msg = cache::internal_no_outputs(service, &remote_scope, max_revs, &revs);
        return Err(jm.log.error(msg.as_str()));
    };
    let r = cache::write_map(
        lake_cache,
        scope,
        cache::CacheMap::cast_ref(&map),
        cache::cache_service_name_q(&service),
        LOption::some(remote_scope),
        false,
    );
    jm.log.io(r).map(drop)
}

/// `Package.fetchArtifactCache pkg` (private, v4.37).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Package.0.Lake.Package.fetchArtifactCache",
    world,
    boxed
)]
pub fn package_fetch_artifact_cache(
    p: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(&fetch, pkg, stack, store, ctx, state);
    let r = fetch_artifact_cache_in(&mut jm, &p).map(|()| Obj::boxed(0));
    jm.finish(r)
}

/// `Package.getReleaseUrl self` within a job: the GitHub release download URL of the build
/// archive for the tag at HEAD, from the release repository, the remote URL, or the repository's
/// filtered `origin` URL.
fn release_url_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    p: &Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    let repo = git_repo(p);
    let configured = crate::config::package::release_repo_q(p)
        .get()
        .cloned()
        .or_else(|| crate::config::package::remote_url_q(p).get().cloned());
    // The original runs `getFilteredRemoteUrl?` before choosing.
    let filtered =
        crate::util::git::get_filtered_remote_url_q(LString::new("origin"), repo.clone());
    let Some(repo_url) = configured.or_else(|| filtered.get().cloned()) else {
        return Err(jm
            .log
            .error("release repository URL not known; the package may need to set 'releaseRepo'"));
    };
    let Some(tag) = crate::util::git::find_tag_q(LString::new("HEAD"), repo.clone())
        .get()
        .cloned()
    else {
        let rev = match crate::util::git::get_head_revision_q(repo).get() {
            Some(r) => format!(" '{}'", r.as_str()),
            None => String::new(),
        };
        return Err(jm
            .log
            .error(&format!("no release tag found for revision{rev}")));
    };
    let archive = LString::cast_ref(pkg_field(p, 22)).clone();
    Ok(LString::new(&format!(
        "{}/releases/download/{}/{}",
        repo_url.as_str(),
        tag.as_str(),
        archive.as_str()
    ))
    .into_obj())
}

/// `Package.getReleaseUrl self`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Package.0.Lake.Package.getReleaseUrl",
    world,
    boxed,
    red_arg(x0, x6, void),
    red_arg_boxed
)]
pub fn package_get_release_url(
    p: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = release_url_in(&mut jm, &p);
    jm.finish(r)
}

/// `Package.fetchBuildArchive self url archiveFile headers` within a job: the archive downloaded
/// unless its trace (the URL's hash) is up to date, then unpacked into the build directory
/// unless it was up to date and that directory exists. Unpacking strips the archive's native
/// binaries and marks the build directory (spec 031 FR18, spec 003 FR14: [`strip_native`]).
fn fetch_build_archive_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    p: &Obj,
    url: &LString,
    archive: &lean_types::init::system::file_path::FilePath,
    headers: &LArray<LString>,
) -> Result<(), crate::util::elog::Failed> {
    use lean_types::init::system::file_path::FilePathApi;
    // (an archive whose trace is there and whose directory too is taken for unpacked: spec 044 FR51)
    let _whole = slean_rt::runs::to_its_end();
    let trace_file = lean_types::init::system::file_path::FilePath::mk(LString::new(&format!(
        "{}.trace",
        archive.to_string().as_str()
    )));
    let download = crate::build::inputs::Archive {
        url: lean_obj::Shared::new(url.clone()),
        headers: lean_obj::Shared::new(headers.clone()),
    };
    let up_to_date = crate::build::inputs::own_file(
        jm,
        archive,
        (None, &trace_file),
        download,
        crate::build::job_m::FETCH,
        &crate::build::trace::mtime_zero(),
    )?;
    let build_dir = crate::config::package::build_dir(p.clone());
    if !(up_to_date && slean_init::system::init::system::io::path_exists(&build_dir)) {
        jm.update_action(3);
        let r =
            crate::build::actions::untar(archive.clone(), build_dir.clone(), true, jm.log.take());
        jm.log.adopt(r)?;
        let dir = std::path::PathBuf::from(build_dir.to_string().as_str());
        if let Err(e) = mark_archive(&dir, url.as_str()) {
            return Err(jm.log.error(&format!(
                "{}: removing the build archive's native binaries: {e}",
                dir.display()
            )));
        }
    }
    Ok(())
}

pub use crate::build::archive::{ARCHIVE_MARKER, is_native_binary, mark_archive, strip_native};

/// spec 031 FR18: whether the package's build directory holds a downloaded build archive's
/// artifacts ([`ARCHIVE_MARKER`]): its Lean libraries' native code (precompiled modules, shared
/// libraries) is never built or loaded; the interpreter and JIT run their IR.
pub fn from_archive(pkg: &Obj) -> bool {
    use lean_types::init::system::file_path::FilePathApi;
    let dir = crate::config::package::build_dir(pkg.clone());
    slean_base::observe::exists(std::path::Path::new(dir.to_string().as_str()).join(ARCHIVE_MARKER))
}

/// spec 031 FR18: whether what's in the package's build directory may have come in a downloaded archive: slean has unpacked one there ([`from_archive`]; stock Lake may have compiled that
/// one's C since, or unpacked another one over it), or stock Lake has, which leaves a trace in the package's Lake directory, the only one there (`fetchBuildArchive`; the archive's name can have been
/// another one than today's), or an archive (`lake unpack`). Where nobody can look there may be one.
pub fn may_be_an_archive_s(pkg: &Obj) -> bool {
    use crate::config::package::{build_archive_file, lake_dir};
    use lean_types::init::system::file_path::FilePathApi;
    let at = |file: lean_types::init::system::file_path::FilePath| {
        std::path::PathBuf::from(file.to_string().as_str())
    };
    let is_a_trace = |name: &std::ffi::OsString| name.as_encoded_bytes().ends_with(b".trace");
    let has_a_trace = || match slean_base::observe::read_dir_names(at(lake_dir(pkg.clone()))) {
        Ok(names) => names.iter().any(is_a_trace),
        Err(e) => e.kind() != std::io::ErrorKind::NotFound,
    };
    from_archive(pkg)
        || has_a_trace()
        || slean_base::observe::exists(at(build_archive_file(pkg.clone())))
}

/// `Package.fetchBuildArchive self url archiveFile headers`: the port's own
/// (`fetch_build_archive_in`), which strips and marks the archive it unpacked (spec 031 FR18).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Package.0.Lake.Package.fetchBuildArchive",
    world,
    boxed
)]
pub fn package_fetch_build_archive(
    p: Obj,
    url: LString,
    archive: lean_types::init::system::file_path::FilePath,
    headers: &LArray<LString>,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = fetch_build_archive_in(&mut jm, &p, &url, &archive, headers).map(|()| Obj::boxed(0));
    jm.finish(r)
}

// ----- Builds after the package's build cache (`afterBuildCacheAsync`, `afterBuildCacheSync`).

/// The `JobM` continuation of both: `setTrace nilTrace`, then the build.
fn after_cache_continuation(build: Obj) -> Obj {
    let bs = lean_obj::Shared::new(build);
    lean_obj::closure::Closure::from_fn(8, move |args| {
        let mut st = args[6].clone();
        st.make_mut().expect("a JobState").set(
            1,
            crate::build::trace::build_trace_nil(LString::new("<nil>")),
        );
        lean_obj::closure::Closure::cast_ref(bs.get()).apply(vec![
            args[1].clone(),
            args[2].clone(),
            args[3].clone(),
            args[4].clone(),
            args[5].clone(),
            st,
            args[7].clone(),
        ])
    })
    .into_obj()
}

/// `Lake.Package.afterBuildCacheAsync self build`: the build directly for the root package,
/// else bound after the package's build cache is fetched (`maybeFetchBuildCache`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Package.afterBuildCacheAsync", erased = [0], world, boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8, void), red_arg_boxed)]
pub fn package_after_build_cache_async(
    p: Obj,
    build: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    if Nat::cast_ref(p.ctor().expect("a Package").field(0)).to_u64() == Some(0) {
        return crate::build::job_monad::run_job_m(build, fetch, pkg, stack, store, ctx, log);
    }
    let (job, log) = match parts(package_maybe_fetch_build_cache(
        p,
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        log,
    )) {
        Ok(x) => x,
        Err(r) => return r,
    };
    let nil = crate::build::trace::build_trace_nil(LString::new("<nil>"));
    let j = crate::build::job_monad::bind_m(
        Obj::boxed(0),
        job,
        after_cache_continuation(build),
        Nat::from_u64(0),
        false,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        &nil,
    );
    eresult(0, j, log)
}

/// `Lake.Package.afterBuildCacheSync self build`: the build as a `Job.async` for the root
/// package, else mapped after the package's build cache is fetched.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Package.afterBuildCacheSync", erased = [0], world, boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8, void), red_arg_boxed)]
pub fn package_after_build_cache_sync(
    p: Obj,
    build: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let nil = crate::build::trace::build_trace_nil(LString::new("<nil>"));
    if Nat::cast_ref(p.ctor().expect("a Package").field(0)).to_u64() == Some(0) {
        let j = crate::build::job_monad::job_async(
            Obj::boxed(0),
            build,
            Nat::from_u64(0),
            LString::new(""),
            fetch,
            pkg,
            stack,
            store,
            ctx,
            &nil,
        );
        return eresult(0, j, log);
    }
    let (job, log) = match parts(package_maybe_fetch_build_cache(
        p,
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        log,
    )) {
        Ok(x) => x,
        Err(r) => return r,
    };
    let j = crate::build::job_monad::map_m(
        Obj::boxed(0),
        job,
        after_cache_continuation(build),
        Nat::from_u64(0),
        false,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        &nil,
    );
    eresult(0, j, log)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.OrdHashSet.empty._at_._private.Lake.Build.Package.0.Lake.Package.recComputeTransDeps.spec_2", module = "Lake.Build.Package")] pub c_l_lake_ordhashset_empty_at_00_private_lake_build_package_0_lake_package_reccomputetransdeps_spec_2 "Lake.OrdHashSet.empty._at_._private.Lake.Build.Package.0.Lake.Package.recComputeTransDeps.spec_2" = {
        let _x_1 = nat(0);
        let v357_x_1 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v354_x_1 = boxed(0);
        let v354_x_2 = nat(16);
        let v355_x_1 = { let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v354_x_2).to_u64().expect("a replicate count") as usize; obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![v354_x_1.clone(); n])) };
        let v355_x_2 = nat(0);
        let v357_x_2 = ctor(0, [v355_x_2.clone(), v355_x_1.clone()], 0).finish();
        ctor(0, [v357_x_2.clone(), v357_x_1.clone()], 0).finish()
    } }
}
