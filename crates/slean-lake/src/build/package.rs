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
    slean_init::core_data::init::data::to_string::name::name_to_string(Name::cast_ref(n).clone(), true)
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
        && !slean_init::system::init::system::io::path_exists(&crate::config::package::build_dir(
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

// ----- Build archives: Reservoir barrels and GitHub releases.

fn pkg_field(p: &Obj, i: usize) -> &Obj {
    p.ctor().expect("a Package").field(i)
}

/// `Package.optFacetDetails self facet`.
#[allow(clippy::too_many_arguments)]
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
/// revision for the toolchain.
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
    Ok(LString::new(&format!(
        "{url}/barrel?rev={}&toolchain={}",
        rev.as_str(),
        enc(&toolchain)
    ))
    .into_obj())
}

/// `Package.getBarrelUrl self`.
#[allow(clippy::too_many_arguments)]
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
    let archive = LString::cast_ref(pkg_field(p, 21)).clone();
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
    let dep_trace =
        crate::build::trace::of_hash(crate::build::trace::of_string(url), LString::new("<hash>"));
    let trace_file = lean_types::init::system::file_path::FilePath::mk(LString::new(&format!(
        "{}.trace",
        archive.to_string().as_str()
    )));
    let (ce, gm) = crate::build::common::file_instances_pub();
    let (us, as_, hs) = (
        lean_obj::Shared::new(url.clone().into_obj()),
        lean_obj::Shared::new(archive.clone().into_obj()),
        lean_obj::Shared::new(headers.clone().into_obj()),
    );
    let build = lean_obj::closure::Closure::from_fn(7, move |args| {
        let pkg_q = LOption::<Obj>::cast_ref(&args[1]).clone();
        let store = Store::cast_ref(&args[3]);
        let mut jm = crate::build::job_m::JobM::of(
            &args[0],
            &pkg_q,
            &args[2],
            store,
            &args[4],
            args[5].clone(),
        );
        let r = crate::build::actions::download(
            LString::cast_ref(us.get()).clone(),
            lean_types::init::system::file_path::FilePath::cast_ref(as_.get()).clone(),
            LArray::<LString>::cast_ref(hs.get()),
            jm.log.take(),
        );
        let r = crate::build::common::adopt_log(&mut jm, r);
        jm.finish(r)
    })
    .into_obj();
    let old = lean_types::init::system::io::SystemTime::from_obj(crate::build::trace::mtime_zero());
    let up_to_date = crate::build::common::build_unless_in(
        jm,
        &ce,
        &gm,
        &archive.clone().into_obj(),
        &dep_trace,
        &trace_file,
        &build,
        crate::build::job_m::FETCH,
        &old,
    )?;
    let build_dir = crate::config::package::build_dir(p.clone());
    if !(up_to_date && slean_init::system::init::system::io::path_exists(&build_dir)) {
        jm.update_action(3);
        let r =
            crate::build::actions::untar(archive.clone(), build_dir.clone(), true, jm.log.take());
        crate::build::common::adopt_log(jm, r)?;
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
    std::path::Path::new(dir.to_string().as_str())
        .join(ARCHIVE_MARKER)
        .exists()
}

/// `Package.fetchBuildArchive self url archiveFile headers`. Where the binary links Lake's own
/// (stock Lake compiled from its IR, spec 031 Step 2B), it runs and the archive it unpacked is then
/// stripped and marked (spec 031 FR18), else the port's own (`fetch_build_archive_in`).
#[allow(clippy::too_many_arguments)]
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
    // The compiled original of `Package.fetchBuildArchive` (a private declaration).
    if slean_leanobj::port::original_addr_if_linked(
        "l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive",
    )
    .is_some()
    {
        return fetch_build_archive_original(
            p, url, archive, headers, fetch, pkg, stack, store, ctx, state,
        );
    }
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = fetch_build_archive_in(&mut jm, &p, &url, &archive, headers).map(|()| Obj::boxed(0));
    jm.finish(r)
}

/// spec 031 FR18 over stock Lake: `Package.fetchBuildArchive`'s compiled original, then the
/// build directory stripped and marked when it unpacked the archive into it: when the directory
/// was missing before (Lake fetches only then, `maybeFetchBuildCache`), or the archive was fetched
/// again (its trace rewritten: `buildUnlessUpToDate?` found it stale). A directory left as it was
/// (the archive up to date, the directory there: a local build, say) is not touched.
#[allow(clippy::too_many_arguments)]
fn fetch_build_archive_original(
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
    use lean_types::init::system::file_path::FilePathApi;
    let dir = std::path::PathBuf::from(
        crate::config::package::build_dir(p.clone())
            .to_string()
            .as_str(),
    );
    let trace = std::path::PathBuf::from(format!("{}.trace", archive.to_string().as_str()));
    let modified = |f: &std::path::Path| std::fs::metadata(f).and_then(|m| m.modified()).ok();
    let (dir_before, trace_before) = (dir.exists(), modified(&trace));
    let r = crate::exports::lake_build_package::originals::package_fetch_build_archive(
        p,
        url.clone(),
        archive,
        headers,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        state,
    );
    let unpacked = dir.exists() && (!dir_before || modified(&trace) != trace_before);
    // Not `lake-native`, whose lines say which path each command took (`native: …`,
    // `delegated (…)`): tools read its last line as the build's path.
    if let Some(log) = slean_config::log("lake-archive") {
        log.write(&format!(
            "lake: Package.fetchBuildArchive ran as Lake's own{}\n",
            if unpacked { ", its archive stripped and marked (spec 031 FR18)" } else { "" }
        ));
    }
    // `EResult Log.Pos JobState Unit`: `ok () s` (constructor 0) when the original succeeded.
    let ok_state = r
        .ctor()
        .filter(|c| c.tag() == 0)
        .map(|c| c.field(1).clone());
    if let (true, Some(state)) = (unpacked, ok_state)
        && let Err(e) = mark_archive(&dir, url.as_str())
    {
        // As the port fails: an error logged in the job, its position the failure.
        let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
        let failed = jm.log.error(&format!(
            "{}: removing the build archive's native binaries: {e}",
            dir.display()
        ));
        return jm.finish(Err(failed));
    }
    r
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
