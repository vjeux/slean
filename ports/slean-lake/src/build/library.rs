//! Port of the simple facet builds of Lake's `Lake.Build.Library`
//! (`src/lake/Lake/Build/Library.lean`): a library's elaboration and IR artifacts (the mix of
//! its modules' facet jobs) and its default facets. Module collection, static and shared
//! libraries and extra dependency targets stay compiled for now.

use crate::build::fetch::build_info_fetch;
use crate::build::infos;
use crate::build::job_m::Store;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;

fn eresult(tag: u8, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(tag, [a, s], 0).finish()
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

/// `do let mods ← (← self.modules.fetch).await; mods.foldlM (init := Job.nil) fun job mod =>
/// return job.mix (← (facet mod).fetch)`.
#[allow(clippy::too_many_arguments)]
fn mix_module_facets(
    lib: Obj,
    facet: fn(Obj) -> Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Result<Obj, Obj> {
    let (job, log) = parts(build_info_fetch(
        infos::modules(lib),
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        log,
    ))?;
    let (mods, mut log) = parts(crate::build::job_monad::job_await(job, log))?;
    let mut acc = crate::build::job_basic::nil(LString::new("<nil>"));
    for m in LArray::<Obj>::cast_ref(&mods).iter() {
        let (j, l) = parts(build_info_fetch(
            facet(m.clone()),
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        ))?;
        acc = crate::build::job_monad::mix(acc, j);
        log = l;
    }
    Ok(eresult(0, acc, log))
}

/// `LeanLib.recBuildElabArts self`: the mix of the library's modules' `elabArts` jobs.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Library.0.Lake.LeanLib.recBuildElabArts",
    world,
    boxed
)]
pub fn lean_lib_rec_build_elab_arts(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    mix_module_facets(
        lib,
        infos::module_elab_arts,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
    .unwrap_or_else(|r| r)
}

/// `LeanLib.recBuildIRArts self`: the mix of the library's modules' `irArts` jobs.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Library.0.Lake.LeanLib.recBuildIRArts",
    world,
    boxed
)]
pub fn lean_lib_rec_build_ir_arts(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    mix_module_facets(
        lib,
        infos::module_ir_arts,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
    .unwrap_or_else(|r| r)
}

/// `LeanLib.recBuildDefaultFacets self`: `Job.mixArray` of the library's default facets' jobs.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Library.0.Lake.LeanLib.recBuildDefaultFacets",
    world,
    boxed
)]
pub fn lean_lib_rec_build_default_facets(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let facets = crate::config::lean_lib::default_facets(&lib);
    let mut jobs = Vec::new();
    let mut log = log;
    for f in facets.iter() {
        let info = infos::lean_lib_facet_core(f.clone(), lib.clone());
        match parts(build_info_fetch(
            info,
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        )) {
            Ok((j, l)) => {
                jobs.push(crate::build::job_basic::to_opaque(j));
                log = l;
            }
            Err(r) => return r,
        }
    }
    let jobs = LArray::from_vec(jobs);
    eresult(
        0,
        crate::build::job_monad::mix_array(&jobs, LString::new("<collection>")),
        log,
    )
}

fn name_str(n: &Obj) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(
        lean_types::init::prelude::Name::cast_ref(n).clone(),
        true,
    )
    .as_str()
    .to_string()
}

/// `LeanLib.recBuildExtraDepTargets self`: `Job.nil "<package>/<library>:extraDep"` mixed with the
/// package's `extraDep` job, the library's extra dependency targets and its `needs` (fetched in
/// its package). A `LeanLibConfig` holds `needs` at field 5.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Library.0.Lake.LeanLib.recBuildExtraDepTargets",
    world,
    boxed
)]
pub fn lean_lib_rec_build_extra_dep_targets(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let run = || -> Result<Obj, Obj> {
        let p = lib.ctor().expect("a LeanLib").field(0).clone();
        let caption = format!(
            "{}/{}:extraDep",
            name_str(p.ctor().expect("a Package").field(1)),
            name_str(lib.ctor().expect("a LeanLib").field(1))
        );
        let mut job = crate::build::job_basic::nil(LString::new(&caption));
        let info = infos::package_extra_dep(p.clone());
        let (j, mut log) = parts(build_info_fetch(
            info,
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        ))?;
        job = crate::build::job_monad::mix(job, j);
        for target in crate::config::lean_lib::extra_dep_targets(&lib).iter() {
            let r = crate::build::targets_fetch::fetch_target_job(
                p.clone(),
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
        let cfg = lib.ctor().expect("a LeanLib").field(2).clone();
        for key in LArray::<Obj>::cast_ref(cfg.ctor().expect("a LeanLibConfig").field(5)).iter() {
            let r = crate::build::target_fetch::partial_build_key_fetch_in(
                p.clone(),
                key.clone(),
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
}

lean_obj::import! {
    /// `Lake.LeanLib.getModuleArray self`.
    fn get_module_array_l(lib: Obj) -> Result<LArray<Obj>, lean_types::init::system::io_error::Error> = "l_Lake_LeanLib_getModuleArray";
}

/// A module's name, ordered by `Name.quickCmp` (equal exactly when the names are), as
/// `ModuleSet` compares modules.
struct ModKey(lean_types::init::prelude::Name);

impl PartialEq for ModKey {
    fn eq(&self, o: &Self) -> bool {
        slean_rt::containers::name::quick_cmp(&self.0, &o.0) == std::cmp::Ordering::Equal
    }
}
impl Eq for ModKey {}
impl PartialOrd for ModKey {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for ModKey {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        slean_rt::containers::name::quick_cmp(&self.0, &o.0)
    }
}

/// `ModuleCollection`: the modules in order, the set seen, and whether one failed.
#[derive(Default)]
struct Collection {
    mods: Vec<Obj>,
    seen: std::collections::BTreeSet<ModKey>,
    has_errors: bool,
}

fn mod_name(m: &Obj) -> lean_types::init::prelude::Name {
    lean_types::init::prelude::Name::cast_ref(m.ctor().expect("a Module").field(1)).clone()
}

/// The `FetchM` context of a port.
pub(crate) struct FCx<'a> {
    fetch: &'a Obj,
    pkg: &'a LOption<Obj>,
    stack: &'a Obj,
    store: &'a Store,
    ctx: &'a Obj,
}

impl<'a> FCx<'a> {
    pub fn of(
        fetch: &'a Obj,
        pkg: &'a LOption<Obj>,
        stack: &'a Obj,
        store: &'a Store,
        ctx: &'a Obj,
    ) -> Self {
        FCx {
            fetch,
            pkg,
            stack,
            store,
            ctx,
        }
    }
}

/// `recCollectLocalModules.go root col viaImport`: the root's local imports first (depth first,
/// in import order), then the root. A root whose imports failed marks the collection and is kept
/// only when not reached by an import. A canceled imports job cancels the walk.
fn collect_go(
    c: &FCx<'_>,
    lib_name: &Obj,
    root: &Obj,
    col: &mut Collection,
    via_import: bool,
    log: Obj,
) -> Result<Obj, Obj> {
    if !col.seen.insert(ModKey(mod_name(root))) {
        return Ok(log);
    }
    let r = build_info_fetch(
        infos::imports(root.clone()),
        c.fetch.clone(),
        c.pkg,
        c.stack,
        c.store,
        c.ctx,
        log,
    );
    let (job, log) = parts(r)?;
    // `waitUnlessCanceled?` lifted into `FetchM`: a canceled job fails the fetch.
    let res = crate::build::job_monad::wait(job);
    let rc = res.ctor().expect("a JobResult");
    if rc.tag() != 0 {
        if crate::build::job_basic::job_result_is_canceled(&res) {
            let pos = crate::util::log::log_size(&log).into_obj();
            return Err(Obj::new_ctor(1, [pos, log], 0).finish());
        }
        col.has_errors = true;
        if !via_import {
            col.mods.push(root.clone());
        }
        return Ok(log);
    }
    let mut log = log;
    for m in LArray::<Obj>::cast_ref(rc.field(0)).iter() {
        let lib = m.ctor().expect("a Module").field(0);
        if lean_types::externs::init::prelude::name_beq(
            lean_types::init::prelude::Name::cast_ref(lib.ctor().expect("a LeanLib").field(1)),
            lean_types::init::prelude::Name::cast_ref(lib_name),
        ) {
            log = collect_go(c, lib_name, m, col, true, log)?;
        }
    }
    col.mods.push(root.clone());
    Ok(log)
}

/// `LeanLib.recCollectLocalModules self`: the library's modules and their local imports, imports
/// first, each once; when some failed, an error that some modules have bad imports.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Library.0.Lake.LeanLib.recCollectLocalModules",
    world,
    boxed
)]
pub fn lean_lib_rec_collect_local_modules(
    lib: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let c = FCx {
        fetch: &fetch,
        pkg,
        stack,
        store,
        ctx,
    };
    crate::build::register::ensure_job_rs(Obj::boxed(0), log, |log| {
        let lib_name = lib.ctor().expect("a LeanLib").field(1).clone();
        let mut l = crate::util::elog::Log::of(log);
        let mods = match l.io(get_module_array_l(lib.clone())) {
            Ok(m) => m,
            Err(f) => return l.finish(Err(f)),
        };
        let mut log = l.take();
        let mut col = Collection::default();
        for m in mods.iter() {
            match collect_go(&c, &lib_name, m, &mut col, false, log) {
                Ok(l) => log = l,
                Err(r) => return r,
            }
        }
        let mut l = crate::util::elog::Log::of(log);
        if col.has_errors {
            l.push(
                crate::util::elog::ERROR,
                &format!(
                    "{}: some modules have bad imports or could not be read",
                    name_str(&lib_name)
                ),
            );
        }
        let job = job_pure_anon(LArray::from_vec(col.mods).into_obj());
        eresult(0, job, l.take())
    })
}

/// `Job.pure a` of an anonymous data kind, in a new state, without a caption.
fn job_pure_anon(a: Obj) -> Obj {
    let s = crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        crate::build::trace::build_trace_nil(LString::new("<nil>")),
        lean_obj::Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let task = lean_obj::LTask::pure(eresult(0, a, s)).into_obj();
    Obj::new_ctor(0, [task, Obj::boxed(0), LString::new("").into_obj()], 1)
        .u8(0, 0)
        .finish()
}

lean_obj::global! {
    pub static DATA_KIND_FILE_PATH_L: Obj = "l_Lake_instDataKindFilePath";
    pub static DATA_KIND_DYNLIB_L: Obj = "l_Lake_instDataKindDynlib";
}

/// `mods.flatMapM fun mod => mod.nativeFacets shouldExport |>.mapM (·.fetch mod)`.
#[allow(clippy::too_many_arguments)]
fn native_jobs(
    c: &FCx<'_>,
    mods: &LArray<Obj>,
    should_export: bool,
    mut log: Obj,
) -> Result<(Vec<Obj>, Obj), Obj> {
    let mut jobs = Vec::new();
    for m in mods.iter() {
        for facet in crate::config::module::module_native_facets(m.clone(), should_export).iter() {
            let r = crate::build::fetch::module_facet_fetch(
                facet.clone(),
                m.clone(),
                c.fetch.clone(),
                c.pkg,
                c.stack,
                c.store,
                c.ctx,
                log,
            );
            let (j, l) = parts(r)?;
            jobs.push(j);
            log = l;
        }
    }
    Ok((jobs, log))
}

/// `targets.mapM (·.fetchIn pkg)` of a `TargetArray` of the given data kind.
fn fetch_targets_in(
    c: &FCx<'_>,
    kind: &Obj,
    p: &Obj,
    targets: &LArray<Obj>,
    mut log: Obj,
) -> Result<(Vec<Obj>, Obj), Obj> {
    let mut jobs = Vec::new();
    for t in targets.iter() {
        let r = crate::build::target_fetch::target_fetch_in_port(
            kind.clone(),
            p.clone(),
            t.clone(),
            c.fetch.clone(),
            c.pkg,
            c.stack,
            c.store,
            c.ctx,
            log,
        );
        let (j, l) = parts(r)?;
        jobs.push(j);
        log = l;
    }
    Ok((jobs, log))
}

/// `LeanLib.recBuildStatic self shouldExport`: in the library's package, its modules' native
/// objects (exported or not) and its extra link objects archived into the static library (an
/// `a` artifact, restored); registered as `<name>:static`, with `(with|without exports)` when
/// verbose.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Library.0.Lake.LeanLib.recBuildStatic",
    world,
    boxed
)]
pub fn lean_lib_rec_build_static(
    lib: Obj,
    should_export: bool,
    fetch: Obj,
    _pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let verbose = ctx
        .ctor()
        .expect("a BuildContext")
        .field(0)
        .ctor()
        .expect("a BuildConfig")
        .u8(4)
        == 2;
    let suffix = match (verbose, should_export) {
        (false, _) => "",
        (true, true) => " (with exports)",
        (true, false) => " (without exports)",
    };
    let lc = lib.ctor().expect("a LeanLib");
    let caption = LString::new(&format!("{}:static{suffix}", name_str(lc.field(1))));
    let p = lc.field(0).clone();
    let cur = LOption::some(p.clone());
    let c = FCx {
        fetch: &fetch,
        pkg: &cur,
        stack,
        store,
        ctx,
    };
    crate::build::register::with_register_job_rs(
        DATA_KIND_FILE_PATH_L.get().clone(),
        caption,
        false,
        ctx,
        log,
        |log| {
            let run = || -> Result<Obj, Obj> {
                let (mj, log) = parts(build_info_fetch(
                    infos::modules(lib.clone()),
                    fetch.clone(),
                    &cur,
                    stack,
                    store,
                    ctx,
                    log,
                ))?;
                let (mods, log) = parts(crate::build::job_monad::job_await(mj, log))?;
                let (mut o_jobs, log) =
                    native_jobs(&c, LArray::<Obj>::cast_ref(&mods), should_export, log)?;
                let more = crate::config::lean_lib::more_link_objs(lib.clone());
                let (more_jobs, log) =
                    fetch_targets_in(&c, DATA_KIND_FILE_PATH_L.get(), &p, &more, log)?;
                o_jobs.extend(more_jobs);
                let lib_file = if should_export {
                    crate::config::lean_lib::static_export_lib_file(lib.clone())
                } else {
                    crate::config::lean_lib::static_lib_file(lib.clone())
                };
                let bootstrap = crate::config::package::bootstrap(&p);
                let objs = crate::build::job_monad::collect_array(
                    &LArray::from_vec(o_jobs),
                    LString::new("objs"),
                );
                let lf = lean_obj::Shared::new(lib_file);
                let body = move |m: &mut crate::build::job_m::JobM<'_>,
                                 o_files: Obj,
                                 pkg_q: &LOption<Obj>| {
                    let (lf2, files) = (lf.clone(), lean_obj::Shared::new(o_files));
                    let build = crate::build::common::job_action(move |m| {
                        let lean = crate::build::common::lean_install(m);
                        let ar = lean_types::init::system::file_path::FilePath::cast_ref(
                            lean.ctor().expect("a LeanInstall").field(13),
                        )
                        .clone();
                        let thin = bootstrap && cfg!(windows) && should_export;
                        let files =
                            LArray::<lean_types::init::system::file_path::FilePath>::cast_ref(
                                files.get(),
                            )
                            .clone();
                        let r = if bootstrap && cfg!(target_os = "macos") {
                            crate::build::actions::libtool_static(
                                lf2.get().clone(),
                                &files,
                                m.log.take(),
                            )
                        } else {
                            crate::build::actions::compile_static_lib(
                                lf2.get().clone(),
                                files,
                                ar,
                                thin,
                                m.log.take(),
                            )
                        };
                        crate::build::common::adopt_log(m, r)
                    });
                    m.add_trace(crate::build::common::maker_trace());
                    let art = crate::build::common::build_artifact_in_pub(
                        m,
                        lf.get(),
                        &build,
                        "a",
                        true,
                        false,
                        pkg_q,
                    )?;
                    Ok(art.ctor().expect("an Artifact").field(1).clone())
                };
                let trace = crate::build::trace::build_trace_nil(LString::new("<nil>"));
                let job = crate::build::common::map_file_job(
                    objs,
                    body,
                    fetch.clone(),
                    &cur,
                    stack,
                    store,
                    ctx,
                    &trace,
                );
                Ok(eresult(0, job, log))
            };
            run().unwrap_or_else(|r| r)
        },
    )
}

/// spec 015 FR85: whether the library `lib`, which Lake precompiles, runs from its modules' IR, without a
/// shared library: one of Lean code alone that needs the native code of a downloaded package, or that
/// `SLEAN_TUNE=precompile=memory` asks it of.
pub(crate) fn runs_from_ir(c: &FCx<'_>, lib: &Obj, log: Obj) -> Result<(bool, Obj), Obj> {
    use crate::build::native_precompile::{known_native_lib, note_native_lib, wanted};
    if let Some(known) = known_native_lib(lib) {
        return Ok((known, log));
    }
    let (wanted, log) = match wanted() {
        Some(wanted) => (wanted, log),
        None => needs_archive(c, lib, log)?,
    };
    Ok((note_native_lib(lib, wanted), log))
}

/// spec 031 FR18: whether a module of the library `lib` imports, however far, one of a package whose build
/// directory came from a downloaded archive: the library's native code needs the archive's then.
fn needs_archive(c: &FCx<'_>, lib: &Obj, log: Obj) -> Result<(bool, Obj), Obj> {
    let fetch = |info: Obj, log: Obj| {
        let f = c.fetch.clone();
        let (job, log) = parts(build_info_fetch(
            info, f, c.pkg, c.stack, c.store, c.ctx, log,
        ))?;
        parts(crate::build::job_monad::job_await(job, log))
    };
    let (mods, mut log) = fetch(infos::modules(lib.clone()), log)?;
    let mut packages = std::collections::BTreeSet::new();
    for m in LArray::<Obj>::cast_ref(&mods).iter() {
        let (imps, l) = fetch(infos::trans_imports(m.clone()), log)?;
        log = l;
        for imp in LArray::<Obj>::cast_ref(&imps).iter() {
            use lean_types::init::system::file_path::FilePathApi as _;
            let pkg = crate::config::module::module_pkg(imp);
            let dir = crate::config::package::build_dir(pkg.clone());
            if !packages.insert(dir.to_string().as_str().to_string()) {
                continue;
            }
            // (its archive is there once this is done)
            log = fetch(infos::package_extra_dep(pkg.clone()), log)?.1;
            if crate::build::package::from_archive(&pkg) {
                return Ok((true, log));
            }
        }
    }
    Ok((false, log))
}

/// `LeanLib.recBuildShared self`: in the library's package, the shared library of its modules'
/// exported native objects and extra link objects, linked against the shared libraries of the
/// other libraries its modules import, its extra link libraries and its package's extern
/// libraries' dynlibs (`buildLeanSharedLib`); registered as `<name>:shared`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Library.0.Lake.LeanLib.recBuildShared",
    world,
    boxed
)]
pub fn lean_lib_rec_build_shared(
    lib: Obj,
    fetch: Obj,
    _pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let lc = lib.ctor().expect("a LeanLib");
    let name = lc.field(1).clone();
    let caption = LString::new(&format!("{}:shared", name_str(&name)));
    let p = lc.field(0).clone();
    let cur = LOption::some(p.clone());
    let c = FCx {
        fetch: &fetch,
        pkg: &cur,
        stack,
        store,
        ctx,
    };
    crate::build::register::with_register_job_rs(
        DATA_KIND_DYNLIB_L.get().clone(),
        caption,
        false,
        ctx,
        log,
        |log| {
            let run = || -> Result<Obj, Obj> {
                let (mj, log) = parts(build_info_fetch(
                    infos::modules(lib.clone()),
                    fetch.clone(),
                    &cur,
                    stack,
                    store,
                    ctx,
                    log,
                ))?;
                let (mods, log) = parts(crate::build::job_monad::job_await(mj, log))?;
                let mods = LArray::<Obj>::cast_ref(&mods).clone();
                let (mut obj_jobs, log) = native_jobs(&c, &mods, true, log)?;
                let more = crate::config::lean_lib::more_link_objs(lib.clone());
                let (more_jobs, mut log) =
                    fetch_targets_in(&c, DATA_KIND_FILE_PATH_L.get(), &p, &more, log)?;
                obj_jobs.extend(more_jobs);
                // `OrdModuleSet` of the modules' transitive imports, in first-insertion order.
                let mut seen = std::collections::BTreeSet::new();
                let mut imps = Vec::new();
                for m in mods.iter() {
                    let (j, l) = parts(build_info_fetch(
                        infos::trans_imports(m.clone()),
                        fetch.clone(),
                        &cur,
                        stack,
                        store,
                        ctx,
                        log,
                    ))?;
                    let (ti, l) = parts(crate::build::job_monad::job_await(j, l))?;
                    log = l;
                    for imp in LArray::<Obj>::cast_ref(&ti).iter() {
                        if seen.insert(ModKey(mod_name(imp))) {
                            imps.push(imp.clone());
                        }
                    }
                }
                let mut libs = std::collections::BTreeSet::new();
                libs.insert(ModKey(
                    lean_types::init::prelude::Name::cast_ref(&name).clone(),
                ));
                let mut lib_jobs = Vec::new();
                for imp in &imps {
                    let ilib = imp.ctor().expect("a Module").field(0).clone();
                    let iname = lean_types::init::prelude::Name::cast_ref(
                        ilib.ctor().expect("a LeanLib").field(1),
                    )
                    .clone();
                    if libs.contains(&ModKey(iname.clone())) {
                        continue;
                    }
                    // spec 031 FR18: an archive's library is never built from its C, linked or
                    // loaded; this library, which needs its native code, is never loaded either.
                    if crate::build::package::from_archive(&crate::config::module::module_pkg(imp))
                    {
                        crate::build::module_imports::note_needs_archived(
                            &crate::config::lean_lib::shared_lib_file(lib.clone()),
                        );
                        libs.insert(ModKey(iname));
                        continue;
                    }
                    let (j, l) = parts(build_info_fetch(
                        infos::lean_lib_shared(ilib),
                        fetch.clone(),
                        &cur,
                        stack,
                        store,
                        ctx,
                        log,
                    ))?;
                    lib_jobs.push(j);
                    log = l;
                    libs.insert(ModKey(iname));
                }
                let more_libs = crate::config::lean_lib::more_link_libs(lib.clone());
                let (ml, l) = fetch_targets_in(&c, DATA_KIND_DYNLIB_L.get(), &p, &more_libs, log)?;
                lib_jobs.extend(ml);
                log = l;
                for el in crate::config::config_target::extern_libs(p.clone()).iter() {
                    let (j, l) = parts(build_info_fetch(
                        infos::extern_lib_dynlib(el.clone()),
                        fetch.clone(),
                        &cur,
                        stack,
                        store,
                        ctx,
                        log,
                    ))?;
                    lib_jobs.push(j);
                    log = l;
                }
                let trace = crate::build::trace::build_trace_nil(LString::new("<nil>"));
                let job = crate::build::common::build_lean_shared_lib(
                    crate::config::lean_lib::lib_name(lib.clone()),
                    crate::config::lean_lib::shared_lib_file(lib.clone()),
                    &LArray::from_vec(obj_jobs),
                    LArray::from_vec(lib_jobs),
                    crate::config::lean_lib::weak_link_args(lib.clone()),
                    crate::config::lean_lib::link_args(lib.clone()),
                    crate::config::lean_lib::is_plugin(lib.clone()),
                    cfg!(windows),
                    LOption::none(),
                    fetch.clone(),
                    &cur,
                    stack,
                    store,
                    ctx,
                    &trace,
                );
                Ok(eresult(0, job, log))
            };
            run().unwrap_or_else(|r| r)
        },
    )
}
