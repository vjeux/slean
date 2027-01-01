//! Port of the import facets of Lake's `Lake.Build.Module` (`src/lake/Lake/Build/Module.lean`):
//! a module's parsed imports and its transitive and precompiled imports. The rest of the module
//! stays compiled for now.
//!
//! A `ModuleInput` holds `[path, trace, header, imports]`; a `ModuleImport` `[toImport,
//! module?]`. Modules are equal when their names (field 1) are (`ModuleSet`).

use crate::build::fetch::build_info_fetch;
use crate::build::infos;
use crate::build::job_m::Store;
use crate::build::module_hash::ModuleHash;
use crate::build::native_slean::Went;
use crate::build::register::ensure_job_rs;
use crate::build::{ahead, below};
use crate::util::elog::parts;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::file_path::FilePathApi;
use lean_types::lean::environment::OLeanLevel;
use slean_base::made::By;
use slean_base::part::Part;
use slean_base::sync::{Arc, Mutex};
use slean_pack::grown::Kept;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn eresult(tag: u8, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(tag, [a, s], 0).finish()
}

lean_obj::import! {
    /// `Task.map f t prio sync` (not kept alive).
    fn task_map_m(f: Obj, t: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_map_core";
    /// `Task.bind x f prio sync` (not kept alive).
    fn task_bind_m(x: Obj, f: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_bind_core";
}

/// A module's name, ordered by `Name.quickCmp` (equal exactly when the names are).
pub(crate) struct ModKey(pub Name);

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

/// A module's name as an `OrdSet` key: shared, as the import sets are filled from Lake's job
/// threads.
pub(crate) struct SharedModKey(lean_obj::Shared<Name>);

impl SharedModKey {
    pub(crate) fn of(name: &Name) -> Self {
        SharedModKey(lean_obj::Shared::new(name.clone()))
    }
}

impl PartialEq for SharedModKey {
    fn eq(&self, o: &Self) -> bool {
        slean_rt::containers::name::quick_cmp(self.0.get(), o.0.get()) == std::cmp::Ordering::Equal
    }
}
impl Eq for SharedModKey {}
impl PartialOrd for SharedModKey {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for SharedModKey {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        slean_rt::containers::name::quick_cmp(self.0.get(), o.0.get())
    }
}

/// An `OrdModuleSet`: modules in first-insertion order without repeats.
#[derive(Default)]
struct OrdSet {
    seen: std::collections::BTreeSet<SharedModKey>,
    mods: Vec<lean_obj::Shared<Obj>>,
}

impl OrdSet {
    fn insert(&mut self, m: &Obj) {
        let key = SharedModKey::of(Name::cast_ref(field(m, 1)));
        if self.seen.insert(key) {
            self.mods.push(lean_obj::Shared::new(m.clone()));
        }
    }
    fn to_array(&self) -> Obj {
        LArray::from_vec(self.mods.iter().map(|m| m.get().clone()).collect()).into_obj()
    }
}

fn default_state() -> Obj {
    crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        crate::build::trace::build_trace_nil(LString::new("<nil>")),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    )
}

/// `Job.ofTask task` of an anonymous data kind, without a caption.
fn job_of_task(task: Obj) -> Obj {
    Obj::new_ctor(0, [task, Obj::boxed(0), LString::new("").into_obj()], 1)
        .u8(0, 0)
        .finish()
}

/// `Module.fetchExportInfo self`: its `metaExportInfo` facet.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.fetchExportInfo",
    world,
    boxed
)]
pub fn module_fetch_export_info(
    m: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    build_info_fetch(
        infos::module_meta_export_info(m),
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

/// `Module.recParseImports mod`: the input's resolved imports, each once, in order (a sync map
/// of the input job).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.recParseImports",
    world,
    boxed
)]
pub fn module_rec_parse_imports(
    m: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let (job, log) = match parts(build_info_fetch(
        infos::input(m),
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        log,
    )) {
        Ok(p) => p,
        Err(r) => return r,
    };
    let body = |_: &mut crate::build::job_m::JobM<'_>, input: Obj, _: &LOption<Obj>| {
        let mut set = OrdSet::default();
        for imp in LArray::<Obj>::cast_ref(field(&input, 3)).iter() {
            if let Some(md) = LOption::<Obj>::cast_ref(field(imp, 1)).get() {
                set.insert(md);
            }
        }
        Ok(set.to_array())
    };
    let trace = crate::build::trace::build_trace_nil(LString::new("<nil>"));
    let j = crate::build::common::map_job_kind_sync(
        Obj::boxed(0),
        job,
        body,
        true,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        &trace,
    );
    eresult(0, j, log)
}

/// `collectImportsAux fileName imports f`: the imports' transitive sets (`f`: whether to include
/// the import itself, and its job) folded in order into one `OrdModuleSet` job; a failed import
/// logs `<file>: bad import '<name>'` and fails the job (at position 0, or at its first error).
#[allow(clippy::too_many_arguments)]
fn collect_imports_aux(
    file_name: &str,
    imports: &LArray<Obj>,
    f: impl Fn(&Obj, Obj) -> Result<(bool, Obj, Obj), Obj>,
    log: Obj,
) -> Result<(Obj, Obj), Obj> {
    let mut imps = Vec::new();
    let mut log = log;
    for imp in imports.iter() {
        let (include_self, job, l) = f(imp, log)?;
        imps.push((imp.clone(), job, include_self));
        log = l;
    }
    let acc = Arc::new(Mutex::new(OrdSet::default()));
    let mut task = lean_obj::LTask::pure(eresult(0, Obj::boxed(0), default_state())).into_obj();
    for (imp, job, include_self) in imps {
        let imp_s = lean_obj::Shared::new(imp);
        let imp_task = lean_obj::Shared::new(field(&job, 0).clone());
        let acc = acc.clone();
        let file = file_name.to_string();
        let bind = Closure::from_fn(1, move |args| {
            let r = lean_obj::Shared::new(args[0].clone());
            let (acc, imp_s, file) = (acc.clone(), imp_s.clone(), file.clone());
            let map = Closure::from_fn(1, move |args| {
                let it = args[0].ctor().expect("a JobResult");
                let rc = r.get().ctor().expect("a JobResult");
                if it.tag() == 0 {
                    if rc.tag() == 0 {
                        let mut a = acc.lock().expect("the import set");
                        for t in LArray::<Obj>::cast_ref(it.field(0)).iter() {
                            a.insert(t);
                        }
                        if include_self {
                            a.insert(imp_s.get());
                        }
                    }
                    r.get().clone()
                } else {
                    let name = LString::new(&Name::cast_ref(field(imp_s.get(), 1)).to_string());
                    let entry = Obj::new_ctor(
                        0,
                        [
                            LString::new(&format!("{file}: bad import '{}'", name.as_str()))
                                .into_obj(),
                        ],
                        1,
                    )
                    .u8(0, crate::util::elog::ERROR)
                    .finish();
                    let s =
                        crate::build::job_basic::job_state_log_entry(entry, rc.field(1).clone());
                    let e = if rc.tag() == 0 {
                        Nat::from_u64(0).into_obj()
                    } else {
                        rc.field(0).clone()
                    };
                    eresult(1, e, s)
                }
            });
            task_map_m(map.into_obj(), imp_task.get().clone(), 0, 1, 0)
        });
        task = task_bind_m(task, bind.into_obj(), 0, 1, 0);
    }
    let fin = Closure::from_fn(1, move |args| {
        let c = args[0].ctor().expect("a JobResult");
        if c.tag() == 0 {
            eresult(
                0,
                acc.lock().expect("the import set").to_array(),
                c.field(1).clone(),
            )
        } else {
            args[0].clone()
        }
    });
    let task = task_map_m(fin.into_obj(), task, 0, 1, 0);
    Ok((job_of_task(task), log))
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

/// `recComputeTransImports` / `recComputePrecompileImports`: the module's imports (awaited)
/// collected with each import's facet.
#[allow(clippy::too_many_arguments)]
fn rec_compute_imports(
    m: Obj,
    precompile: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    ensure_job_rs(Obj::boxed(0), log, |log| {
        let run = || -> Result<Obj, Obj> {
            let file = crate::config::module::module_rel_lean_file(m.clone())
                .to_string()
                .as_str()
                .to_string();
            let (imports, log) = fetch_await(
                infos::imports(m.clone()),
                &fetch,
                pkg,
                stack,
                store,
                ctx,
                log,
            )?;
            let f = |imp: &Obj, log: Obj| -> Result<(bool, Obj, Obj), Obj> {
                let (include_self, info) = if precompile {
                    let lib = field(imp, 0);
                    (
                        crate::config::lean_lib::should_precompile(lib),
                        infos::precompile_imports(imp.clone()),
                    )
                } else {
                    (true, infos::trans_imports(imp.clone()))
                };
                let (job, log) = parts(build_info_fetch(
                    info,
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    log,
                ))?;
                Ok((include_self, job, log))
            };
            let (job, log) = collect_imports_aux(&file, LArray::<Obj>::cast_ref(&imports), f, log)?;
            Ok(eresult(0, job, log))
        };
        run().unwrap_or_else(|r| r)
    })
}

/// `Module.recComputeTransImports mod`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.recComputeTransImports",
    world,
    boxed
)]
pub fn module_rec_compute_trans_imports(
    m: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    rec_compute_imports(m, false, fetch, pkg, stack, store, ctx, log)
}

/// `Module.recComputePrecompileImports mod`: imports of libraries that precompile are included.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.recComputePrecompileImports",
    world,
    boxed
)]
pub fn module_rec_compute_precompile_imports(
    m: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    rec_compute_imports(m, true, fetch, pkg, stack, store, ctx, log)
}

lean_obj::global! {
    pub static DATA_KIND_DYNLIB_M: Obj = "l_Lake_instDataKindDynlib";
}

/// The kind of a library's job.
pub(crate) fn dynlib_kind() -> Obj {
    DATA_KIND_DYNLIB_M.get().clone()
}

fn lib_of(m: &Obj) -> &Obj {
    field(m, 0)
}

fn lib_name(m: &Obj) -> Name {
    Name::cast_ref(field(lib_of(m), 1)).clone()
}

/// spec 031 FR18: which `Dynlib`s of downloaded archives' packages aren't there, by path, as they are asked for
/// ([`Archived::lacks`]).
#[derive(Default)]
pub(crate) struct Archived(std::collections::HashMap<String, Option<String>>);

impl Archived {
    /// The file for want of which `lib` can't be loaded, if so: it, or a library that it's linked with, was a downloaded archive's,
    /// whose binaries were removed, and hasn't been made here since. (What is in an archive's directory was made here.) A library is
    /// looked at once, however many others were linked with it: 30 modules each importing the two before it reach
    /// the first in a million ways.
    pub(crate) fn lacks(&mut self, lib: &Obj) -> Option<String> {
        let path = lean_types::init::system::file_path::FilePath::cast_ref(field(lib, 0));
        let path = path.to_string().as_str().to_string();
        if let Some(known) = self.0.get(&path) {
            return known.clone();
        }
        let file = std::path::Path::new(&path);
        let is_gone = crate::build::archive::in_archive(file) && !slean_base::observe::exists(file);
        let linked = LArray::<Obj>::cast_ref(field(lib, 2));
        let lacks = match is_gone {
            true => Some(path.clone()),
            false => linked.iter().find_map(|d| self.lacks(d)),
        };
        self.0.insert(path, lacks.clone());
        lacks
    }
}

/// `Module.fetchImportLibs self imps precompileModules precompileImports`: for each other library
/// imported, once, its shared library when it (or every import) precompiles; for modules of the module's
/// own library, their dynlibs when its modules precompile. What a shared library is linked with: a
/// `lean` loads [`crate::build::in_memory::import_libs`].
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.fetchImportLibs",
    world,
    boxed
)]
pub fn module_fetch_import_libs(
    this: &Obj,
    imps: &LArray<Obj>,
    precompile_modules: bool,
    precompile_imports: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let own = lib_name(this);
    let mut libs = std::collections::BTreeSet::new();
    let mut jobs = Vec::new();
    let mut log = log;
    for imp in imps.iter() {
        let n = lib_name(imp);
        if libs.contains(&ModKey(n.clone())) {
            continue;
        }
        let is_own = lean_types::externs::init::prelude::name_beq(&own, &n);
        let info = if is_own {
            precompile_modules.then(|| infos::module_dynlib(imp.clone()))
        } else {
            (precompile_imports || crate::config::lean_lib::should_precompile(lib_of(imp)))
                .then(|| infos::lean_lib_shared(lib_of(imp).clone()))
        };
        if let Some(info) = info {
            let r = build_info_fetch(info, fetch.clone(), pkg, stack, store, ctx, log);
            match parts(r) {
                Ok((j, l)) => {
                    jobs.push(j);
                    log = l;
                }
                Err(r) => return r,
            }
        }
        if !is_own {
            libs.insert(ModKey(n));
        }
    }
    eresult(0, LArray::from_vec(jobs).into_obj(), log)
}

/// `fetchImportLibs mods`: what the `lean` of a file outside the workspace's modules loads of the
/// precompiled libraries among the modules' libraries ([`crate::build::in_memory::import_libs`]),
/// collected as "import dynlibs".
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.fetchImportLibs", world, boxed)]
pub fn fetch_import_libs(
    mods: &LArray<Obj>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let cx = crate::build::in_memory::Cx {
        fetch,
        pkg,
        stack,
        store,
        ctx,
    };
    match crate::build::in_memory::import_libs(None, mods, false, false, &cx, log) {
        Ok((libs, log)) => eresult(0, libs.imports, log),
        Err(r) => r,
    }
}

/// `mkLoadOrder.go lib ps v o`: the library after its dependencies and runtime-only
/// dependencies, each once (by name); a library on the path is a cycle (the library, then the
/// path back to it).
fn load_order_go(
    lib: &Obj,
    ps: &[String],
    v: &mut std::collections::BTreeSet<String>,
    o: &mut Vec<Obj>,
) -> Result<(), Vec<String>> {
    let name = LString::cast_ref(field(lib, 1)).as_str().to_string();
    if v.contains(&name) {
        return Ok(());
    }
    if ps.contains(&name) {
        let mut cycle = vec![name];
        cycle.extend(ps.iter().cloned());
        return Err(cycle);
    }
    let mut ps2 = vec![name.clone()];
    ps2.extend(ps.iter().cloned());
    v.insert(name);
    for i in [2, 3] {
        for d in LArray::<Obj>::cast_ref(field(lib, i)).iter() {
            load_order_go(d, &ps2, v, o)?;
        }
    }
    o.push(lib.clone());
    Ok(())
}

/// `mkLoadOrder libs` within a port: the libraries in load order, else Lake's cycle error.
fn load_order(
    libs: &LArray<Obj>,
    log: &mut crate::util::elog::Log,
) -> Result<Vec<Obj>, crate::util::elog::Failed> {
    let mut v = std::collections::BTreeSet::new();
    let mut o = Vec::new();
    for lib in libs.iter() {
        if let Err(cycle) = load_order_go(lib, &[], &mut v, &mut o) {
            let lines: Vec<String> = cycle.iter().map(|n| format!("  {n}")).collect();
            return Err(log.error(&format!("library dependency cycle:\n{}", lines.join("\n"))));
        }
    }
    Ok(o)
}

/// `Lake.mkLoadOrder libs`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.mkLoadOrder", world, boxed, red_arg(x0 borrowed, x6, void), red_arg_boxed)]
pub fn mk_load_order(
    libs: &LArray<Obj>,
    _fetch: &Obj,
    _pkg: &LOption<Obj>,
    _stack: &Obj,
    _store: &Store,
    _ctx: &Obj,
    log: Obj,
) -> Obj {
    let mut log = crate::util::elog::Log::of(log);
    let r = load_order(libs, &mut log).map(|o| LArray::from_vec(o).into_obj());
    log.finish(r)
}

/// Whether Lake's shared library is loaded with the plugins `ps` and the dynamic libraries `ds`: on Linux
/// and macOS, when any is a shared library; and when all are in memory, where the file `is_on_lake`. (spec
/// 015 FR77: slean's `lean` has Lake in it, and loads those in memory into any process. With Lake's library
/// a file has a process to itself, and only one that imports what that registers can tell.)
fn loads_lake<E>(
    ps: &[Obj],
    ds: &[Obj],
    is_on_lake: impl FnOnce() -> Result<bool, E>,
) -> Result<bool, E> {
    let is_list = |lib: &Obj| {
        let path = lean_types::init::system::file_path::FilePath::cast_ref(field(lib, 0));
        slean_base::natives::is_load_list(path.to_string().as_str())
    };
    let mut all = ps.iter().chain(ds).peekable();
    if all.peek().is_none() || !(cfg!(target_os = "linux") || cfg!(target_os = "macos")) {
        return Ok(false);
    }
    match all.all(is_list) {
        true => is_on_lake(),
        false => Ok(true),
    }
}

/// `computeModuleDeps impLibs externLibs dynlibs plugins`: the import libraries in load order,
/// plugins among them added to the plugins and the rest after the extern libraries and dynlibs;
/// on Linux and macOS, Lake's shared library first among the plugins ([`loads_lake`], of a file that nobody
/// names here). A `ModuleDeps` holds `[dynlibs, plugins]`; a `LakeInstall` holds `sharedDynlib` at field 4.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.computeModuleDeps", world, boxed)]
pub fn compute_module_deps(
    imp_libs: &LArray<Obj>,
    extern_libs: LArray<Obj>,
    dynlibs: &LArray<Obj>,
    plugins: LArray<Obj>,
    _fetch: &Obj,
    _pkg: &LOption<Obj>,
    _stack: &Obj,
    _store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let mut log = crate::util::elog::Log::of(log);
    let r = module_deps(imp_libs, &extern_libs, dynlibs, &plugins, &mut log);
    let r = r.map(|(ds, ps)| {
        let loads = loads_lake(&ps, &ds, || Ok::<_, ()>(true)) == Ok(true);
        with_lake(loads, ds, ps, ctx)
    });
    let r = r.map(|(ds, ps)| {
        let lists = [ds, ps].map(|l| LArray::from_vec(l).into_obj());
        Obj::new_ctor(0, lists, 0).finish()
    });
    log.finish(r)
}

// ----- Import information (`fetchImportInfo`).

fn job_of(task: Obj) -> Obj {
    job_of_task(task)
}

/// The pending `s.zipWith (sync := true) (·.addImport nonModule imp ·) importJob` steps applied to
/// `s` as one job ([`crate::build::job_monad::zip_fold`]: the import info grows in place, spec
/// 031 FR21), `pending` emptied.
fn flush_imports(s: Obj, pending: &mut Vec<(Obj, Obj)>, non_module: bool) -> Obj {
    if pending.is_empty() {
        return s;
    }
    let (imps, jobs): (Vec<Obj>, Vec<Obj>) = std::mem::take(pending).into_iter().unzip();
    let imps: Vec<lean_obj::Shared<Obj>> = imps.into_iter().map(lean_obj::Shared::new).collect();
    crate::build::job_monad::zip_fold(s, jobs, move |info, i, exp| {
        let imp = lean_types::lean::setup::Import::cast_ref(imps[i].get()).clone();
        crate::build::module_misc::add_import(info, non_module, imp, exp)
    })
}

/// `fetchImportInfo fileName pkgName modName header allowNonModules`: the import information of
/// a header, each import's export information added (`addImport`; several modules of that name
/// must agree on their disambiguation hash, else Lake's error). A module importing itself
/// fails; a non-module file importing a module-system module warns.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.fetchImportInfo", world, boxed)]
pub fn fetch_import_info(
    file_name: LString,
    pkg_name: &Name,
    mod_name: Name,
    header: &lean_types::lean::setup::ModuleHeader,
    allow_non_modules: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let hc = header.as_obj().ctor().expect("a ModuleHeader");
    let non_module = hc.u8(0) == 0;
    let info = crate::build::module_misc::import_info_nil(mod_name.clone());
    let mut s = job_of(lean_obj::LTask::pure(eresult(0, info, default_state())).into_obj());
    let mut pending: Vec<(Obj, Obj)> = Vec::new();
    let mut log = crate::util::elog::Log::of(log);
    let file = file_name.as_str().to_string();
    let ws = field(ctx, 1).clone();
    let imports = LArray::<Obj>::cast_ref(hc.field(0));
    let mut imports: std::collections::VecDeque<Obj> = imports.iter().cloned().collect();
    let mut brought: Vec<Name> = Vec::new();
    let cx = crate::build::in_memory::Cx {
        fetch: fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
    };
    let finds = crate::config::config_target::Finds::of(&ws);
    let roots = match ahead::may_begin() {
        false => Vec::new(),
        true => {
            let mods = imports
                .iter()
                .map(|imp| finds.imported(Name::cast_ref(field(imp, 0)), Some(pkg_name)));
            let mods: Vec<Obj> = mods
                .flat_map(|mods| mods.iter().cloned().collect::<Vec<_>>())
                .collect();
            mods.into_iter()
                .map(|m| (m, ahead::Asked::Import))
                .collect()
        }
    };
    let mut ahead = ahead::make(&roots, &cx);
    while let Some(imp) = imports.pop_front() {
        let imp = &imp;
        let imp_mod = Name::cast_ref(field(imp, 0)).clone();
        if lean_types::externs::init::prelude::name_beq(&mod_name, &imp_mod) {
            log.push(
                crate::util::elog::ERROR,
                &format!("{file}: module imports itself"),
            );
            crate::build::beyond::note_itself(store, pkg_name, &mod_name);
            let st = default_state();
            // `return .error`: the steps so far are dropped with `s`.
            pending.clear();
            s = job_of(
                lean_obj::LTask::pure(eresult(1, Nat::from_u64(0).into_obj(), st)).into_obj(),
            );
            continue;
        }
        let mods = finds.imported(&imp_mod, Some(pkg_name));
        if non_module && !allow_non_modules {
            if let Some(md) = mods
                .iter()
                .find(|m| crate::config::module::module_requires_module_system(m))
            {
                let mp = field(field(md, 0), 0);
                if lean_types::externs::init::prelude::name_beq(
                    pkg_name,
                    Name::cast_ref(field(mp, 2)),
                ) {
                    log.push(
                        2,
                        &format!("{file}: missing `module` header as required by the `requiresModuleSystem` option"),
                    );
                } else {
                    let im = LString::new(&imp_mod.to_string());
                    log.push(
                        2,
                        &format!(
                            "{file}: imports `{}` from package `{}`, which is designed for use with the module system; consider adding `module` to the start of this file",
                            im.as_str(),
                            crate::config::package::pretty_name(mp.clone()).as_str()
                        ),
                    );
                }
            }
        }
        let n = mods.len();
        if n == 0 {
            // spec 031 FR138: a file that nothing builds, or an error.
            let names = crate::build::native_slean::names_of(store);
            let of = (&ws, &*names);
            let brings = crate::build::nobodys::brought_by(&imp_mod, &file, of, &mut log);
            match brings.and_then(|b| Ok((b.trace(&mut log)?, b.built))) {
                Ok((files, built)) => {
                    // (as if the importer had each imported itself, whole)
                    for m in built {
                        let is = |n: &Name| lean_types::externs::init::prelude::name_beq(n, &m);
                        if !brought.iter().any(is) {
                            use lean_types::lean::setup::{Import, ImportApi as _};
                            brought.push(m.clone());
                            imports.push_back(Import::mk(m, true, true, true).into_obj());
                        }
                    }
                    let Some(its) = files else {
                        continue;
                    };
                    s = flush_imports(s, &mut pending, non_module);
                    let its = lean_obj::Shared::new(its);
                    let nothing = lean_obj::LTask::pure(eresult(0, Obj::boxed(0), default_state()));
                    let nothing = vec![job_of(nothing.into_obj())];
                    s = crate::build::job_monad::zip_fold(s, nothing, move |info, _, _| {
                        crate::build::module_misc::add_files(info, its.get().clone())
                    });
                }
                Err(_) => {
                    pending.clear();
                    let failed = eresult(1, Nat::from_u64(0).into_obj(), default_state());
                    s = job_of(lean_obj::LTask::pure(failed).into_obj());
                }
            }
            continue;
        }
        // spec 031 FR115: the build's modules this one waits on.
        if ahead::may_begin() {
            let kept = lean_types::names::kept;
            let module = kept(&mod_name);
            crate::build::lake_workers::schedule::note_imports(&module, [kept(&imp_mod)]);
        }
        let imp_s = lean_obj::Shared::new(imp.clone());
        if n == 1 {
            ahead.comes_to(mods.get(0).expect("a module"));
            let r = module_fetch_export_info(
                mods.get(0).expect("a module").clone(),
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                log.take(),
            );
            let info = match log.adopt(r) {
                Ok(info) => info,
                Err(e) => return log.finish(Err(e)),
            };
            // `s.zipWith (sync := true) (·.addImport nonModule imp ·) importJob`, one job for the
            // run of such steps ([`flush_imports`]).
            pending.push((imp.clone(), info));
        } else {
            s = flush_imports(s, &mut pending, non_module);
            let mut jobs = Vec::with_capacity(n);
            for m in mods.iter() {
                ahead.comes_to(m);
                let r = module_fetch_export_info(
                    m.clone(),
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    log.take(),
                );
                match log.adopt(r) {
                    Ok(info) => jobs.push(info),
                    Err(e) => return log.finish(Err(e)),
                }
            }
            let exp_job = crate::build::job_monad::collect_array(
                &LArray::from_vec(jobs),
                LString::new("<collection>"),
            );
            let exp_s = lean_obj::Shared::new(exp_job);
            let mods_s = lean_obj::Shared::new(mods.clone().into_obj());
            let file_s = file.clone();
            // `s.bindM (sync := true) fun impInfo => expInfosJob.mapM (sync := true) fun expInfos =>`
            let k = Closure::from_fn(8, move |args| {
                let imp_info = lean_obj::Shared::new(args[0].clone());
                let (imp_s, mods_s, file_s) = (imp_s.clone(), mods_s.clone(), file_s.clone());
                let body = move |m: &mut crate::build::job_m::JobM<'_>, exp_infos: Obj, _: &LOption<Obj>| {
                    let infos = LArray::<Obj>::cast_ref(&exp_infos);
                    let imp = imp_s.get();
                    let h0 = crate::build::module_misc::disambiguation_hash(infos.get(0).expect("an export info"), non_module, lean_types::lean::setup::Import::cast_ref(imp));
                    let all_equiv = infos.iter().skip(1).all(|e| crate::build::module_misc::disambiguation_hash(e, non_module, lean_types::lean::setup::Import::cast_ref(imp)) == h0);
                    if !all_equiv {
                        let im = LString::new(&Name::cast_ref(field(imp, 0)).to_string());
                        let mut msg = format!(
                            "{file_s}: could not disambiguate the module `{}`; multiple packages provide distinct definitions:",
                            im.as_str()
                        );
                        let mods = LArray::<Obj>::cast_ref(mods_s.get());
                        for (i, e) in infos.iter().enumerate() {
                            let h = crate::build::trace::to_string_port(crate::build::module_misc::disambiguation_hash(e, non_module, lean_types::lean::setup::Import::cast_ref(imp)));
                            let mp = field(field(mods.get(i).expect("a module"), 0), 0);
                            msg.push_str(&format!("\n  {} (hash: {})", crate::build::module_misc::discriminant(mp.clone()).as_str(), h.as_str()));
                        }
                        return Err(m.log.error(&msg));
                    }
                    let impt = lean_types::lean::setup::Import::cast_ref(imp).clone();
                    Ok(crate::build::module_misc::add_import(imp_info.get().clone(), non_module, impt, infos.get(0).expect("an export info").clone()))
                };
                let pkg_q = LOption::<Obj>::cast_ref(&args[2]).clone();
                let store = Store::cast_ref(&args[4]);
                let st = args[6].clone();
                let trace = field(&st, 1).clone();
                let j = crate::build::common::map_job_kind_sync(
                    Obj::boxed(0),
                    exp_s.get().clone(),
                    body,
                    true,
                    args[1].clone(),
                    &pkg_q,
                    &args[3],
                    store,
                    &args[5],
                    &trace,
                );
                eresult(0, j, st)
            })
            .into_obj();
            let trace = crate::build::trace::build_trace_nil(LString::new("<nil>"));
            s = crate::build::job_monad::bind_m(
                Obj::boxed(0),
                s,
                k,
                Nat::from_u64(0),
                true,
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                &trace,
            );
        }
    }
    let s = flush_imports(s, &mut pending, non_module);
    log.finish(Ok(s))
}

// ----- Export information.

pub(crate) fn mod_name_str(m: &Obj) -> String {
    Name::cast_ref(field(m, 1)).to_string()
}

fn art_path(a: &Obj) -> Obj {
    field(a, 1).clone()
}

fn art_trace(a: &Obj) -> Obj {
    crate::config::artifact::artifact_trace(a)
}

fn paths(groups: Vec<Vec<Obj>>) -> Obj {
    LArray::from_vec(
        groups
            .into_iter()
            .map(|g| LArray::from_vec(g).into_obj())
            .collect(),
    )
    .into_obj()
}

fn tmix(a: Obj, b: Obj) -> Obj {
    crate::build::trace::build_trace_mix(a, b)
}

/// `Module.computeExportInfo mod`: once its elaboration artifacts are built, the input's trace,
/// the olean as the import artifacts (`<mod>:importArts` mixed with the olean's trace) and the
/// imports' public transitive trace. A `ModuleExportInfo` holds `[srcTrace, arts, artsTrace,
/// transTrace]`; `ModuleOutputArtifacts` `[olean, oleanServer?, oleanPrivate?, ilean, irSig?,
/// ir?, c?, bc?, ltar?]` and the byte `isModule`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.computeExportInfo",
    world,
    boxed
)]
pub fn module_compute_export_info(
    m: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let (job, log) = match parts(build_info_fetch(
        infos::module_elab_arts(m.clone()),
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        log,
    )) {
        Ok(p) => p,
        Err(r) => return r,
    };
    let ms = lean_obj::Shared::new(m);
    let body = move |jm: &mut crate::build::job_m::JobM<'_>, arts: Obj, _: &LOption<Obj>| {
        let m = ms.get();
        let input_job = jm.fetch_info(infos::input(m.clone()))?;
        let input = jm.await_job(input_job)?;
        let ii_job = jm.fetch_info(infos::module_import_info(m.clone()))?;
        let import_info = jm.await_job(ii_job)?;
        let olean = field(&arts, 0);
        let arts_trace = crate::build::trace::build_trace_nil(LString::new(&format!(
            "{}:importArts",
            mod_name_str(m)
        )));
        Ok(Obj::new_ctor(
            0,
            [
                field(&input, 1).clone(),
                paths(vec![vec![art_path(olean)]]),
                tmix(arts_trace, art_trace(olean)),
                field(&import_info, 2).clone(),
            ],
            0,
        )
        .finish())
    };
    let trace = crate::build::trace::build_trace_nil(LString::new("<nil>"));
    let j = crate::build::common::map_job_kind_sync(
        Obj::boxed(0),
        job,
        body,
        true,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        &trace,
    );
    eresult(0, j, log)
}

/// `Module.computeMetaExportInfo mod`: once its IR artifacts and export information are built,
/// the export information with the meta, IR-signature and all-artifact traces and the imports'
/// transitive traces; a module (module system) also needs its server and private oleans, its
/// IR signature and its IR (else Lake's "No ... generated" errors).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.computeMetaExportInfo",
    world,
    boxed
)]
pub fn module_compute_meta_export_info(
    m: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let (ir_job, log) = match parts(build_info_fetch(
        infos::module_ir_arts(m.clone()),
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        log,
    )) {
        Ok(p) => p,
        Err(r) => return r,
    };
    let (exp_job, log) = match parts(build_info_fetch(
        infos::module_export_info(m.clone()),
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        log,
    )) {
        Ok(p) => p,
        Err(r) => return r,
    };
    let ms = lean_obj::Shared::new(m);
    let exp_s = lean_obj::Shared::new(exp_job);
    let k = Closure::from_fn(8, move |args| {
        let arts = lean_obj::Shared::new(args[0].clone());
        let ms = ms.clone();
        let body = move |jm: &mut crate::build::job_m::JobM<'_>, info: Obj, _: &LOption<Obj>| {
            let m = ms.get();
            let arts = arts.get();
            let ii_job = jm.fetch_info(infos::module_import_info(m.clone()))?;
            let ii = jm.await_job(ii_job)?;
            let name = mod_name_str(m);
            let nil = |c: String| crate::build::trace::build_trace_nil(LString::new(&c));
            let (meta_t, irsig_t, all_t) = (
                nil(format!("{name}:importArts (meta)")),
                nil(format!("{name}:importArts (leanir)")),
                nil(format!("{name}:importAllArts")),
            );
            let ac = arts.ctor().expect("a ModuleOutputArtifacts");
            let olean = ac.field(0);
            let mut f: [Obj; 9] = std::array::from_fn(|i| Obj::boxed(i));
            let mut exp = info.clone();
            if ac.u8(0) != 0 {
                let get = |i: usize, msg: &str, jm: &mut crate::build::job_m::JobM<'_>| {
                    LOption::<Obj>::cast_ref(ac.field(i))
                        .get()
                        .cloned()
                        .ok_or_else(|| jm.log.error(msg))
                };
                let server = get(
                    1,
                    "No server olean generated. Ensure the module system is enabled.",
                    jm,
                )?;
                let private = get(
                    2,
                    "No private olean generated. Ensure the module system is enabled.",
                    jm,
                )?;
                let ir_sig = get(
                    4,
                    "No `.ir.sig` generated. Ensure the module system is enabled.",
                    jm,
                )?;
                let ir = get(
                    5,
                    "No `.ir` generated. Ensure the module system is enabled.",
                    jm,
                )?;
                exp.make_mut().expect("a ModuleExportInfo").set(
                    1,
                    paths(vec![
                        vec![art_path(olean), art_path(&server)],
                        vec![art_path(&ir_sig), art_path(&ir)],
                    ]),
                );
                f[1] = tmix(
                    tmix(tmix(meta_t, art_trace(olean)), art_trace(&ir_sig)),
                    art_trace(&ir),
                );
                f[2] = tmix(tmix(irsig_t, art_trace(olean)), art_trace(&ir_sig));
                f[3] = paths(vec![
                    vec![art_path(olean), art_path(&server), art_path(&private)],
                    vec![art_path(&ir_sig), art_path(&ir)],
                ]);
                f[4] = tmix(
                    tmix(
                        tmix(
                            tmix(tmix(all_t, art_trace(olean)), art_trace(&server)),
                            art_trace(&private),
                        ),
                        art_trace(&ir_sig),
                    ),
                    art_trace(&ir),
                );
            } else {
                f[1] = tmix(meta_t, art_trace(olean));
                f[2] = tmix(irsig_t, art_trace(olean));
                f[3] = paths(vec![vec![art_path(olean)]]);
                f[4] = tmix(all_t, art_trace(olean));
            }
            // The imports' transitive traces: ModuleImportInfo [directArts, trace, transTrace,
            // metaTransTrace, allTransTrace, legacyTransTrace, irSigTrace, irSigTransTrace].
            exp.make_mut()
                .expect("a ModuleExportInfo")
                .set(3, field(&ii, 2).clone());
            f[0] = exp;
            f[5] = field(&ii, 3).clone();
            f[6] = field(&ii, 4).clone();
            f[7] = field(&ii, 5).clone();
            f[8] = field(&ii, 7).clone();
            Ok(Obj::new_ctor(0, f, 0).finish())
        };
        let pkg_q = LOption::<Obj>::cast_ref(&args[2]).clone();
        let store = Store::cast_ref(&args[4]);
        let st = args[6].clone();
        let trace = field(&st, 1).clone();
        let j = crate::build::common::map_job_kind_sync(
            Obj::boxed(0),
            exp_s.get().clone(),
            body,
            true,
            args[1].clone(),
            &pkg_q,
            &args[3],
            store,
            &args[5],
            &trace,
        );
        eresult(0, j, st)
    })
    .into_obj();
    let trace = crate::build::trace::build_trace_nil(LString::new("<nil>"));
    let j = crate::build::job_monad::bind_m(
        Obj::boxed(0),
        ir_job,
        k,
        Nat::from_u64(0),
        true,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        &trace,
    );
    eresult(0, j, log)
}

// ----- Module pre-setup (`recFetchPreSetup`).

lean_obj::import! {
    /// `Lean.LeanOptionValue.asCliFlagValue v`.
    fn as_cli_flag_value_m(v: Obj) -> LString = "l_Lean_LeanOptionValue_asCliFlagValue";
    /// `Lean.LeanOptions.append self new`.
    fn lean_options_append_m(a: Obj, b: Obj) -> Obj = "l_Lean_LeanOptions_append";
}

/// `ds` and `ps`, with Lake's shared library first among the plugins if that `loads`.
fn with_lake(loads: bool, ds: Vec<Obj>, mut ps: Vec<Obj>, ctx: &Obj) -> (Vec<Obj>, Vec<Obj>) {
    if loads {
        let lake = field(field(field(ctx, 1), 0), 0);
        ps.insert(0, field(lake, 4).clone());
    }
    (ds, ps)
}

/// `computeModuleDeps` in the job of a file with the imports `imports` (`ModuleImport`s).
fn deps_of(
    jm: &mut crate::build::job_m::JobM<'_>,
    imports: &LArray<Obj>,
    [imp_libs, extern_libs, dynlibs, plugins]: [&Obj; 4],
) -> Result<(Vec<Obj>, Vec<Obj>), crate::util::elog::Failed> {
    let [imp_libs, extern_libs, dynlibs, plugins] =
        [imp_libs, extern_libs, dynlibs, plugins].map(LArray::<Obj>::cast_ref);
    let (ds, ps) = module_deps(imp_libs, extern_libs, dynlibs, plugins, &mut jm.log)?;
    let loads = loads_lake(&ps, &ds, || {
        let is_on = jm.run_fetch(|cx, log| {
            let (is_on, log) = crate::build::in_memory::is_on_lake(imports, cx, log)?;
            Ok((Obj::boxed(is_on.into()), log))
        });
        Ok(is_on?.unbox() == Some(1))
    })?;
    Ok(with_lake(loads, ds, ps, jm.ctx))
}

/// What [`compute_module_deps`] gives but for Lake's shared library, within a job's log.
fn module_deps(
    imp_libs: &LArray<Obj>,
    extern_libs: &LArray<Obj>,
    dynlibs: &LArray<Obj>,
    plugins: &LArray<Obj>,
    log: &mut crate::util::elog::Log,
) -> Result<(Vec<Obj>, Vec<Obj>), crate::util::elog::Failed> {
    let order = load_order(imp_libs, log)?;
    let mut ds: Vec<Obj> = extern_libs.iter().cloned().collect();
    ds.extend(dynlibs.iter().cloned());
    let mut ps: Vec<Obj> = plugins.iter().cloned().collect();
    // spec 031 FR18: a library that the lakefile names, but that was only in a downloaded archive
    let mut archived = Archived::default();
    for lib in order.into_iter().filter(|l| archived.lacks(l).is_none()) {
        if lib.ctor().expect("a Dynlib").u8(0) != 0 {
            ps.push(lib);
        } else {
            ds.push(lib);
        }
    }
    Ok((ds, ps))
}

/// The shared libraries among `given` (`Dynlib`s) and all that they are linked with, each file once, and whether it's one of `given`. Not
/// those that slean loads in memory: they have a list of their modules there.
fn shared_libraries(given: &[&LArray<Obj>]) -> Vec<(Obj, bool)> {
    let mut seen = std::collections::BTreeSet::new();
    let mut all = Vec::new();
    let given = given.iter().flat_map(|l| l.iter().cloned());
    let mut left: std::collections::VecDeque<_> = given.map(|lib| (lib, true)).collect();
    while let Some((lib, is_given)) = left.pop_front() {
        let file = lean_types::init::system::file_path::FilePath::cast_ref(field(&lib, 0));
        let file = file.to_string().as_str().to_string();
        if slean_base::natives::is_load_list(&file) || !seen.insert(file) {
            continue;
        }
        // (`Dynlib.deps` and `Dynlib.runtimeOnlyDeps`)
        let linked = [2, 3].map(|i| LArray::<Obj>::cast_ref(field(&lib, i)));
        left.extend(
            linked
                .iter()
                .flat_map(|l| l.iter().map(|d| (d.clone(), false))),
        );
        all.push((lib, is_given));
    }
    all
}

/// spec 031 FR140: what the trace of a module that loads the libraries `given` has besides `known`, the traces of the jobs that made them:
/// the name and the content of each shared library that they are linked with, all the way down. The file of the one above is the same
/// whatever those are: the package's C code (`extern_lib`, `moreLinkLibs`), the modules of another library. So has it a given one
/// whose own job doesn't say its content. `None`: `known` says it all, as it does in most cases, and the trace is stock Lake's.
fn linked_trace(
    jm: &mut crate::build::job_m::JobM<'_>,
    given: &[&LArray<Obj>],
    known: &Obj,
) -> Result<Option<Obj>, crate::util::elog::Failed> {
    use crate::build::trace::fields;
    use lean_types::containers::ListApi;
    use lean_types::init::system::file_path::FilePath;
    let mut files = Vec::new();
    for (lib, is_given) in shared_libraries(given) {
        let file = FilePath::cast_ref(field(&lib, 0));
        let job = jm.run_fetch(|cx, log| cx.content(file, log))?;
        files.push((lib, is_given, job));
    }
    // How often each hash is there.
    let mut there = std::collections::BTreeMap::<u64, usize>::new();
    let mut left: Vec<&Obj> = files.first().map(|_| known).into_iter().collect();
    while let Some((_, inputs, _, hash)) = left.pop().map(fields) {
        *there.entry(hash).or_default() += 1;
        // (a list since v4.37, an array before)
        left.extend(lean_types::List::<Obj>::cast_ref(inputs).iter());
    }
    let mut all = Vec::new();
    for (lib, is_given, job) in files {
        let name = LString::cast_ref(field(&lib, 1)).as_str().to_string();
        let done = crate::build::job_monad::wait(job);
        let content = match done.ctor().expect("a JobResult").tag() {
            0 => field(field(&done, 1), 1).clone(),
            _ => of_hash(string_hash("no such file"), "no such file"),
        };
        let (_, _, _, hash) = fields(&content);
        match there.get_mut(&hash).filter(|n| is_given && **n > 0) {
            Some(n) => *n -= 1,
            None => all.push((name, hash, content)),
        }
    }
    // (in an order that has nothing to do with where the workspace lies)
    // order: two of one name and one hash are the same part of the trace
    all.sort_by(|(a, x, _), (b, y, _)| (a, x).cmp(&(b, y)));
    let one =
        |(name, _, content): (String, u64, Obj)| tmix(of_hash(string_hash(&name), &name), content);
    let all = all.into_iter().map(one).reduce(tmix);
    Ok(all.map(|t| tmix(nil_t("linked libraries"), t)))
}

fn nil_t(c: &str) -> Obj {
    crate::build::trace::build_trace_nil(LString::new(c))
}

fn with_caption(t: Obj, c: &str) -> Obj {
    let mut t = t;
    t.make_mut()
        .expect("a BuildTrace")
        .set(0, LString::new(c).into_obj());
    t
}

/// `.ofHash h caption`.
fn of_hash(h: u64, caption: &str) -> Obj {
    crate::build::trace::of_hash(h, LString::new(caption))
}

fn of_hashable(h: u64) -> u64 {
    crate::build::trace::mix(crate::build::trace::NIL, h)
}

fn string_hash(s: &str) -> u64 {
    slean_rt::string::hash(&LString::new(s))
}

/// `recFetchPreSetup.traceOptions opts caption`: each option's `-D<name>=<value>` hashed as a
/// string and mixed, in name order, into `.nil caption`.
fn trace_options(opts: &Obj, caption: &str) -> Obj {
    slean_rt::containers::tree_map::raw::foldl(opts, nil_t(caption), |t, n, v| {
        let n = LString::new(&Name::cast_ref(n).to_string());
        let opt = format!(
            "-D{}={}",
            n.as_str(),
            as_cli_flag_value_m(v.clone()).as_str()
        );
        tmix(t, of_hash(of_hashable(string_hash(&opt)), &opt))
    })
}

/// `recFetchPreSetup`'s handler of a failed `precompileImports.await` (v4.37): the log from the
/// failure on taken (`takeLogFrom`), the import info awaited so that its errors appear in the
/// log, the taken log replayed after it, and the failure rethrown at the import info's own
/// failure, else at the log's end before the replay.
fn rethrow_after_import_info(r: Obj, info_job: &Obj) -> Obj {
    let c = r.ctor().expect("an EResult");
    let p = crate::util::log::log_split(c.field(1).clone(), c.field(0).clone());
    let pc = p.as_obj().ctor().expect("a Prod");
    let (log, taken) = (pc.field(0).clone(), pc.field(1).clone());
    let r = crate::build::job_monad::job_await(info_job.clone(), log);
    let rc = r.ctor().expect("an EResult");
    let (e, log) = if rc.tag() == 0 {
        let log = rc.field(1).clone();
        (crate::util::log::log_size(&log).into_obj(), log)
    } else {
        (rc.field(0).clone(), rc.field(1).clone())
    };
    let mut l = crate::util::elog::Log::of(log);
    for entry in LArray::<Obj>::cast_ref(&taken).iter() {
        l.push_entry(entry.clone());
    }
    eresult(1, e, l.take())
}

/// `Module.recFetchPreSetup mod`: after the library's extra dependencies (awaited), the input,
/// import information, import libraries, package extern libraries, module dynlibs and plugins,
/// the module's dependency trace (`deps`, then `libs` or their nil form for
/// platform-independent modules, Lean, the source, the options and the pure traces of
/// `isModule`, the name, the package id and the Lean arguments) and its pre-setup. Since v4.37,
/// the input is awaited before the precompiled imports, and their failure replays the import
/// info's log first (`rethrow_after_import_info`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.recFetchPreSetup",
    world,
    boxed
)]
pub fn module_rec_fetch_pre_setup(
    m: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    ensure_job_rs(Obj::boxed(0), log, |log| {
        let run = || -> Result<Obj, Obj> {
            let lib = field(&m, 0).clone();
            let fetch_j = |info: Obj, log: Obj| {
                parts(build_info_fetch(
                    info,
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    log,
                ))
            };
            let (extra_job, log) = fetch_j(infos::lean_lib_extra_dep(lib.clone()), log)?;
            let cx = crate::build::in_memory::Cx {
                fetch: fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
            };
            crate::build::early::while_waiting(&m, &extra_job, &cx);
            let (_, log) = parts(crate::build::job_monad::job_await(extra_job.clone(), log))?;
            let (input_job, log) = fetch_j(infos::input(m.clone()), log)?;
            let (info_job, log) = fetch_j(infos::module_import_info(m.clone()), log)?;
            let spi = crate::config::module::module_should_precompile_imports(&m);
            let pi_info = if spi {
                infos::trans_imports(m.clone())
            } else {
                infos::precompile_imports(m.clone())
            };
            let (pi_job, log) = fetch_j(pi_info, log)?;
            // v4.37: the import info and the precompiled imports both depend on the input and
            // repeat its errors; awaiting it first prints them once and skips the failing
            // dependents.
            let (_, log) = parts(crate::build::job_monad::job_await(input_job.clone(), log))?;
            let (pre_imps, log) = match parts(crate::build::job_monad::job_await(pi_job, log)) {
                Ok(p) => p,
                Err(r) => return Err(rethrow_after_import_info(r, &info_job)),
            };
            let pre_imps = LArray::<Obj>::cast_ref(&pre_imps);
            let of = [extra_job, input_job, info_job];
            let (job, log) = pre_setup_of(&m, of, pre_imps, &cx, log)?;
            Ok(eresult(0, job, log))
        };
        run().unwrap_or_else(|r| r)
    })
}

/// `recFetchPreSetup` of the module `m`, from its jobs on: what it needs, its input and its import information. `pre_imps` are the imports whose native code its `lean` may load.
pub(crate) fn pre_setup_of(
    m: &Obj,
    [extra_job, input_job, info_job]: [Obj; 3],
    pre_imps: &LArray<Obj>,
    cx: &crate::build::in_memory::Cx<'_>,
    log: Obj,
) -> Result<(Obj, Obj), Obj> {
    let lib = field(m, 0);
    let spi = crate::config::module::module_should_precompile_imports(m);
    let sp = crate::config::module::module_should_precompile(m);
    let (libs, log) = crate::build::in_memory::import_libs(Some(m), pre_imps, sp, spi, cx, log)?;
    let (ext_job, log) = loaded_extern_libs(lib, spi, cx, log)?;
    let (dyn_job, log) = parts(crate::build::target_fetch::target_array_fetch_in(
        DATA_KIND_DYNLIB_M.get().clone(),
        field(lib, 0).clone(),
        crate::config::module::module_dynlibs(m.clone()).into_obj(),
        LString::new("module dynlibs"),
        cx.fetch.clone(),
        cx.pkg,
        cx.stack,
        cx.store,
        cx.ctx,
        log,
    ))?;
    let job = pre_setup_chain(
        m.clone(),
        extra_job,
        input_job,
        info_job,
        libs.imports,
        ext_job,
        dyn_job,
        libs.plugins,
        &cx.fetch,
        cx.pkg,
        cx.stack,
        cx.store,
        cx.ctx,
    );
    Ok((job, log))
}

/// The import information of the module `m`, whose header is `header`, made by itself ([`input_job`]).
pub(crate) fn import_info_of(
    m: &Obj,
    header: &Obj,
    cx: &crate::build::in_memory::Cx<'_>,
    log: Obj,
) -> Result<(Obj, Obj), Obj> {
    use crate::config::module as md;
    parts(fetch_import_info(
        LString::from_obj(md::module_rel_lean_file(m.clone()).into_obj()),
        Name::cast_ref(field(field(field(m, 0), 0), 2)),
        Name::cast_ref(field(m, 1)).clone(),
        lean_types::lean::setup::ModuleHeader::cast_ref(header),
        md::module_allow_non_modules(m),
        cx.fetch.clone(),
        cx.pkg,
        cx.stack,
        cx.store,
        cx.ctx,
        log,
    ))
}

/// The job of the extern libraries of its package that the `lean` of a module of `lib` loads: all of them where it loads native code of its
/// imports (`loads`).
fn loaded_extern_libs(
    lib: &Obj,
    loads: bool,
    cx: &crate::build::in_memory::Cx<'_>,
    log: Obj,
) -> Result<(Obj, Obj), Obj> {
    if loads {
        return crate::build::in_memory::extern_libs(lib, cx, log);
    }
    let caption = LString::new("package external libraries");
    let none = crate::build::job_monad::collect_array(&LArray::new(), caption);
    Ok((none, log))
}

/// The `bindM` chain of `recFetchPreSetup` over the input, import information, import
/// libraries, extern libraries and dynlibs, ending in the plugins' `mapM`.
#[allow(clippy::too_many_arguments)]
fn pre_setup_chain(
    m: Obj,
    extra_job: Obj,
    input_job: Obj,
    info_job: Obj,
    imp_libs_job: Obj,
    ext_job: Obj,
    dyn_job: Obj,
    plug_job: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
) -> Obj {
    let sh = lean_obj::Shared::new;
    let (m, extra, info_j, imp_j, ext_j, dyn_j, plug_j) = (
        sh(m),
        sh(extra_job),
        sh(info_job),
        sh(imp_libs_job),
        sh(ext_job),
        sh(dyn_job),
        sh(plug_job),
    );
    // Each continuation runs in `JobM` (args: the value, then fetch, pkg, stack, store, ctx,
    // state, world) and returns the next job.
    let bind_next = |job: Obj, k: Obj, args: &[Obj]| -> Obj {
        let pkg_q = LOption::<Obj>::cast_ref(&args[2]).clone();
        let store = Store::cast_ref(&args[4]);
        let st = args[6].clone();
        let trace = field(&st, 1).clone();
        let j = crate::build::job_monad::bind_m(
            Obj::boxed(0),
            job,
            k,
            Nat::from_u64(0),
            true,
            args[1].clone(),
            &pkg_q,
            &args[3],
            store,
            &args[5],
            &trace,
        );
        eresult(0, j, st)
    };
    let k_input = Closure::from_fn(8, move |args| {
        let input = sh(args[0].clone());
        let (m, extra, imp_j, ext_j, dyn_j, plug_j) = (
            m.clone(),
            extra.clone(),
            imp_j.clone(),
            ext_j.clone(),
            dyn_j.clone(),
            plug_j.clone(),
        );
        let k_info = Closure::from_fn(8, move |args| {
            let info = sh(args[0].clone());
            // `newTrace`.
            let mut st = args[6].clone();
            st.make_mut().expect("a JobState").set(1, nil_t("<nil>"));
            let (m, extra, input, ext_j, dyn_j, plug_j) = (
                m.clone(),
                extra.clone(),
                input.clone(),
                ext_j.clone(),
                dyn_j.clone(),
                plug_j.clone(),
            );
            let k_imp = Closure::from_fn(8, move |args| {
                let imp = sh(args[0].clone());
                let (m, extra, input, info, dyn_j, plug_j) = (
                    m.clone(),
                    extra.clone(),
                    input.clone(),
                    info.clone(),
                    dyn_j.clone(),
                    plug_j.clone(),
                );
                let k_ext = Closure::from_fn(8, move |args| {
                    let ext = sh(args[0].clone());
                    let (m, extra, input, info, imp, plug_j) = (
                        m.clone(),
                        extra.clone(),
                        input.clone(),
                        info.clone(),
                        imp.clone(),
                        plug_j.clone(),
                    );
                    let k_dyn = Closure::from_fn(8, move |args| {
                        let dynl = sh(args[0].clone());
                        let (m, extra, input, info, imp, ext) = (
                            m.clone(),
                            extra.clone(),
                            input.clone(),
                            info.clone(),
                            imp.clone(),
                            ext.clone(),
                        );
                        let body = move |jm: &mut crate::build::job_m::JobM<'_>,
                                         plugins: Obj,
                                         _: &LOption<Obj>| {
                            pre_setup_body(
                                jm,
                                m.get(),
                                extra.get(),
                                input.get(),
                                info.get(),
                                imp.get(),
                                ext.get(),
                                dynl.get(),
                                &plugins,
                            )
                        };
                        let pkg_q = LOption::<Obj>::cast_ref(&args[2]).clone();
                        let store = Store::cast_ref(&args[4]);
                        let st = args[6].clone();
                        let trace = field(&st, 1).clone();
                        let is_here = ahead::goes_on_here(plug_j.get());
                        let j = crate::build::common::map_job_kind_sync(
                            Obj::boxed(0),
                            plug_j.get().clone(),
                            body,
                            is_here,
                            args[1].clone(),
                            &pkg_q,
                            &args[3],
                            store,
                            &args[5],
                            &trace,
                        );
                        eresult(0, j, st)
                    })
                    .into_obj();
                    bind_next(dyn_j.get().clone(), k_dyn, &args)
                })
                .into_obj();
                bind_next(ext_j.get().clone(), k_ext, &args)
            })
            .into_obj();
            let mut args2 = args.clone();
            args2[6] = st;
            bind_next(imp_j.get().clone(), k_imp, &args2)
        })
        .into_obj();
        bind_next(info_j.get().clone(), k_info, &args)
    })
    .into_obj();
    let trace = nil_t("<nil>");
    crate::build::job_monad::bind_m(
        Obj::boxed(0),
        input_job,
        k_input,
        Nat::from_u64(0),
        true,
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        &trace,
    )
}

/// The plugins' `mapM` body of `recFetchPreSetup`: the module's trace and pre-setup.
#[allow(clippy::too_many_arguments)]
fn pre_setup_body(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    extra_job: &Obj,
    input: &Obj,
    info: &Obj,
    imp_libs: &Obj,
    ext_libs: &Obj,
    dynlibs: &Obj,
    plugins: &Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    // `takeTrace`: the libraries' trace, the job's trace reset to nil.
    let lib_trace = jm.trace().clone();
    jm.set_trace(nil_t("<nil>"));
    let extra_trace = crate::build::job_basic::get_trace(extra_job.clone());
    let dep_trace = tmix(tmix(nil_t("deps"), extra_trace), field(info, 1).clone());
    let name = LString::new(&Name::cast_ref(field(m, 1)).to_string());
    // `setTraceCaption`.
    let t = with_caption(jm.trace().clone(), name.as_str());
    jm.set_trace(t);
    let lib_trace = with_caption(lib_trace, "libs");
    let loaded = [imp_libs, ext_libs, dynlibs, plugins].map(LArray::<Obj>::cast_ref);
    let lib_trace = match linked_trace(jm, &loaded, &lib_trace)? {
        Some(linked) => tmix(lib_trace, linked),
        None => lib_trace,
    };
    let nil_lib = tmix(
        tmix(
            tmix(
                tmix(nil_t("libs"), nil_t("import dynlibs")),
                nil_t("package external libraries"),
            ),
            nil_t("module dynlibs"),
        ),
        nil_t("module plugins"),
    );
    match crate::config::module::module_platform_independent(m)
        .get()
        .map(|b| lean_types::containers::BoxedApi::get(b))
    {
        None => {
            jm.add_trace(dep_trace);
            jm.add_trace(lib_trace);
        }
        Some(false) => {
            jm.add_trace(dep_trace);
            jm.add_trace(lib_trace);
            jm.add_trace(crate::build::common::platform_trace());
        }
        Some(true) => {
            jm.add_trace(dep_trace);
            jm.add_trace(nil_lib);
        }
    }
    let imports = LArray::<Obj>::cast_ref(field(input, 3)).clone();
    let (ds, ps) = deps_of(jm, &imports, [imp_libs, ext_libs, dynlibs, plugins])?;
    // `(← getLeanOptOverrides).find? mod.pkg.baseName |>.getD {}` (BuildConfig field 3).
    let p = field(field(m, 0), 0);
    let overrides = field(field(jm.ctx, 0), 3);
    let base = Name::cast_ref(field(p, 1));
    let extra = slean_rt::containers::tree_map::raw::get_entry(
        &|a: &Obj, b: &Obj| {
            slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
        },
        overrides,
        base.as_obj(),
    )
    .map(|(_, v)| v.clone())
    .unwrap_or_else(slean_rt::containers::tree_map::raw::empty);
    let lean_options = lean_options_append_m(
        crate::config::module::module_lean_options(m).into_obj(),
        extra,
    );
    let lt = jm.lean_trace();
    jm.add_trace(lt);
    jm.add_trace(field(input, 1).clone());
    jm.add_trace(trace_options(&lean_options, "options"));
    let header = field(input, 2);
    let is_module = header.ctor().expect("a ModuleHeader").u8(0) != 0;
    jm.add_trace(of_hash(
        of_hashable(if is_module { 11 } else { 13 }),
        &format!("isModule: {is_module}"),
    ));
    let mn = Name::cast_ref(field(m, 1));
    jm.add_trace(of_hash(
        of_hashable(mn.hash()),
        &format!("Module.name: {}", name.as_str()),
    ));
    let id = crate::config::package::id_q(p.clone());
    let (id_hash, id_str) = match id.get() {
        None => (11, "none".to_string()),
        Some(s) => {
            use slean_init::core_data::init::data::to_string::basic::add_paren_heuristic;
            (
                crate::build::trace::mix(string_hash(s.as_str()), 13),
                format!("(some {})", add_paren_heuristic(s.clone()).as_str()),
            )
        }
    };
    jm.add_trace(of_hash(
        of_hashable(id_hash),
        &format!("Package.id?: {id_str}"),
    ));
    let args = crate::config::module::module_lean_args(m);
    let args: Vec<String> = args.iter().map(|s| s.as_str().to_string()).collect();
    jm.add_trace(crate::build::trace::of_pure_strings(
        "Module.leanArgs",
        &args,
    ));
    let src_trace = field(input, 1);
    Ok(Obj::new_ctor(
        0,
        [
            jm.trace().clone(),
            field(info, 6).clone(),
            crate::build::trace::fields(src_trace).2.clone(),
            field(input, 0).clone(),
            field(input, 3).clone(),
            field(info, 0).clone(),
            LArray::from_vec(ps).into_obj(),
            LArray::from_vec(ds).into_obj(),
            lean_options,
        ],
        1,
    )
    .u8(0, u8::from(is_module))
    .finish())
}

// ----- Module setup (`mkModuleSetup`, `recFetchSetup`) and transitive import artifacts.

/// `Lake.importLevel isModule inServer` (private, new in v4.37): the level at which Lean loads a
/// file's imports, as `Lean.Elab.processHeaderCore` chooses it: a module's at `.server` in the
/// server, else `.exported`; a non-module's at `.private`.
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.importLevel", boxed, ret_repr = u8)]
pub fn import_level(is_module: bool, in_server: bool) -> OLeanLevel {
    if is_module {
        if in_server {
            OLeanLevel::Server
        } else {
            OLeanLevel::Exported
        }
    } else {
        OLeanLevel::Private
    }
}

/// `Lake.getBuildStore` (private, new in v4.37): a snapshot of the build store.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.getBuildStore",
    world,
    boxed,
    red_arg(x3 borrowed, x5, void),
    red_arg_boxed
)]
pub fn get_build_store(
    _fetch: &Obj,
    _pkg: &LOption<Obj>,
    _stack: &Obj,
    store: &Store,
    _ctx: &Obj,
    log: Obj,
) -> Obj {
    eresult(0, crate::build::store::get(store).into_obj(), log)
}

/// `snap.fetch info` within a port: the snapshot's job for the info's key, else the info fetched
/// through the main build store (the index).
#[allow(clippy::too_many_arguments)]
fn snap_fetch(
    snap: &Obj,
    info: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let key = crate::build::fetch::build_info_key(&info);
    let cmp = |a: &Obj, b: &Obj| crate::build::key::quick_cmp_ord(a, b);
    if let Some((_, job)) = slean_rt::containers::tree_map::raw::get_entry(&cmp, snap, &key) {
        return eresult(0, job.clone(), log);
    }
    build_info_fetch(info, fetch.clone(), pkg, stack, store, ctx, log)
}

/// `Lake.BuildStore.fetch self info` (private, new in v4.37): the target job from the build store
/// snapshot `self` if present, else fetched through the main build store.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.BuildStore.fetch",
    erased = [0, 3],
    world,
    boxed,
    red_arg(x1, x2, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9, void),
    red_arg_boxed
)]
pub fn build_store_fetch(
    snap: lean_types::lean_std::data::d_tree_map::basic::DTreeMap<Obj, Obj>,
    info: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    snap_fetch(snap.as_obj(), info, &fetch, pkg, stack, store, ctx, log)
}

/// spec 031 FR138: the executables' roots among what a module imports, by their names, each with its package. Two packages may
/// have one of the same name, and `lean` can read one alone.
#[derive(Default)]
pub(crate) struct Roots(std::collections::BTreeMap<ModKey, Obj>);

impl Roots {
    /// With the module `m` too, if it's a root: a library's module may have the name of one, in another package.
    pub(crate) fn with(&mut self, m: &Obj, log: Obj) -> Result<Obj, Obj> {
        if !crate::config::config_target::is_a_root(m) {
            return Ok(log);
        }
        let (name, pkg) = (Name::cast_ref(field(m, 1)), field(field(m, 0), 0));
        let key = |p: &Obj| Name::cast_ref(field(p, 2)).clone();
        let first = self.0.entry(ModKey(name.clone())).or_insert(pkg.clone());
        if lean_types::externs::init::prelude::name_beq(&key(first), &key(pkg)) {
            return Ok(log);
        }
        let of = |p: &Obj| crate::build::module_misc::discriminant(p.clone());
        let mut log = crate::util::elog::Log::of(log);
        let e = log.error(&format!(
            "could not disambiguate the module `{name}`; its imports lead to those of two packages:\n  {}\n  {}",
            of(first).as_str(),
            of(pkg).as_str()
        ));
        Err(log.finish(Err(e)))
    }
}

/// `f` of what a walk over the modules below another one begins with ([`below::From`]), with this index and store.
#[allow(clippy::too_many_arguments)]
fn from_here<R>(
    roots: Roots,
    importer: &str,
    direct_imports: &LArray<Obj>,
    direct_arts: Obj,
    level: OLeanLevel,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    f: impl FnOnce(below::From<'_>) -> R,
) -> R {
    let own = [&infos::MODULE_INPUT, &infos::MODULE_META_EXPORT_INFO];
    let keeps = own
        .iter()
        .all(|f| crate::build::fetch::is_lakes(f.get(), ctx));
    let snap = crate::build::store::get(store).into_obj();
    let asks = |info: Obj, log: Obj| {
        let (job, log) = parts(snap_fetch(&snap, info, fetch, pkg, stack, store, ctx, log))?;
        parts(crate::build::job_monad::job_await(job, log))
    };
    f(below::From {
        roots,
        importer,
        direct_imports,
        direct_arts,
        level,
        asks: &asks,
        keeps,
        store,
        ctx,
    })
}

/// [`below::trans_import_arts`] with this index and store.
#[allow(clippy::too_many_arguments)]
fn trans_import_arts(
    roots: Roots,
    importer: &str,
    direct_imports: &LArray<Obj>,
    direct_arts: Obj,
    level: OLeanLevel,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Result<((Obj, bool), Obj), Obj> {
    from_here(
        roots,
        importer,
        direct_imports,
        direct_arts,
        level,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        |from| below::trans_import_arts(from, log),
    )
}

/// spec 043 FR34: the packs that the setup of the module `m` would give its `lean` ([`module_setup`]), without that. None where nobody can say, or
/// where the setup has an error.
pub(crate) fn packs_below(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
) -> Option<below::Below> {
    let (fetch, stack, store) = jm.fetch_ctx();
    let pkg = jm.pkg_q();
    let pc = presetup.ctor().expect("a ModulePreSetup");
    let mut roots = Roots::default();
    roots.with(m, LArray::<Obj>::new().into_obj()).ok()?;
    let packs = from_here(
        roots,
        &path_s(&crate::config::module::module_rel_lean_file(m.clone())),
        LArray::<Obj>::cast_ref(pc.field(4)),
        pc.field(5).clone(),
        import_level(pc.u8(0) != 0, false),
        &fetch,
        &pkg,
        &stack,
        Store::cast_ref(&store),
        jm.ctx,
        below::packs_below,
    );
    packs.ok()?
}

/// `Lake.fetchTransImportArts directImports directArts level` (v4.37: the level at which Lean
/// loads the imports, in place of v4.36's `nonModule`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.fetchTransImportArts",
    world,
    boxed,
    repr(x2 = u8)
)]
pub fn fetch_trans_import_arts(
    direct_imports: &LArray<Obj>,
    direct_arts: Obj,
    level: OLeanLevel,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    match trans_import_arts(
        Roots::default(),
        "",
        direct_imports,
        direct_arts,
        level,
        &fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    ) {
        Ok(((s, _), log)) => eresult(0, s, log),
        Err(r) => r,
    }
}

/// A `ModuleSetup`, which holds `[name, package?, imports?, importArts, dynlibs, plugins, options]` and the byte
/// `isModule`, for the `Dynlib`s `dynlibs` and `plugins`.
fn setup_of(
    [name, package, arts, options]: [Obj; 4],
    dynlibs: &[Obj],
    plugins: &[Obj],
    is_module: bool,
) -> Obj {
    let path_of = |d: &Obj| field(d, 0).clone();
    let dynlibs = dynlibs.iter().map(path_of).collect();
    // `ModuleSetup.plugins` holds `Plugin`s (`[path, initFn?]`, `Plugin.ofFilePath`).
    let plugin = |d: &Obj| Obj::new_ctor(0, [path_of(d), Obj::boxed(0)], 0).finish();
    let plugins = plugins.iter().map(plugin).collect();
    let [dynlibs, plugins] = [dynlibs, plugins].map(|l| LArray::from_vec(l).into_obj());
    let fields = [
        name,
        package,
        Obj::boxed(0),
        arts,
        dynlibs,
        plugins,
        options,
    ];
    let setup = Obj::new_ctor(0, fields, 1);
    setup.u8(0, u8::from(is_module)).finish()
}

/// `mkModuleSetup mod presetup`: the module's name, `isModule`, package id, the transitive import artifacts (v4.37: at
/// `importLevel isModule (inServer := false)`), its dynlib and plugin paths and options. And whether `lean` would read it so from its text ([`setup_reads_back`]).
#[allow(clippy::too_many_arguments)]
fn module_setup(
    m: &Obj,
    presetup: &Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Result<((Obj, bool), Obj), Obj> {
    let pc = presetup.ctor().expect("a ModulePreSetup");
    let is_module = pc.u8(0) != 0;
    let mut roots = Roots::default();
    let log = roots.with(m, log)?;
    let ((arts, arts_do), log) = trans_import_arts(
        roots,
        &path_s(&crate::config::module::module_rel_lean_file(m.clone())),
        LArray::<Obj>::cast_ref(pc.field(4)),
        pc.field(5).clone(),
        import_level(is_module, false),
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )?;
    let list = |i: usize| -> Vec<Obj> {
        let l = LArray::<Obj>::cast_ref(pc.field(i));
        l.iter().cloned().collect()
    };
    let package = crate::config::package::id_q(field(field(m, 0), 0).clone()).into_obj();
    let of = [field(m, 1).clone(), package, arts, pc.field(8).clone()];
    let setup = setup_of(of, &list(7), &list(6), is_module);
    let read_back = arts_do && setup_reads_back(&setup);
    Ok(((setup, read_back), log))
}

/// spec 017 FR102: whether `lean` would read the setup `setup` of Lake's from its text as it is, but for the files of the modules below, of which that's known
/// ([`below::trans_import_arts`]): each name as [`below::name_reads_back`], and the strings are text.
fn setup_reads_back(setup: &Obj) -> bool {
    use lean_types::init::system::file_path::FilePathApi as _;
    use lean_types::lean::setup::{ModuleSetup, ModuleSetupApi as _, PluginApi as _};
    use lean_types::lean::util::lean_options::{LeanOptionValue, LeanOptionValueView};
    let setup = ModuleSetup::cast_ref(setup);
    let options = slean_rt::containers::tree_map::raw::foldl;
    let option = |all: bool, name: &Obj, value: &Obj| {
        let value = match LeanOptionValue::cast_ref(value).view() {
            LeanOptionValueView::OfString { s } => s.is_text(),
            LeanOptionValueView::OfNat { n } => !n.is_below_zero(),
            _ => true,
        };
        all && value && below::name_reads_back(Name::cast_ref(name))
    };
    let mut plugins = setup.plugins().iter();
    below::name_reads_back(setup.name())
        && setup.imports_q().get().is_none()
        && setup.package_q().get().is_none_or(LString::is_text)
        && setup.dynlibs().iter().all(|p| p.to_string().is_text())
        && plugins.all(|p| p.path().to_string().is_text() && p.init_fn_q().get().is_none())
        && options(setup.options().as_obj(), true, option)
}

/// [`module_setup`] within a job.
fn module_setup_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
) -> Result<(Obj, bool), crate::util::elog::Failed> {
    let (ctx, log) = (jm.ctx, jm.log.take());
    let r = module_setup(m, presetup, fetch, pkg, stack, store, ctx, log);
    let mut read_back = false;
    let r = r.map(|((setup, is), log)| {
        read_back = is;
        eresult(0, setup, log)
    });
    Ok((jm.log.adopt(r.unwrap_or_else(|e| e))?, read_back))
}

/// [`module_setup`] of the module `m`, for a job that makes something of it ([`crate::build::inputs::Work`]).
pub(crate) fn module_setup_of(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
) -> Result<(Obj, bool), crate::util::elog::Failed> {
    let (f, st, sto) = jm.fetch_ctx();
    let pkg = jm.pkg_q();
    module_setup_in(jm, m, presetup, &f, &pkg, &st, Store::cast_ref(&sto))
}

/// `Lake.mkModuleSetup mod presetup`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.mkModuleSetup", world, boxed)]
pub fn mk_module_setup(
    m: Obj,
    presetup: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let r = module_setup(&m, &presetup, &fetch, pkg, stack, store, ctx, log);
    r.map_or_else(|e| e, |((s, _), log)| eresult(0, s, log))
}

/// `Module.recFetchSetup mod`: the module's setup from its pre-setup, registered as
/// `<mod>:setup`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.Module.recFetchSetup", world, boxed)]
pub fn module_rec_fetch_setup(
    m: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let caption = LString::new(&format!("{}:setup", mod_name_str(&m)));
    ensure_job_rs(Obj::boxed(0), log, |log| {
        crate::build::register::with_register_job_rs(
            Obj::boxed(0),
            caption,
            false,
            ctx,
            log,
            |log| {
                let (job, log) = match parts(build_info_fetch(
                    infos::presetup(m.clone()),
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    log,
                )) {
                    Ok(p) => p,
                    Err(r) => return r,
                };
                let ms = lean_obj::Shared::new(m.clone());
                let body = move |jm: &mut crate::build::job_m::JobM<'_>,
                                 presetup: Obj,
                                 pkg_q: &LOption<Obj>| {
                    let (f, st, sto) = jm.fetch_ctx();
                    module_setup_in(
                        jm,
                        ms.get(),
                        &presetup,
                        &f,
                        pkg_q,
                        &st,
                        Store::cast_ref(&sto),
                    )
                    .map(|(setup, _)| setup)
                };
                let trace = crate::build::trace::build_trace_nil(LString::new("<nil>"));
                let j = crate::build::common::map_job_kind_sync(
                    Obj::boxed(0),
                    job,
                    body,
                    false,
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    &trace,
                );
                eresult(0, j, log)
            },
        )
    })
}

// ----- Module output artifacts: resolving cached outputs, caching and restoring artifacts.

lean_obj::import! {
    /// `Lake.ModuleOutputDescrs.fromJson? j`.
    fn module_output_descrs_from_json_q(j: Obj) -> Obj = "l_Lake_ModuleOutputDescrs_fromJson_x3f";
}

fn has_llvm() -> bool {
    lean_types::externs::init::meta::defs::has_llvm_backend(Obj::boxed(0))
}

/// `ModuleOutputDescrs.resolve descrs service? scope?` within a job: each description's
/// artifact resolved (and downloaded); the bitcode too when the LLVM backend is on (else an
/// error when it lacks).
fn resolve_descrs_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    descrs: &Obj,
    service: &LOption<Obj>,
    scope: &LOption<Obj>,
) -> Result<Obj, crate::util::elog::Failed> {
    let d = descrs.ctor().expect("a ModuleOutputDescrs");
    let res = |jm: &mut crate::build::job_m::JobM<'_>, x: &Obj| {
        crate::build::common::resolve_artifact_in(jm, x.clone(), service, scope, false)
    };
    let opt = |jm: &mut crate::build::job_m::JobM<'_>,
               i: usize|
     -> Result<Obj, crate::util::elog::Failed> {
        match LOption::<Obj>::cast_ref(d.field(i)).get() {
            Some(x) => Ok(LOption::some(crate::build::common::resolve_artifact_in(
                jm,
                x.clone(),
                service,
                scope,
                false,
            )?)
            .into_obj()),
            None => Ok(Obj::boxed(0)),
        }
    };
    // In the original's field order: olean, oleanServer?, oleanPrivate?, irSig?, ir?, ilean, c?,
    // ltar?.
    let olean = res(jm, d.field(0))?;
    let server = opt(jm, 1)?;
    let private = opt(jm, 2)?;
    let ir_sig = opt(jm, 4)?;
    let ir = opt(jm, 5)?;
    let ilean = res(jm, d.field(3))?;
    let c = opt(jm, 6)?;
    let ltar = opt(jm, 8)?;
    let bc = if has_llvm() {
        match LOption::<Obj>::cast_ref(d.field(7)).get() {
            Some(x) => LOption::some(res(jm, x)?).into_obj(),
            None => {
                return Err(jm
                    .log
                    .error("LLVM backend enabled but module outputs lack bitcode"));
            }
        }
    } else {
        Obj::boxed(0)
    };
    Ok(Obj::new_ctor(
        0,
        [olean, server, private, ilean, ir_sig, ir, c, bc, ltar],
        1,
    )
    .u8(0, d.u8(0))
    .finish())
}

/// `ModuleOutputDescrs.resolve descrs service? scope?`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.ModuleOutputDescrs.resolve",
    world,
    boxed
)]
pub fn module_output_descrs_resolve(
    descrs: Obj,
    service: LOption<Obj>,
    scope: LOption<Obj>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(&fetch, pkg, stack, store, ctx, state);
    let r = resolve_descrs_in(&mut jm, &descrs, &service, &scope);
    jm.finish(r)
}

fn ill_formed(
    jm: &mut crate::build::job_m::JobM<'_>,
    what: &str,
    data: &Obj,
    e: &LString,
) -> crate::util::elog::Failed {
    let fmt = slean_lean::data::data::json::render(
        &lean_types::lean::data::json::basic::Json::cast_ref(data),
    );
    let text = slean_init::core_data::init::data::format::basic::pretty(
        fmt,
        &Nat::from_u64(80),
        Nat::from_u64(2),
        Nat::from_u64(0),
    );
    jm.log.error(&format!(
        "ill-formed {what}:\n{}\n{}",
        text.as_str(),
        e.as_str()
    ))
}

/// `resolveModuleOutputArtifacts out` within a job.
fn resolve_output_artifacts_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    out: &Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    let c = out.ctor().expect("a CacheOutput");
    let r = module_output_descrs_from_json_q(c.field(0).clone());
    let rc = r.ctor().expect("an Except");
    if rc.tag() == 1 {
        let service = LOption::<Obj>::cast_ref(c.field(1)).clone();
        let scope = LOption::<Obj>::cast_ref(c.field(2)).clone();
        resolve_descrs_in(jm, rc.field(0), &service, &scope)
    } else {
        Err(ill_formed(
            jm,
            "module outputs",
            c.field(0),
            LString::cast_ref(rc.field(0)),
        ))
    }
}

/// `resolveModuleOutputArtifacts out`: the outputs' module artifacts.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.resolveModuleOutputArtifacts",
    world,
    boxed
)]
pub fn resolve_module_output_artifacts(
    out: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(&fetch, pkg, stack, store, ctx, state);
    let r = resolve_output_artifacts_in(&mut jm, &out);
    jm.finish(r)
}

/// `resolveModuleOutputs out`: a string output is a module archive (`ltar`, tag 0); otherwise the
/// module artifacts (`arts`, tag 1), falling back to the archive (its log dropped) when they do
/// not resolve and an archive is recorded.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.resolveModuleOutputs", world, boxed)]
pub fn resolve_module_outputs(
    out: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(&fetch, pkg, stack, store, ctx, state);
    let r = (|| {
        let c = out.ctor().expect("a CacheOutput");
        let data = c.field(0);
        let service = LOption::<Obj>::cast_ref(c.field(1)).clone();
        let scope = LOption::<Obj>::cast_ref(c.field(2)).clone();
        if let Some(dc) = data.ctor().filter(|d| d.tag() == 3) {
            let p = lean_types::init::system::file_path::FilePath::mk(
                LString::cast_ref(dc.field(0)).clone(),
            );
            return match crate::config::artifact::of_file_path_q(&p).view() {
                lean_types::init::prelude::ExceptView::Ok { a0 } => {
                    let art = crate::build::common::resolve_artifact_in(
                        &mut jm,
                        a0.clone(),
                        &service,
                        &scope,
                        false,
                    )?;
                    Ok(Obj::new_ctor(0, [art], 0).finish())
                }
                lean_types::init::prelude::ExceptView::Error { a0 } => {
                    Err(ill_formed(&mut jm, "module archive output", data, &a0))
                }
            };
        }
        let r = module_output_descrs_from_json_q(data.clone());
        let rc = r.ctor().expect("an Except");
        if rc.tag() != 1 {
            return Err(ill_formed(
                &mut jm,
                "module outputs",
                data,
                LString::cast_ref(rc.field(0)),
            ));
        }
        let descrs = rc.field(0).clone();
        let ltar = LOption::<Obj>::cast_ref(field(&descrs, 8)).get().cloned();
        match ltar {
            Some(descr) => match resolve_descrs_in(&mut jm, &descrs, &service, &scope) {
                Ok(arts) => Ok(Obj::new_ctor(1, [arts], 0).finish()),
                Err(crate::util::elog::Failed(e)) => {
                    // `dropLogFrom e`.
                    let log = jm.log.take();
                    jm.log = crate::util::elog::Log::of(crate::util::log::log_drop_from(
                        log,
                        &Nat::from_u64(e as u64).into_obj(),
                    ));
                    let art = crate::build::common::resolve_artifact_in(
                        &mut jm, descr, &service, &scope, false,
                    )?;
                    Ok(Obj::new_ctor(0, [art], 0).finish())
                }
            },
            None => Ok(Obj::new_ctor(
                1,
                [resolve_descrs_in(&mut jm, &descrs, &service, &scope)?],
                0,
            )
            .finish()),
        }
    })();
    jm.finish(r)
}

/// What a `ModuleOutputArtifacts` holds, in the order of its fields.
const OUTPUTS: [Part; 9] = [
    Part::Olean,
    Part::Server,
    Part::Private,
    Part::Ilean,
    Part::IrSig,
    Part::Ir,
    Part::C,
    Part::Bitcode,
    Part::Ltar,
];

/// Whether the file `part` of the module `m` is there.
fn has_file(m: &Obj, part: Part) -> bool {
    slean_init::system::init::system::io::path_exists(&crate::config::module::file(m, part))
}

/// `computeArtifact` of the file `part` of the module `m`.
fn compute_part_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    part: Part,
) -> Result<Obj, crate::util::elog::Failed> {
    let file = crate::config::module::file(m, part);
    crate::build::common::compute_artifact_in(jm, &file, &LString::new(part.ext()), false)
}

/// [`compute_part_in`] if the module has it: an option.
fn compute_part_if(
    jm: &mut crate::build::job_m::JobM<'_>,
    has: bool,
    m: &Obj,
    part: Part,
) -> Result<Obj, crate::util::elog::Failed> {
    if has {
        Ok(LOption::some(compute_part_in(jm, m, part)?).into_obj())
    } else {
        Ok(Obj::boxed(0))
    }
}

/// `Module.cacheOutputArtifacts mod isModule useLocalFile postponesCompile` within a job: each
/// output file saved to the Lake cache (the module system's server/private oleans; the IR
/// signature and IR unless compilation is postponed; the C unless a module postpones; the
/// bitcode with the LLVM backend; the archive when present).
fn cache_output_artifacts_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    is_module: bool,
    use_local: bool,
    postpones: bool,
) -> Result<Obj, crate::util::elog::Failed> {
    if crate::build::native_slean::held(m).is_some() {
        let arts = compute_artifacts_in(jm, m, is_module, postpones)?;
        let kept = cache_native_artifacts_in(jm, m, arts, (is_module, postpones), use_local)?;
        return Ok(kept.unwrap_or_else(|arts| arts));
    }
    use crate::config::module as md;
    let cache = jm.lake_cache();
    let save = |jm: &mut crate::build::job_m::JobM<'_>, part: Part| {
        jm.log.io(crate::build::common::save_artifact_in(
            cache.clone(),
            &md::file(m, part),
            LString::new(part.ext()),
            false,
            false,
            use_local,
        ))
    };
    let opt = |jm: &mut crate::build::job_m::JobM<'_>,
               c: bool,
               part: Part|
     -> Result<Obj, crate::util::elog::Failed> {
        if c {
            Ok(LOption::some(save(jm, part)?).into_obj())
        } else {
            Ok(Obj::boxed(0))
        }
    };
    let olean = save(jm, Part::Olean)?;
    let server = opt(jm, is_module, Part::Server)?;
    let private = opt(jm, is_module, Part::Private)?;
    let ir_sig = opt(jm, is_module && !postpones, Part::IrSig)?;
    let ir = opt(jm, is_module && !postpones, Part::Ir)?;
    let ilean = save(jm, Part::Ilean)?;
    // (slean's default mode makes no C, but stock Lake's build of the module left one)
    let has_c = !(is_module && postpones) && has_file(m, Part::C);
    let c = opt(jm, eager_c(is_module, postpones) || has_c, Part::C)?;
    let bc = opt(jm, has_llvm(), Part::Bitcode)?;
    let ltar = opt(jm, has_file(m, Part::Ltar), Part::Ltar)?;
    Ok(Obj::new_ctor(
        0,
        [olean, server, private, ilean, ir_sig, ir, c, bc, ltar],
        1,
    )
    .u8(0, u8::from(is_module))
    .finish())
}

/// `Module.cacheOutputArtifacts mod isModule useLocalFile postponesCompile`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.Module.cacheOutputArtifacts", world, boxed, red_arg(x0, x1, x2, x3, x8 borrowed, x9, void), red_arg_boxed)]
pub fn module_cache_output_artifacts(
    m: Obj,
    is_module: bool,
    use_local: bool,
    postpones: bool,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = cache_output_artifacts_in(&mut jm, &m, is_module, use_local, postpones);
    jm.finish(r)
}

/// `restoreArtifact file art` within a job.
fn restore_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    file: lean_types::init::system::file_path::FilePath,
    art: Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    let r = crate::build::common::restore_artifact(file, art, false, jm.log.take());
    jm.log.adopt(r)
}

/// `Module.restoreNeededArtifacts mod cached`: the ilean restored to the build directory.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.restoreNeededArtifacts",
    world,
    boxed,
    red_arg(x0, x1, x7, void),
    red_arg_boxed
)]
pub fn module_restore_needed_artifacts(
    m: Obj,
    cached: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = restore_needed_in(&mut jm, &m, cached);
    jm.finish(r)
}

/// `Module.restoreAllArtifacts mod cached`: every cached artifact restored to the build
/// directory.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.restoreAllArtifacts",
    world,
    boxed,
    red_arg(x0, x1, x7, void),
    red_arg_boxed
)]
pub fn module_restore_all_artifacts(
    m: Obj,
    cached: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = restore_all_in(&mut jm, &m, cached);
    jm.finish(r)
}

/// `Module.computeIRArtifacts mod elabArts reuse`: the elaboration artifacts with the IR
/// signature, IR and C computed (hashed) from their files; the archive kept only when reused.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.Module.computeIRArtifacts", world, boxed, red_arg(x0, x1, x2, x7 borrowed, x8, void), red_arg_boxed)]
pub fn module_compute_ir_artifacts(
    m: Obj,
    elab_arts: Obj,
    reuse: bool,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    // `computeArtifact` in `FetchM`: the file hashes come from their cached `.hash` files when
    // trusted, so this runs as a job body over the log.
    let st = crate::build::job_basic::job_state(
        log,
        nil_t("<nil>"),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, st);
    let r = (|| {
        let ir_sig = compute_part_in(&mut jm, &m, Part::IrSig)?;
        let ir = compute_part_in(&mut jm, &m, Part::Ir)?;
        let c = compute_part_in(&mut jm, &m, Part::C)?;
        let mut a = elab_arts.clone();
        let mut am = a.make_mut().expect("a ModuleOutputArtifacts");
        am.set(4, LOption::some(ir_sig).into_obj());
        am.set(5, LOption::some(ir).into_obj());
        am.set(6, LOption::some(c).into_obj());
        if !reuse {
            am.set(8, Obj::boxed(0));
        }
        Ok(a)
    })();
    // Back to `FetchM`: the job state's log.
    let res = jm.finish(r);
    let c = res.ctor().expect("an EResult");
    let log = field(c.field(1), 0).clone();
    eresult(c.tag(), c.field(0).clone(), log)
}

// ----- Module artifacts computed after a build, and the Lean build itself.

lean_obj::import! {
    /// `ToJson ModuleOutputDescrs`.
    fn module_output_descrs_to_json_m(d: Obj) -> Obj = "l_Lake_ModuleOutputDescrs_toJson";
}

/// `ModulePreSetup.postponeCompile self` (private): `compiler.postponeCompile` in the setup's
/// Lean options (its object 8, through `LeanOptions.toOptions`), else the option's default.
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.ModulePreSetup.postponeCompile",
    boxed
)]
pub fn presetup_postpone_compile(p: Obj) -> bool {
    let opts =
        slean_lean::data::util::lean_options::to_options(Value::from_obj(field(&p, 8).clone()));
    slean_lean::data::data::options::get(
        &opts,
        slean_lean::lean_globals::lean::compiler::options::POSTPONE_COMPILE.get(),
    )
}

/// spec 017 FR63 (DEC-10 slice 3): whether a module's build writes its C (`lean -c`) with its
/// other artifacts: not when the module postpones its compilation (`leanir` writes it), nor in
/// native mode, where a module's C is compiled only for a target that asks for it (its `:c`:
/// [`compile_c`]).
fn eager_c(is_module: bool, postpones: bool) -> bool {
    !(is_module && postpones) && !crate::build::native_slean::enabled()
}

fn presetup_postpone_compile_m(p: Obj) -> u8 {
    presetup_postpone_compile(p) as u8
}

/// `Module.computeArtifacts mod isModule skipIR` within a job: each output file's artifact
/// (hashed), as `cacheOutputArtifacts` selects them, with `skipIR` for postponed compilation.
fn compute_artifacts_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    is_module: bool,
    skip_ir: bool,
) -> Result<Obj, crate::util::elog::Failed> {
    if let Some((held, name)) = crate::build::native_slean::held(m) {
        crate::build::native_slean::say_where_the_setup_is(m)
            .map_err(|e| jm.log.error(&format!("{}: {e}", held.path().display())))?;
        return native_artifacts_in(jm, m, is_module, skip_ir, &held, &name);
    }
    let olean = compute_part_in(jm, m, Part::Olean)?;
    let server = compute_part_if(jm, is_module, m, Part::Server)?;
    let private = compute_part_if(jm, is_module, m, Part::Private)?;
    let ilean = compute_part_in(jm, m, Part::Ilean)?;
    let ir_sig = compute_part_if(jm, is_module && !skip_ir, m, Part::IrSig)?;
    let ir = compute_part_if(jm, is_module && !skip_ir, m, Part::Ir)?;
    let c = compute_part_if(jm, eager_c(is_module, skip_ir), m, Part::C)?;
    let bc = compute_part_if(jm, has_llvm(), m, Part::Bitcode)?;
    let ltar = compute_part_if(jm, has_file(m, Part::Ltar), m, Part::Ltar)?;
    Ok(Obj::new_ctor(
        0,
        [olean, server, private, ilean, ir_sig, ir, c, bc, ltar],
        1,
    )
    .u8(0, u8::from(is_module))
    .finish())
}

/// `Module.computeArtifacts mod isModule skipIR` (`FetchM`: run over the log).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.Module.computeArtifacts", world, boxed, red_arg(x0, x1, x2, x7 borrowed, x8, void), red_arg_boxed)]
pub fn module_compute_artifacts(
    m: Obj,
    is_module: bool,
    skip_ir: bool,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let st = crate::build::job_basic::job_state(
        log,
        nil_t("<nil>"),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, st);
    let r = compute_artifacts_in(&mut jm, &m, is_module, skip_ir);
    let res = jm.finish(r);
    let c = res.ctor().expect("an EResult");
    eresult(c.tag(), c.field(0).clone(), field(c.field(1), 0).clone())
}

/// `adjustMTime arts traceFile` within a job: the artifacts' modification time set to the trace
/// file's, when it exists.
fn adjust_m_time_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    arts: Obj,
    trace_file: &lean_types::init::system::file_path::FilePath,
) -> Result<Obj, crate::util::elog::Failed> {
    use lean_types::init::system::file_path::FilePath;
    use lean_types::init::system::io_error::ErrorView;
    // (every way to what an importer is given ends here)
    let first = Some(field(&arts, 0).clone());
    let others = [
        (1, Part::Server),
        (2, Part::Private),
        (4, Part::IrSig),
        (5, Part::Ir),
    ];
    let others = others.map(|(at, part)| (part, some_art(field(&arts, at))));
    let files = std::iter::once((Part::Olean, first)).chain(others);
    let file = |art: &Obj| std::path::PathBuf::from(path_s(FilePath::cast_ref(field(art, 1))));
    if Part::Olean.is(&file(field(&arts, 0))) {
        let files = files.filter_map(|(part, art)| {
            let art = art?;
            let (hash, _) = crate::config::artifact::descr_fields_pub(field(&art, 0));
            Some(crate::build::native_slean::File::of(part, file(&art), hash))
        });
        crate::build::native_slean::names_of(jm.store()).name_files(files.collect());
    }
    match crate::build::trace::get_file_m_time(trace_file) {
        Ok(mtime) => Ok(crate::build::module_misc::set_m_time(arts, mtime)),
        Err(e) if matches!(e.view(), ErrorView::NoFileOrDirectory { .. }) => Ok(arts),
        Err(e) => {
            let e = slean_init::system::init::system::io_error::to_string(e);
            Err(jm.log.error(&format!(
                "failed to retrieve module artifact modification time: {}",
                e.as_str()
            )))
        }
    }
}

/// `adjustMTime arts traceFile`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.adjustMTime", world, boxed, red_arg(x0, x1 borrowed, x7, void), red_arg_boxed)]
pub fn adjust_m_time(
    arts: Obj,
    trace_file: &lean_types::init::system::file_path::FilePath,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = adjust_m_time_in(&mut jm, arts, trace_file);
    jm.finish(r)
}

/// The arguments of the module's `lean` that its package and its library say: the weak ones, then the others.
pub(crate) fn lean_args_of(m: &Obj) -> Vec<Obj> {
    let weak = crate::config::module::module_weak_lean_args(m.clone());
    let others = crate::config::module::module_lean_args(m);
    let all = weak.iter().chain(others.iter());
    all.map(|s| s.clone().into_obj()).collect()
}

/// What the `lean` of a module is given, besides its arguments.
pub(crate) struct OfLean {
    pub(crate) source: lean_types::init::system::file_path::FilePath,
    pub(crate) setup: lean_types::lean::setup::ModuleSetup,
    /// Whether it would read `setup` so from its text ([`setup_reads_back`]).
    pub(crate) reads_back: bool,
    pub(crate) arts: lean_types::lean::setup::ModuleArtifacts,
    pub(crate) lean_path: lean_types::List<lean_types::init::system::file_path::FilePath>,
    pub(crate) lean: lean_types::init::system::file_path::FilePath,
}

/// The one of the module `m`, by its `presetup`.
pub(crate) fn of_lean(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
) -> Result<OfLean, crate::util::elog::Failed> {
    use lean_types::init::system::file_path::FilePath;
    let pc = presetup.ctor().expect("a ModulePreSetup");
    let source = FilePath::cast_ref(pc.field(3)).clone();
    let (setup, reads_back) = module_setup_of(jm, m, presetup)?;
    let arts = crate::build::module_misc::mk_artifacts(m.clone(), source.clone(), pc.u8(0) != 0);
    let ws = field(jm.ctx, 1);
    Ok(OfLean {
        source,
        setup: lean_types::lean::setup::ModuleSetup::from_obj(setup),
        reads_back,
        arts: lean_types::lean::setup::ModuleArtifacts::from_obj(arts.into_obj()),
        lean_path: crate::config::workspace::lean_path(ws),
        lean: FilePath::cast_ref(field(field(field(ws, 0), 1), 7)).clone(),
    })
}

/// The source of the module `m`, by its `presetup`, as its messages name it: from its package's directory.
fn rel_lean_file_of(m: &Obj, presetup: &Obj) -> lean_types::init::system::file_path::FilePath {
    use lean_types::init::system::file_path::FilePath;
    let src = FilePath::cast_ref(field(presetup, 3)).clone();
    let dir = FilePath::cast_ref(field(field(field(m, 0), 0), 4)).clone();
    crate::util::file_path::rel_path_from_port(&dir, src)
}

/// `Module.buildLean mod presetup` within a job: a build action over the job's trace and the
/// module's trace file that writes the module setup, clears the old outputs (and their hashes),
/// compiles the module with `lean` (the weak then regular Lean arguments, the workspace's
/// Lean path), fails if the source changed since the pre-setup read it (v4.37), and computes the
/// new artifacts. With these, whether the module is made of what its trace says (spec 017 FR88): else it has no
/// trace, and the next build makes it again. `would`: the module as it would have stayed, if it's only built to see whether it's that; where it isn't, that's a find
/// (spec 043 FR34, [`crate::build::finds`]). `gone`: that there's nothing of the module any more ([`its_turn`]).
fn build_lean_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    would: Option<crate::build::kept::Would>,
    gone: Option<crate::build::native_slean::Gone>,
) -> Result<(Obj, bool), crate::util::elog::Failed> {
    let dep_trace = jm.trace().clone();
    let trace_file = crate::config::module::trace_file(m.clone());
    // spec 031 FR131: whether this module was built before, which is what says whether a `.hash` name too long for the
    // filesystem is an error. (Asked before the build, which begins by deleting the trace.)
    let built_before = crate::build::native_slean::held(m).is_some()
        || slean_init::system::init::system::io::path_exists(&trace_file);
    let (ms, ps) = (
        lean_obj::Shared::new(m.clone()),
        lean_obj::Shared::new(presetup.clone()),
    );
    let making = crate::build::native_slean::enabled()
        .then(|| Arc::new(crate::build::native_slean::Making::of(m)));
    let found: Arc<Mutex<Found>> = Arc::default();
    let (made, finds) = (making.clone(), found.clone());
    // spec 031 FR150: whether its files import more than its source
    let beyond: Arc<std::sync::atomic::AtomicBool> = Arc::default();
    let imports_more = beyond.clone();
    let gone = Arc::new(Mutex::new(gone));
    let its = gone.clone();
    let is_to_see = would.is_some();
    let body = Closure::from_fn(7, move |args| {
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
        let r = (|| {
            let (m, presetup) = (ms.get(), ps.get());
            let largs = lean_args_of(m);
            let rel = rel_lean_file_of(m, presetup);
            let OfLean {
                source: src,
                setup,
                reads_back,
                arts,
                lean_path,
                lean,
            } = of_lean(&mut jm, m, presetup)?;
            // spec 031 FR151 (one that would have stayed is made to see what `lean` makes of it)
            let early = crate::build::early::comes(jm.store(), m);
            let early = early.filter(|_| !is_to_see);
            let source = early
                .as_ref()
                .map(|_| source_read(&mut jm, m))
                .transpose()?;
            crate::cdn::compiling(Name::cast_ref(field(field(field(m, 0), 0), 1)));
            let trace_file = crate::config::module::trace_file(m.clone());
            let mut built_before = built_before;
            let last_find = crate::build::finds::last(&jm);
            let given = made
                .as_ref()
                .and_then(|_| crate::build::kept::given(&mut jm, m, presetup, &largs));
            if let Some(making) = &made {
                let trace = std::path::PathBuf::from(path_s(&trace_file));
                let mut gone = its.lock().unwrap_or_else(|e| e.into_inner());
                if gone.is_none() {
                    // (Lean code that has a module built by this function alone)
                    let clear = crate::build::module_misc::clear_old_artifacts;
                    match jm.log.io(clear(m, &trace, |_: &str, _| false))? {
                        Went::Gone(is) => *gone = Some(is),
                        Went::Stays(_) => unreachable!("nothing keeps it"),
                    }
                }
                let was_there = gone.as_ref().is_some_and(|gone| gone.was_there);
                drop(gone);
                built_before |= was_there;
                if crate::build::kept::is_on() {
                    let source = source_read(&mut jm, m)?;
                    making.has_commands(&trace, source, was_there);
                }
                // (v4.37: `clearOutputArtifacts` clears the output hashes itself, behind the outputs)
                jm.log
                    .io(crate::build::module_misc::clear_hash_files(m, built_before))?;
            } else {
                let clear = crate::build::module_misc::clear_output_artifacts_of;
                jm.log.io(clear(m.clone(), built_before))?;
            }
            // (Now, and not before: a trace of stock Lake's says until here that the `.slean` isn't the module, spec 017 FR81.)
            jm.log
                .io(crate::util::io::remove_file_if_exists(&trace_file))?;
            let log = jm.log.take();
            let longer = std::cell::Cell::new(0);
            let ran_early = |lean: &str, args: &[String], env: &[(&str, String)]| {
                let to = (made.as_deref()?, source?);
                let (said, ms) = early.as_ref()?.taken(&jm, (lean, args, env), to)?;
                longer.set(ms);
                Some(said)
            };
            let r = crate::build::actions::compile_lean_module_at(
                (
                    src.clone(),
                    rel,
                    setup.clone(),
                    crate::config::module::setup_file(m.clone()),
                    arts,
                ),
                LArray::from_vec(largs.iter().cloned().map(LString::from_obj).collect()),
                lean_path,
                lean,
                Some(crate::build::actions::ByLake {
                    making: made.as_deref(),
                    ahead: Some(&ran_early),
                    reads_back,
                }),
                log,
            );
            jm.add_build_time(longer.get());
            // (one that failed once its file was written, for its C say, or whose source has changed, leaves the file, without a trace)
            let leaves_it = || {
                if let Some(making) = made.as_ref().filter(|making| making.made.is_file()) {
                    let trace = std::path::PathBuf::from(path_s(&trace_file));
                    let _ = put_made(making, &[], &trace, &Kept::default());
                }
            };
            jm.log.adopt(r).inspect_err(|_| leaves_it())?;
            // v4.37: a source modified since the pre-setup read it fails the build
            // (`presetup.srcMTime`, `ModulePreSetup` field 2).
            {
                use lean_types::init::system::io::{SystemTime, SystemTimeApi};
                let now = jm.log.io(crate::build::trace::get_file_m_time(&src));
                let now = now.inspect_err(|_| leaves_it())?;
                let old = SystemTime::cast_ref(field(presetup, 2));
                if (old.sec(), old.nsec()) != (now.sec(), now.nsec()) {
                    leaves_it();
                    return Err(jm.log.error(&format!(
                        "module source file:\n   {}\nchanged since build began; rerun the build",
                        src.to_string().as_str()
                    )));
                }
            }
            let is_module = setup.as_obj().ctor().expect("a ModuleSetup").u8(0) != 0;
            let postpone = presetup_postpone_compile_m(presetup.clone()) != 0;
            let is_beyond = |jm: &mut crate::build::job_m::JobM<'_>, made| {
                let is = crate::build::beyond::is_found(jm, (m, presetup), made)?;
                imports_more.store(is, std::sync::atomic::Ordering::SeqCst);
                Ok(is)
            };
            let Some(making) = &made else {
                is_beyond(&mut jm, None)?;
                return compute_artifacts_in(&mut jm, m, is_module, postpone);
            };
            let of = (making.as_ref(), (last_find, given.as_ref()));
            let (arts, mut all) = artifacts_of_made(&mut jm, m, (is_module, postpone), of)?;
            // (Then its trace doesn't say what it's made of. One of which that's so already is made again anyway, and asked then: its text was saved meanwhile, say.)
            if all.is_of_its_trace && is_beyond(&mut jm, Some(&making.made))? {
                all.is_of_its_trace = false;
            }
            *finds.lock().unwrap() = all;
            Ok(arts)
        })();
        jm.finish(r)
    })
    .into_obj();
    let descr_json = |a: &Obj| {
        lean_types::lean::data::json::basic::Json::from_obj(module_output_descrs_to_json_m(
            crate::build::module_artifacts::descrs(a.clone()),
        ))
    };
    let is_kept = std::cell::Cell::new(true);
    let is_another = std::cell::Cell::new(None);
    let write = |data: Obj| {
        let Some(making) = &making else {
            if beyond.load(std::sync::atomic::Ordering::SeqCst) {
                return Ok(());
            }
            let made = crate::build::native_slean::own_lean();
            return crate::build::common::write_metadata_by(trace_file.clone(), data, made);
        };
        let Found {
            mut records,
            is_of_its_trace,
            mut kept,
        } = std::mem::take(&mut *found.lock().unwrap());
        // (what isn't made of what its trace says is made again)
        kept.asked = kept.asked.filter(|_| is_of_its_trace);
        let trace = std::path::PathBuf::from(path_s(&trace_file));
        if is_of_its_trace {
            let log = crate::build::common::log_of(&data).clone();
            let says = crate::build::common::metadata_text(data);
            let would = would.as_ref();
            is_another.set(would.and_then(|would| would.is_another(&making.made, &log)));
            records.push((trace.clone(), says));
        }
        is_kept.set(is_of_its_trace);
        let said = || crate::build::native_slean::say_where_the_setup_is(m);
        put_made(making, &records, &trace, &kept)
            .and_then(|()| said())
            .map_err(|e| {
                slean_init::system::init::system::io_error::user_error(LString::new(&format!(
                    "{}: {e}",
                    making.own.display()
                )))
            })
    };
    // (its run notes for itself what it changes, spec 044 FR51)
    let _again = slean_rt::runs::repeatable();
    let built = crate::build::common::build_action_when(
        jm,
        &descr_json,
        &dep_trace,
        &trace_file,
        crate::build::common::TraceGoes::WithTheOutputs,
        &body,
        crate::build::job_m::BUILD,
        &write,
    );
    if built.is_ok() && beyond.load(std::sync::atomic::Ordering::SeqCst) {
        return Err(crate::build::beyond::ends(jm));
    }
    if let (Err(_), Some(gone)) = (&built, &*gone.lock().unwrap_or_else(|e| e.into_inner())) {
        gone.stays_gone(m);
    }
    let is_refused = making.as_ref().is_some_and(|making| making.is_refused());
    let another = match built {
        Ok(_) => is_another.take(),
        Err(_) => is_refused.then(crate::build::kept::Another::refused),
    };
    if let (Some(would), Some(another), Some(making)) = (would, another, &making) {
        would.is_found(jm, m, &another, making, &rel_lean_file_of(m, presetup))?;
    }
    built.map(|arts| (arts, is_kept.get()))
}

/// `Module.buildLean mod presetup`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.Module.buildLean", world, boxed)]
pub fn module_build_lean(
    m: Obj,
    presetup: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(&fetch, pkg, stack, store, ctx, state);
    let r = build_lean_in(&mut jm, &m, &presetup, None, None).map(|(arts, _)| arts);
    jm.finish(r)
}

// ----- Module archives (`ltar`) and the elaboration build (`recBuildElabArts`).

fn leantar(jm: &crate::build::job_m::JobM<'_>) -> String {
    let lean = crate::build::common::lean_install(jm);
    lean_types::init::system::file_path::FilePath::cast_ref(field(&lean, 10))
        .to_string()
        .as_str()
        .to_string()
}

fn run_proc(
    jm: &mut crate::build::job_m::JobM<'_>,
    cmd: String,
    args: Vec<String>,
    input: Option<String>,
) -> Result<(), crate::util::elog::Failed> {
    let spawn = crate::build::actions::spawn_args(&cmd, args);
    let input = match input {
        Some(s) => LOption::some(LString::new(&s)),
        None => LOption::none(),
    };
    let r = crate::util::proc::proc(spawn, true, input, jm.log.take());
    jm.log.adopt(r).map(drop)
}

fn path_s(p: &lean_types::init::system::file_path::FilePath) -> String {
    p.to_string().as_str().to_string()
}

/// `Module.unpackLtar self ltar inputHash` within a job: `leantar -C <lib> -C <ir> -x -j -` fed
/// `[{"file": <ltar>, "hash": <hex>}]`.
fn unpack_ltar_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    ltar: &lean_types::init::system::file_path::FilePath,
    input_hash: u64,
) -> Result<(), crate::util::elog::Failed> {
    use crate::config::module as md;
    let _whole = slean_rt::runs::to_its_end();
    let file = slean_lean::data::data::json::compress(
        lean_types::lean::data::json::basic::Json::from_obj(
            Obj::new_ctor(3, [LString::new(&path_s(ltar)).into_obj()], 0).finish(),
        ),
    );
    let hash = crate::build::trace::to_string_port(input_hash);
    // `Json.arr #[Json.mkObj [("file", _), ("hash", _)]]` compressed: keys in order.
    let input = format!(
        "[{{\"file\":{},\"hash\":\"{}\"}}]",
        file.as_str(),
        hash.as_str()
    );
    let args = vec![
        "-C".into(),
        path_s(&md::module_lean_lib_dir(m.clone())),
        "-C".into(),
        path_s(&md::module_ir_dir(m.clone())),
        "-x".into(),
        "-j".into(),
        "-".into(),
    ];
    let cmd = leantar(jm);
    let unpacked = run_proc(jm, cmd, args, Some(input));
    let trace = md::trace_file(m.clone());
    slean_pack::lake_traces::written_elsewhere(std::path::Path::new(&path_s(&trace)));
    unpacked
}

/// `Module.unpackLtar self ltar inputHash`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.Module.unpackLtar", world, boxed, red_arg(x0, x1, x2, x7 borrowed, x8, void), red_arg_boxed)]
pub fn module_unpack_ltar(
    m: Obj,
    ltar: lean_types::init::system::file_path::FilePath,
    input_hash: u64,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = unpack_ltar_in(&mut jm, &m, &ltar, input_hash).map(|()| Obj::boxed(0));
    jm.finish(r)
}

fn some_art(o: &Obj) -> Option<Obj> {
    LOption::<Obj>::cast_ref(o).get().cloned()
}

/// The `ModuleOutputs`/`ModuleOutputArtifacts` resolvers as `ResolveOutputs` instances.
fn resolver(f: fn(Obj, Obj, &LOption<Obj>, &Obj, &Store, &Obj, Obj) -> Obj) -> Obj {
    Closure::from_fn(8, move |args| {
        let pkg = LOption::<Obj>::cast_ref(&args[2]);
        let store = Store::cast_ref(&args[4]);
        f(
            args[0].clone(),
            args[1].clone(),
            pkg,
            &args[3],
            store,
            &args[5],
            args[6].clone(),
        )
    })
    .into_obj()
}

enum FetchState {
    Complete(Obj),
    /// With the saved trace, and an archive.
    Incomplete(Saved, Option<Obj>),
}

/// A module's trace as it was read, for a build that goes by it ([`module_trace`]).
struct Saved {
    trace: Obj,
    /// Who wrote the module.
    by: By,
    /// Whether that one has stayed as it was since its last run, and then the last find that this run knew of (spec 043 FR34): of the module whose trace that is, so
    /// it's not asked again of what's there later.
    stayed: Option<u64>,
}

fn descrs_json(arts: &Obj) -> lean_types::lean::data::json::basic::Json {
    lean_types::lean::data::json::basic::Json::from_obj(module_output_descrs_to_json_m(
        crate::build::module_artifacts::descrs(arts.clone()),
    ))
}

/// The outputs that the trace `saved` records, if it's one with outputs.
fn outputs_of(saved: &Obj) -> Option<lean_types::lean::data::json::basic::Json> {
    use lean_types::lean::data::json::basic::Json;
    let data = saved.ctor().filter(|c| c.tag() == 2)?.field(0).ctor()?;
    LOption::<Json>::cast_ref(data.field(1)).get().cloned()
}

/// Writes the entry of the module `m`, whose inputs are `input_hash` and whose artifacts `arts`, into Lake's artifact cache. `stayed`: [`Saved::stayed`] of it, which whoever takes it
/// from there has to know.
fn write_outputs(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    input_hash: u64,
    arts: &Obj,
    stayed: Option<u64>,
) -> Result<(), crate::util::elog::Failed> {
    let p = field(field(m, 0), 0);
    let cache = jm.lake_cache();
    let scope = crate::config::package::cache_scope(p.clone());
    let out = (descrs_json(arts), LOption::none(), LOption::none());
    jm.log.io(crate::config::cache::write_entry(
        cache, scope, input_hash, out, true, stayed,
    ))
}

/// spec 017 FR45, spec 031 FR60 (DIFFERENCES.md: Lake's artifact cache holds `.slean` files):
/// `cacheOutputArtifacts` for a module held natively. Its artifacts are computed as without the
/// cache (its parts name its `.slean`); when that file is its own, its `.ilean`, C, bitcode and
/// archive files are saved as Lake saves them, and the `.slean` in the cache's artifact directory
/// under the hashes of all it holds, those the module's record lists
/// ([`crate::build::native_slean::cached_file`]). A module held in a store (a CDN install's) is not
/// saved.
///
/// `arts` are its artifacts, which the caller has: these again, `Err` where another build has put its own module there since, and the cache
/// has none of them (spec 017 FR88).
fn cache_native_artifacts_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    mut arts: Obj,
    (is_module, postpones): (bool, bool),
    use_local: bool,
) -> Result<Result<Obj, Obj>, crate::util::elog::Failed> {
    use crate::config::module as md;
    let Some(own) = crate::build::native_slean::own_file(m) else {
        return Ok(Ok(arts));
    };
    let cache = jm.lake_cache();
    let save = |jm: &mut crate::build::job_m::JobM<'_>, part: Part| {
        jm.log.io(crate::build::common::save_artifact_in(
            cache.clone(),
            &md::file(m, part),
            LString::new(part.ext()),
            false,
            false,
            use_local,
        ))
    };
    let ilean = save(jm, Part::Ilean)?;
    let c = if eager_c(is_module, postpones) {
        Some(save(jm, Part::C)?)
    } else {
        None
    };
    let bc = if has_llvm() {
        Some(save(jm, Part::Bitcode)?)
    } else {
        None
    };
    let ltar = if has_file(m, Part::Ltar) {
        Some(save(jm, Part::Ltar)?)
    } else {
        None
    };
    let module =
        ModuleHash::of_outputs(&descrs_json(&arts)).expect("a module's outputs name all its parts");
    let mut a = arts.make_mut().expect("a ModuleOutputArtifacts");
    a.set(3, ilean);
    for (i, v) in [(6, c), (7, bc), (8, ltar)] {
        if let Some(v) = v {
            a.set(i, LOption::some(v).into_obj());
        }
    }
    // (its `.ilean` as it was saved is that of the module, or another build's)
    if ModuleHash::of_outputs(&descrs_json(&arts)).as_ref() != Some(&module) {
        return Ok(Err(arts));
    }
    let dir = artifact_dir_of(cache);
    let cached = crate::build::native_slean::cached_file(&dir, &module);
    if whole(&cached).is_some() {
        return Ok(Ok(arts));
    }
    crate::plan::obs::mutate("write", &cached);
    let is_it = |part: &std::path::Path| {
        let hashes = slean_pack::held::part_hashes_of(part)?.0;
        let ilean = slean_pack::ilean::of_module_pack(part)?;
        slean_pack::install::let_go(part);
        Some(module.is_of(&hashes, crate::build::trace::of_bytes(&ilean)))
    };
    let another = std::cell::Cell::new(false);
    let copy = |part: &std::path::Path| {
        // (what's there isn't the module any more, or nothing is)
        let copied = std::fs::copy(&own, part);
        let gone = |e: &std::io::Error| e.kind() == std::io::ErrorKind::NotFound;
        another
            .set(copied.as_ref().is_err_and(gone) || copied.is_ok() && is_it(part) != Some(true));
        match (another.get(), copied) {
            (true, _) => Err(std::io::ErrorKind::NotFound.into()),
            (_, copied) => copied.map(drop),
        }
    };
    match slean_base::replace::replace_with(&cached, copy) {
        Ok(()) => Ok(Ok(arts)),
        Err(_) if another.get() => Ok(Err(arts)),
        Err(e) => Err(jm
            .log
            .error(&format!("failed to cache artifact {}: {e}", own.display()))),
    }
}

/// spec 017 FR77: the cached module's pack `file`, if it's there, all of it: a part, which a slean of before left there when
/// it was stopped, or a disk that lost its power, isn't the module.
fn whole(file: &std::path::Path) -> Option<std::sync::Arc<slean_pack::raw::Pack>> {
    let there = crate::plan::obs::is_file(file);
    there
        .then(|| slean_pack::install::open(file).ok())
        .flatten()
}

/// The artifact directory of the Lake cache `cache`.
fn artifact_dir_of(cache: Obj) -> std::path::PathBuf {
    std::path::PathBuf::from(
        crate::config::cache::artifact_dir(cache)
            .to_string()
            .as_str(),
    )
}

/// Lake's file with the hash of the file `dst`.
fn hash_beside(dst: &std::path::Path) -> std::path::PathBuf {
    std::path::PathBuf::from(format!("{}.hash", dst.display()))
}

/// spec 031 FR60, FR139, spec 017 FR77: the cached artifact `src` put at `dst`, with `hash`, its content's, in the hash file beside it, as
/// Lake's `restoreArtifact` writes it; or left as it is, where it's that already, byte for byte. A hash left by the
/// workspace's earlier build made the jobs reading the artifact (its `.c`'s object, then the executable) take the earlier content for
/// this one (Lean's tests/lake/tests/inputFile, run twice with one artifact cache). The hash of the file before goes first: a build
/// that ends in between leaves none, never the one of another file.
fn put_restored(src: &std::path::Path, dst: &std::path::Path, hash: u64) -> std::io::Result<()> {
    let hash_file = hash_beside(dst);
    let says = crate::util::string::lower_hex_u64(hash);
    let read = |file: &std::path::Path| crate::plan::obs::read(file).ok();
    let is_it = |there: Vec<u8>| read(src) == Some(there);
    if read(&hash_file).is_some_and(|said| said == says.as_bytes()) && read(dst).is_some_and(is_it)
    {
        return Ok(());
    }
    clear_away(&hash_file)?;
    crate::plan::obs::mutate("write", dst);
    slean_base::replace::replace_with(dst, |part| std::fs::copy(src, part).map(|_| ()))?;
    slean_base::replace::replace_file(&hash_file, says.as_bytes())
}

/// Removes the file at `path`, if there's one. (There's none with a name that's longer than a disk takes: a module's name may be so long that
/// its hash's file has no place, spec 031 FR131.)
pub(crate) fn clear_away(path: &std::path::Path) -> std::io::Result<()> {
    use std::io::ErrorKind::{InvalidFilename, NotFound};
    let none = |e: &std::io::Error| matches!(e.kind(), NotFound | InvalidFilename);
    if crate::plan::obs::symlink_metadata(path).is_err_and(|e| none(&e)) {
        return Ok(());
    }
    crate::plan::obs::mutate("remove", path);
    std::fs::remove_file(path).or_else(|e| none(&e).then_some(()).ok_or(e))
}

/// spec 031 FR139: puts `cached`, the pack of a module in the artifact cache, in the place `own` of the module's own, with `records` as Lake's, each
/// by its path and what it says, the trace of its build among them: in one step, so that whoever looks meanwhile finds the module as it was,
/// or as it is now, and never one without its trace. `left` is what an earlier build may have left there
/// ([`crate::build::native_slean::left_of_before`]). `had_stayed`: [`Saved::stayed`] of the module that this trace is of.
///
/// A pack that's the same already stays, whoever reads it, and so does a trace of the same inputs. That's asked of the pack's bytes: the trace alone
/// would say it of any file that somebody put there with it. (`is_out`: nothing of what's there counts, though it may be the same: [`module_trace`].)
fn put_module(
    cached: &std::path::Path,
    own: &std::path::Path,
    records: &[(std::path::PathBuf, String)],
    left: &[std::path::PathBuf],
    is_out: bool,
    had_stayed: Option<u64>,
) -> std::io::Result<()> {
    use crate::build::common::inputs_of;
    use slean_base::made::{numbered, signed};
    use slean_pack::lake_traces::{self, own_key};
    // (in a package with directories of its own they are files: spec 017 FR60)
    let (in_pack, beside): (Vec<_>, Vec<_>) =
        (records.iter().cloned()).partition(|(file, _)| own_key(file).is_some());
    let beside: Vec<_> = (beside.iter().map(|(file, says)| (file, signed(says)))).collect();
    // (a hash is the same one, or another; a trace is asked for its inputs)
    let same = |said: &str, says: &str| {
        let is_of = |inputs| numbered(said) == numbered(says) && inputs_of(said) == Some(inputs);
        said == says || inputs_of(says).is_some_and(is_of)
    };
    let said = |file: &std::path::Path| crate::plan::obs::read_to_string(file).ok();
    let stays = !is_out
        && (beside.iter()).all(|(file, says)| said(file).is_some_and(|said| same(&said, says)))
        && lake_traces::is_copy_with(cached, own, &in_pack, same);
    if !stays {
        for (file, _) in &beside {
            clear_away(file)?;
        }
        let trace = in_pack.iter().map(|(file, _)| &**file);
        let trace = trace.into_iter().find(|file| Part::Trace.is(file));
        let kept = trace.map(|trace| crate::build::kept::of_cached(cached, own, trace, had_stayed));
        let kept = slean_pack::grown::Kept {
            hashes: lake_traces::hashes_in(cached),
            ..kept.unwrap_or_default()
        };
        crate::plan::obs::mutate("write", own);
        slean_pack::install::let_go(own);
        slean_base::replace::replace_with(own, |part| {
            lake_traces::copy_with(cached, part, &in_pack, left, &kept)
        })?;
        clear_away(&crate::build::native_slean::last_of(own))?;
        for (file, _) in &in_pack {
            lake_traces::written_elsewhere(file);
        }
        for (file, says) in &beside {
            slean_base::replace::replace_file(file, says.as_bytes())?;
        }
    }
    // (while one of these is there, the `.slean` isn't the module: `slean_pack::held::own_by`)
    let of_before = in_pack.iter().map(|(file, _)| file).chain(left);
    for file in of_before.filter(|file| !beside.iter().any(|(now, _)| now == file)) {
        clear_away(file)?;
    }
    Ok(())
}

/// spec 017 FR88: puts the pack that `lean` has made of the module in the place of the module's own, with `records` as Lake's, the
/// trace of its build among them, unless that's a trace of something else than it was made of (`trace` is where it would be): in one
/// step, so that no other build's trace comes to stand for it, nor this one's for another build's pack.
///
/// In a package with directories of its own the records are files, written after it. Where another build's pack is there by then, they
/// go again. `kept` is what's written down of the module besides (spec 043 FR34).
fn put_made(
    making: &crate::build::native_slean::Making,
    records: &[(std::path::PathBuf, String)],
    trace: &std::path::Path,
    kept: &Kept,
) -> std::io::Result<()> {
    use slean_pack::lake_traces::{self, own_key};
    let (made, own) = (&making.made, &making.own);
    let (in_pack, beside): (Vec<_>, Vec<_>) =
        (records.iter().cloned()).partition(|(file, _)| own_key(file).is_some());
    lake_traces::fill_new(made, &in_pack, &[], kept)?;
    for file in beside.iter().map(|(file, _)| &**file).chain([trace]) {
        clear_away(file)?;
    }
    let ours = slean_olean::file::place_at(made)?;
    crate::plan::obs::mutate("write", own);
    slean_pack::install::let_go(own);
    slean_base::replace::place(made, own)?;
    // (another build may have written its own since)
    for file in beside.iter().map(|(file, _)| &**file).chain([trace]) {
        clear_away(file)?;
    }
    for (file, _) in &in_pack {
        lake_traces::written_elsewhere(file);
        clear_away(file)?;
    }
    for (file, says) in &beside {
        slean_base::replace::replace_file(file, slean_base::made::signed(says).as_bytes())?;
    }
    let is_there = || slean_olean::file::place_at(own).is_ok_and(|at| at == ours);
    for (file, _) in beside.iter().filter(|_| !is_there()) {
        clear_away(file)?;
    }
    if in_pack.iter().any(|(file, _)| file == trace) {
        clear_away(&crate::build::native_slean::last_of(own))?;
    }
    Ok(())
}

/// What a module's build found of the pack that it made ([`artifacts_of_made`]).
#[derive(Default)]
struct Found {
    /// Lake's records of it but for its trace.
    records: Vec<(std::path::PathBuf, String)>,
    /// Whether it's made of what its trace says.
    is_of_its_trace: bool,
    /// spec 043 FR34: what's written down of it for the builds after this one.
    kept: Kept,
}

/// Whether the module `m`, whose pack `making` has, is `made_of` what the traces of this build name. (Of a source that was saved since it was
/// read only the text counts that `lean` has read.)
fn is_of_its_trace(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    making: &crate::build::native_slean::Making,
    made_of: &slean_pack::made_of::MadeOf,
) -> Result<bool, crate::util::elog::Failed> {
    let source = source_read(jm, m)?;
    Ok(making.is_given(made_of.given, source)
        && crate::build::native_slean::names_of(jm.store()).are(&made_of.packs))
}

/// The hash of the text of the module `m` that this build has read.
pub(crate) fn source_read(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
) -> Result<u64, crate::util::elog::Failed> {
    let input_job = jm.fetch_info(infos::input(m.clone()))?;
    let input = jm.await_job(input_job)?;
    Ok(crate::build::trace::fields(field(&input, 1)).3)
}

/// spec 017 FR88: the artifacts of the module `m`, whose new pack `making` has, by what that pack says of itself, and the rest of what
/// Lake is to write.
fn artifacts_of_made(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    (is_module, skip_ir): (bool, bool),
    (making, given): (
        &crate::build::native_slean::Making,
        (u64, Option<&crate::build::kept::Given>),
    ),
) -> Result<(Obj, Found), crate::util::elog::Failed> {
    use crate::build::native_slean as native;
    let made = &making.made;
    let mut made_of = slean_pack::made_of::read(made)
        .map_err(|e| jm.log.error(&format!("{}: {e}", making.own.display())))?;
    let none = |jm: &mut crate::build::job_m::JobM<'_>, what: &str| {
        jm.log.error(&format!("{}: {what}", making.own.display()))
    };
    if slean_pack::held::part_sums_of(made).is_none() {
        return Err(none(jm, "no module's pack was written"));
    }
    // spec 017 FR50: a module above may be official Lean's, or the CDN's, and its trace names this one by the files that official Lean makes of it.
    let hashes = slean_pack::held::official_hashes(made).map_err(|e| jm.log.error(&e))?;
    let id = hashes.of;
    let Some(ilean) = slean_pack::ilean::of_module_pack(made) else {
        return Err(none(jm, "the module's pack has no `.ilean`"));
    };
    let hash = crate::build::trace::of_bytes(&ilean);
    slean_pack::install::let_go(made);
    let own = lean_types::init::system::file_path::FilePath::mk(LString::new(
        &making.own.to_string_lossy(),
    ));
    let at =
        lean_types::init::system::file_path::FilePath::mk(LString::new(&made.to_string_lossy()));
    let mtime = crate::build::trace::get_file_m_time(&at).map_or_else(
        |_| crate::build::trace::mtime_zero(),
        lean_obj::Value::into_obj,
    );
    let file = crate::config::module::file(m, Part::Ilean);
    let descr = crate::config::artifact::artifact_with_ext(hash, LString::new(Part::Ilean.ext()));
    let of_ilean = crate::build::common::artifact(
        descr,
        file.clone(),
        file.to_string().clone(),
        mtime.clone(),
    );
    let parts =
        (hashes.each.iter()).map(|(p, h)| (*p, crate::build::module_hash::PartHash::new(*h)));
    let parts: std::collections::HashMap<_, _> = parts.collect();
    let seen = native::seen(parts.iter());
    let trace = std::path::PathBuf::from(path_s(&crate::config::module::trace_file(m.clone())));
    let at = (&*making.own, &*making.made, &*trace);
    let asked = made_of.asked.take();
    let mut kept = crate::build::kept::of_made(at, given, &made_of.packs, asked, seen);
    kept.hashes = Some(hashes);
    let of = (parts, own, mtime, mod_name_str(m));
    let arts = artifacts_of_parts(jm, m, (is_module, skip_ir), of, |_| Ok(of_ilean))?;
    native::names_of(jm.store()).name_made(&making.own, id, seen);
    let record = (
        hash_beside(std::path::Path::new(&path_s(&file))),
        crate::util::string::lower_hex_u64(hash),
    );
    let is_of_its_trace = is_of_its_trace(jm, m, making, &made_of)?;
    let records = vec![record];
    Ok((
        arts,
        Found {
            records,
            is_of_its_trace,
            kept,
        },
    ))
}

/// The outputs that the trace `saved` names, if it's of the inputs `input_hash`.
fn recorded_for(saved: &Obj, input_hash: u64) -> Option<lean_types::lean::data::json::basic::Json> {
    let data = saved.ctor().filter(|c| c.tag() == 2)?.field(0).ctor()?;
    outputs_of(saved).filter(|_| data.u64(0) == input_hash)
}

/// What slean's own entry in the artifact cache says of a module of the package `p` whose inputs are `input_hash`: its outputs, and [`Saved::stayed`] of it when it came there. None
/// where stock Lake's is newer: a `.slean` is only in one of this build's own (spec 031 FR128).
fn own_entry(
    jm: &crate::build::job_m::JobM<'_>,
    p: &Obj,
    input_hash: u64,
) -> Option<(lean_types::lean::data::json::basic::Json, Option<u64>)> {
    use crate::config::cache::{had_stayed, last_entry};
    let scope = crate::config::package::cache_scope(p.clone());
    let (file, true) = last_entry(&jm.lake_cache(), &scope, input_hash) else {
        return None;
    };
    let text = crate::plan::obs::read_to_string(path_s(&file)).ok()?;
    let entry = crate::build::common::json_of(&text)?;
    let data = slean_lean::data::data::json::field(&entry, "data")?;
    Some((data, had_stayed(&entry)))
}

/// spec 017 FR45: [`fetch_from_cache`] for a module whose cache entry holds its `.slean`
/// ([`cache_native_artifacts_in`]): the outputs this input recorded (the saved trace's, else the
/// cache's), whose parts' hashes name the cached `.slean`; the log replayed or the fetch trace
/// written, as Lake restores; the `.slean` and the other recorded files put into the build
/// directory where they aren't there already (a native module is read where its library directory
/// holds it, so restored in full; [`put_module`]), and the artifacts computed. `None` when the entry holds no `.slean` (stock Lake's `.olean`
/// files, which Lake's own restore copies and native mode reads) or a recorded file is missing.
fn restore_native_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    saved: &Saved,
    input_hash: u64,
    p: &Obj,
) -> Result<Option<FetchState>, crate::util::elog::Failed> {
    use crate::config::module as md;
    let cache = jm.lake_cache();
    let (out, had_stayed) = match recorded_for(&saved.trace, input_hash) {
        Some(out) => (out, saved.stayed),
        None => match own_entry(jm, p, input_hash) {
            Some((out, stayed)) if !crate::build::finds::is_out(jm, stayed) => (out, stayed),
            _ => return Ok(None),
        },
    };
    let dir = artifact_dir_of(cache);
    let fp = |f: lean_types::init::system::file_path::FilePath| {
        std::path::PathBuf::from(f.to_string().as_str())
    };
    let trace_file = fp(md::trace_file(m.clone()));
    if had_stayed.is_some() && slean_pack::lake_traces::own_key(&trace_file).is_none() {
        // (a package with directories of its own: its modules' records are files, which couldn't say that)
        return Ok(None);
    }
    let Some(cached) = ModuleHash::of_outputs(&out)
        .map(|module| crate::build::native_slean::cached_file(&dir, &module))
    else {
        return Ok(None);
    };
    let Some(pack) = whole(&cached) else {
        return Ok(None);
    };
    // (without its code where that's generated later: `leanir` writes files, which stay with a module that stays as it was)
    let mut parts = &Part::DATA[..];
    let mut files = Vec::new();
    for (key, val) in slean_lean::data::data::json::entries(&out) {
        if key == "o" || key == "m" {
            continue;
        }
        let Some(name) = slean_lean::data::data::json::as_text(&val) else {
            return Ok(None);
        };
        let part = match Part::split(name).map(|(_, part)| part) {
            Some(part @ (Part::Ilean | Part::C | Part::Bitcode | Part::Ltar)) => part,
            // The IR and its signature are parts of the `.slean`.
            Some(Part::Ir | Part::IrSig) => {
                parts = &Part::LEVELS;
                continue;
            }
            _ => return Ok(None),
        };
        // (named by its content's hash)
        let hash = name.split_once('.').map(|(hash, _)| hash.as_bytes());
        let hash = hash.and_then(crate::build::trace::of_hex_opt);
        let src = dir.join(name);
        match hash.filter(|_| crate::plan::obs::is_file(&src)) {
            Some(hash) => files.push((part, src, fp(md::file(m, part)), hash)),
            None => return Ok(None),
        }
    }
    let up_to_date = crate::build::common::replay_cached_in(jm, input_hash, &saved.trace);
    let data = match saved.trace.ctor().filter(|_| up_to_date) {
        Some(saved) => saved.field(0).clone(),
        None => crate::build::common::of_fetch(input_hash, out),
    };
    let trace = crate::build::common::metadata_text(data);
    let mut records = vec![(trace_file, trace)];
    let olean = md::olean_file(m.clone());
    let own = fp(crate::build::native_slean::output_file(&olean));
    let setup = md::setup_file(m.clone());
    let mut left = crate::build::native_slean::left_of_before(&olean, &setup, parts);
    // (spec 031 FR118: an `.ilean` that the pack has is no file)
    if slean_pack::ilean::is_in(&pack) {
        for (_, _, file, hash) in files.extract_if(.., |(part, ..)| *part == Part::Ilean) {
            let says = crate::util::string::lower_hex_u64(hash);
            records.push((hash_beside(&file), says));
            left.push(file);
        }
    }
    let restore = || -> std::io::Result<()> {
        // As Lake's `clearOutputArtifacts`, but for what is replaced here.
        let outputs = crate::build::module_misc::all_outputs(m)
            .into_iter()
            .map(fp);
        let restored = |file: &std::path::PathBuf| files.iter().any(|(_, _, dst, _)| dst == file);
        for file in outputs.filter(|file| !up_to_date && !left.contains(file) && !restored(file)) {
            clear_away(&file)?;
        }
        for (_, src, dst, hash) in &files {
            put_restored(src, dst, *hash)?;
        }
        let is_out = saved.by == By::Another;
        put_module(&cached, &own, &records, &left, is_out, had_stayed)
    };
    crate::build::native_slean::built_into(m);
    restore().map_err(|e| {
        let what = cached.display();
        jm.log
            .error(&format!("failed to restore artifact {what}: {e}"))
    })?;
    let is_module = presetup.ctor().expect("a ModulePreSetup").u8(0) != 0;
    let postpone = presetup_postpone_compile_m(presetup.clone()) != 0;
    let arts = compute_artifacts_in(jm, m, is_module, postpone)?;
    Ok(Some(FetchState::Complete(arts)))
}

/// `recBuildElabArts.fetchFromCache? presetup savedTrace restoreAll`: the cached outputs of the
/// job's input hash, as a module archive (unpacked, then its traced artifacts restored and,
/// when the cache is writable, re-cached) or as artifacts (their fetch trace written unless
/// replayed, restored in full or only the needed ones, with an existing archive).
fn fetch_from_cache(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    saved: Saved,
    restore_all: bool,
) -> Result<FetchState, crate::util::elog::Failed> {
    use crate::config::module as md;
    let input_hash = crate::build::trace::fields(jm.trace()).3;
    let p = field(field(m, 0), 0).clone();
    if crate::build::native_slean::enabled()
        && let Some(st) = restore_native_in(jm, m, presetup, &saved, input_hash, &p)?
    {
        return Ok(st);
    }
    // spec 043 FR34: what's restored from here on, stock Lean's files with the same hashes or an archive, couldn't say that the module had stayed as it was: so one that had isn't
    let had_stayed = match recorded_for(&saved.trace, input_hash) {
        Some(_) => saved.stayed,
        None => own_entry(jm, &p, input_hash).and_then(|(_, stayed)| stayed),
    };
    if had_stayed.is_some() {
        return Ok(FetchState::Incomplete(saved, None));
    }
    let inst = resolver(resolve_module_outputs);
    let mut ours = saved.by == By::Us;
    let got = match crate::build::common::get_artifacts_using_trace_in(
        jm,
        &inst,
        input_hash,
        &saved.trace,
        &p,
    )? {
        Some(a) => Some(a),
        None => {
            // (spec 031 FR128: an entry of this build's own, else one of stock Lake's)
            let scope = crate::config::package::cache_scope(p.clone());
            ours = crate::config::cache::last_entry(&jm.lake_cache(), &scope, input_hash).1;
            crate::build::common::get_artifacts_using_cache_in(jm, &inst, input_hash, &p)?
        }
    };
    let Some(outs) = got else {
        return Ok(FetchState::Incomplete(saved, None));
    };
    let oc = outs.ctor().expect("a ModuleOutputs");
    let pc = presetup.ctor().expect("a ModulePreSetup");
    let postpone = presetup_postpone_compile_m(presetup.clone()) != 0;
    if oc.tag() == 0 {
        let ltar = oc.field(0).clone();
        jm.update_action(3);
        jm.log
            .io(crate::build::module_misc::clear_output_artifacts(m.clone()))?;
        let ltar_path =
            lean_types::init::system::file_path::FilePath::cast_ref(field(&ltar, 1)).clone();
        unpack_ltar_in(jm, m, &ltar_path, input_hash)?;
        let saved = module_trace(jm, m)?;
        let inst2 = resolver(resolve_module_output_artifacts);
        match crate::build::common::get_artifacts_using_trace_in(
            jm,
            &inst2,
            input_hash,
            &saved.trace,
            &p,
        )? {
            Some(arts) => {
                let mut a = arts;
                a.make_mut()
                    .expect("a ModuleOutputArtifacts")
                    .set(8, LOption::some(ltar).into_obj());
                let a = restore_all_in(jm, m, a)?;
                if crate::build::common::artifact_cache_writable(jm, &p) {
                    let a = cache_output_artifacts_in(jm, m, pc.u8(0) != 0, restore_all, postpone)?;
                    write_outputs(jm, m, input_hash, &a, None)?;
                    Ok(FetchState::Complete(a))
                } else {
                    Ok(FetchState::Complete(a))
                }
            }
            // (an archive of another slean's: spec 017 FR73)
            None if saved.by == By::Another => Ok(FetchState::Incomplete(saved, None)),
            None => {
                let ltar = if restore_all {
                    restore_in(jm, md::module_ltar_file(m.clone()), ltar)?
                } else {
                    ltar
                };
                Ok(FetchState::Incomplete(saved, Some(ltar)))
            }
        }
    } else {
        let arts = oc.field(0).clone();
        // (a module in Lean's files whose entry names no C isn't all there: it looks as if its code were still to be
        // generated, to stock Lake too, which reads the trace that is written below)
        if !(pc.u8(0) != 0 && postpone) && some_art(field(&arts, 6)).is_none() {
            return Ok(FetchState::Incomplete(saved, None));
        }
        if !crate::build::common::replay_cached_in(jm, input_hash, &saved.trace) {
            jm.log
                .io(crate::build::module_misc::clear_output_artifacts(m.clone()))?;
            jm.log.io(crate::build::common::write_fetch_trace_by(
                md::trace_file(m.clone()),
                input_hash,
                descrs_json(&arts),
                ours && crate::build::native_slean::own_lean(),
            ))?;
        }
        let arts = if restore_all {
            restore_all_in(jm, m, arts)?
        } else {
            restore_needed_in(jm, m, arts)?
        };
        if some_art(field(&arts, 8)).is_none() {
            let ltar_file = md::module_ltar_file(m.clone());
            if slean_init::system::init::system::io::path_exists(&ltar_file) {
                let ltar = crate::build::common::compute_artifact_in(
                    jm,
                    &ltar_file,
                    &LString::new("ltar"),
                    false,
                )?;
                let mut a = arts;
                a.make_mut()
                    .expect("a ModuleOutputArtifacts")
                    .set(8, LOption::some(ltar).into_obj());
                return Ok(FetchState::Complete(a));
            }
        }
        Ok(FetchState::Complete(arts))
    }
}

/// `Module.restoreAllArtifacts mod cached`, in the original's order: the `.olean` and the `.ilean` always, the rest when
/// present.
fn restore_all_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    cached: Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    use crate::config::module as md;
    let c = cached.ctor().expect("a ModuleOutputArtifacts");
    let mut f: Vec<Obj> = (0..9).map(|i| c.field(i).clone()).collect();
    for (i, part) in OUTPUTS.into_iter().enumerate() {
        let file = md::file(m, part);
        if i == 0 || i == 3 {
            f[i] = restore_in(jm, file, f[i].clone())?;
        } else if let Some(a) = LOption::<Obj>::cast_ref(&f[i]).get().cloned() {
            f[i] = LOption::some(restore_in(jm, file, a)?).into_obj();
        }
    }
    let arr: [Obj; 9] = std::array::from_fn(|i| f[i].clone());
    Ok(Obj::new_ctor(0, arr, 1).u8(0, c.u8(0)).finish())
}

/// `Module.restoreNeededArtifacts mod cached`.
fn restore_needed_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    cached: Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    let ilean = restore_in(
        jm,
        crate::config::module::ilean_file(m.clone()),
        field(&cached, 3).clone(),
    )?;
    let mut c = cached;
    c.make_mut().expect("a ModuleOutputArtifacts").set(3, ilean);
    Ok(c)
}

/// `Module`'s `GetMTime` and `CheckExists` instances for the pre-setup.
fn module_instances(m: &Obj, is_module: bool, skip_ir: bool) -> (Obj, Obj) {
    let (m1, m2) = (
        lean_obj::Shared::new(m.clone()),
        lean_obj::Shared::new(m.clone()),
    );
    let ce = Closure::from_fn(2, move |_args| {
        Obj::boxed(usize::from(crate::build::module_misc::check_exists(
            m1.get().clone(),
            is_module,
            skip_ir,
        )))
    })
    .into_obj();
    let gm = Closure::from_fn(2, move |_args| {
        lean_obj::closure::est_out(
            crate::build::module_misc::get_m_time(m2.get().clone(), is_module, skip_ir)
                .map(|t| t.into_obj())
                .map_err(|e| e.into_obj()),
        )
    })
    .into_obj();
    (ce, gm)
}

/// Post-compile action after [`build_lean_in`], on the thread that does the module's build ([`crate::build::lake_workers::enqueue_lean_job`]).
enum PostCompile {
    /// Return `build_lean_in`'s artifacts as-is.
    Plain,
    /// Cacheable artifact-cache write (`cache_output_artifacts_in` + `with_ltar` + `write_outputs`).
    Cacheable {
        restore: bool,
        dep_hash: u64,
        ltar: Option<lean_obj::Shared<Obj>>,
    },
    /// Uncacheable artifact-cache read (`compute_artifacts_in` + `with_ltar`).
    Uncacheable { ltar: Option<lean_obj::Shared<Obj>> },
}

/// Fast-path outcome of [`elab_fetch_prepare`]: either already finished (`Ready`, no Lean
/// compilation needed) or must run `lean` (`Compile`, dispatched to `lake_workers::enqueue_lean_job`
/// without holding a `TaskManager` worker).
enum ElabPlan {
    Ready(Obj),
    Compile(PostCompile),
}

fn with_ltar(arts: Obj, ltar: Option<&Obj>) -> Obj {
    if some_art(field(&arts, 8)).is_none()
        && let Some(l) = ltar
    {
        let mut a = arts;
        a.make_mut()
            .expect("a ModuleOutputArtifacts")
            .set(8, LOption::some(l.clone()).into_obj());
        return a;
    }
    arts
}

/// Module `m`'s saved trace, and who wrote the module (spec 017 FR73). One that's out of date by what was found since its last run (spec 043 FR34) is one without a trace, as
/// another slean's is.
fn module_trace(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
) -> Result<Saved, crate::util::elog::Failed> {
    let file = crate::config::module::trace_file(m.clone());
    let read = crate::build::common::read_trace(file, jm.log.take(), true);
    let saved = Saved {
        trace: jm.log.adopt(read.saved)?,
        by: read.by,
        stayed: read.stayed,
    };
    Ok(match crate::build::finds::is_out(jm, saved.stayed) {
        true => Saved {
            trace: Obj::boxed(0),
            by: By::Another,
            stayed: None,
        },
        false => saved,
    })
}

/// spec 031 FR66: the directories that module `m` is built into, made as its job comes to it, where stock Lake
/// makes them too, and not once it's the module's turn to run: another job may write into one (`meow`, a target
/// of Lean's tests/lake/tests/targets, found none in 24 of 100 builds, with stock Lake in 1). An error is the
/// build's own to say, which makes them again.
fn make_directories(m: &Obj) {
    for file in [
        crate::config::module::olean_file(m.clone()),
        crate::config::module::setup_file(m.clone()),
    ] {
        let _ = crate::util::io::create_parent_dirs(file);
    }
}

/// `recBuildElabArts.fetchCore presetup` — fast phase (trace replay, cache lookup, `ltar` unpack).
/// Returns [`ElabPlan::Compile`] whenever `build_lean_in` is required so the caller can hand off to
/// `lake_workers::enqueue_lean_job` and free its `TaskManager` worker immediately (spec 044 DEC-8).
fn elab_fetch_prepare(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
) -> Result<ElabPlan, crate::util::elog::Failed> {
    use crate::config::module as md;
    let dep_trace = jm.trace().clone();
    let pc = presetup.ctor().expect("a ModulePreSetup");
    let is_module = pc.u8(0) != 0;
    let postpone = presetup_postpone_compile_m(presetup.clone()) != 0;
    let (ce, gm) = module_instances(m, is_module, postpone);
    let old = lean_types::init::system::io::SystemTime::cast_ref(pc.field(2)).clone();
    let saved = module_trace(jm, m)?;
    let p = field(field(m, 0), 0).clone();
    let dep_hash = crate::build::trace::fields(&dep_trace).3;
    // (spec 043 FR34: what's in an archive couldn't say that the module had stayed as it was)
    let had_stayed = saved.stayed.is_some();
    let check_up_to_date = |jm: &mut crate::build::job_m::JobM<'_>,
                            status: u8|
     -> Result<bool, crate::util::elog::Failed> {
        if !crate::build::module_misc::check_artifacts_exist(m.clone(), is_module, postpone) {
            if status == 2 && !had_stayed {
                // v4.37: the stale hashes of the outputs the archive restores are cleared first
                // (the `.ltar`'s own stays: it is the archive unpacked).
                jm.log
                    .io(crate::build::module_misc::clear_output_hashes_core(
                        m.clone(),
                    ))?;
                unpack_ltar_in(jm, m, &md::module_ltar_file(m.clone()), dep_hash)?;
                // (an archive of another slean's: spec 017 FR73)
                return Ok(module_trace(jm, m)?.by != By::Another);
            }
            return Ok(false);
        }
        Ok(true)
    };
    // spec 017 FR73: what a slean with another number wrote is out of date, with `--old` too, which asks
    // for no trace.
    let replay = |jm: &mut crate::build::job_m::JobM<'_>, saved: &Saved| match saved.by {
        By::Another => 0,
        _ => crate::build::common::replay_if_in(jm, &ce, &gm, m, &dep_trace, &saved.trace, &old),
    };
    if crate::build::common::artifact_cache_writable(jm, &p) {
        let restore = crate::build::common::restore_all_artifacts(jm, &p);
        match fetch_from_cache(jm, m, presetup, saved, restore)? {
            FetchState::Complete(arts) => Ok(ElabPlan::Ready(arts)),
            FetchState::Incomplete(saved, ltar) => {
                let status = replay(jm, &saved);
                let ltar_s = ltar.as_ref().map(|o| lean_obj::Shared::new(o.clone()));
                if crate::build::common::is_up_to_date(status) && check_up_to_date(jm, status)? {
                    if crate::build::common::is_cacheable(status) {
                        let arts = cache_output_artifacts_in(jm, m, is_module, restore, postpone)?;
                        // spec 017 FR88: another build may have put its own module there since the trace was read, of other inputs
                        let is_it = outputs_of(&saved.trace)
                            .as_ref()
                            .and_then(ModuleHash::of_outputs)
                            == ModuleHash::of_outputs(&descrs_json(&arts));
                        let arts = with_ltar(arts, ltar.as_ref());
                        if is_it {
                            write_outputs(jm, m, dep_hash, &arts, saved.stayed)?;
                        }
                        Ok(ElabPlan::Ready(arts))
                    } else {
                        let arts = compute_artifacts_in(jm, m, is_module, postpone)?;
                        Ok(ElabPlan::Ready(with_ltar(arts, ltar.as_ref())))
                    }
                } else if crate::build::common::is_cacheable(status) {
                    Ok(ElabPlan::Compile(PostCompile::Cacheable {
                        restore,
                        dep_hash,
                        ltar: ltar_s,
                    }))
                } else {
                    Ok(ElabPlan::Compile(PostCompile::Uncacheable { ltar: ltar_s }))
                }
            }
        }
    } else {
        let status = replay(jm, &saved);
        if crate::build::common::is_up_to_date(status) {
            if check_up_to_date(jm, status)? {
                Ok(ElabPlan::Ready(compute_artifacts_in(
                    jm, m, is_module, postpone,
                )?))
            } else {
                Ok(ElabPlan::Compile(PostCompile::Plain))
            }
        } else if crate::build::common::artifact_cache_readable(jm, &p) {
            match fetch_from_cache(jm, m, presetup, saved, true)? {
                FetchState::Complete(arts) => Ok(ElabPlan::Ready(arts)),
                FetchState::Incomplete(saved, ltar) => {
                    if crate::build::common::is_up_to_date(replay(jm, &saved)) {
                        let arts = compute_artifacts_in(jm, m, is_module, postpone)?;
                        Ok(ElabPlan::Ready(with_ltar(arts, ltar.as_ref())))
                    } else {
                        Ok(ElabPlan::Compile(PostCompile::Plain))
                    }
                }
            }
        } else {
            Ok(ElabPlan::Compile(PostCompile::Plain))
        }
    }
}

/// [`elab_fetch_prepare`], but for a module that's what its run would make of it, though its trace names other imports (spec 043 FR34): Lake goes on with
/// it as behind that run. (Where the build writes Lake's artifact cache, that has the module's files by its inputs as they are now, too.) And one that is
/// compiled only to see if that's right.
fn elab_fetch(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
) -> Result<(ElabPlan, Option<crate::build::kept::Would>), crate::util::elog::Failed> {
    use crate::build::kept::{self, Stays};
    use crate::config::module as md;
    let dep_trace = jm.trace().clone();
    let post = match elab_fetch_prepare(jm, m, presetup)? {
        ElabPlan::Compile(post) if kept::is_on() => post,
        ElabPlan::Ready(arts) => {
            return match crate::build::beyond::is_found_there(jm, (m, presetup), &arts)? {
                true => Err(crate::build::beyond::ends(jm)),
                false => Ok((ElabPlan::Ready(arts), None)),
            };
        }
        plan => return Ok((plan, None)),
    };
    let own = path_s(&crate::build::native_slean::output_file(&md::olean_file(
        m.clone(),
    )));
    let trace = path_s(&md::trace_file(m.clone()));
    let at = (std::path::Path::new(&own), std::path::Path::new(&trace));
    let is_module = presetup.ctor().expect("a ModulePreSetup").u8(0) != 0;
    let postpone = presetup_postpone_compile_m(presetup.clone()) != 0;
    let arts =
        |jm: &mut crate::build::job_m::JobM<'_>| compute_artifacts_in(jm, m, is_module, postpone);
    let args = lean_args_of(m);
    match kept::stays(jm, (m, presetup), at, &dep_trace, &args, arts) {
        Some(Stays::With(arts)) => {
            // (by what a run asked that knew of the last find)
            let stayed = Some(crate::build::finds::last(jm));
            let arts = after_the_build(jm, m, presetup, post, (arts, true), stayed)?;
            Ok((ElabPlan::Ready(arts), None))
        }
        Some(Stays::ToSee(would)) => Ok((ElabPlan::Compile(post), Some(would))),
        None => Ok((ElabPlan::Compile(post), None)),
    }
}

/// What a module's turn to be built came to ([`its_turn`]).
enum Turn {
    /// Another build has made it since: these are its artifacts.
    Taken(Obj),
    /// It's built, and there's nothing of it any more.
    Builds(
        (PostCompile, Option<crate::build::kept::Would>),
        Option<crate::build::native_slean::Gone>,
    ),
}

/// spec 017 FR77: the module `m`, which is to be built by the plan `of`, gets its turn. That may be long after this build has asked for it, and another build may have made it since, of the
/// same inputs: then it's asked for again, as by a build that begins now, and is up to date. Whoever took that one away, to make it once more, took it from the modules above it, which the
/// other build is at. Any other version goes before this one is made.
fn its_turn(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    mut of: (PostCompile, Option<crate::build::kept::Would>),
) -> Result<Turn, crate::util::elog::Failed> {
    if !crate::build::native_slean::enabled() || jm.no_build() {
        return Ok(Turn::Builds(of, None));
    }
    let trace = path_s(&crate::config::module::trace_file(m.clone()));
    let trace = std::path::Path::new(&trace);
    let inputs = crate::build::trace::fields(jm.trace()).3;
    let mut asked = None;
    loop {
        // (one that was asked for already, and is out of date though it's of these inputs, a damaged one say, goes)
        let is_new = |says: &str, place| {
            asked != Some(place) && crate::build::common::inputs_of(says) == Some(inputs)
        };
        let went = crate::build::module_misc::clear_old_artifacts(m, trace, is_new);
        asked = match jm.log.io(went)? {
            Went::Gone(gone) => return Ok(Turn::Builds(of, Some(gone))),
            Went::Stays(place) => Some(place),
        };
        let log = jm.log.snapshot();
        of = match elab_fetch(jm, m, presetup)? {
            (ElabPlan::Ready(arts), _) => return Ok(Turn::Taken(arts)),
            (ElabPlan::Compile(post), would) => (post, would),
        };
        jm.log = crate::util::elog::Log::of(log);
    }
}

/// Slow phase of `recBuildElabArts.fetchCore`: runs [`build_lean_in`] and its post-compile
/// cache actions as a piece of work of slean's threads ([`crate::build::lake_workers::enqueue_lean_job`]).
fn elab_run_compile(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    of: (PostCompile, Option<crate::build::kept::Would>),
) -> Result<Obj, crate::util::elog::Failed> {
    let ((post, would), gone) = match its_turn(jm, m, presetup, of)? {
        Turn::Taken(arts) => return Ok(arts),
        Turn::Builds(of, gone) => (of, gone),
    };
    let built = build_lean_in(jm, m, presetup, would, gone)?;
    after_the_build(jm, m, presetup, post, built, None)
}

/// The artifacts `arts` of a module that was built, or that stays as it is, once its trace says so: with all that Lake does behind a build (`post`).
/// `is_kept`: whether the module is made of what the trace says. `stayed`: [`Saved::stayed`] of it.
fn after_the_build(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    post: PostCompile,
    (arts, is_kept): (Obj, bool),
    stayed: Option<u64>,
) -> Result<Obj, crate::util::elog::Failed> {
    let is_module = presetup.ctor().expect("a ModulePreSetup").u8(0) != 0;
    let postpone = presetup_postpone_compile_m(presetup.clone()) != 0;
    match post {
        PostCompile::Plain => Ok(arts),
        PostCompile::Cacheable {
            restore,
            dep_hash,
            ltar,
        } => {
            let ltar = ltar.as_ref().map(|s| s.get());
            // spec 017 FR88: what isn't made of what its trace says is no entry of the cache.
            let kept = match crate::build::native_slean::enabled() {
                _ if !is_kept => Err(arts),
                true => cache_native_artifacts_in(jm, m, arts, (is_module, postpone), restore)?,
                false => Ok(cache_output_artifacts_in(
                    jm, m, is_module, restore, postpone,
                )?),
            };
            match kept {
                Ok(arts) => {
                    let arts = with_ltar(arts, ltar);
                    write_outputs(jm, m, dep_hash, &arts, stayed)?;
                    Ok(arts)
                }
                Err(arts) => Ok(with_ltar(arts, ltar)),
            }
        }
        PostCompile::Uncacheable { ltar } => Ok(with_ltar(arts, ltar.as_ref().map(|s| s.get()))),
    }
}

/// `Module.recBuildElabArts mod`: registered under the module's name, once its pre-setup is
/// ready, the job trace set to the pre-setup's and the artifacts fetched from the cache, replayed
/// or built (`fetchCore`), their modification times adjusted to the trace file's.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.recBuildElabArts",
    world,
    boxed
)]
pub fn module_rec_build_elab_arts(
    m: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let mod_name = mod_name_str(&m);
    let caption = LString::new(&mod_name);
    crate::build::register::with_register_job_rs(Obj::boxed(0), caption, false, ctx, log, |log| {
        let (job, log) = match parts(build_info_fetch(
            infos::presetup(m.clone()),
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        )) {
            Ok(p) => p,
            Err(r) => return r,
        };
        let ms = lean_obj::Shared::new(m.clone());
        let is_here = ahead::goes_on_here(&job);
        let trace = crate::build::trace::build_trace_nil(LString::new("<nil>"));
        // spec 044 DEC-8: trace replay / cache lookup runs inline on the task-manager worker;
        // modules that need `lean` are pieces of work of slean's threads (`lake_workers::enqueue_lean_job`), whose
        // results come by an `IO.Promise`, so no `TaskManager` worker is ever blocked waiting for a slot or running
        // an in-process `lean` session.
        let j = crate::build::job_monad::bind_job_task(
            Obj::boxed(0),
            job,
            move |c, presetup, state| {
                let m = ms.get().clone();
                let mut ready: Result<ElabPlan, crate::util::elog::Failed> =
                    Ok(ElabPlan::Ready(Obj::boxed(0)));
                let mut would = None;
                let next_state = c.with_job_m(state, |jm| {
                    jm.set_trace(field(&presetup, 0).clone());
                    let plan = elab_fetch(jm, &m, &presetup);
                    ready = plan.map(|(plan, its)| {
                        would = its;
                        plan
                    });
                    if matches!(ready, Ok(ElabPlan::Compile(_))) && !jm.no_build() {
                        make_directories(&m);
                    }
                    jm.take_state()
                });
                match ready {
                    Err(e) => {
                        let out = c.with_job_m(next_state, |jm| {
                            let s = jm.take_state();
                            Obj::new_ctor(1, [Nat::from_u64(e.0 as u64).into_obj(), s], 0).finish()
                        });
                        crate::build::job_monad::JobStep::Done(out)
                    }
                    Ok(ElabPlan::Ready(arts)) => {
                        let out = c.with_job_m(next_state, |jm| {
                            let r = adjust_m_time_in(
                                jm,
                                arts,
                                &crate::config::module::trace_file(m.clone()),
                            );
                            let s = jm.take_state();
                            match r {
                                Ok(a) => Obj::new_ctor(0, [a, s], 0).finish(),
                                Err(crate::util::elog::Failed(pos)) => {
                                    Obj::new_ctor(1, [Nat::from_u64(pos as u64).into_obj(), s], 0)
                                        .finish()
                                }
                            }
                        });
                        crate::build::job_monad::JobStep::Done(out)
                    }
                    Ok(ElabPlan::Compile(post)) => {
                        let (promise, task) = crate::build::job_monad::promise_task();
                        let module = lean_types::names::kept(Name::cast_ref(field(&m, 1)));
                        let prio = crate::build::lake_workers::schedule::priority(&module);
                        let lake_session = slean_rt::session::current();
                        let m_s = lean_obj::Shared::new(m);
                        let pre_s = lean_obj::Shared::new(presetup);
                        let st_s = lean_obj::Shared::new(next_state);
                        crate::build::lake_workers::enqueue_lean_job(prio, move || {
                            let _bind = lake_session.map(slean_rt::session::bind);
                            let out = c.with_job_m(st_s.get().clone(), |jm| {
                                let m = m_s.get();
                                let r = elab_run_compile(jm, m, pre_s.get(), (post, would))
                                    .and_then(|arts| {
                                        adjust_m_time_in(
                                            jm,
                                            arts,
                                            &crate::config::module::trace_file(m.clone()),
                                        )
                                    });
                                let s = jm.take_state();
                                match r {
                                    Ok(a) => Obj::new_ctor(0, [a, s], 0).finish(),
                                    Err(crate::util::elog::Failed(pos)) => Obj::new_ctor(
                                        1,
                                        [Nat::from_u64(pos as u64).into_obj(), s],
                                        0,
                                    )
                                    .finish(),
                                }
                            });
                            crate::build::job_monad::resolve_promise(&promise, out);
                        });
                        crate::build::job_monad::JobStep::Async(task)
                    }
                }
            },
            is_here,
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            &trace,
        );
        eresult(0, j, log)
    })
}

// ----- Packing archives (`packLtar`, `recBuildLtar`) and the IR build (`recBuildIRArts`).

/// spec 031 FR132: the files that stock Lean keeps a module in, made of the pack that holds it, for `leantar` to
/// read. They lie in a directory of their own, which goes when this does: beside the pack, an importer would take
/// them for the module.
struct Lent(std::path::PathBuf);

impl Lent {
    /// The parts, the `.ilean` and the trace of the module that is in `held`, whose record of a build is at
    /// `trace`, beside the code generated after it, and whose C is the artifact `c`, in a directory beside its archive
    /// `ltar`; `file` gives a file's name for its extension.
    fn new(
        held: &crate::slean_files::Held,
        trace: &std::path::Path,
        c: &str,
        ltar: &std::path::Path,
        file: impl Fn(&str) -> String,
    ) -> Result<Lent, String> {
        let lent = Lent(slean_base::replace::beside(ltar));
        let write = |part: Part, bytes: &[u8]| {
            let f = lent.0.join(file(part.ext()));
            std::fs::write(&f, bytes).map_err(|e| format!("{}: {e}", f.display()))
        };
        crate::plan::obs::mutate("write", &lent.0);
        std::fs::create_dir_all(&lent.0).map_err(|e| format!("{}: {e}", lent.0.display()))?;
        let parts = slean_pack::held::module_files(held)?;
        for (part, bytes) in &parts {
            write(*part, bytes)?;
        }
        // (code that `leanir` generated after the module lies beside its pack, in Lean's files or in packs that stand
        // for them: spec 017 FR46)
        for of_code in Part::CODE {
            let f = of_code.beside(trace);
            if parts.iter().any(|(part, _)| *part == of_code) || !f.is_file() {
                continue;
            }
            let of_pack = slean_pack::adapter::holds_code(&f)
                .then(|| slean_pack::adapter::held_part_file(&f))
                .flatten();
            let bytes = of_pack.map_or_else(|| std::fs::read(&f), Ok);
            let bytes = bytes.map_err(|e| format!("{}: {e}", f.display()))?;
            write(of_code, &bytes)?;
        }
        let ilean = Part::Ilean.beside(trace);
        let bytes = slean_pack::ilean::get(&ilean).map_or_else(|| std::fs::read(&ilean), Ok);
        write(
            Part::Ilean,
            &bytes.map_err(|e| format!("{}: {e}", ilean.display()))?,
        )?;
        let text = crate::build::common::record_text(trace)
            .map_err(|e| format!("{}: {e}", trace.display()))?;
        // (what a pack holds has its number in the pack: spec 017 FR73)
        let text = slean_base::made::signed(&with_c(&text, c));
        write(Part::Trace, text.as_bytes())?;
        Ok(lent)
    }
}

/// The trace `text` of a module with its C, the artifact `c`, among the outputs, as stock Lake's `lean` writes it
/// with the others; not where it lists no IR either, which `leanir` made after (`compiler.postponeCompile`).
fn with_c(text: &str, c: &str) -> String {
    use crate::build::common::with_outputs;
    use lean_types::lean::data::json::basic::{Json, JsonApi as _, JsonView};
    use slean_lean::data::data::json::{field, set_obj_val_bang};
    with_outputs(text, |o| {
        let m = field(&o, "m");
        let is_module = m.is_some_and(|m| matches!(m.view(), JsonView::Bool { b: true }));
        if field(&o, "c").is_some() || (is_module && field(&o, "r").is_none()) {
            return o;
        }
        let c = Json::str(LString::new(c));
        set_obj_val_bang(o, LString::new("c"), c)
    })
}

impl Drop for Lent {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `Module.packLtar self arts` within a job: the artifacts (restored first when missing)
/// archived by `leantar -s -C <lib> -C <ir> <ltar> <name>.trace -i <idx> <file>...` (index 0 for
/// the oleans, ilean and IR, 1 for the C and bitcode); the archive saved to the cache when it is
/// writable, else hashed. Of a module that a pack holds, `<lib>` is a directory with the files stock Lean keeps it
/// in ([`Lent`]).
fn pack_ltar_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    arts: Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    use crate::config::module as md;
    // (`leantar` puts the archive in place once all of it is written)
    let _again = slean_rt::runs::repeatable();
    let ac = arts.ctor().expect("a ModuleOutputArtifacts");
    let skip_ir = some_art(ac.field(6)).is_none();
    let arts =
        if crate::build::module_misc::check_artifacts_exist(m.clone(), ac.u8(0) != 0, skip_ir) {
            arts.clone()
        } else {
            restore_all_in(jm, m, arts.clone())?
        };
    // Natively a module's C is a file only where a target asks for it (spec 017 FR63), as its archive does.
    let held = crate::build::native_slean::held(m);
    let arts = match &held {
        Some(_) if some_art(field(&arts, 6)).is_none() => {
            let c = compile_c(jm, m, arts.clone())?;
            let mut arts = arts;
            let mut its = arts.make_mut().expect("a ModuleOutputArtifacts");
            its.set(6, LOption::some(c).into_obj());
            arts
        }
        _ => arts,
    };
    let ac = arts.ctor().expect("a ModuleOutputArtifacts");
    let fname = |ext: &str| {
        md::module_file_name(&LString::new(ext), m)
            .as_str()
            .to_string()
    };
    let std_path = |f| std::path::PathBuf::from(path_s(&f));
    let lent = match held {
        Some((held, _)) => {
            let trace = std_path(md::trace_file(m.clone()));
            let c = some_art(ac.field(6)).expect("its C");
            let c = crate::config::artifact::rel_path(field(&c, 0));
            let ltar = std_path(md::module_ltar_file(m.clone()));
            let lent = Lent::new(&held, &trace, &path_s(&c), &ltar, fname);
            Some(lent.map_err(|e| jm.log.error(&e))?)
        }
        None => None,
    };
    let lib = match &lent {
        Some(Lent(dir)) => dir.to_string_lossy().into_owned(),
        None => path_s(&md::module_lean_lib_dir(m.clone())),
    };
    let mut args = vec![
        "-s".to_string(),
        "-C".into(),
        lib,
        "-C".into(),
        path_s(&md::module_ir_dir(m.clone())),
        path_s(&md::module_ltar_file(m.clone())),
        fname("trace"),
    ];
    let mut add = |idx: &str, art: &Obj| {
        let (_, ext) = crate::config::artifact::descr_fields_pub(field(art, 0));
        args.push("-i".into());
        args.push(idx.into());
        args.push(fname(ext.as_str()));
    };
    add("0", ac.field(0));
    for i in [1, 2] {
        if let Some(a) = some_art(ac.field(i)) {
            add("0", &a);
        }
    }
    add("0", ac.field(3));
    for i in [4, 5] {
        if let Some(a) = some_art(ac.field(i)) {
            add("0", &a);
        }
    }
    if let Some(a) = some_art(ac.field(6)) {
        add("1", &a);
    }
    if has_llvm() {
        match some_art(ac.field(7)) {
            Some(a) => add("1", &a),
            None => {
                return Err(jm
                    .log
                    .error("LLVM backend enabled but module outputs lack bitcode"));
            }
        }
    }
    // v4.37: any existing `ltar` is removed first: restored from the cache, it may be read-only,
    // which `leantar` cannot overwrite on Windows.
    jm.log.io(crate::util::io::remove_file_if_exists(
        &md::module_ltar_file(m.clone()),
    ))?;
    let cmd = leantar(jm);
    run_proc(jm, cmd, args, None)?;
    drop(lent);
    let p = field(field(m, 0), 0).clone();
    let ltar_file = md::module_ltar_file(m.clone());
    if crate::build::common::artifact_cache_writable(jm, &p) {
        let use_local = crate::build::common::restore_all_artifacts(jm, &p);
        let cache = jm.lake_cache();
        jm.log.io(crate::build::common::save_artifact_in(
            cache,
            &ltar_file,
            LString::new("ltar"),
            false,
            false,
            use_local,
        ))
    } else {
        crate::build::common::compute_artifact_in(jm, &ltar_file, &LString::new("ltar"), false)
    }
}

/// `Module.packLtar self arts`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.Module.packLtar", world, boxed)]
pub fn module_pack_ltar(
    m: Obj,
    arts: Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = pack_ltar_in(&mut jm, &m, arts);
    jm.finish(r)
}

/// `Module.recBuildLtar self`: in the module's package, once its IR artifacts are built, their
/// archive (packed when missing, unless `--no-build`, which wants a rebuild); the job's trace is
/// `<mod>:ltar` with the archive's; registered as `<mod>:ltar`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.Module.recBuildLtar", world, boxed)]
pub fn module_rec_build_ltar(
    m: Obj,
    fetch: Obj,
    _pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let name = mod_name_str(&m);
    let caption = LString::new(&format!("{name}:ltar"));
    let cur = LOption::some(field(field(&m, 0), 0).clone());
    crate::build::register::with_register_job_rs(
        DATA_KIND_FILE_PATH_MI.get().clone(),
        caption,
        false,
        ctx,
        log,
        |log| {
            let (job, log) = match parts(build_info_fetch(
                infos::module_ir_arts(m.clone()),
                fetch.clone(),
                &cur,
                stack,
                store,
                ctx,
                log,
            )) {
                Ok(p) => p,
                Err(r) => return r,
            };
            let ms = lean_obj::Shared::new(m.clone());
            let body =
                move |jm: &mut crate::build::job_m::JobM<'_>, arts: Obj, _: &LOption<Obj>| {
                    let m = ms.get();
                    let art = match some_art(field(&arts, 8)) {
                        Some(a) => a,
                        None => {
                            if jm.no_build() {
                                jm.set_wants_rebuild();
                                return Err(jm
                                    .log
                                    .error("archive does not exist and needs to be built"));
                            }
                            jm.update_action(crate::build::job_m::BUILD);
                            pack_ltar_in(jm, m, arts)?
                        }
                    };
                    jm.set_trace(nil_t(&format!("{}:ltar", mod_name_str(m))));
                    jm.add_trace(art_trace(&art));
                    Ok(art_path(&art))
                };
            let trace = nil_t("<nil>");
            let j = crate::build::common::map_job_kind_sync(
                DATA_KIND_FILE_PATH_MI.get().clone(),
                job,
                body,
                false,
                fetch.clone(),
                &cur,
                stack,
                store,
                ctx,
                &trace,
            );
            eresult(0, j, log)
        },
    )
}

lean_obj::global! {
    pub static DATA_KIND_FILE_PATH_MI: Obj = "l_Lake_instDataKindFilePath";
}

/// `recBuildIRArts.importAllTrace arts`: `<mod>:importAllArts` mixed with the olean's trace (and
/// the server and private oleans' for modules).
fn import_all_trace(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    arts: &Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    let ac = arts.ctor().expect("a ModuleOutputArtifacts");
    let t = nil_t(&format!("{}:importAllArts", mod_name_str(m)));
    if ac.u8(0) != 0 {
        let server = some_art(ac.field(1)).ok_or_else(|| {
            jm.log
                .error("No server olean generated. Ensure the module system is enabled.")
        })?;
        let private = some_art(ac.field(2)).ok_or_else(|| {
            jm.log
                .error("No private olean generated. Ensure the module system is enabled.")
        })?;
        Ok(tmix(
            tmix(tmix(t, art_trace(ac.field(0))), art_trace(&server)),
            art_trace(&private),
        ))
    } else {
        Ok(tmix(t, art_trace(ac.field(0))))
    }
}

/// `recBuildIRArts.trackOutputsIfEnabled arts`: when the package's outputs are tracked, its
/// archive (packed when missing) recorded under the job's input hash.
fn track_outputs(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    arts: Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    let p = field(field(m, 0), 0).clone();
    let ctx = jm.ctx.ctor().expect("a BuildContext");
    let outputs_idx = Nat::cast_ref(field(ctx.field(0), 2)).clone();
    if Nat::cast_ref(field(&p, 0)).clone() != outputs_idx {
        return Ok(arts);
    }
    let Some(r) = LOption::<Obj>::cast_ref(ctx.field(5)).get().cloned() else {
        return Ok(arts);
    };
    let input_hash = crate::build::trace::fields(jm.trace()).3;
    use lean_types::containers::BoxedApi;
    let pi = crate::config::module::module_platform_independent(m)
        .get()
        .is_some_and(|b| b.get());
    let (ltar, arts) = match some_art(field(&arts, 8)) {
        Some(l) => (l, arts),
        None => {
            let l = pack_ltar_in(jm, m, arts.clone())?;
            let mut a = arts;
            a.make_mut()
                .expect("a ModuleOutputArtifacts")
                .set(8, LOption::some(l.clone()).into_obj());
            (l, a)
        }
    };
    let descr = crate::config::artifact::artifact_descr_to_json(field(&ltar, 0).clone());
    let map = crate::build::common::st_ref_take_pub(&r);
    let map = crate::config::cache::cache_map_insert_core(
        input_hash,
        descr,
        lean_types::lean_std::data::hash_map::basic::HashMap::from_obj(map),
        pi,
    );
    let _ = crate::build::common::st_ref_put_pub(&r, map.into_obj());
    Ok(arts)
}

/// `Module.recBuildIRArts mod`: once the elaboration artifacts are built, with the pre-setup's
/// trace, the IR compiled (`leanir` over the module's IR setup) unless the elaboration produced
/// C or the IR is up to date with `<mod> (leanir)`, the importAll trace and the IR signature
/// trace; the IR artifacts computed and their times adjusted; outputs tracked when enabled.
/// Registered as `<mod>:irArts`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.recBuildIRArts",
    world,
    boxed
)]
pub fn module_rec_build_ir_arts(
    m: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let caption = LString::new(&format!("{}:irArts", mod_name_str(&m)));
    crate::build::register::with_register_job_rs(Obj::boxed(0), caption, false, ctx, log, |log| {
        let (job, log) = match parts(build_info_fetch(
            infos::module_elab_arts(m.clone()),
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        )) {
            Ok(p) => p,
            Err(r) => return r,
        };
        let ms = lean_obj::Shared::new(m.clone());
        let is_here = ahead::goes_on_here(&job);
        let body = move |jm: &mut crate::build::job_m::JobM<'_>, elab: Obj, _: &LOption<Obj>| {
            use crate::config::module as md;
            let m = ms.get();
            let pj = jm.fetch_info(infos::presetup(m.clone()))?;
            let presetup = jm.await_job(pj)?;
            jm.set_trace(field(&presetup, 0).clone());
            // The module's elaboration compiled its code (spec 017 FR63: in native mode its C is
            // compiled only by its `:c`): no `leanir`.
            let is_module = presetup.ctor().expect("a ModulePreSetup").u8(0) != 0;
            let postpones = presetup_postpone_compile_m(presetup.clone()) != 0;
            if some_art(field(&elab, 6)).is_some()
                || (crate::build::native_slean::enabled() && !(is_module && postpones))
            {
                return track_outputs(jm, m, elab);
            }
            let iat = import_all_trace(jm, m, &elab)?;
            let ir_trace = md::ir_trace_file(m.clone());
            let ws = field(jm.ctx, 1).clone();
            let code = crate::build::inputs::ModuleCode {
                of: module_of(m, &presetup, iat),
                leanir: lean_obj::Shared::new(lean_program(&ws, 8)),
                lean_path: lean_obj::Shared::new(
                    crate::config::workspace::lean_path(&ws).into_obj(),
                ),
            };
            let up_to_date = crate::build::inputs::own_file(
                jm,
                &md::ir_file(m.clone()),
                (Some(&format!("{} (leanir)", mod_name_str(m))), &ir_trace),
                code,
                crate::build::job_m::BUILD,
                field(&presetup, 2),
            )?;
            let (f, st, sto) = jm.fetch_ctx();
            let pkg_q = jm.pkg_q();
            let r = module_compute_ir_artifacts(
                m.clone(),
                elab,
                up_to_date,
                &f,
                &pkg_q,
                &st,
                Store::cast_ref(&sto),
                jm.ctx,
                jm.log.take(),
            );
            let arts = jm.log.adopt(r)?;
            let arts = adjust_m_time_in(jm, arts, &ir_trace)?;
            track_outputs(jm, m, arts)
        };
        let trace = nil_t("<nil>");
        let j = crate::build::common::map_job_kind_sync(
            Obj::boxed(0),
            job,
            body,
            is_here,
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            &trace,
        );
        eresult(0, j, log)
    })
}

/// spec 017 FR69: a module's C, `text`, which its pack holds, at `c_file`: the file written unless
/// it is there already, and its hash beside it, whoever wrote the ones that were there. The C's
/// artifact.
fn write_held_c(
    jm: &mut crate::build::job_m::JobM<'_>,
    c_file: &lean_types::init::system::file_path::FilePath,
    text: &[u8],
) -> Result<Obj, crate::util::elog::Failed> {
    use crate::build::{common, trace};
    let at = std::path::PathBuf::from(c_file.to_string().as_str());
    if crate::plan::obs::read(c_file.to_string().as_str()).map_or(true, |b| *b != *text) {
        crate::plan::obs::mutate("write", &at);
        // (the module's two objects may each write it at once)
        slean_base::replace::replace_file(&at, text).map_err(|e| {
            jm.log
                .error(&format!("failed to write {}: {e}", at.display()))
        })?;
    }
    let hash = jm.log.io(trace::compute_file_hash(c_file, false))?;
    if common::load_hash_file(&format!("{}.hash", at.display())) != Some(hash) {
        jm.log.io(common::write_file_hash(c_file.clone(), hash))?;
    }
    common::compute_artifact_in(jm, c_file, &LString::new("c"), false)
}

/// spec 017 FR63 (DEC-10 slice 3), FR69: a module's C in native mode, whose build wrote no file of
/// it, for its `:c` (what a target that compiles C fetches: a `:c.o` of an executable or a library).
/// It is the C the module's one run emitted, which its pack holds ([`write_held_c`]). Only for a
/// pack without it (a CDN install's, or one written before packs held C) the module is compiled by
/// a `lean -c` with the C its only output, unless the C is up to date with its trace (`<mod> (c)`:
/// [`crate::build::inputs::ModuleC`]), kept with its records as `<mod>.c.trace`. `arts` are the
/// module's IR artifacts; the C's artifact.
pub(crate) fn compile_c(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    arts: Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    use crate::config::module as md;
    let c_file = md::c_file(m.clone());
    // spec 031 FR18: a downloaded archive's C is nobody's here, and it would become machine code: it's made of the module's
    // source
    let archived = crate::build::package::from_archive(&md::module_pkg(m));
    match HeldC::of(&arts) {
        _ if archived => {}
        HeldC::File(c) => return Ok(c.into_inner()),
        HeldC::Pack(pack, _) => {
            if let Some(text) = slean_pack::c_text::of(&pack) {
                return write_held_c(jm, &c_file, &text);
            }
        }
        HeldC::Elsewhere => {}
    }
    // (stock Lake's `:c` doesn't ask for it)
    let pj = jm.fetch_info(infos::presetup(m.clone()))?;
    let presetup = jm.known(pj)?;
    let iat = import_all_trace(jm, m, &arts)?;
    let c_trace = slean_init::system::init::system::file_path::add_extension(
        c_file.clone(),
        &LString::new("trace"),
    );
    let ws = field(jm.ctx, 1).clone();
    let c = crate::build::inputs::ModuleC {
        of: module_of(m, &presetup, iat),
        lean: lean_obj::Shared::new(lean_program(&ws, 7)),
        lean_path: lean_obj::Shared::new(crate::config::workspace::lean_path(&ws).into_obj()),
    };
    let caption = format!("{} (c)", mod_name_str(m));
    let old = field(&presetup, 2);
    crate::build::inputs::own_artifact(jm, (&c_file, "c"), (&caption, &c_trace), c, old)
}

/// Where a module's C is, so that no `lean` has to run for it.
pub(crate) enum HeldC {
    /// An artifact: `leanir` wrote the C of a module whose code generation is postponed, with its IR (spec 017 FR46).
    File(lean_obj::Shared<Obj>),
    /// The module's own pack, into which its one run emitted it (spec 017 FR69), and its section's id there.
    Pack(std::path::PathBuf, [u8; 16]),
    /// Neither. Where stock Lean's Lake built the module, its trace recorded a file ([`steps_c_file`]), which is
    /// looked for once the C is wanted: that means reading it.
    Elsewhere,
}

impl HeldC {
    /// That of a module whose artifacts are `arts`: where a pack holds the module, each of its parts is that file
    /// ([`native_artifacts_in`]).
    pub(crate) fn of(arts: &Obj) -> HeldC {
        type FilePath = lean_types::init::system::file_path::FilePath;
        if let Some(c) = some_art(field(arts, 6)) {
            return HeldC::File(lean_obj::Shared::new(c));
        }
        let olean = path_s(FilePath::cast_ref(field(field(arts, 0), 1)));
        let olean = std::path::PathBuf::from(olean);
        let id = Part::Slean
            .is(&olean)
            .then(|| slean_pack::c_text::id(&olean));
        id.flatten()
            .map_or(HeldC::Elsewhere, |id| HeldC::Pack(olean, id))
    }

    /// What stands for it, the C of `m`, for a job that takes something of it. None where the module's trace does.
    pub(crate) fn trace(&self, m: &Obj) -> Option<Obj> {
        match self {
            HeldC::File(c) => Some(art_trace(c.get())),
            HeldC::Pack(_, id) => {
                let hash = u64::from_le_bytes(*id.first_chunk()?);
                let caption = LString::new(&format!("{}:c", mod_name_str(m)));
                Some(crate::build::trace::of_hash(hash, caption))
            }
            HeldC::Elsewhere => None,
        }
    }

    fn text(&self, m: &Obj) -> Option<String> {
        let bytes = match self {
            HeldC::File(c) => {
                type FilePath = lean_types::init::system::file_path::FilePath;
                std::fs::read(path_s(FilePath::cast_ref(field(c.get(), 1)))).ok()
            }
            HeldC::Pack(pack, _) => slean_pack::c_text::of(pack),
            HeldC::Elsewhere => std::fs::read(steps_c_file(m)?).ok(),
        };
        String::from_utf8(bytes?).ok()
    }
}

/// What the jobs of [`crate::build::inputs`] take of the module `m`, `own` its [`import_all_trace`].
fn module_of(m: &Obj, presetup: &Obj, own: Obj) -> crate::build::inputs::Module {
    crate::build::inputs::Module {
        module: lean_obj::Shared::new(m.clone()),
        presetup: lean_obj::Shared::new(presetup.clone()),
        own: lean_obj::Shared::new(own),
    }
}

/// The program that is the field `i` of the workspace `ws`'s Lean (`LeanInstall`: 7 `lean`, 8 `leanir`).
fn lean_program(ws: &Obj, i: usize) -> lean_types::init::system::file_path::FilePath {
    let lean = field(field(field(ws, 0), 1), i);
    lean_types::init::system::file_path::FilePath::cast_ref(lean).clone()
}

lean_obj::import! {
    /// `ToJson ModuleSetup`.
    fn module_setup_to_json_m(s: Obj) -> lean_types::lean::data::json::basic::Json = "l_Lean_instToJsonModuleSetup_toJson";
}

// ----- Object files of a module (`c.o`, `bc.o`).

/// `pkg.getLeanIncludeDir?` within `FetchM`: for a bootstrap package, the build's include
/// directory of the package (`BuildContext.leanIncludeDirs`, field 3), else nothing.
fn lean_include_dir(ctx: &Obj, p: &Obj, log: Obj) -> Result<(Obj, Obj), Obj> {
    if !crate::config::package::bootstrap(p) {
        return Ok((Obj::boxed(0), log));
    }
    let dirs = LArray::<Obj>::cast_ref(field(ctx, 3));
    let idx = Nat::cast_ref(field(p, 0)).to_u64().unwrap_or(u64::MAX) as usize;
    match dirs
        .get(idx)
        .and_then(|o| LOption::<Obj>::cast_ref(o).get().cloned())
    {
        Some(d) => Ok((LOption::some(d).into_obj(), log)),
        None => {
            let mut l = crate::util::elog::Log::of(log);
            let f = l.error("failed to fetch trace of the Lean include directory");
            Err(l.finish(Err(f)))
        }
    }
}

fn is_verbose_ctx(ctx: &Obj) -> bool {
    field(ctx, 0).ctor().expect("a BuildConfig").u8(4) == 2
}

/// The module name `n` as slean-ir names it.
pub(crate) fn ir_name(n: &Name) -> slean_ir::name::Name {
    lean_types::names::kept(n).into()
}

/// spec 017 FR64: the library directory of each module an object is compiled from, the module's and its
/// imports': their own packages', as Lake resolved them. A name does not say which module it is: every
/// package's executable may have the root `Main`. A module that is none of the workspace's (Lean's own)
/// is looked for by its name, as `lean` does: in the workspace's directories, then in Lean's.
pub(crate) struct LibDirs {
    own: std::collections::HashMap<slean_ir::name::Name, std::path::PathBuf>,
    others: Vec<std::path::PathBuf>,
}

impl LibDirs {
    /// Those of the module `m` and of `imports`, its transitive ones. The rest are in the directories of `packages`, all
    /// of the workspace's, or in `lean_lib`, Lean's own.
    pub(crate) fn of(
        m: &Obj,
        imports: &Obj,
        packages: &LArray<Obj>,
        lean_lib: &lean_types::init::system::file_path::FilePath,
    ) -> LibDirs {
        use lean_types::containers::ListApi;
        type FilePath = lean_types::init::system::file_path::FilePath;
        let path = |p: &FilePath| std::path::PathBuf::from(path_s(p));
        let own = LArray::<Obj>::cast_ref(imports)
            .iter()
            .chain([m])
            .map(|m| {
                let pkg = crate::config::module::m_pkg(m).clone();
                let dir = crate::config::package::lean_lib_dir(pkg);
                (ir_name(Name::cast_ref(field(m, 1))), path(&dir))
            })
            .collect();
        let of_packages = crate::config::workspace::lean_path_of(packages);
        let mut others: Vec<_> = of_packages.iter().map(path).collect();
        others.push(path(lean_lib));
        LibDirs { own, others }
    }
}

/// The module `m`'s object at `out`, compiled from its IR and its imports' in `dirs`; why slean's compiler
/// refuses it. `c` says the order of its initializers (spec 015 FR82), and `modules` has those that other objects were made of; `asks`
/// says whether the names of the packages' C functions that it calls are free (spec 003 FR26).
pub(crate) fn object_from_ir(
    m: &Obj,
    c: &HeldC,
    dirs: &LibDirs,
    modules: &std::sync::Arc<slean_ir::fileenv::Modules>,
    out: &std::path::Path,
    asks: &slean_ir::exe_object::Asks<'_>,
) -> Result<(), String> {
    let c = c.text(m);
    let name = ir_name(Name::cast_ref(field(m, 1)));
    slean_ir::exe_object::module_object_among(modules, &name, dirs, out, c.as_deref(), asks)
        .map(drop)
}

/// spec 015 FR107: the modules that the objects are made of whose jobs aren't done yet, whichever build's they are: with the last of
/// these jobs it goes.
fn modules_of_objects() -> std::sync::Arc<slean_ir::fileenv::Modules> {
    static MODULES: slean_base::sync::Mutex<std::sync::Weak<slean_ir::fileenv::Modules>> =
        slean_base::sync::Mutex::new(std::sync::Weak::new());
    let mut modules = MODULES.lock().unwrap();
    modules.upgrade().unwrap_or_else(|| {
        let new = std::sync::Arc::new(slean_ir::fileenv::Modules::shared());
        *modules = std::sync::Arc::downgrade(&new);
        new
    })
}

impl slean_ir::fileenv::ModuleDirs for LibDirs {
    fn of(&self, m: &slean_ir::name::Name) -> &[std::path::PathBuf] {
        match self.own.get(m) {
            Some(d) => std::slice::from_ref(d),
            None => &self.others,
        }
    }
}

/// spec 017 DEC-10 (item 3 step B): in native mode, a module's `c.o` (what an executable links)
/// compiled from its IR by slean-ir's AOT compiler (`slean_ir::exe_object`), no C file and no C
/// compiler: its symbols are visible as `-DLEAN_EXPORTING` makes C's on ELF and Mach-O, so the
/// object stands for both variants (`export`). Built once its IR artifacts are (`<mod>:irArts`,
/// whose job completes with the module's build), unless the object is up to date with its trace
/// (`<mod> (o)`: [`crate::build::inputs::ModuleObject`]), kept beside it (`<mod>.c.o.export.trace`,
/// `<mod>.c.o.noexport.trace`). A module the AOT compiler refuses (a declaration with no code it
/// emits, such as an `@[extern]` it has no C implementation for) compiles its C (`compile_c`) with
/// the toolchain's cc instead, as without it. The job's trace is the object's, as `buildO`'s.
#[allow(clippy::too_many_arguments)]
fn rec_build_ir_to_o(
    m: Obj,
    export: bool,
    fetch: Obj,
    cur: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let (job, log) = match parts(build_info_fetch(
        infos::module_ir_arts(m.clone()),
        fetch.clone(),
        cur,
        stack,
        store,
        ctx,
        log,
    )) {
        Ok(p) => p,
        Err(r) => return r,
    };
    let ms = lean_obj::Shared::new(m);
    let modules = modules_of_objects();
    let body = move |jm: &mut crate::build::job_m::JobM<'_>, arts: Obj, _: &LOption<Obj>| {
        use crate::build::common::strings;
        use crate::build::inputs::{Args, Lean, ModuleObject, own_artifact};
        use crate::config::module as md;
        use lean_obj::Shared;
        let m = ms.get();
        let o_file = object_file(m, export);
        if let Some(o) = object_of_stock(jm, m, &arts, &o_file, export)? {
            return Ok(o);
        }
        // (stock Lake's `:c.o` asks for none of these)
        let pj = jm.fetch_info(infos::presetup(m.clone()))?;
        let presetup = jm.known(pj)?;
        let ij = jm.fetch_info(infos::module_import_info(m.clone()))?;
        let import_info = jm.known(ij)?;
        let iat = import_all_trace(jm, m, &arts)?;
        let o_trace = slean_init::system::init::system::file_path::add_extension(
            o_file.clone(),
            &LString::new("trace"),
        );
        let tj = jm.fetch_info(infos::trans_imports(m.clone()))?;
        let imports = jm.known(tj)?;
        // The files it is compiled from, whose newest one `--old` compares its age with, as `buildO` the C
        // file's.
        let of_imports = field(&import_info, 5).clone();
        let mut files = tmix(iat.clone(), of_imports.clone());
        if let Some(ir) = some_art(field(&arts, 5)) {
            files = tmix(files, art_trace(&ir));
        }
        let object = ModuleObject {
            of: module_of(m, &presetup, iat),
            c: HeldC::of(&arts),
            arts: Shared::new(arts),
            imports: Shared::new(imports),
            of_imports: Shared::new(of_imports),
            packages: Shared::new(crate::config::workspace::packages(field(jm.ctx, 1)).clone()),
            modules: modules.clone(),
            args: Args::default()
                .weak(strings(&md::module_weak_leanc_args(m.clone())))
                .traced("traceArgs", leanc_args(m, export)),
            lean: Lean::of(jm),
        };
        let caption = format!("{} (o)", mod_name_str(m));
        let art = own_artifact(
            jm,
            (&o_file, "o"),
            (&caption, &o_trace),
            object,
            field(&files, 2),
        )?;
        jm.set_trace(art_trace(&art));
        Ok(field(&art, 1).clone())
    };
    let trace = nil_t("<nil>");
    let j = crate::build::common::map_job_kind_sync(
        DATA_KIND_FILE_PATH_MI.get().clone(),
        job,
        body,
        false,
        fetch,
        cur,
        stack,
        store,
        ctx,
        &trace,
    );
    eresult(0, j, log)
}

/// Where the object of module `m` is, the one with exports or the other.
fn object_file(m: &Obj, export: bool) -> lean_types::init::system::file_path::FilePath {
    use crate::config::module as md;
    match export {
        true => md::module_co_export_file(m.clone()),
        false => md::module_co_no_export_file(m.clone()),
    }
}

/// The object `o_file` of module `m`, whose artifacts are `arts`, as what the job gives, where stock Lake has built the module and made it of its C ([`crate::build::inputs::made_by_stock`]). It's asked for by what
/// the module's trace says of that C, which nobody has to make then. (A module that a pack holds isn't one that stock Lake has built.)
fn object_of_stock(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    arts: &Obj,
    o_file: &lean_types::init::system::file_path::FilePath,
    export: bool,
) -> Result<Option<Obj>, crate::util::elog::Failed> {
    use crate::build::inputs::{made_by_stock, stock_object_trace};
    let c = match HeldC::of(arts) {
        HeldC::Pack(..) => None,
        HeldC::File(c) => Some(crate::build::trace::fields(&art_trace(c.get())).3),
        HeldC::Elsewhere => recorded_c_hash(m, arts),
    };
    let Some(c) = c else {
        return Ok(None);
    };
    let of_stock = stock_object_trace(jm, m, c, export)?;
    let art = made_by_stock(jm, (o_file, "o"), &of_stock)?;
    Ok(art.map(|art| field(&art, 1).clone()))
}

/// What the C of module `m` is compiled with that its object's trace has: `leancArgs`, and with exports `-DLEAN_EXPORTING`.
pub(crate) fn leanc_args(m: &Obj, export: bool) -> Vec<String> {
    let mut args = crate::build::common::strings(&crate::config::module::module_leanc_args(m));
    args.extend(export.then(|| "-DLEAN_EXPORTING".to_string()));
    args
}

/// `recBuildLeanCToOExport` / `recBuildLeanCToONoExport`: in the module's package, its C file
/// compiled by the toolchain's cc (`Internal.buildLeanO`, `-DLEAN_EXPORTING` added for exports),
/// registered as `<mod>:c.o` (with `(with exports)` or `(without exports)` when verbose); in
/// native mode from the module's IR (`rec_build_ir_to_o`), but with exports on Windows.
#[allow(clippy::too_many_arguments)]
fn rec_build_c_to_o(
    m: Obj,
    export: bool,
    fetch: Obj,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let suffix = match (is_verbose_ctx(ctx), export) {
        (false, _) => "",
        (true, true) => " (with exports)",
        (true, false) => " (without exports)",
    };
    let caption = LString::new(&format!("{}:c.o{suffix}", mod_name_str(&m)));
    let p = field(field(&m, 0), 0).clone();
    let cur = LOption::some(p.clone());
    crate::build::register::with_register_job_rs(
        DATA_KIND_FILE_PATH_MI.get().clone(),
        caption,
        false,
        ctx,
        log,
        |log| {
            // spec 017 DEC-10: in native mode, the object from the module's IR; with exports but
            // on Windows, where exporting is the objects' own (`dllexport`).
            if crate::build::native_slean::enabled() && !(export && cfg!(windows)) {
                return rec_build_ir_to_o(
                    m.clone(),
                    export,
                    fetch.clone(),
                    &cur,
                    stack,
                    store,
                    ctx,
                    log,
                );
            }
            if !crate::build::native_slean::enabled() {
                let cx = (&cur, stack, store, ctx);
                return build_c_to_o((&m, &p), export, fetch.clone(), cx, log);
            }
            let (arts, log) = match parts(build_info_fetch(
                infos::module_ir_arts(m.clone()),
                fetch.clone(),
                &cur,
                stack,
                store,
                ctx,
                log,
            )) {
                Ok(p) => p,
                Err(r) => return r,
            };
            let of = [&m, &p].map(|o| lean_obj::Shared::new(o.clone()));
            let body = move |jm: &mut crate::build::job_m::JobM<'_>, arts: Obj| {
                let [m, p] = [of[0].get(), of[1].get()];
                if let Some(o) = object_of_stock(jm, m, &arts, &object_file(m, export), export)? {
                    return Ok(crate::build::in_memory::done_with(o, jm.trace().clone()));
                }
                jm.run_fetch(|cx, log| {
                    let r = build_c_to_o(
                        (m, p),
                        export,
                        cx.fetch.clone(),
                        (cx.pkg, cx.stack, cx.store, cx.ctx),
                        log,
                    );
                    parts(r)
                })
            };
            let nil = nil_t("<nil>");
            let job = crate::build::common::bind_job(
                arts,
                body,
                fetch.clone(),
                &cur,
                stack,
                store,
                ctx,
                &nil,
            );
            eresult(0, job, log)
        },
    )
}

/// The job of the object of the module `m`, of the package `p`, compiled of its C by the toolchain's C compiler, with exports or without.
fn build_c_to_o(
    (m, p): (&Obj, &Obj),
    export: bool,
    fetch: Obj,
    (cur, stack, store, ctx): (&LOption<Obj>, &Obj, &Store, &Obj),
    log: Obj,
) -> Obj {
    use crate::config::module as md;
    let run = || -> Result<Obj, Obj> {
        let leanc = crate::build::common::la(leanc_args(m, export));
        let (inc, log) = lean_include_dir(ctx, p, log)?;
        let (cj, log) = parts(build_info_fetch(
            infos::module_c(m.clone()),
            fetch.clone(),
            cur,
            stack,
            store,
            ctx,
            log,
        ))?;
        let job = crate::build::common::build_lean_o_with(
            object_file(m, export),
            cj,
            md::module_weak_leanc_args(m.clone()),
            leanc,
            LOption::from_obj(inc),
            true,
            fetch.clone(),
            cur,
            stack,
            store,
            ctx,
            &nil_t("<nil>"),
        );
        Ok(eresult(0, job, log))
    };
    run().unwrap_or_else(|r| r)
}

/// `Module.recBuildLeanCToOExport self`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.recBuildLeanCToOExport",
    world,
    boxed
)]
pub fn module_rec_build_lean_c_to_o_export(
    m: Obj,
    fetch: Obj,
    _pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    rec_build_c_to_o(m, true, fetch, stack, store, ctx, log)
}

/// `Module.recBuildLeanCToONoExport self`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.recBuildLeanCToONoExport",
    world,
    boxed
)]
pub fn module_rec_build_lean_c_to_o_no_export(
    m: Obj,
    fetch: Obj,
    _pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    rec_build_c_to_o(m, false, fetch, stack, store, ctx, log)
}

/// `Module.recBuildLeanBcToO self`: in the module's package, its bitcode compiled by the
/// toolchain's cc (`buildLeanO`), registered as `<mod>:bc.o`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.recBuildLeanBcToO",
    world,
    boxed
)]
pub fn module_rec_build_lean_bc_to_o(
    m: Obj,
    fetch: Obj,
    _pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use crate::config::module as md;
    let caption = LString::new(&format!("{}:bc.o", mod_name_str(&m)));
    let cur = LOption::some(field(field(&m, 0), 0).clone());
    crate::build::register::with_register_job_rs(
        DATA_KIND_FILE_PATH_MI.get().clone(),
        caption,
        false,
        ctx,
        log,
        |log| {
            let (bj, log) = match parts(build_info_fetch(
                infos::module_bc(m.clone()),
                fetch.clone(),
                &cur,
                stack,
                store,
                ctx,
                log,
            )) {
                Ok(p) => p,
                Err(r) => return r,
            };
            let job = crate::build::common::build_lean_o(
                md::module_bco_file(m.clone()),
                bj,
                md::module_weak_leanc_args(m.clone()),
                md::module_leanc_args(&m),
                fetch.clone(),
                &cur,
                stack,
                store,
                ctx,
                &nil_t("<nil>"),
            );
            eresult(0, job, log)
        },
    )
}

// ----- Link information (`recComputeModuleLinkInfo`) and module dynlibs (`recBuildDynlib`).

/// `(job).waitUnlessCanceled?` lifted into `FetchM`: the value; `Err(None)` for a failed job; a
/// canceled one fails the fetch at the log's end (`cancelJob`).
fn wait_unless_canceled(job: Obj, log: Obj) -> Result<(Option<Obj>, Obj), Obj> {
    let res = crate::build::job_monad::wait(job);
    let c = res.ctor().expect("a JobResult");
    if c.tag() == 0 {
        return Ok((Some(c.field(0).clone()), log));
    }
    if crate::build::job_basic::job_result_is_canceled(&res) {
        let pos = crate::util::log::log_size(&log).into_obj();
        return Err(Obj::new_ctor(1, [pos, log], 0).finish());
    }
    Ok((None, log))
}

/// `recComputeModuleLinkInfo root shouldExport`: the native objects of the root and its
/// transitive imports, the libraries' extra link objects and libraries, and the static extern
/// libraries of the root's package and its transitive dependencies; once collected
/// ("Module.moreLinkObjs"/"Module.moreLinkLibs"), the link information with the library's link
/// arguments traced and the caption `<root>:linkInfo`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.recComputeModuleLinkInfo",
    world,
    boxed
)]
pub fn rec_compute_module_link_info(
    root: Obj,
    should_export: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let run = |log: Obj| -> Result<Obj, Obj> {
        let fetch_j = |info: Obj, log: Obj| {
            parts(build_info_fetch(
                info,
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                log,
            ))
        };
        let facet_jobs = |m: &Obj, log: Obj, jobs: &mut Vec<Obj>| -> Result<Obj, Obj> {
            let mut log = log;
            for f in crate::config::module::module_native_facets(m.clone(), should_export).iter() {
                let r = crate::build::fetch::module_facet_fetch(
                    f.clone(),
                    m.clone(),
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    log,
                );
                let (j, l) = parts(r)?;
                jobs.push(j);
                log = l;
            }
            Ok(log)
        };
        let fetch_in = |kind: &Obj,
                        p: &Obj,
                        targets: Obj,
                        log: Obj,
                        jobs: &mut Vec<Obj>|
         -> Result<Obj, Obj> {
            let mut log = log;
            for t in LArray::<Obj>::cast_ref(&targets).iter() {
                let r = crate::build::target_fetch::target_fetch_in_port(
                    kind.clone(),
                    p.clone(),
                    t.clone(),
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    log,
                );
                let (j, l) = parts(r)?;
                jobs.push(j);
                log = l;
            }
            Ok(log)
        };
        let fp_kind = DATA_KIND_FILE_PATH_MI.get().clone();
        let dl_kind = DATA_KIND_DYNLIB_M.get().clone();
        let mut obj_jobs = Vec::new();
        let mut lib_jobs = Vec::new();
        let log = facet_jobs(&root, log, &mut obj_jobs)?;
        let (tj, log) = fetch_j(infos::trans_imports(root.clone()), log)?;
        let (imports, mut log) = wait_unless_canceled(tj, log)?;
        let Some(imports) = imports else {
            let mut l = crate::util::elog::Log::of(log);
            let f = l.error(&format!(
                "bad imports (see the '{}' job for details)",
                mod_name_str(&root)
            ));
            return Err(l.finish(Err(f)));
        };
        let imports = LArray::<Obj>::cast_ref(&imports).clone();
        // spec 031 FR138: two packages' roots of one name each have a `main`.
        let mut roots = Roots::default();
        for m in [&root].into_iter().chain(imports.iter()) {
            log = roots.with(m, log)?;
        }
        for m in imports.iter() {
            log = facet_jobs(m, log, &mut obj_jobs)?;
        }
        let root_lib = field(&root, 0).clone();
        let root_pkg = field(&root_lib, 0).clone();
        log = fetch_in(
            &fp_kind,
            &root_pkg,
            crate::config::lean_lib::more_link_objs(root_lib.clone()).into_obj(),
            log,
            &mut obj_jobs,
        )?;
        // The imports' libraries, once each (by name), in order.
        let mut seen = std::collections::BTreeSet::new();
        let mut libs = Vec::new();
        for m in imports.iter() {
            let lib = field(m, 0);
            if seen.insert(ModKey(Name::cast_ref(field(lib, 1)).clone())) {
                libs.push(lib.clone());
            }
        }
        for lib in &libs {
            let lp = field(lib, 0).clone();
            log = fetch_in(
                &fp_kind,
                &lp,
                crate::config::lean_lib::more_link_objs(lib.clone()).into_obj(),
                log,
                &mut obj_jobs,
            )?;
            log = fetch_in(
                &dl_kind,
                &lp,
                crate::config::lean_lib::more_link_libs(lib.clone()).into_obj(),
                log,
                &mut lib_jobs,
            )?;
        }
        log = fetch_in(
            &dl_kind,
            &root_pkg,
            crate::config::lean_lib::more_link_libs(root_lib.clone()).into_obj(),
            log,
            &mut lib_jobs,
        )?;
        let (dj, log2) = fetch_j(infos::trans_deps(root_pkg.clone()), log)?;
        let (deps, mut log) = parts(crate::build::job_monad::job_await(dj, log2))?;
        let mut deps: Vec<Obj> = LArray::<Obj>::cast_ref(&deps).iter().cloned().collect();
        deps.push(root_pkg.clone());
        for dep in &deps {
            for el in crate::config::config_target::extern_libs(dep.clone()).iter() {
                let (j, l) = fetch_j(infos::extern_lib_static(el.clone()), log)?;
                obj_jobs.push(j);
                log = l;
            }
        }
        let objs_job = crate::build::job_monad::collect_array(
            &LArray::from_vec(obj_jobs),
            LString::new("Module.moreLinkObjs"),
        );
        let libs_job = lean_obj::Shared::new(crate::build::job_monad::collect_array(
            &LArray::from_vec(lib_jobs),
            LString::new("Module.moreLinkLibs"),
        ));
        let rs = lean_obj::Shared::new(root.clone());
        let k = Closure::from_fn(8, move |args| {
            let objs = lean_obj::Shared::new(args[0].clone());
            let rs = rs.clone();
            let body =
                move |jm: &mut crate::build::job_m::JobM<'_>, libs: Obj, _: &LOption<Obj>| {
                    let root = rs.get();
                    let lib = field(root, 0).clone();
                    let link_args: Vec<String> = crate::config::lean_lib::link_args(lib.clone())
                        .iter()
                        .map(|s| s.as_str().to_string())
                        .collect();
                    let of_args =
                        crate::build::trace::of_pure_strings("Module.moreLinkArgs", &link_args);
                    jm.add_trace(of_args);
                    let t = with_caption(
                        jm.trace().clone(),
                        &format!("{}:linkInfo", mod_name_str(root)),
                    );
                    jm.set_trace(t);
                    let mut args: Vec<Obj> = crate::config::lean_lib::weak_link_args(lib.clone())
                        .iter()
                        .map(|s| s.clone().into_obj())
                        .collect();
                    args.extend(
                        crate::config::lean_lib::link_args(lib)
                            .iter()
                            .map(|s| s.clone().into_obj()),
                    );
                    Ok(Obj::new_ctor(
                        0,
                        [LArray::from_vec(args).into_obj(), objs.get().clone(), libs],
                        0,
                    )
                    .finish())
                };
            let pkg_q = LOption::<Obj>::cast_ref(&args[2]).clone();
            let store = Store::cast_ref(&args[4]);
            let st = args[6].clone();
            let trace = field(&st, 1).clone();
            let j = crate::build::common::map_job_kind_sync(
                Obj::boxed(0),
                libs_job.get().clone(),
                body,
                true,
                args[1].clone(),
                &pkg_q,
                &args[3],
                store,
                &args[5],
                &trace,
            );
            eresult(0, j, st)
        })
        .into_obj();
        let job = crate::build::job_monad::bind_m(
            Obj::boxed(0),
            objs_job,
            k,
            Nat::from_u64(0),
            true,
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            &nil_t("<nil>"),
        );
        Ok(eresult(0, job, log))
    };
    // v4.37: under `ensureJob` (a failure is a failed job).
    ensure_job_rs(Obj::boxed(0), log, |log| run(log).unwrap_or_else(|r| r))
}

/// `Module.recBuildDynlib mod`: in the module's package, its exported native objects linked into
/// a plugin shared library against its import libraries (the same library's module dynlibs and
/// the other libraries' shared ones), its library's extra link libraries and its package's
/// extern libraries' dynlibs; registered as `<mod>:dynlib`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.Module.recBuildDynlib",
    world,
    boxed
)]
pub fn module_rec_build_dynlib(
    m: Obj,
    fetch: Obj,
    _pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use crate::config::module as md;
    let caption = LString::new(&format!("{}:dynlib", mod_name_str(&m)));
    let p = field(field(&m, 0), 0).clone();
    let cur = LOption::some(p.clone());
    crate::build::register::with_register_job_rs(
        DATA_KIND_DYNLIB_M.get().clone(),
        caption,
        false,
        ctx,
        log,
        |log| {
            let run = || -> Result<Obj, Obj> {
                let mut obj_jobs = Vec::new();
                let mut log = log;
                for f in md::module_native_facets(m.clone(), true).iter() {
                    let r = crate::build::fetch::module_facet_fetch(
                        f.clone(),
                        m.clone(),
                        fetch.clone(),
                        &cur,
                        stack,
                        store,
                        ctx,
                        log,
                    );
                    let (j, l) = parts(r)?;
                    obj_jobs.push(j);
                    log = l;
                }
                let (ij, log) = parts(build_info_fetch(
                    infos::imports(m.clone()),
                    fetch.clone(),
                    &cur,
                    stack,
                    store,
                    ctx,
                    log,
                ))?;
                let (imps, log) = parts(crate::build::job_monad::job_await(ij, log))?;
                let r = module_fetch_import_libs(
                    &m,
                    LArray::<Obj>::cast_ref(&imps),
                    true,
                    true,
                    fetch.clone(),
                    &cur,
                    stack,
                    store,
                    ctx,
                    log,
                );
                let (lj, mut log) = parts(r)?;
                let mut lib_jobs: Vec<Obj> = LArray::<Obj>::cast_ref(&lj).iter().cloned().collect();
                let lib = field(&m, 0).clone();
                for t in crate::config::lean_lib::more_link_libs(lib).iter() {
                    let r = crate::build::target_fetch::target_fetch_in_port(
                        DATA_KIND_DYNLIB_M.get().clone(),
                        p.clone(),
                        t.clone(),
                        fetch.clone(),
                        &cur,
                        stack,
                        store,
                        ctx,
                        log,
                    );
                    let (j, l) = parts(r)?;
                    lib_jobs.push(j);
                    log = l;
                }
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
                let job = crate::build::common::build_lean_shared_lib(
                    md::module_dynlib_name(m.clone()),
                    md::module_dynlib_file(m.clone()),
                    &LArray::from_vec(obj_jobs),
                    LArray::from_vec(lib_jobs),
                    md::module_weak_link_args(m.clone()),
                    md::module_link_args(m.clone()),
                    true,
                    cfg!(windows),
                    LOption::none(),
                    fetch.clone(),
                    &cur,
                    stack,
                    store,
                    ctx,
                    &nil_t("<nil>"),
                );
                Ok(eresult(0, job, log))
            };
            run().unwrap_or_else(|r| r)
        },
    )
}

// ----- Module input (`recFetchInput`).

/// `Module.recFetchInput mod`: asynchronously, the module's source read and traced (its path,
/// modification time and text hash), its header parsed (`Lean.parseImports'`) and each import
/// resolved in the workspace. A `ModuleInput` holds `[path, trace, header, imports]`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.Module.recFetchInput", world, boxed)]
pub fn module_rec_fetch_input(
    m: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let path = crate::config::module::lean_file(m.clone());
    let ps = lean_obj::Shared::new(path.into_obj());
    let own = lean_obj::Shared::new(field(field(field(&m, 0), 0), 2).clone());
    let ms = lean_obj::Shared::new(m.clone());
    let act = Closure::from_fn(7, move |args| {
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
        let r = (|| {
            let path = lean_types::init::system::file_path::FilePath::cast_ref(ps.get()).clone();
            // v4.37: the modification time is read before the file, so that a modification in
            // between is caught by `buildLean`'s check.
            let mtime = jm.log.io(crate::build::trace::get_file_m_time(&path))?;
            let contents = jm.log.io(crate::util::io::read_file(&path))?;
            let caption = path.to_string().clone();
            let source = crate::build::trace::of_text(&contents);
            let trace = crate::build::trace::trace(
                caption,
                crate::build::trace::no_inputs(),
                source,
                mtime.into_obj(),
            );
            jm.set_trace(trace.clone());
            let header = jm
                .log
                .io(slean_lean::elab::parse_imports_fast::parse_imports_prime(
                    contents,
                    path.to_string().clone(),
                ))?;
            let header =
                crate::build::beyond::header((jm.store(), jm.ctx), ms.get(), source, header);
            let imports = resolve_imports(jm.ctx, Name::cast_ref(own.get()), header.as_obj());
            Ok(Obj::new_ctor(
                0,
                [
                    path.into_obj(),
                    trace,
                    header.into_obj(),
                    imports.into_obj(),
                ],
                0,
            )
            .finish())
        })();
        jm.finish(r)
    })
    .into_obj();
    let (caption, trace) = (LString::new(""), nil_t("<nil>"));
    let kind = Obj::boxed(0);
    let job = match ahead::is_at_it() {
        true => {
            crate::build::job_monad::sync(kind, act, caption, fetch, pkg, stack, store, ctx, &trace)
        }
        false => crate::build::job_monad::job_async(
            kind,
            act,
            Nat::from_u64(0),
            caption,
            fetch,
            pkg,
            stack,
            store,
            ctx,
            &trace,
        ),
    };
    eresult(0, job, log)
}

/// The job of the source of the module `m`, made by itself: the build's store doesn't have it, and doesn't get it. For whoever reads ahead of Lake's walk ([`ahead`]), where the facet is Lake's own.
pub(crate) fn input_job(m: &Obj, cx: &crate::build::in_memory::Cx<'_>) -> Obj {
    let log = LArray::<Obj>::new().into_obj();
    let made = module_rec_fetch_input(
        m.clone(),
        cx.fetch.clone(),
        cx.pkg,
        cx.stack,
        cx.store,
        cx.ctx,
        log,
    );
    // (it begins a job, and the reading is that one's)
    field(&made, 0).clone()
}

// ----- Server setup (`setupEditedModule`, `setupExternalModule`, `setupServerModule`).

type ChainBody = dyn Fn(&mut crate::build::job_m::JobM<'_>, &[Obj]) -> Result<Obj, crate::util::elog::Failed>
    + Send
    + Sync;

/// `j₁.bindM (sync := true) fun v₁ => … jₙ.mapM fun vₙ => body #[v₁, …, vₙ]`: the jobs' values
/// in order, the last continuation asynchronous.
#[allow(clippy::too_many_arguments)]
fn job_chain(
    jobs: std::sync::Arc<Vec<lean_obj::Shared<Obj>>>,
    i: usize,
    vals: Vec<lean_obj::Shared<Obj>>,
    body: std::sync::Arc<ChainBody>,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let job = jobs[i].get().clone();
    if i + 1 == jobs.len() {
        let f = move |jm: &mut crate::build::job_m::JobM<'_>, v: Obj, _: &LOption<Obj>| {
            let mut all: Vec<Obj> = vals.iter().map(|s| s.get().clone()).collect();
            all.push(v);
            body(jm, &all)
        };
        return crate::build::common::map_job_kind_sync(
            Obj::boxed(0),
            job,
            f,
            false,
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            trace,
        );
    }
    let k = Closure::from_fn(8, move |args| {
        let mut vals = vals.clone();
        vals.push(lean_obj::Shared::new(args[0].clone()));
        let pkg_q = LOption::<Obj>::cast_ref(&args[2]).clone();
        let store = Store::cast_ref(&args[4]);
        let st = args[6].clone();
        let trace = field(&st, 1).clone();
        let j = job_chain(
            jobs.clone(),
            i + 1,
            vals,
            body.clone(),
            &args[1],
            &pkg_q,
            &args[3],
            store,
            &args[5],
            &trace,
        );
        eresult(0, j, st)
    })
    .into_obj();
    crate::build::job_monad::bind_m(
        Obj::boxed(0),
        job,
        k,
        Nat::from_u64(0),
        true,
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

/// The header's imports, each with its module in the workspace (`ModuleImport`:
/// `[toImport, module?]`), as a module of the package of key `own` means it.
fn resolve_imports(ctx: &Obj, own: &Name, header: &Obj) -> LArray<Obj> {
    let finds = crate::config::config_target::Finds::of(field(ctx, 1));
    LArray::from_vec(
        LArray::<Obj>::cast_ref(field(header, 0))
            .iter()
            .map(|imp| {
                let found = finds.imported(Name::cast_ref(field(imp, 0)), Some(own));
                let found = LOption::from_option(found.get(0).cloned());
                Obj::new_ctor(0, [imp.clone(), found.into_obj()], 0).finish()
            })
            .collect(),
    )
}

/// The setup body shared by `setupEditedModule` and `setupExternalModule`: the module
/// dependencies (`computeModuleDeps`) and the transitive import artifacts, at `importLevel
/// header.isModule inServer` (v4.37: in the server, they also cover modules reachable only through
/// private imports, whose IR the language server loads).
#[allow(clippy::too_many_arguments)]
fn server_setup_body(
    jm: &mut crate::build::job_m::JobM<'_>,
    importer: &str,
    name: Obj,
    package: Obj,
    header: &Obj,
    imports: &LArray<Obj>,
    info: &Obj,
    imp_libs: &Obj,
    extern_libs: &Obj,
    dynlibs: &Obj,
    plugins: &Obj,
    options: Obj,
    in_server: bool,
) -> Result<Obj, crate::util::elog::Failed> {
    let (f, st, sto) = jm.fetch_ctx();
    let pkg_q = jm.pkg_q();
    let (ds, ps) = deps_of(jm, imports, [imp_libs, extern_libs, dynlibs, plugins])?;
    let is_module = header.ctor().expect("a ModuleHeader").u8(0) != 0;
    let r = trans_import_arts(
        Roots::default(),
        importer,
        imports,
        field(info, 0).clone(),
        import_level(is_module, in_server),
        &f,
        &pkg_q,
        &st,
        Store::cast_ref(&sto),
        jm.ctx,
        jm.log.take(),
    );
    let r = r.map_or_else(|e| e, |((a, _), log)| eresult(0, a, log));
    let arts = jm.log.adopt(r)?;
    let of = [name, package, arts, options];
    Ok(setup_of(of, &ds, &ps, is_module))
}

/// `setupEditedModule mod header`: like `recFetchPreSetup`, for an edited header: the library's
/// extra dependencies, the header's import information, its import libraries (transitive imports
/// when precompiling them, else the precompiled ones), the package's extern libraries when
/// precompiling imports, and the module's dynlibs and plugins; then the setup with the server
/// options.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.setupEditedModule", world, boxed)]
pub fn setup_edited_module(
    m: Obj,
    header: lean_types::lean::setup::ModuleHeader,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    use crate::config::module as md;
    let run = || -> Result<Obj, Obj> {
        let fetch_j = |info: Obj, log: Obj| {
            parts(build_info_fetch(
                info,
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                log,
            ))
        };
        let lib = field(&m, 0).clone();
        let p = field(&lib, 0).clone();
        let (extra, log) = fetch_j(infos::lean_lib_extra_dep(lib.clone()), log)?;
        let imports = resolve_imports(ctx, Name::cast_ref(field(&p, 2)), header.as_obj());
        let file = md::module_rel_lean_file(m.clone()).to_string().clone();
        let local: Vec<Obj> = imports
            .iter()
            .filter_map(|i| LOption::<Obj>::cast_ref(field(i, 1)).get().cloned())
            .collect();
        let local = LArray::from_vec(local);
        let r = fetch_import_info(
            file.clone(),
            Name::cast_ref(field(&p, 2)),
            Name::cast_ref(field(&m, 1)).clone(),
            &header,
            md::module_allow_non_modules(&m),
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        );
        let (info_job, log) = parts(r)?;
        let spi = md::module_should_precompile_imports(&m);
        let (pj, log) = compute_imports_aux(
            file.as_str(),
            &local,
            !spi,
            &fetch,
            pkg,
            stack,
            store,
            ctx,
            log,
        )?;
        let (pre, log) = parts(crate::build::job_monad::job_await(pj, log))?;
        let cx = crate::build::in_memory::Cx {
            fetch: fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
        };
        let (libs, mut log) = crate::build::in_memory::import_libs(
            Some(&m),
            LArray::<Obj>::cast_ref(&pre),
            md::module_should_precompile(&m),
            spi,
            &cx,
            log,
        )?;
        let (ext_job, l) = loaded_extern_libs(field(&m, 0), spi, &cx, log)?;
        log = l;
        let dk = DATA_KIND_DYNLIB_M.get().clone();
        let fetch_in = |t: Obj, caption: &str, log: Obj| {
            parts(crate::build::target_fetch::target_array_fetch_in(
                dk.clone(),
                p.clone(),
                t,
                LString::new(caption),
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                log,
            ))
        };
        let (dyn_job, log) = fetch_in(
            md::module_dynlibs(m.clone()).into_obj(),
            "module dynlibs",
            log,
        )?;
        let sh = lean_obj::Shared::new;
        let jobs = std::sync::Arc::new(vec![
            sh(extra),
            sh(info_job),
            sh(libs.imports),
            sh(ext_job),
            sh(dyn_job),
            sh(libs.plugins),
        ]);
        let (ms, hs, is) = (
            sh(m.clone()),
            sh(header.as_obj().clone()),
            sh(imports.into_obj()),
        );
        let file = file.as_str().to_owned();
        let body: std::sync::Arc<ChainBody> = std::sync::Arc::new(move |jm, v| {
            let m = ms.get();
            let p = field(field(m, 0), 0).clone();
            let package = crate::config::package::id_q(p).into_obj();
            let options = md::module_server_options(m).into_obj();
            server_setup_body(
                jm,
                &file,
                field(m, 1).clone(),
                package,
                hs.get(),
                LArray::<Obj>::cast_ref(is.get()),
                &v[1],
                &v[2],
                &v[3],
                &v[4],
                &v[5],
                options,
                true,
            )
        });
        let job = job_chain(
            jobs,
            0,
            Vec::new(),
            body,
            &fetch,
            pkg,
            stack,
            store,
            ctx,
            &nil_t("<nil>"),
        );
        Ok(eresult(0, job, log))
    };
    run().unwrap_or_else(|r| r)
}

/// `setupExternalModule fileName header leanOpts inServer`: a file outside the workspace's
/// modules, set up against the root package (its extra dependencies, the header's precompiled
/// imports' libraries, its extern libraries when it precompiles modules, its dynlibs and plugins)
/// as `_unknown` with the given options; v4.37's `inServer` (for the server) makes its import
/// artifacts cover modules reachable only through private imports.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Module.0.Lake.setupExternalModule", world, boxed)]
pub fn setup_external_module(
    file_name: LString,
    header: lean_types::lean::setup::ModuleHeader,
    lean_opts: lean_types::lean::util::lean_options::LeanOptions,
    in_server: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let run = || -> Result<Obj, Obj> {
        let fetch_j = |info: Obj, log: Obj| {
            parts(build_info_fetch(
                info,
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                log,
            ))
        };
        let ws = field(ctx, 1).clone();
        let root = crate::config::workspace::root(&ws);
        let (extra, log) = fetch_j(infos::package_extra_dep(root.clone()), log)?;
        let own = Name::cast_ref(field(&root, 2)).clone();
        let imports = resolve_imports(ctx, &own, header.as_obj());
        let local = LArray::from_vec(
            imports
                .iter()
                .filter_map(|i| LOption::<Obj>::cast_ref(field(i, 1)).get().cloned())
                .collect(),
        );
        let anon = Name::anonymous();
        let r = fetch_import_info(
            file_name.clone(),
            &own,
            anon.clone(),
            &header,
            true,
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        );
        let (info_job, log) = parts(r)?;
        let (pj, log) = compute_imports_aux(
            file_name.as_str(),
            &local,
            true,
            &fetch,
            pkg,
            stack,
            store,
            ctx,
            log,
        )?;
        let (pre, log) = parts(crate::build::job_monad::job_await(pj, log))?;
        let cx = crate::build::in_memory::Cx {
            fetch: fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
        };
        let pre = LArray::<Obj>::cast_ref(&pre);
        let (libs, mut log) =
            crate::build::in_memory::import_libs(None, pre, false, false, &cx, log)?;
        let mut ext = Vec::new();
        if crate::config::package::precompile_modules(&root) {
            for el in crate::config::config_target::extern_libs(root.clone()).iter() {
                let (j, l) = fetch_j(infos::extern_lib_dynlib(el.clone()), log)?;
                ext.push(j);
                log = l;
            }
        }
        let ext_job = crate::build::job_monad::collect_array(
            &LArray::from_vec(ext),
            LString::new("<collection>"),
        );
        let dk = DATA_KIND_DYNLIB_M.get().clone();
        let fetch_in = |t: Obj, log: Obj| {
            parts(crate::build::target_fetch::target_array_fetch_in(
                dk.clone(),
                root.clone(),
                t,
                LString::new("<collection>"),
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                log,
            ))
        };
        let (dyn_job, log) = fetch_in(crate::config::package::dynlibs(&root).into_obj(), log)?;
        let sh = lean_obj::Shared::new;
        // The original binds the extern libraries last.
        let jobs = std::sync::Arc::new(vec![
            sh(extra),
            sh(info_job),
            sh(libs.imports),
            sh(dyn_job),
            sh(libs.plugins),
            sh(ext_job),
        ]);
        let (hs, is, os) = (
            sh(header.as_obj().clone()),
            sh(imports.into_obj()),
            sh(lean_opts.into_obj()),
        );
        let file = file_name.as_str().to_owned();
        let body: std::sync::Arc<ChainBody> = std::sync::Arc::new(move |jm, v| {
            let unknown = Name::str(Name::anonymous(), LString::new("_unknown"));
            server_setup_body(
                jm,
                &file,
                unknown.into_obj(),
                Obj::boxed(0),
                hs.get(),
                LArray::<Obj>::cast_ref(is.get()),
                &v[1],
                &v[2],
                &v[5],
                &v[3],
                &v[4],
                os.get().clone(),
                in_server,
            )
        });
        let job = job_chain(
            jobs,
            0,
            Vec::new(),
            body,
            &fetch,
            pkg,
            stack,
            store,
            ctx,
            &nil_t("<nil>"),
        );
        Ok(eresult(0, job, log))
    };
    run().unwrap_or_else(|r| r)
}

/// `computeTransImportsAux fileName imports` (or `computePrecompileImportsAux`, which includes an
/// import itself only when its library precompiles modules): the imports' transitive
/// (precompiled) imports collected as `collectImportsAux` does.
#[allow(clippy::too_many_arguments)]
fn compute_imports_aux(
    file: &str,
    imports: &LArray<Obj>,
    precompile: bool,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Result<(Obj, Obj), Obj> {
    let f = |imp: &Obj, log: Obj| -> Result<(bool, Obj, Obj), Obj> {
        let (include_self, info) = if precompile {
            (
                crate::config::lean_lib::should_precompile(field(imp, 0)),
                infos::precompile_imports(imp.clone()),
            )
        } else {
            (true, infos::trans_imports(imp.clone()))
        };
        let (job, log) = parts(build_info_fetch(
            info,
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        ))?;
        Ok((include_self, job, log))
    };
    collect_imports_aux(file, imports, f, log)
}

/// `setupServerModule fileName path header?`: registered as `setup-file <fileName>`, the header
/// (parsed from the file when not given) set up as the workspace module whose source the path
/// is, else as an external file with the workspace's server options.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.setupServerModule", world, boxed)]
pub fn setup_server_module(
    file_name: LString,
    path: lean_types::init::system::file_path::FilePath,
    header_q: LOption<lean_types::lean::setup::ModuleHeader>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let caption = LString::new(&format!("setup-file {}", file_name.as_str()));
    crate::build::register::with_register_job_rs(Obj::boxed(0), caption, false, ctx, log, |log| {
        let mut l = crate::util::elog::Log::of(log);
        let header = match header_q.get() {
            Some(h) => h.clone().into_obj(),
            None => {
                let r = l
                    .io(crate::util::io::read_file(&path))
                    .and_then(|contents| {
                        l.io(slean_lean::elab::parse_imports_fast::parse_imports_prime(
                            contents,
                            file_name.clone(),
                        ))
                    });
                match r {
                    Ok(h) => h.into_obj(),
                    Err(f) => return l.finish(Err(f)),
                }
            }
        };
        let header = lean_types::lean::setup::ModuleHeader::from_obj(header);
        let ws = field(ctx, 1).clone();
        match crate::config::config_target::workspace_find_module_by_src_q(path.clone(), &ws).get()
        {
            Some(m) => {
                // `logVerbose`: a trace entry.
                l.push(
                    0,
                    &format!("file identified as module: {}", mod_name_str(m)),
                );
                setup_edited_module(
                    m.clone(),
                    header.clone(),
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    l.take(),
                )
            }
            None => {
                let opts = crate::config::workspace::server_options(&ws);
                setup_external_module(
                    file_name.clone(),
                    header.clone(),
                    opts,
                    true,
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    l.take(),
                )
            }
        }
    })
}

/// spec 015 FR82: the file on disk of module `m`'s C, when it is that of the module's last build, by the
/// hash its trace recorded.
pub(crate) fn steps_c_file(m: &Obj) -> Option<std::path::PathBuf> {
    use crate::config::module as md;
    use lean_types::init::system::file_path::FilePath;
    let path = |f: FilePath| std::path::PathBuf::from(f.to_string().as_str());
    recorded_c(
        path(md::c_file(m.clone())),
        &path(md::trace_file(m.clone())),
    )
}

/// spec 031 FR18: the hash of the C that the trace of module `m` records, if the module's data and its IR, by its artifacts `arts`, are the
/// recorded ones, too. (One that slean built has none there.)
pub(crate) fn recorded_c_hash(m: &Obj, arts: &Obj) -> Option<u64> {
    use slean_lean::data::data::json;
    let file = crate::config::module::trace_file(m.clone());
    let was = crate::build::common::recorded_outputs(std::path::Path::new(&path_s(&file)))?;
    let is = descrs_json(arts);
    let same = |part: &&str| {
        let text = |of| Some(json::compress(json::field(of, part)?).as_str().to_string());
        text(&was) == text(&is)
    };
    let c = json::field(&was, "c")?;
    ["o", "rs", "r"]
        .iter()
        .all(same)
        .then(|| crate::build::common::recorded_hash(&c))?
}

/// `at`, the file of a module's C, when the module's trace, in the file `trace`, recorded that one.
fn recorded_c(at: std::path::PathBuf, trace: &std::path::Path) -> Option<std::path::PathBuf> {
    let c = crate::plan::obs::read(&at).ok()?;
    use slean_lean::data::data::json;
    let outputs = crate::build::common::recorded_outputs(trace)?;
    // (`<hash>.c`, a hash having sixteen digits)
    let hash = crate::build::trace::hex(crate::build::trace::of_bytes(&c));
    let recorded = json::field(&outputs, "c")?;
    let recorded = json::as_text(&recorded)?;
    recorded.starts_with(hash.as_str()).then_some(at)
}

/// `prepareLeanCommand.mkSpawnArgs leanFile setup cfgArgs` within a job: the setup written
/// (compressed JSON) to a fresh temporary file, and `lean <cfgArgs> <leanFile> --setup <file>
/// <moreArgs>` in the workspace's augmented environment, both logged verbosely.
fn lean_spawn_args(
    jm: &mut crate::build::job_m::JobM<'_>,
    lean_file: &lean_types::init::system::file_path::FilePath,
    setup: Obj,
    cfg_args: &LArray<LString>,
    more_args: &LArray<LString>,
) -> Result<Obj, crate::util::elog::Failed> {
    use lean_types::init::system::io::{SpawnArgsApi, StdioConfigApi};
    let mut args: Vec<LString> = cfg_args.iter().cloned().collect();
    args.push(lean_file.to_string().clone());
    let tmp = jm
        .log
        .io(lean_types::externs::init::system::io::create_temp_file())?;
    let (h, setup_file) = (
        field(tmp.as_obj(), 0).clone(),
        lean_types::init::system::file_path::FilePath::cast_ref(field(tmp.as_obj(), 1)).clone(),
    );
    let contents = slean_lean::data::data::json::compress(module_setup_to_json_m(setup));
    jm.log
        .push(0, &format!("module setup: {}", contents.as_str()));
    jm.log.io(lean_types::externs::init::system::io::put_str(
        &h, &contents,
    ))?;
    args.push(LString::new("--setup"));
    args.push(setup_file.to_string().clone());
    args.extend(more_args.iter().cloned());
    let ws = field(jm.ctx, 1).clone();
    let lean = lean_types::init::system::file_path::FilePath::cast_ref(field(
        &field(field(&ws, 0), 1).clone(),
        7,
    ))
    .clone();
    let env = crate::config::workspace::augmented_env_vars(ws);
    let cfg = lean_types::init::system::io::StdioConfig::mk(
        lean_types::init::system::io::Stdio::Inherit,
        lean_types::init::system::io::Stdio::Inherit,
        lean_types::init::system::io::Stdio::Inherit,
    );
    let spawn = lean_types::init::system::io::SpawnArgs::mk(
        cfg,
        lean.to_string().clone(),
        LArray::from_vec(args),
        LOption::none(),
        env,
        true,
        false,
    );
    jm.log
        .push(0, crate::util::proc::mk_cmd_log(spawn.clone()).as_str());
    Ok(spawn.into_obj())
}

/// `prepareLeanCommand leanFile moreArgs`: registered as `prepare lean <leanFile>`, the `lean`
/// invocation for the file (resolved, else "file not found") with its module's setup and
/// arguments, or for an external file the setup against the root package with the workspace's
/// options and arguments.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.prepareLeanCommand", world, boxed)]
pub fn prepare_lean_command(
    lean_file: lean_types::init::system::file_path::FilePath,
    more_args: LArray<LString>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let file_s = lean_file.to_string().clone();
    let caption = LString::new(&format!("prepare lean {}", file_s.as_str()));
    crate::build::register::with_register_job_rs(Obj::boxed(0), caption, false, ctx, log, |log| {
        let mut l = crate::util::elog::Log::of(log);
        use lean_types::containers::OptionApi;
        let Some(path) = crate::util::io::resolve_path_q(lean_file.clone())
            .get()
            .cloned()
        else {
            let f = l.error(&format!("file not found: {}", file_s.as_str()));
            return l.finish(Err(f));
        };
        let ws = field(ctx, 1).clone();
        let (setup_job, cfg_args, log) =
            match crate::config::config_target::workspace_find_module_by_src_q(path.clone(), &ws)
                .get()
            {
                Some(m) => {
                    l.push(
                        0,
                        &format!("file identified as module: {}", mod_name_str(m)),
                    );
                    match parts(build_info_fetch(
                        infos::module_setup(m.clone()),
                        fetch.clone(),
                        pkg,
                        stack,
                        store,
                        ctx,
                        l.take(),
                    )) {
                        Ok((j, log)) => {
                            (j, crate::config::module::module_lean_args(m).clone(), log)
                        }
                        Err(r) => return r,
                    }
                }
                None => {
                    let r = l
                        .io(crate::util::io::read_file(&path))
                        .and_then(|contents| {
                            l.io(slean_lean::elab::parse_imports_fast::parse_imports_prime(
                                contents,
                                file_s.clone(),
                            ))
                        });
                    let header = match r {
                        Ok(h) => h,
                        Err(f) => return l.finish(Err(f)),
                    };
                    let opts = crate::config::workspace::lean_options(&ws);
                    match parts(setup_external_module(
                        file_s.clone(),
                        header,
                        opts,
                        false,
                        fetch.clone(),
                        pkg,
                        stack,
                        store,
                        ctx,
                        l.take(),
                    )) {
                        Ok((j, log)) => (j, crate::config::workspace::lean_args(&ws), log),
                        Err(r) => return r,
                    }
                }
            };
        let (ps, cs, ms) = (
            lean_obj::Shared::new(path.into_obj()),
            lean_obj::Shared::new(cfg_args.into_obj()),
            lean_obj::Shared::new(more_args.clone().into_obj()),
        );
        let body = move |jm: &mut crate::build::job_m::JobM<'_>, setup: Obj, _: &LOption<Obj>| {
            let p = lean_types::init::system::file_path::FilePath::cast_ref(ps.get());
            lean_spawn_args(
                jm,
                p,
                setup,
                LArray::<LString>::cast_ref(cs.get()),
                LArray::<LString>::cast_ref(ms.get()),
            )
        };
        let j = crate::build::common::map_job_kind_sync(
            Obj::boxed(0),
            setup_job,
            body,
            true,
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            &nil_t("<nil>"),
        );
        eresult(0, j, log)
    })
}

/// spec 017 FR45: `Module.computeArtifacts` for a module held natively at `held`: its parts'
/// artifacts name that file, each with its part's hash (the `.olean` file's bytes', so traces are
/// Lake's), and its `.ilean`, C, bitcode and archive files are computed as Lake computes them.
fn native_artifacts_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    is_module: bool,
    skip_ir: bool,
    held: &crate::slean_files::Held,
    name: &slean_base::names::Name,
) -> Result<Obj, crate::util::elog::Failed> {
    let trust = jm.trust_hash();
    let names = crate::build::native_slean::names_of(jm.store());
    let parts = match crate::build::native_slean::part_hashes(&names, m, held, trust) {
        Ok(p) => p,
        Err(e) => return Err(jm.log.error(&e)),
    };
    let file = crate::build::native_slean::held_file(held);
    let mtime = crate::build::trace::get_file_m_time(&file).map_or_else(
        |_| crate::build::trace::mtime_zero(),
        lean_obj::Value::into_obj,
    );
    let ilean = |jm: &mut crate::build::job_m::JobM<'_>| compute_part_in(jm, m, Part::Ilean);
    let of = (parts, file, mtime, name.to_string());
    artifacts_of_parts(jm, m, (is_module, skip_ir), of, ilean)
}

/// The artifacts of the module `m`, called `name`, whose pack is the file `file`: its parts' by their hashes `parts`, its `.ilean`'s by
/// `ilean`, and its other files' as Lake computes them.
fn artifacts_of_parts<'a>(
    jm: &mut crate::build::job_m::JobM<'a>,
    m: &Obj,
    (is_module, skip_ir): (bool, bool),
    (parts, file, mtime, name): (
        std::collections::HashMap<Part, crate::build::module_hash::PartHash>,
        lean_types::init::system::file_path::FilePath,
        Obj,
        String,
    ),
    ilean: impl FnOnce(&mut crate::build::job_m::JobM<'a>) -> Result<Obj, crate::util::elog::Failed>,
) -> Result<Obj, crate::util::elog::Failed> {
    let held_part = |jm: &mut crate::build::job_m::JobM<'_>,
                     part: Part|
     -> Result<Obj, crate::util::elog::Failed> {
        let Some(&h) = parts.get(&part) else {
            return Err(jm.log.error(&format!(
                "{}: {name} has no .{} part",
                path_s(&file),
                part.ext()
            )));
        };
        let descr = crate::config::artifact::artifact_with_ext(h.lake(), LString::new(part.ext()));
        Ok(crate::build::common::artifact(
            descr,
            file.clone(),
            file.to_string().clone(),
            mtime.clone(),
        ))
    };
    let opt = |jm: &mut crate::build::job_m::JobM<'_>,
               c: bool,
               part: Part|
     -> Result<Obj, crate::util::elog::Failed> {
        if c {
            Ok(LOption::some(held_part(jm, part)?).into_obj())
        } else {
            Ok(Obj::boxed(0))
        }
    };
    let olean = held_part(jm, Part::Olean)?;
    let server = opt(jm, is_module, Part::Server)?;
    let private = opt(jm, is_module, Part::Private)?;
    let ilean = ilean(jm)?;
    let ir_sig = opt(jm, is_module && !skip_ir, Part::IrSig)?;
    let ir = opt(jm, is_module && !skip_ir, Part::Ir)?;
    let c = compute_part_if(jm, eager_c(is_module, skip_ir), m, Part::C)?;
    let bc = compute_part_if(jm, has_llvm(), m, Part::Bitcode)?;
    let ltar = compute_part_if(jm, has_file(m, Part::Ltar), m, Part::Ltar)?;
    Ok(Obj::new_ctor(
        0,
        [olean, server, private, ilean, ir_sig, ir, c, bc, ltar],
        1,
    )
    .u8(0, u8::from(is_module))
    .finish())
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.OrdHashSet.empty._at_._private.Lake.Build.Module.0.Lake.Module.recParseImports.spec_1", module = "Lake.Build.Module")] pub c_l_lake_ordhashset_empty_at_00_private_lake_build_module_0_lake_module_recparseimports_spec_1 "Lake.OrdHashSet.empty._at_._private.Lake.Build.Module.0.Lake.Module.recParseImports.spec_1" = {
        let _x_1 = nat(0);
        let v349_x_1 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v346_x_1 = boxed(0);
        let v346_x_2 = nat(16);
        let v347_x_1 = { let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v346_x_2).to_u64().expect("a replicate count") as usize; obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![v346_x_1.clone(); n])) };
        let v347_x_2 = nat(0);
        let v349_x_2 = ctor(0, [v347_x_2.clone(), v347_x_1.clone()], 0).finish();
        ctor(0, [v349_x_2.clone(), v349_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.OrdHashSet.empty._at_._private.Lake.Build.Module.0.Lake.recComputeModuleLinkInfo.spec_11", module = "Lake.Build.Module")] pub c_l_lake_ordhashset_empty_at_00_private_lake_build_module_0_lake_reccomputemodulelinkinfo_spec_11 "Lake.OrdHashSet.empty._at_._private.Lake.Build.Module.0.Lake.recComputeModuleLinkInfo.spec_11" = {
        let _x_1 = nat(0);
        let v353_x_1 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v350_x_1 = boxed(0);
        let v350_x_2 = nat(16);
        let v351_x_1 = { let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v350_x_2).to_u64().expect("a replicate count") as usize; obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![v350_x_1.clone(); n])) };
        let v351_x_2 = nat(0);
        let v353_x_2 = ctor(0, [v351_x_2.clone(), v351_x_1.clone()], 0).finish();
        ctor(0, [v353_x_2.clone(), v353_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "module_imports/derived.rs"]
pub mod derived;

#[cfg(test)]
mod tests {
    use super::*;
    use lean_types::lean::setup::ModuleSetup;
    use slean_base::random::Random;

    /// A setup's strings: what a name, a path or an option may have in it.
    const STRINGS: [&str; 22] = [
        "Mathlib",
        "Order",
        "a b",
        "b.c",
        "",
        "a»b",
        "«x»",
        "_hyg",
        "_inaccessible",
        "#a",
        "?u",
        "_",
        "[anonymous]",
        "é",
        "∀ x 𝔸",
        "1",
        "x✝",
        "/w/.lake/build/lib/lean/A.slean",
        "C:\\w\\\"A\"",
        "two\nlines\r\t",
        "\u{1}\u{1f}\u{7f}",
        "null",
    ];

    fn string(r: &mut Random) -> LString {
        LString::new(r.pick(&STRINGS))
    }

    fn name(r: &mut Random) -> Name {
        use lean_types::init::prelude::NameApi as _;
        (0..r.below(4)).fold(Name::anonymous(), |n, _| match r.below(6) {
            0 => Name::num(n, lean_obj::Nat::small(r.below(4))),
            1 => Name::num(
                n,
                lean_obj::Nat::from_decimal(b"9000000000000000000007").unwrap(),
            ),
            _ => Name::str(n, string(r)),
        })
    }

    /// A setup as Lake makes them, with such names.
    fn setup(r: &mut Random) -> Obj {
        use lean_types::lean::util::lean_options::{LeanOptionValue, LeanOptionValueApi as _};
        let map = |r: &mut Random, value: &mut dyn FnMut(&mut Random) -> Obj| {
            let cmp = |a: &Obj, b: &Obj| {
                slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
            };
            let n = r.below(5);
            (0..n).fold(slean_rt::containers::tree_map::raw::empty(), |m, _| {
                let (k, v) = (name(r).into_obj(), value(r));
                slean_rt::containers::tree_map::raw::insert(&cmp, m, k, v)
            })
        };
        let files = |r: &mut Random| {
            let n = r.below(4);
            LArray::from_vec((0..n).map(|_| string(r)).collect::<Vec<_>>())
        };
        let arts = map(r, &mut |r| {
            LArray::from_vec(vec![files(r), files(r)]).into_obj()
        });
        let options = map(r, &mut |r| match r.below(4) {
            0 => LeanOptionValue::of_bool(true).into_obj(),
            1 => LeanOptionValue::of_nat(lean_obj::Nat::small(r.below(2000))).into_obj(),
            2 => {
                let n = lean_obj::Nat::from_decimal(b"123456789012345678901234567890");
                LeanOptionValue::of_nat(n.unwrap()).into_obj()
            }
            _ => LeanOptionValue::of_string(string(r)).into_obj(),
        });
        let package = match r.below(3) {
            0 => LOption::none(),
            _ => LOption::some(string(r)),
        };
        let libs = |r: &mut Random| -> Vec<Obj> {
            let lib = |p: LString| Obj::new_ctor(0, [p.into_obj()], 0).finish();
            files(r).iter().cloned().map(lib).collect()
        };
        let (dynlibs, plugins) = (libs(r), libs(r));
        let of = [name(r).into_obj(), package.into_obj(), arts, options];
        setup_of(of, &dynlibs, &plugins, r.below(2) == 0)
    }

    /// What `setup` has, a line for each thing, each string by its bytes, and each map in its order: as the Lean program in
    /// [`a_setup_in_memory_is_the_one_that_its_text_says`] writes it.
    fn said(setup: &Obj) -> String {
        use lean_types::init::prelude::NameView;
        use lean_types::init::system::file_path::FilePathApi as _;
        use lean_types::lean::setup::{ModuleSetupApi as _, PluginApi as _};
        use lean_types::lean::util::lean_options::{LeanOptionValue, LeanOptionValueView};
        use slean_rt::containers::tree_map::raw::foldl;
        let setup = ModuleSetup::cast_ref(setup);
        let hex =
            |s: &LString| -> String { s.as_bytes().iter().map(|b| format!("{b:02x}")).collect() };
        fn parts(n: &Name, hex: &dyn Fn(&LString) -> String) -> String {
            match n.view() {
                NameView::Anonymous => String::new(),
                NameView::Str { pre, str } => format!("{}/{}", parts(pre, hex), hex(str)),
                NameView::Num { pre, i } => format!("{}#{i}", parts(pre, hex)),
                _ => unreachable!("a name has three constructors"),
            }
        }
        let parts = |n: &Name| parts(n, &hex);
        let mut all = format!("name {}\n", parts(setup.name()));
        let package = setup.package_q().get().map_or("none".into(), hex);
        all += &format!("package {package}\nisModule {}\n", setup.is_module());
        all += &format!("imports {}\n", setup.imports_q().get().is_some());
        for p in setup.dynlibs().iter() {
            all += &format!("dynlib {}\n", hex(&p.to_string()));
        }
        for p in setup.plugins().iter() {
            let init = p.init_fn_q().get().is_some();
            all += &format!("plugin {} {init}\n", hex(&p.path().to_string()));
        }
        all = foldl(setup.options().as_obj(), all, |all, n, v| {
            let value = match LeanOptionValue::cast_ref(v).view() {
                LeanOptionValueView::OfString { s } => format!("text {}", hex(s)),
                LeanOptionValueView::OfBool { b } => b.to_string(),
                LeanOptionValueView::OfNat { n } => n.to_string(),
                _ => unreachable!("an option has three kinds of values"),
            };
            format!("{all}option {} {value}\n", parts(Name::cast_ref(n)))
        });
        foldl(setup.import_arts(), all, |all, n, v| {
            let files = LArray::<LArray<LString>>::cast_ref(v).iter().map(|files| {
                let files: String = files.iter().map(|f| format!(" {}", hex(f))).collect();
                format!("[{files}]")
            });
            let files: String = files.collect();
            format!("{all}below {} {files}\n", parts(Name::cast_ref(n)))
        })
    }

    /// spec 017 FR102, proofs/SetupInMemory.lean: a setup that a run gets in memory is the one that `lean` reads from its text. Stock Lean reads the text of each
    /// (`ModuleSetup.load`), and slean's `lean` reads the same there, whatever that is; where Lake gives the setup itself, it's that one. Some of these names read otherwise, or aren't read at all.
    #[test]
    fn a_setup_in_memory_is_the_one_that_its_text_says() {
        let Some(lean) = slean_test_env::need("stock Lean", slean_test_env::stock_toolchain())
        else {
            return;
        };
        use lean_types::lean::setup::ModuleSetupApi as _;
        let dir = std::env::temp_dir().join(format!("slean-setups-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let mut r = Random::new(0x5e70_9a11_2027_0101);
        const N: usize = 600;
        let all: Vec<Obj> = (0..N).map(|_| setup(&mut r)).collect();
        for (i, setup) in all.iter().enumerate() {
            let text = crate::build::actions::setup_text(setup, i % 2 == 0);
            std::fs::write(dir.join(format!("{i}.json")), text.as_bytes()).unwrap();
        }
        let program = "import Lean.Setup
open Lean
def hex (s : String) : String := s.toUTF8.foldl (fun t b => t ++ String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]) \"\"
def parts : Name → String
  | .anonymous => \"\"
  | .str p s => parts p ++ \"/\" ++ hex s
  | .num p n => parts p ++ \"#\" ++ toString n
def main (args : List String) : IO Unit := do
  for i in [0:args[1]!.toNat!] do
    IO.println s!\"== {i}\"
    let s ← try ModuleSetup.load (args[0]! ++ s!\"/{i}.json\") catch _ => IO.println \"refused\"; continue
    IO.println s!\"name {parts s.name}\\npackage {match s.package? with | none => \"none\" | some p => hex p}\\nisModule {s.isModule}\\nimports {s.imports?.isSome}\"
    for p in s.dynlibs do IO.println s!\"dynlib {hex p.toString}\"
    for p in s.plugins do IO.println s!\"plugin {hex p.path.toString} {p.initFn?.isSome}\"
    for (n, v) in s.options.values do
      let v := match v with | .ofString s => \"text \" ++ hex s | .ofBool b => toString b | .ofNat n => toString n
      IO.println s!\"option {parts n} {v}\"
    for (n, arts) in s.importArts do
      let files := arts.toArrays.foldl (fun t a => t ++ \"[\" ++ a.foldl (fun t p => t ++ \" \" ++ hex p.toString) \"\" ++ \"]\") \"\"
      IO.println s!\"below {parts n} {files}\"
";
        std::fs::write(dir.join("Reads.lean"), program).unwrap();
        let out = std::process::Command::new(lean.join("bin/lean"))
            .arg("--run")
            .arg(dir.join("Reads.lean"))
            .arg(&dir)
            .arg(N.to_string())
            .output()
            .unwrap();
        let errors = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{errors}");
        let out = String::from_utf8(out.stdout).unwrap();
        let mut by_lean = out.split("== ").skip(1);
        let (mut given, mut another, mut refused) = (0, 0, 0);
        for (i, setup) in all.iter().enumerate() {
            let text = by_lean.next().expect("one for each");
            let right = text.split_once('\n').expect("its number").1.trim_end();
            let file = dir.join(format!("{i}.json"));
            let file = lean_types::init::system::file_path::FilePath::mk(LString::new(
                &file.to_string_lossy(),
            ));
            let read = slean_lean::env::setup::module_setup_load(&file);
            let read = read.map_or("refused\n".into(), |read| said(read.as_obj()));
            assert_eq!(read.trim_end(), right, "{i}: slean reads it otherwise");
            let arts = ModuleSetup::cast_ref(setup).import_arts().clone();
            let below = |all: bool, n: &Obj, a: &Obj| all && below::reads_back(n, a);
            let arts = slean_rt::containers::tree_map::raw::foldl(&arts, true, below);
            let its = said(setup);
            match (arts && setup_reads_back(setup), right) {
                (true, _) => {
                    assert_eq!(its.trim_end(), right, "{i}: given in memory");
                    given += 1;
                }
                (false, "refused") => refused += 1,
                (false, _) => another += usize::from(its.trim_end() != right),
            }
        }
        // (each of the three is there, or the test asks nothing)
        assert!(
            given > 50 && another > 20 && refused > 50,
            "{given} given, {another} read as another, {refused} refused"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 015 FR82: the C beside a module's `.olean` counts where the trace says that the last build wrote it, and that
    /// this slean or stock Lean made it (spec 017 FR73).
    #[test]
    fn a_c_counts_that_the_last_build_wrote() {
        let dir = std::env::temp_dir().join(format!("slean-lake-c-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (c, trace) = (dir.join("M.c"), dir.join("M.trace"));
        let counts = || recorded_c(c.clone(), &trace) == Some(c.clone());
        assert!(!counts());
        std::fs::write(&c, "// C").unwrap();
        assert!(!counts());
        let hash = format!("{:016x}", crate::build::trace::of_bytes(b"// C"));
        let of = |start: &str, outputs: &str| {
            let rest =
                r#""schemaVersion": "2025-09-10", "depHash": "0000000000000009", "log": []}"#;
            std::fs::write(&trace, format!("{start}\"outputs\": {outputs}, {rest}"))
        };
        let says = |outputs: &str| of("{", outputs);
        for name in [hash.clone(), format!("{hash}.c")] {
            says(&format!(r#"{{"o": ["0.olean"], "c": "{name}"}}"#)).unwrap();
            assert!(counts(), "{name}");
        }
        // Another build's, and none.
        std::fs::write(&c, "// another C").unwrap();
        assert!(!counts());
        std::fs::write(&c, "// C").unwrap();
        assert!(counts());
        for outputs in [r#"{"o": ["0.olean"]}"#, "null"] {
            says(outputs).unwrap();
            assert!(!counts(), "{outputs}");
        }
        let c_s = format!(r#"{{"o": ["0.olean"], "c": "{hash}.c"}}"#);
        of(slean_base::made::trace_start(), &c_s).unwrap();
        assert!(counts());
        let another = "0".repeat(32);
        of(&format!("{{\"slean\": \"{another}\",\n "), &c_s).unwrap();
        assert!(!counts(), "another slean's");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A module's pack whose C is `text`.
    fn pack(text: u8) -> Vec<u8> {
        let c = slean_pack::c_text::section(&[text; 100]);
        slean_pack::adapter::empty_module(&slean_base::name!("M").into(), vec![c])
    }

    /// The trace of a build of `inputs` that logged `log`.
    fn trace_of(inputs: u64, log: &str) -> String {
        format!(
            r#"{{"synthetic": false, "schemaVersion": "2025-09-10", "outputs": null, "log": [{log}], "inputs": [], "depHash": "{inputs:016x}"}}"#
        )
    }

    /// spec 031 FR139: a module out of the artifact cache stays the file that it is where it's there already, also with the trace of a
    /// build of its own; another file goes, whatever trace it has, and with it what an earlier build left. Its records are there with it.
    #[test]
    fn a_restored_module_is_left_or_replaced_whole() {
        use slean_base::file::FileId;
        use slean_pack::lake_traces::{get_now, put};
        let d = std::env::temp_dir().join(format!("slean-lake-put-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let cached = d.join("cached.slean");
        std::fs::create_dir_all(&d).unwrap();
        std::fs::write(&cached, pack(1)).unwrap();
        // The records in the module's pack, and beside it (a package with directories of its own).
        for lib in ["ws/.lake/build/lib/lean", "ws/.lake/build/library"] {
            let lib = d.join(lib);
            std::fs::create_dir_all(&lib).unwrap();
            let (own, trace) = (lib.join("M.slean"), lib.join("M.trace"));
            let left = [trace.clone(), lib.join("M.olean"), lib.join("M.olean.hash")];
            let says = |trace: &std::path::Path| match get_now(trace) {
                Some(record) => String::from_utf8(record.data).unwrap(),
                None => std::fs::read_to_string(trace).unwrap(),
            };
            let place = |text: &str| {
                let records = [(trace.clone(), text.to_string())];
                put_module(&cached, &own, &records, &left, false, None).unwrap();
                assert_eq!(
                    std::fs::read(&own).unwrap()[..200],
                    std::fs::read(&cached).unwrap()[..200]
                );
                assert!(!left[1..].iter().any(|file| file.exists()));
                FileId::at(&own, false).unwrap()
            };
            std::fs::write(&left[1], "of a build by stock Lake").unwrap();
            let of_7 = trace_of(7, "");
            let first = place(&of_7);
            assert_eq!(crate::build::common::inputs_of(&says(&trace)), Some(7));
            // The same once more, with another log: the file stays, and what the build that is there said.
            let again = place(&trace_of(7, r#"{"message": "another", "level": "info"}"#));
            assert_eq!(again, first);
            assert!(!says(&trace).contains("another"));
            // Of other inputs: the module with its new trace, in one step.
            let of_8 = place(&trace_of(8, ""));
            assert_ne!(of_8, first);
            assert_eq!(crate::build::common::inputs_of(&says(&trace)), Some(8));
            // Another module's file, with a trace that says the right thing.
            let text = says(&trace);
            std::fs::write(&own, pack(2)).unwrap();
            if !put(&trace, text.as_bytes()) {
                std::fs::write(&trace, &text).unwrap();
            }
            assert_eq!(says(&trace), text);
            place(&trace_of(8, ""));
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 031 FR139 (positive controls: on Lean 4.33 to 4.35 the first of these took a minute before, and the second one ended the process): a hash whose
    /// digits begin a number in JSON is one of a module's records as any other.
    #[test]
    fn a_hash_is_never_read_as_a_number() {
        use slean_pack::lake_traces::get_now;
        let d = std::env::temp_dir().join(format!("slean-lake-number-{}", std::process::id()));
        let lib = d.join("ws/.lake/build/lib/lean");
        std::fs::create_dir_all(&lib).unwrap();
        let cached = d.join("cached.slean");
        std::fs::write(&cached, pack(1)).unwrap();
        let (own, hash) = (lib.join("M.slean"), lib.join("M.ilean.hash"));
        let trace = trace_of(7, "");
        let place = |says: &str| {
            let records = [
                (lib.join("M.trace"), trace.clone()),
                (hash.clone(), says.to_string()),
            ];
            put_module(&cached, &own, &records, &[], false, None).unwrap();
            assert_eq!(get_now(&hash).unwrap().data, says.as_bytes());
            slean_base::file::FileId::at(&own, false).unwrap()
        };
        assert_eq!(crate::build::common::inputs_of(&trace), Some(7));
        for says in ["8638e0364746822c", "72e70866570522bd", "1234567890123456"] {
            assert_eq!(crate::build::common::inputs_of(says), None);
            let there = place(says);
            assert_eq!(place(says), there, "{says}: the module that's there stays");
            assert_ne!(place("0123456789abcdef"), there, "{says}: another one");
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 017 FR77: Lake believes the hash beside an artifact without looking at the file. While a restored one takes
    /// the place of the file before there's none, so that a build stopped then leaves none; after that it's the new
    /// file's. Red first: the earlier file's stayed until the new one was there.
    #[test]
    fn a_restored_artifact_never_has_the_hash_of_the_one_before() {
        let d = std::env::temp_dir().join(format!("slean-lake-restored-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let (dst, hash_file) = (d.join("a.o"), d.join("a.o.hash"));
        let hash = || std::fs::read_to_string(&hash_file).ok();
        let one = crate::build::trace::of_bytes(b"one");
        std::fs::write(&dst, "one").unwrap();
        std::fs::write(&hash_file, format!("{one:016x}")).unwrap();
        // (nothing to copy: it ends in between)
        assert!(put_restored(&d.join("gone"), &dst, 1).is_err());
        assert_eq!(std::fs::read_to_string(&dst).unwrap(), "one");
        assert_eq!(hash(), None);
        let two = crate::build::trace::of_bytes(b"two");
        let cached = d.join(format!("{two:016x}.o"));
        std::fs::write(&cached, "two").unwrap();
        put_restored(&cached, &dst, two).unwrap();
        assert_eq!(std::fs::read_to_string(&dst).unwrap(), "two");
        assert_eq!(hash(), Some(format!("{two:016x}")));
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 031 FR18: a library linked with others is asked about once for each of them, not once for
    /// each way to reach it (64 libraries, each linked with the two before it), and is never loaded
    /// when one of them, however far below, was only in a downloaded archive.
    #[test]
    fn each_library_below_a_module_is_looked_at_once() {
        let dir = std::env::temp_dir().join(format!("slean-lake-lacks-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("lib")).unwrap();
        std::fs::write(dir.join(crate::build::archive::ARCHIVE_MARKER), "url\n").unwrap();
        std::fs::write(dir.join("lib/made0.so"), "").unwrap();
        let of = |tag: &str| {
            let mut libs: Vec<Obj> = Vec::new();
            for i in 0..64usize {
                let deps: Vec<Obj> = libs[i.saturating_sub(2)..].to_vec();
                libs.push(crate::build::common::dynlib(
                    LString::new(&format!("{tag}{i}")),
                    LString::new(&match i {
                        0 => dir.join(format!("lib/{tag}0.so")).display().to_string(),
                        _ => format!("/no/such/{tag}{i}.so"),
                    })
                    .into_obj(),
                    LArray::from_vec(deps).into_obj(),
                    true,
                ));
            }
            libs
        };
        // (the first of these is there, the first of those isn't)
        let (made, gone) = (of("made"), of("gone"));
        let mut archived = Archived::default();
        assert_eq!(archived.lacks(&made[63]), None);
        assert_eq!(archived.0.len(), 64);
        assert!(gone.iter().rev().all(|l| archived.lacks(l).is_some()));
        assert_eq!(archived.0.len(), 128);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
