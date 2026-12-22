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
use crate::build::register::ensure_job_rs;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::file_path::FilePathApi;
<<<<<<< branch
use lean_types::lean::environment::OLeanLevel;
use std::sync::{Arc, Mutex};
||||||| base
use std::sync::{Arc, Mutex};
=======
use slean_base::sync::{Arc, Mutex};
>>>>>>> main

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn eresult(tag: u8, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(tag, [a, s], 0).finish()
}

fn parts(r: Obj) -> Result<(Obj, Obj), Obj> {
    let c = r.ctor().expect("an EResult");
    if c.tag() == 0 {
        Ok((c.field(0).clone(), c.field(1).clone()))
    } else {
        Err(r)
    }
}

lean_obj::import! {
    /// `Task.map f t prio sync` (not kept alive).
    fn task_map_m(f: Obj, t: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_map_core";
    /// `Task.bind x f prio sync` (not kept alive).
    fn task_bind_m(x: Obj, f: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_bind_core";
}

/// A module's name, ordered by `Name.quickCmp` (equal exactly when the names are).
struct ModKey(Name);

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
struct SharedModKey(lean_obj::Shared<Name>);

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
        let key = SharedModKey(lean_obj::Shared::new(Name::cast_ref(field(m, 1)).clone()));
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
                    let name = slean_init::core_data::init::data::to_string::name::name_to_string(
                        Name::cast_ref(field(imp_s.get(), 1)).clone(),
                        true,
                    );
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

fn lib_of(m: &Obj) -> &Obj {
    field(m, 0)
}

fn lib_name(m: &Obj) -> Name {
    Name::cast_ref(field(lib_of(m), 1)).clone()
}

/// spec 015 FR21, FR78: those of `imps`, the precompiled imports of the module `m` (`None`: of a file
/// that is no module), whose native code Lake would load from their libraries' shared libraries, for
/// the libraries slean runs without one: `lean` runs their initializers, and their code as linked.
fn native_imports_of(m: Option<&Obj>, imps: &LArray<Obj>) -> Vec<Obj> {
    use crate::config::{lean_lib::should_precompile, module as md};
    let own = m.map(lib_name);
    let of_own = m.is_some_and(md::module_should_precompile);
    let of_every = m.is_some_and(md::module_should_precompile_imports);
    let wanted = |imp: &Obj| {
        let same = |own| lean_types::externs::init::prelude::name_beq(own, &lib_name(imp));
        match own.as_ref().is_some_and(same) {
            true => of_own,
            false => of_every || should_precompile(lib_of(imp)),
        }
    };
    imps.iter()
        .filter(|imp| {
            wanted(imp)
                && !crate::build::package::from_archive(&md::module_pkg(imp))
                && crate::build::native_precompile::native_lib(lib_of(imp))
        })
        .cloned()
        .collect()
}

/// Notes the modules `natives` as the native imports of the run whose setup is `setup`.
fn note_native_imports(setup: &str, natives: &[Obj]) {
    use crate::build::native_precompile::{native_import, set_native_imports};
    set_native_imports(setup, natives.iter().map(native_import).collect());
}

/// `Module.fetchImportLibs self imps precompileModules precompileImports`: for each other
/// library imported, once, its shared library when it (or every import) precompiles; for
/// modules of the module's own library, their dynlibs when its modules precompile. A library of
/// a package whose build directory came from a downloaded archive contributes none (spec 031
/// FR18: its IR runs in the interpreter and JIT; the archive's generated C is never compiled
/// into a library slean loads).
#[allow(clippy::too_many_arguments)]
/// spec 031 FR18: the job an importer gets for an import library of a package whose build directory
/// came from a downloaded archive: the library as Lake's job gives it (`Dynlib` of its path and
/// name) with the trace of its recorded hash (the `.hash` file Lake wrote beside it, which
/// unpacking keeps; its `.trace` file's modification time), so that importers' traces, the
/// archive's own modules' included, are Lake's and the archive's modules replay. Nothing is built,
/// and [`compute_module_deps`] leaves it out of the `lean` run's libraries ([`Archived`]).
/// `None` when no hash was recorded: the import contributes nothing (its importers' traces then
/// differ from Lake's, and they are built again).
fn archived_lib_job(
    kind: Obj,
    name: LString,
    file: lean_types::init::system::file_path::FilePath,
    plugin: bool,
) -> Option<Obj> {
    let path = file.to_string().as_str().to_string();
    let hash_file = format!("{path}.hash");
    // spec 031 FR117: a module whose pack holds its records (spec 017 FR60) reads them there.
    let text = match slean_pack::lake_traces::get(std::path::Path::new(&hash_file)) {
        Some(r) => String::from_utf8(r.data).ok()?,
        None => crate::plan::obs::read_to_string(hash_file).ok()?,
    };
    let hash = u64::from_str_radix(text.trim(), 16).ok()?;
    let trace_file =
        lean_types::init::system::file_path::FilePath::mk(LString::new(&format!("{path}.trace")));
    let mtime = crate::build::trace::get_file_m_time(&trace_file)
        .map(Value::into_obj)
        .unwrap_or_else(|_| crate::build::trace::mtime_zero());
    let trace = crate::build::trace::trace(
        file.to_string().clone(),
        crate::build::trace::no_inputs(),
        hash,
        mtime,
    );
    let lib = crate::build::common::dynlib(
        name.clone(),
        file.into_obj(),
        LArray::<Obj>::new().into_obj(),
        plugin,
    );
    let st = crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        trace,
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let r = Obj::new_ctor(0, [lib, st], 0).finish();
    Some(crate::build::job_basic::of_task(
        kind,
        lean_obj::LTask::pure(r).into_obj(),
        name,
    ))
}

/// spec 031 FR18: the libraries built from local sources whose native code needs an archive's,
/// which is never loaded: a module's library one of whose imports' libraries it was linked without
/// ([`module_rec_build_dynlib`]), a library's shared library some module of which imports an
/// archive's module ([`crate::build::library::lean_lib_rec_build_shared`]). By path.
static NEEDS_ARCHIVED: slean_base::sync::LazyLock<Mutex<std::collections::HashSet<String>>> =
    slean_base::sync::LazyLock::new(|| Mutex::new(std::collections::HashSet::new()));

/// spec 031 FR18: notes that the library at `file`, built from local sources, needs native code of
/// a package whose build directory came from a downloaded archive ([`Archived`]).
pub(crate) fn note_needs_archived(file: &lean_types::init::system::file_path::FilePath) {
    NEEDS_ARCHIVED
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(file.to_string().as_str().to_string());
}

/// spec 031 FR18: which `Dynlib`s are never loaded (`--load-dynlib`, `--plugin`), by path, as they
/// are asked for ([`Archived::has`]).
#[derive(Default)]
struct Archived(std::collections::HashMap<String, bool>);

impl Archived {
    /// Whether `lib` is never loaded: a library of a package whose build directory came from a
    /// downloaded archive, or one whose native code needs such a library's (its initializers call the
    /// archive's, which are not there: Duper's `Duper_Duper_Interface.so` failed on
    /// `initialize_auto_Auto_Tactic`), noted or through a library it was linked with; their modules'
    /// IR runs in the interpreter, as the archive's does. A library is looked at once, however many
    /// others were linked with it: 30 modules each importing the two before it reach the first in a
    /// million ways.
    fn has(&mut self, lib: &Obj) -> bool {
        let path = lean_types::init::system::file_path::FilePath::cast_ref(field(lib, 0));
        let path = path.to_string().as_str().to_string();
        if let Some(&known) = self.0.get(&path) {
            return known;
        }
        let archived = crate::build::archive::in_archive(std::path::Path::new(&path))
            || crate::build::native_precompile::never_loaded(&path)
            || NEEDS_ARCHIVED
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .contains(&path)
            || LArray::<Obj>::cast_ref(field(lib, 2))
                .iter()
                .any(|d| self.has(d));
        self.0.insert(path, archived);
        archived
    }
}

/// spec 031 FR18: whether one of `imps` belongs to a package whose build directory came from a
/// downloaded archive.
pub(crate) fn imports_archived(imps: &LArray<Obj>) -> bool {
    imps.iter()
        .any(|imp| crate::build::package::from_archive(&crate::config::module::module_pkg(imp)))
}

/// `Module.fetchImportLibs`: the import libraries of `this`'s imports. With `trace_archived`, an
/// import library of a package whose build directory came from a downloaded archive is the job
/// [`archived_lib_job`] (its recorded trace, nothing built or loaded: spec 031 FR18), else it is
/// left out (a module's own library, linked with them).
#[allow(clippy::too_many_arguments)]
pub fn module_fetch_import_libs_traced(
    this: &Obj,
    imps: &LArray<Obj>,
    precompile_modules: bool,
    precompile_imports: bool,
    trace_archived: bool,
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
        if crate::build::package::from_archive(&crate::config::module::module_pkg(imp)) {
            if trace_archived {
                let job = if lean_types::externs::init::prelude::name_beq(&own, &n) {
                    precompile_modules
                        .then(|| {
                            archived_lib_job(
                                DATA_KIND_DYNLIB_M.get().clone(),
                                crate::config::module::module_dynlib_name(imp.clone()),
                                crate::config::module::module_dynlib_file(imp.clone()),
                                true,
                            )
                        })
                        .flatten()
                } else if precompile_imports
                    || crate::config::lean_lib::should_precompile(lib_of(imp))
                {
                    let lib = lib_of(imp).clone();
                    archived_lib_job(
                        DATA_KIND_DYNLIB_M.get().clone(),
                        crate::config::lean_lib::lib_name(lib.clone()),
                        crate::config::lean_lib::shared_lib_file(lib.clone()),
                        crate::config::lean_lib::is_plugin(lib),
                    )
                } else {
                    None
                };
                jobs.extend(job);
            }
            if !lean_types::externs::init::prelude::name_beq(&own, &n) {
                libs.insert(ModKey(n));
            }
            continue;
        }
        if lean_types::externs::init::prelude::name_beq(&own, &n) {
            // spec 015 FR21: a pure-Lean library's modules run on slean's JIT/AOT, their dynlibs
            // never built or loaded (their recorded traces when Lake built them).
            if precompile_modules && crate::build::native_precompile::native_lib(lib_of(imp)) {
                let file = crate::config::module::module_dynlib_file(imp.clone());
                crate::build::native_precompile::note_never_loaded(file.to_string().as_str());
            } else if precompile_modules {
                match parts(build_info_fetch(
                    infos::module_dynlib(imp.clone()),
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    log,
                )) {
                    Ok((j, l)) => {
                        jobs.push(j);
                        log = l;
                    }
                    Err(r) => return r,
                }
            }
        } else if precompile_imports || crate::config::lean_lib::should_precompile(lib_of(imp)) {
            if crate::build::native_precompile::native_lib(lib_of(imp)) {
                // spec 015 FR21: the library's shared library is never built or loaded.
                let file = crate::config::lean_lib::shared_lib_file(lib_of(imp).clone());
                crate::build::native_precompile::note_never_loaded(file.to_string().as_str());
                libs.insert(ModKey(n));
                continue;
            }
            match parts(build_info_fetch(
                infos::lean_lib_shared(lib_of(imp).clone()),
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                log,
            )) {
                Ok((j, l)) => {
                    jobs.push(j);
                    log = l;
                }
                Err(r) => return r,
            }
            libs.insert(ModKey(n));
        }
    }
    eresult(0, LArray::from_vec(jobs).into_obj(), log)
}

/// [`module_fetch_import_libs_traced`] leaving archived libraries out: a module's own library
/// links with its import libraries, and an archive's are not there (spec 031 FR18).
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
    module_fetch_import_libs_traced(
        this,
        imps,
        precompile_modules,
        precompile_imports,
        false,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    )
}

/// `fetchImportLibs mods`: the shared libraries of the precompiled libraries among the modules'
/// libraries, once each, collected as "import dynlibs"; those of a package whose build directory
/// came from a downloaded archive as their recorded traces only ([`archived_lib_job`], spec 031
/// FR18).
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
    let mut libs = std::collections::BTreeSet::new();
    let mut jobs = Vec::new();
    let mut log = log;
    for imp in mods.iter() {
        let n = lib_name(imp);
        if libs.contains(&ModKey(n.clone())) {
            continue;
        }
        if crate::build::package::from_archive(&crate::config::module::module_pkg(imp)) {
            if crate::config::lean_lib::should_precompile(lib_of(imp)) {
                let lib = lib_of(imp).clone();
                jobs.extend(archived_lib_job(
                    DATA_KIND_DYNLIB_M.get().clone(),
                    crate::config::lean_lib::lib_name(lib.clone()),
                    crate::config::lean_lib::shared_lib_file(lib.clone()),
                    crate::config::lean_lib::is_plugin(lib),
                ));
            }
            libs.insert(ModKey(n));
            continue;
        }
        if crate::config::lean_lib::should_precompile(lib_of(imp)) {
            if crate::build::native_precompile::native_lib(lib_of(imp)) {
                // spec 015 FR21: the library's shared library is never built or loaded.
                let file = crate::config::lean_lib::shared_lib_file(lib_of(imp).clone());
                crate::build::native_precompile::note_never_loaded(file.to_string().as_str());
                libs.insert(ModKey(n));
                continue;
            }
            match parts(build_info_fetch(
                infos::lean_lib_shared(lib_of(imp).clone()),
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                log,
            )) {
                Ok((j, l)) => {
                    jobs.push(j);
                    log = l;
                }
                Err(r) => return r,
            }
            libs.insert(ModKey(n));
        }
    }
    let job = crate::build::job_monad::collect_array(
        &LArray::from_vec(jobs),
        LString::new("import dynlibs"),
    );
    eresult(0, job, log)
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

/// `computeModuleDeps impLibs externLibs dynlibs plugins`: the import libraries in load order,
/// plugins among them added to the plugins and the rest after the extern libraries and dynlibs;
/// on Linux and macOS, Lake's shared library first among the plugins when anything loads. A
/// `ModuleDeps` holds `[dynlibs, plugins]`; a `LakeInstall` holds `sharedDynlib` at field 4.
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
    let r = load_order(imp_libs, &mut log).map(|order| {
        let mut ds: Vec<Obj> = extern_libs.iter().cloned().collect();
        ds.extend(dynlibs.iter().cloned());
        let mut ps: Vec<Obj> = plugins.iter().cloned().collect();
        // spec 031 FR18: an archive's libraries are in importers' traces, never loaded.
        let mut archived = Archived::default();
        for lib in order.into_iter().filter(|l| !archived.has(l)) {
            if lib.ctor().expect("a Dynlib").u8(0) != 0 {
                ps.push(lib);
            } else {
                ds.push(lib);
            }
        }
        if (cfg!(target_os = "linux") || cfg!(target_os = "macos"))
            && !(ps.is_empty() && ds.is_empty())
        {
            let lake = field(field(field(ctx, 1), 0), 0);
            ps.insert(0, field(lake, 4).clone());
        }
        Obj::new_ctor(
            0,
            [
                LArray::from_vec(ds).into_obj(),
                LArray::from_vec(ps).into_obj(),
            ],
            0,
        )
        .finish()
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
    for imp in LArray::<Obj>::cast_ref(hc.field(0)).iter() {
        let imp_mod = Name::cast_ref(field(imp, 0)).clone();
        if lean_types::externs::init::prelude::name_beq(&mod_name, &imp_mod) {
            log.push(
                crate::util::elog::ERROR,
                &format!("{file}: module imports itself"),
            );
            let st = default_state();
            // `return .error`: the steps so far are dropped with `s`.
            pending.clear();
            s = job_of(
                lean_obj::LTask::pure(eresult(1, Nat::from_u64(0).into_obj(), st)).into_obj(),
            );
            continue;
        }
        let mods = crate::config::config_target::workspace_find_modules(imp_mod.clone(), &ws);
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
                    let im = slean_init::core_data::init::data::to_string::name::name_to_string(
                        imp_mod.clone(),
                        true,
                    );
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
            continue;
        }
        // spec 031 FR115: the build's modules this one waits on.
        crate::build::lake_workers::schedule::note_imports(
            &crate::build::actions::module_key(&mod_name),
            [crate::build::actions::module_key(&imp_mod)],
        );
        let imp_s = lean_obj::Shared::new(imp.clone());
        if n == 1 {
            let r = module_fetch_export_info(
                mods.get(0).expect("a module").clone(),
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                log.take(),
            );
            let c = r.ctor().expect("an EResult");
            log = crate::util::elog::Log::of(c.field(1).clone());
            if c.tag() != 0 {
                let pos = Nat::cast_ref(c.field(0)).to_u64().unwrap_or(0) as usize;
                return log.finish(Err(crate::util::elog::Failed(pos)));
            }
            // `s.zipWith (sync := true) (·.addImport nonModule imp ·) importJob`, one job for the
            // run of such steps ([`flush_imports`]).
            pending.push((imp.clone(), c.field(0).clone()));
        } else {
            s = flush_imports(s, &mut pending, non_module);
            let mut jobs = Vec::with_capacity(n);
            for m in mods.iter() {
                let r = module_fetch_export_info(
                    m.clone(),
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    log.take(),
                );
                let c = r.ctor().expect("an EResult");
                log = crate::util::elog::Log::of(c.field(1).clone());
                if c.tag() != 0 {
                    let pos = Nat::cast_ref(c.field(0)).to_u64().unwrap_or(0) as usize;
                    return log.finish(Err(crate::util::elog::Failed(pos)));
                }
                jobs.push(c.field(0).clone());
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
                        let im = slean_init::core_data::init::data::to_string::name::name_to_string(
                            Name::cast_ref(field(imp, 0)).clone(),
                            true,
                        );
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

fn mod_name_str(m: &Obj) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(
        Name::cast_ref(field(m, 1)).clone(),
        true,
    )
    .as_str()
    .to_string()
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

/// `computeModuleDeps` within a job's log.
fn module_deps(
    imp_libs: &LArray<Obj>,
    extern_libs: &LArray<Obj>,
    dynlibs: &LArray<Obj>,
    plugins: &LArray<Obj>,
    ctx: &Obj,
    log: &mut crate::util::elog::Log,
) -> Result<(Vec<Obj>, Vec<Obj>), crate::util::elog::Failed> {
    let order = load_order(imp_libs, log)?;
    let mut ds: Vec<Obj> = extern_libs.iter().cloned().collect();
    ds.extend(dynlibs.iter().cloned());
    let mut ps: Vec<Obj> = plugins.iter().cloned().collect();
    // spec 031 FR18: an archive's libraries are in importers' traces, never loaded.
    let mut archived = Archived::default();
    for lib in order.into_iter().filter(|l| !archived.has(l)) {
        if lib.ctor().expect("a Dynlib").u8(0) != 0 {
            ps.push(lib);
        } else {
            ds.push(lib);
        }
    }
    if (cfg!(target_os = "linux") || cfg!(target_os = "macos")) && !(ps.is_empty() && ds.is_empty())
    {
        let lake = field(field(field(ctx, 1), 0), 0);
        ps.insert(0, field(lake, 4).clone());
    }
    Ok((ds, ps))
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
        let n = slean_init::core_data::init::data::to_string::name::name_to_string(
            Name::cast_ref(n).clone(),
            true,
        );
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
            let p = field(&lib, 0).clone();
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
            let sp = crate::config::module::module_should_precompile(&m);
            let natives = native_imports_of(Some(&m), LArray::<Obj>::cast_ref(&pre_imps));
            let setup = crate::config::module::setup_file(m.clone());
            note_native_imports(setup.to_string().as_str(), &natives);
            let r = module_fetch_import_libs_traced(
                &m,
                LArray::<Obj>::cast_ref(&pre_imps),
                sp,
                spi,
                true,
                fetch.clone(),
                pkg,
                stack,
                store,
                ctx,
                log,
            );
            let (lib_jobs, mut log) = parts(r)?;
            let imp_libs_job = crate::build::job_monad::collect_array(
                LArray::<Obj>::cast_ref(&lib_jobs),
                LString::new("import dynlibs"),
            );
            let mut ext_jobs = Vec::new();
            if spi {
                for el in crate::config::config_target::extern_libs(p.clone()).iter() {
                    let (j, l) = fetch_j(infos::extern_lib_dynlib(el.clone()), log)?;
                    ext_jobs.push(j);
                    log = l;
                }
            }
            let ext_job = crate::build::job_monad::collect_array(
                &LArray::from_vec(ext_jobs),
                LString::new("package external libraries"),
            );
            let dk = DATA_KIND_DYNLIB_M.get().clone();
            let fetch_in = |targets: Obj, caption: &str, log: Obj| {
                parts(crate::build::target_fetch::target_array_fetch_in(
                    dk.clone(),
                    p.clone(),
                    targets,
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
                crate::config::module::module_dynlibs(m.clone()).into_obj(),
                "module dynlibs",
                log,
            )?;
            let (plug_job, log) = fetch_in(
                crate::config::module::module_plugins(m.clone()).into_obj(),
                "module plugins",
                log,
            )?;
            let job = pre_setup_chain(
                m.clone(),
                extra_job,
                input_job,
                info_job,
                imp_libs_job,
                ext_job,
                dyn_job,
                plug_job,
                &fetch,
                pkg,
                stack,
                store,
                ctx,
            );
            // (as Lake leaves the libraries out of a platform-independent module's trace)
            let independent = crate::config::module::module_platform_independent(&m)
                .get()
                .is_some_and(|b| lean_types::containers::BoxedApi::get(b));
            if natives.is_empty() || independent {
                return Ok(eresult(0, job, log));
            }
            let job = with_native_code(job, natives, &fetch, pkg, stack, store, ctx);
            Ok(eresult(0, job, log))
        };
        run().unwrap_or_else(|r| r)
    })
}

/// spec 015 FR76: the pre-setup `job` of a module with the native imports `natives`: their names
/// and code are in the module's trace, where Lake has the shared libraries it loads. An import's
/// code is all its artifacts and its imports' (`allArtsTrace`, `legacyTransTrace`), those the
/// module does not import itself too: its initializers, and what they register, run from them.
fn with_native_code(
    job: Obj,
    natives: Vec<Obj>,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
) -> Obj {
    let natives: Vec<_> = natives.into_iter().map(lean_obj::Shared::new).collect();
    let body = move |jm: &mut crate::build::job_m::JobM<'_>, pre: Obj, _: &LOption<Obj>| {
        let mut code = nil_t("native imports");
        for imp in &natives {
            // (complete already: the module's import information waited for it)
            let info = jm.fetch_info(infos::module_meta_export_info(imp.get().clone()))?;
            let info = jm.await_job(info)?;
            let name = ir_name(Name::cast_ref(field(imp.get(), 1)));
            let name = slean_ir::fileenv::module_key_of(&name);
            code = tmix(code, of_hash(string_hash(&name), &name));
            code = tmix(code, field(&info, 4).clone());
            code = tmix(code, field(&info, 7).clone());
        }
        let code = crate::build::trace::without_inputs(code);
        let trace = tmix(field(&pre, 0).clone(), code);
        let mut pre = pre;
        pre.make_mut().expect("a ModulePreSetup").set(0, trace);
        Ok(pre)
    };
    crate::build::common::map_job_kind_sync(
        Obj::boxed(0),
        job,
        body,
        false,
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        &nil_t("<nil>"),
    )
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
                        let j = crate::build::common::map_job_kind_sync(
                            Obj::boxed(0),
                            plug_j.get().clone(),
                            body,
                            false,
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
    let name = slean_init::core_data::init::data::to_string::name::name_to_string(
        Name::cast_ref(field(m, 1)).clone(),
        true,
    );
    // `setTraceCaption`.
    let t = with_caption(jm.trace().clone(), name.as_str());
    jm.set_trace(t);
    let lib_trace = with_caption(lib_trace, "libs");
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
    let (ds, ps) = module_deps(
        LArray::<Obj>::cast_ref(imp_libs),
        LArray::<Obj>::cast_ref(ext_libs),
        LArray::<Obj>::cast_ref(dynlibs),
        LArray::<Obj>::cast_ref(plugins),
        jm.ctx,
        &mut jm.log,
    )?;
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
            let s = s.as_str();
            let shown = if s.starts_with('(')
                || s.starts_with('[')
                || s.starts_with('{')
                || s.starts_with("#[")
                || !s.chars().any(char::is_whitespace)
            {
                s.to_string()
            } else {
                format!("({s})")
            };
            (
                crate::build::trace::mix(string_hash(s), 13),
                format!("(some {shown})"),
            )
        }
    };
    jm.add_trace(of_hash(
        of_hashable(id_hash),
        &format!("Package.id?: {id_str}"),
    ));
    let args = crate::config::module::module_lean_args(m);
    let args: Vec<String> = args.iter().map(|s| s.as_str().to_string()).collect();
    crate::build::common::add_pure_strings_trace(jm, &args, "Module.leanArgs");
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

/// `arts.toArrays[0]?.bind (·[i]?)` is present.
fn olean_part(arts: &Obj, i: usize) -> bool {
    LArray::<Obj>::cast_ref(arts)
        .get(0)
        .is_some_and(|a| LArray::<Obj>::cast_ref(a).get(i).is_some())
}

struct Entry {
    m: Obj,
    import_all: bool,
    needs_meta: bool,
}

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

/// `fetchTransImportArts.enqueue importAll needsMeta input q` (v4.37): the input's resolved
/// imports, right to left, that are reachable (exported, or under `import all`), needed as meta,
/// or loaded at a level above `.exported` (whose loads include every transitive import's IR).
fn enqueue(level: OLeanLevel, import_all: bool, needs_meta: bool, input: &Obj, q: &mut Vec<Entry>) {
    for imp in LArray::<Obj>::cast_ref(field(input, 3))
        .iter()
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
    {
        let Some(m) = LOption::<Obj>::cast_ref(field(imp, 1)).get() else {
            continue;
        };
        let ic = field(imp, 0).ctor().expect("an Import");
        let (imp_all, exported, is_meta) = (ic.u8(0) != 0, ic.u8(1) != 0, ic.u8(2) != 0);
        let reachable = import_all || exported;
        let all = level == OLeanLevel::Private || (import_all && imp_all);
        let meta = needs_meta || (reachable && is_meta);
        if reachable || meta || level != OLeanLevel::Exported {
            q.push(Entry {
                m: m.clone(),
                import_all: all,
                needs_meta: meta,
            });
        }
    }
}

/// `fetchTransImportArts directImports directArts level` within a port (v4.37): the direct
/// artifacts extended with the import artifacts of every transitive import Lean loads at
/// `level` (all of them under `import all` or when already private), meta and all visits tracked
/// apart. Jobs come from a snapshot of the build store taken first (`getBuildStore`), else
/// through the index (`BuildStore.fetch`).
#[allow(clippy::too_many_arguments)]
fn trans_import_arts(
    direct_imports: &LArray<Obj>,
    direct_arts: Obj,
    level: OLeanLevel,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Result<(Obj, Obj), Obj> {
    let snap = crate::build::store::get(store).into_obj();
    let fetch_await_m = |info: Obj, log: Obj| -> Result<(Obj, Obj), Obj> {
        let (job, log) = parts(snap_fetch(&snap, info, fetch, pkg, stack, store, ctx, log))?;
        parts(crate::build::job_monad::job_await(job, log))
    };
    let mut q = Vec::new();
    let mut log = log;
    for imp in direct_imports.iter().collect::<Vec<_>>().into_iter().rev() {
        let Some(m) = LOption::<Obj>::cast_ref(field(imp, 1)).get().cloned() else {
            continue;
        };
        let (input, l) = fetch_await_m(infos::input(m), log)?;
        log = l;
        let ic = field(imp, 0).ctor().expect("an Import");
        let import_all = level == OLeanLevel::Private || ic.u8(0) != 0;
        enqueue(level, import_all, ic.u8(2) != 0, &input, &mut q);
    }
    let cmp = |a: &Obj, b: &Obj| {
        slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
    };
    let mut s = direct_arts;
    let mut all_visited = std::collections::BTreeSet::new();
    let mut meta_visited = std::collections::BTreeSet::new();
    while let Some(Entry {
        m,
        import_all,
        needs_meta,
    }) = q.pop()
    {
        let name = Name::cast_ref(field(&m, 1)).clone();
        let do_all = import_all && !all_visited.contains(&ModKey(name.clone()));
        let do_meta = needs_meta && !meta_visited.contains(&ModKey(name.clone()));
        let existing = slean_rt::containers::tree_map::raw::get_entry(&cmp, &s, name.as_obj())
            .map(|(_, v)| v.clone());
        if let Some(arts) = &existing {
            if !(olean_part(arts, 1) && (do_all || do_meta)) {
                continue;
            }
        }
        if import_all {
            all_visited.insert(ModKey(name.clone()));
        }
        if needs_meta {
            meta_visited.insert(ModKey(name.clone()));
        }
        let want_all = all_visited.contains(&ModKey(name.clone()))
            || existing.as_ref().is_some_and(|a| olean_part(a, 2));
        let (info, l) = fetch_await_m(infos::module_meta_export_info(m.clone()), log)?;
        let arts = if want_all {
            field(&info, 3).clone()
        } else {
            field(field(&info, 0), 1).clone()
        };
        s = slean_rt::containers::tree_map::raw::insert(&cmp, s, name.into_obj(), arts);
        let (input, l) = fetch_await_m(infos::input(m.clone()), l)?;
        log = l;
        enqueue(level, import_all, needs_meta, &input, &mut q);
    }
    Ok((s, log))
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
        Ok((s, log)) => eresult(0, s, log),
        Err(r) => r,
    }
}

/// `mkModuleSetup mod presetup` within a job: the module's name, `isModule`, package id, the
/// transitive import artifacts, its dynlib and plugin paths and options. A `ModuleSetup` holds
/// `[name, package?, imports?, importArts, dynlibs, plugins, options]` and the byte `isModule`.
fn module_setup_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
) -> Result<Obj, crate::util::elog::Failed> {
    let pc = presetup.ctor().expect("a ModulePreSetup");
    let is_module = pc.u8(0) != 0;
    let r = trans_import_arts(
        LArray::<Obj>::cast_ref(pc.field(4)),
        pc.field(5).clone(),
        import_level(is_module, false),
        fetch,
        pkg,
        stack,
        store,
        jm.ctx,
        jm.log.take(),
    );
    let (arts, log) = match r {
        Ok(p) => p,
        Err(e) => {
            let c = e.ctor().expect("an EResult");
            jm.log = crate::util::elog::Log::of(c.field(1).clone());
            return Err(crate::util::elog::Failed(
                Nat::cast_ref(c.field(0)).to_u64().unwrap_or(0) as usize,
            ));
        }
    };
    jm.log = crate::util::elog::Log::of(log);
    let p = field(field(m, 0), 0);
    let path_of = |a: &Obj| field(a, 0).clone();
    // `ModuleSetup.plugins` holds `Plugin`s (`[path, initFn?]`, `Plugin.ofFilePath`).
    let plugins = || {
        let ds = LArray::<Obj>::cast_ref(pc.field(6)).iter();
        LArray::from_vec(
            ds.map(|d| Obj::new_ctor(0, [path_of(d), Obj::boxed(0)], 0).finish())
                .collect(),
        )
        .into_obj()
    };
    let paths = |i: usize| {
        LArray::from_vec(
            LArray::<Obj>::cast_ref(pc.field(i))
                .iter()
                .map(path_of)
                .collect(),
        )
        .into_obj()
    };
    Ok(Obj::new_ctor(
        0,
        [
            field(m, 1).clone(),
            crate::config::package::id_q(p.clone()).into_obj(),
            Obj::boxed(0),
            arts,
            paths(7),
            plugins(),
            pc.field(8).clone(),
        ],
        1,
    )
    .u8(0, u8::from(is_module))
    .finish())
}

/// `Lake.mkModuleSetup mod presetup` (v4.37: the import artifacts at `importLevel isModule
/// (inServer := false)`).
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
    let pc = presetup.ctor().expect("a ModulePreSetup");
    let is_module = pc.u8(0) != 0;
    match trans_import_arts(
        LArray::<Obj>::cast_ref(pc.field(4)),
        pc.field(5).clone(),
        import_level(is_module, false),
        &fetch,
        pkg,
        stack,
        store,
        ctx,
        log,
    ) {
        Ok((arts, log)) => {
            let p = field(field(&m, 0), 0);
            let path_of = |a: &Obj| field(a, 0).clone();
            // `ModuleSetup.plugins` holds `Plugin`s (`[path, initFn?]`, `Plugin.ofFilePath`).
            let plugins = || {
                let ds = LArray::<Obj>::cast_ref(pc.field(6)).iter();
                LArray::from_vec(
                    ds.map(|d| Obj::new_ctor(0, [path_of(d), Obj::boxed(0)], 0).finish())
                        .collect(),
                )
                .into_obj()
            };
            let paths = |i: usize| {
                LArray::from_vec(
                    LArray::<Obj>::cast_ref(pc.field(i))
                        .iter()
                        .map(path_of)
                        .collect(),
                )
                .into_obj()
            };
            let setup = Obj::new_ctor(
                0,
                [
                    field(&m, 1).clone(),
                    crate::config::package::id_q(p.clone()).into_obj(),
                    Obj::boxed(0),
                    arts,
                    paths(7),
                    plugins(),
                    pc.field(8).clone(),
                ],
                1,
            )
            .u8(0, u8::from(is_module))
            .finish();
            eresult(0, setup, log)
        }
        Err(r) => r,
    }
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
        lean_types::lean::data::json::basic::Json::cast_ref(data).clone(),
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
        return cache_native_artifacts_in(jm, m, is_module, use_local, postpones);
    }
    use crate::config::module as md;
    let cache = jm.lake_cache();
    let save = |jm: &mut crate::build::job_m::JobM<'_>,
                file: lean_types::init::system::file_path::FilePath,
                ext: &str| {
        jm.log.io(crate::build::common::save_artifact_in(
            cache.clone(),
            &file,
            LString::new(ext),
            false,
            false,
            use_local,
        ))
    };
    let olean = save(jm, md::olean_file(m.clone()), "olean")?;
    let opt = |jm: &mut crate::build::job_m::JobM<'_>,
               c: bool,
               file: lean_types::init::system::file_path::FilePath,
               ext: &str|
     -> Result<Obj, crate::util::elog::Failed> {
        if c {
            Ok(LOption::some(save(jm, file, ext)?).into_obj())
        } else {
            Ok(Obj::boxed(0))
        }
    };
    let server = opt(
        jm,
        is_module,
        md::olean_server_file(m.clone()),
        "olean.server",
    )?;
    let private = opt(
        jm,
        is_module,
        md::olean_private_file(m.clone()),
        "olean.private",
    )?;
    let ir_sig = opt(
        jm,
        is_module && !postpones,
        md::ir_sig_file(m.clone()),
        "ir.sig",
    )?;
    let ir = opt(jm, is_module && !postpones, md::ir_file(m.clone()), "ir")?;
    let ilean = save(jm, md::ilean_file(m.clone()), "ilean")?;
    let c = opt(
        jm,
        eager_c(is_module, postpones),
        md::c_file(m.clone()),
        "c",
    )?;
    let bc = opt(jm, has_llvm(), md::module_bc_file(m.clone()), "bc")?;
    let ltar_file = md::module_ltar_file(m.clone());
    let has_ltar = slean_init::system::init::system::io::path_exists(&ltar_file);
    let ltar = opt(jm, has_ltar, ltar_file, "ltar")?;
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
    let c = r.ctor().expect("an EResult");
    jm.log = crate::util::elog::Log::of(c.field(1).clone());
    if c.tag() == 0 {
        Ok(c.field(0).clone())
    } else {
        Err(crate::util::elog::Failed(
            Nat::cast_ref(c.field(0)).to_u64().unwrap_or(0) as usize,
        ))
    }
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
    let r = (|| {
        let ilean = restore_in(
            &mut jm,
            crate::config::module::ilean_file(m.clone()),
            field(&cached, 3).clone(),
        )?;
        let mut c = cached.clone();
        c.make_mut().expect("a ModuleOutputArtifacts").set(3, ilean);
        Ok(c)
    })();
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
    use crate::config::module as md;
    let mut jm = crate::build::job_m::JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = (|| {
        let c = cached.ctor().expect("a ModuleOutputArtifacts");
        let mut f: Vec<Obj> = (0..9).map(|i| c.field(i).clone()).collect();
        let files: [lean_types::init::system::file_path::FilePath; 9] = [
            md::olean_file(m.clone()),
            md::olean_server_file(m.clone()),
            md::olean_private_file(m.clone()),
            md::ilean_file(m.clone()),
            md::ir_sig_file(m.clone()),
            md::ir_file(m.clone()),
            md::c_file(m.clone()),
            md::module_bc_file(m.clone()),
            md::module_ltar_file(m.clone()),
        ];
        // The original's order: olean, oleanServer?, oleanPrivate?, ilean, irSig?, ir?, c?, bc?,
        // ltar?; olean and ilean always, the rest when present.
        for (i, file) in files.into_iter().enumerate() {
            if i == 0 || i == 3 {
                f[i] = restore_in(&mut jm, file, f[i].clone())?;
            } else if let Some(a) = LOption::<Obj>::cast_ref(&f[i]).get().cloned() {
                f[i] = LOption::some(restore_in(&mut jm, file, a)?).into_obj();
            }
        }
        let arr: [Obj; 9] = std::array::from_fn(|i| f[i].clone());
        Ok(Obj::new_ctor(0, arr, 1).u8(0, c.u8(0)).finish())
    })();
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
        use crate::config::module as md;
        let ir_sig = crate::build::common::compute_artifact_in(
            &mut jm,
            &md::ir_sig_file(m.clone()),
            &LString::new("ir.sig"),
            false,
        )?;
        let ir = crate::build::common::compute_artifact_in(
            &mut jm,
            &md::ir_file(m.clone()),
            &LString::new("ir"),
            false,
        )?;
        let c = crate::build::common::compute_artifact_in(
            &mut jm,
            &md::c_file(m.clone()),
            &LString::new("c"),
            false,
        )?;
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
/// Lean options (its object 8, through `LeanOptions.toOptions`), else the option's default
/// (`Lean.Option.get` at `KVMap.instValueBool`: a value that is not a Boolean reads as the
/// default). Always `false` in <= v4.35 where `compiler.postponeCompile` did not exist.
#[lean_obj::lean_export(
    "_private.Lake.Build.Module.0.Lake.ModulePreSetup.postponeCompile",
    boxed
)]
pub fn presetup_postpone_compile(p: Obj) -> bool {
    {
        let opts =
            slean_lean::data::util::lean_options::to_options(Value::from_obj(field(&p, 8).clone()));
        let opt = crate::config::module::POSTPONE_COMPILE.get().as_obj();
        let o = opt.ctor().expect("a Lean.Option");
        slean_lean::data::data::options::get_bool(
            &opts,
            Name::cast_ref(o.field(0)),
            o.field(1).unbox() == Some(1),
        )
    }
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
    use crate::config::module as md;
    if let Some((held, name, _)) = crate::build::native_slean::held(m) {
        // spec 017 DEC-12: up to date in its pack, whatever build of stock Lake's failed on it since.
        let olean = md::olean_file(m.clone());
        let olean = olean.to_string();
        slean_pack::held::settle(std::path::Path::new(olean.as_str()), held.path())
            .map_err(|e| jm.log.error(&format!("{}: {e}", olean.as_str())))?;
        return native_artifacts_in(jm, m, is_module, skip_ir, &held, &name);
    }
    let comp = |jm: &mut crate::build::job_m::JobM<'_>,
                f: lean_types::init::system::file_path::FilePath,
                ext: &str| {
        crate::build::common::compute_artifact_in(jm, &f, &LString::new(ext), false)
    };
    let opt = |jm: &mut crate::build::job_m::JobM<'_>,
               c: bool,
               f: lean_types::init::system::file_path::FilePath,
               ext: &str|
     -> Result<Obj, crate::util::elog::Failed> {
        if c {
            Ok(LOption::some(crate::build::common::compute_artifact_in(
                jm,
                &f,
                &LString::new(ext),
                false,
            )?)
            .into_obj())
        } else {
            Ok(Obj::boxed(0))
        }
    };
    let olean = comp(jm, md::olean_file(m.clone()), "olean")?;
    let server = opt(
        jm,
        is_module,
        md::olean_server_file(m.clone()),
        "olean.server",
    )?;
    let private = opt(
        jm,
        is_module,
        md::olean_private_file(m.clone()),
        "olean.private",
    )?;
    let ilean = comp(jm, md::ilean_file(m.clone()), "ilean")?;
    let ir_sig = opt(
        jm,
        is_module && !skip_ir,
        md::ir_sig_file(m.clone()),
        "ir.sig",
    )?;
    let ir = opt(jm, is_module && !skip_ir, md::ir_file(m.clone()), "ir")?;
    let c = opt(jm, eager_c(is_module, skip_ir), md::c_file(m.clone()), "c")?;
    let bc = opt(jm, has_llvm(), md::module_bc_file(m.clone()), "bc")?;
    let ltar_file = md::module_ltar_file(m.clone());
    let has_ltar = slean_init::system::init::system::io::path_exists(&ltar_file);
    let ltar = opt(jm, has_ltar, ltar_file, "ltar")?;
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
    use lean_types::init::system::io_error::ErrorView;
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

/// `Module.buildLean mod presetup` within a job: a build action over the job's trace and the
/// module's trace file that writes the module setup, clears the old outputs (and their hashes),
/// compiles the module with `lean` (the weak then regular Lean arguments, the workspace's
/// Lean path), fails if the source changed since the pre-setup read it (v4.37), and computes the
/// new artifacts.
fn build_lean_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    let dep_trace = jm.trace().clone();
    let trace_file = crate::config::module::trace_file(m.clone());
    let (ms, ps) = (
        lean_obj::Shared::new(m.clone()),
        lean_obj::Shared::new(presetup.clone()),
    );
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
            let pc = presetup.ctor().expect("a ModulePreSetup");
            let mut largs: Vec<Obj> = crate::config::module::module_weak_lean_args(m.clone())
                .iter()
                .map(|s| s.clone().into_obj())
                .collect();
            largs.extend(
                crate::config::module::module_lean_args(m)
                    .iter()
                    .map(|s| s.clone().into_obj()),
            );
            let src = lean_types::init::system::file_path::FilePath::cast_ref(pc.field(3)).clone();
            let pkg_dir = lean_types::init::system::file_path::FilePath::cast_ref(field(
                field(field(m, 0), 0),
                4,
            ))
            .clone();
            let rel = crate::util::file_path::rel_path_from_port(&pkg_dir, src.clone());
            let (f, st, sto) = jm.fetch_ctx();
            let setup =
                module_setup_in(&mut jm, m, presetup, &f, &pkg_q, &st, Store::cast_ref(&sto))?;
            let arts =
                crate::build::module_misc::mk_artifacts(m.clone(), src.clone(), pc.u8(0) != 0);
            // v4.37: `clearOutputArtifacts` clears the output hashes itself.
            jm.log
                .io(crate::build::module_misc::clear_output_artifacts(m.clone()))?;
            let ws = field(jm.ctx, 1).clone();
            let lean_path = crate::config::workspace::lean_path(&ws);
            let lean = lean_types::init::system::file_path::FilePath::cast_ref(field(
                &field(field(&ws, 0), 1).clone(),
                7,
            ))
            .clone();
            let log = jm.log.take();
<<<<<<< branch
            let r = crate::build::path_free::observing_in(observe, || {
                crate::build::actions::compile_lean_module(
                    src.clone(),
                    rel,
                    lean_types::lean::setup::ModuleSetup::from_obj(setup.clone()),
                    crate::config::module::setup_file(m.clone()),
                    lean_types::lean::setup::ModuleArtifacts::from_obj(arts.into_obj()),
                    LArray::from_vec(largs.into_iter().map(LString::from_obj).collect()),
                    lean_path,
                    lean,
                    log,
                )
            });

||||||| base
            let r = crate::build::path_free::observing_in(observe, || {
                crate::build::actions::compile_lean_module(
                    src,
                    rel,
                    lean_types::lean::setup::ModuleSetup::from_obj(setup.clone()),
                    crate::config::module::setup_file(m.clone()),
                    lean_types::lean::setup::ModuleArtifacts::from_obj(arts.into_obj()),
                    LArray::from_vec(largs.into_iter().map(LString::from_obj).collect()),
                    lean_path,
                    lean,
                    log,
                )
            });
=======
            let r = crate::build::actions::compile_lean_module(
                src,
                rel,
                lean_types::lean::setup::ModuleSetup::from_obj(setup.clone()),
                crate::config::module::setup_file(m.clone()),
                lean_types::lean::setup::ModuleArtifacts::from_obj(arts.into_obj()),
                LArray::from_vec(largs.into_iter().map(LString::from_obj).collect()),
                lean_path,
                lean,
                log,
            );
>>>>>>> main
            let c = r.ctor().expect("an EResult");
            jm.log = crate::util::elog::Log::of(c.field(1).clone());
            if c.tag() != 0 {
                return Err(crate::util::elog::Failed(
                    Nat::cast_ref(c.field(0)).to_u64().unwrap_or(0) as usize,
                ));
            }
            // v4.37: a source modified since the pre-setup read it fails the build
            // (`presetup.srcMTime`, `ModulePreSetup` field 2).
            {
                use lean_types::init::system::io::{SystemTime, SystemTimeApi};
                let now = jm.log.io(crate::build::trace::get_file_m_time(&src))?;
                let old = SystemTime::cast_ref(pc.field(2));
                if (old.sec(), old.nsec()) != (now.sec(), now.nsec()) {
                    return Err(jm.log.error(&format!(
                        "module source file:\n   {}\nchanged since build began; rerun the build",
                        src.to_string().as_str()
                    )));
                }
            }
            let is_module = setup.ctor().expect("a ModuleSetup").u8(0) != 0;
            let postpone = presetup_postpone_compile_m(presetup.clone()) != 0;
            compute_artifacts_in(&mut jm, m, is_module, postpone)
        })();
        jm.finish(r)
    })
    .into_obj();
    let descr_json = |a: &Obj| {
        lean_types::lean::data::json::basic::Json::from_obj(module_output_descrs_to_json_m(
            crate::build::module_artifacts::descrs(a.clone()),
        ))
    };
    crate::build::common::build_action_in(
        jm,
        &descr_json,
        &dep_trace,
        &trace_file,
        &body,
        crate::build::job_m::BUILD,
    )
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
    let r = build_lean_in(&mut jm, &m, &presetup);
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
    let c = r.ctor().expect("an EResult");
    jm.log = crate::util::elog::Log::of(c.field(1).clone());
    if c.tag() == 0 {
        Ok(())
    } else {
        Err(crate::util::elog::Failed(
            Nat::cast_ref(c.field(0)).to_u64().unwrap_or(0) as usize,
        ))
    }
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
    run_proc(jm, cmd, args, Some(input))?;
    // spec 031 FR117, FR118: the trace leantar wrote as a file goes to the restored `.slean`, which
    // holds the module's records (or holds it already); the `.ilean` it wrote is removed when the
    // restored `.slean` holds the module's.
    let lib = std::path::PathBuf::from(path_s(&md::module_lean_lib_dir(m.clone())));
    let trace = lib.join(md::module_file_name(&LString::new("trace"), m).as_str());
    if slean_pack::lake_traces::held(&trace)
        && let Ok(bytes) = std::fs::read(&trace)
    {
        if slean_pack::lake_traces::get(&trace).is_none() {
            slean_pack::lake_traces::put(&trace, &bytes);
        } else {
            crate::plan::obs::mutate("remove", &trace);
            let _ = std::fs::remove_file(&trace);
        }
    }
    let ilean = lib.join(md::module_file_name(&LString::new("ilean"), m).as_str());
    if ilean.exists() && slean_pack::ilean::held(&ilean) {
        crate::plan::obs::mutate("remove", &ilean);
        let _ = std::fs::remove_file(&ilean);
    }
    Ok(())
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

/// `restoreArtifact file art` within a job (not executable).
fn restore_art(
    jm: &mut crate::build::job_m::JobM<'_>,
    file: lean_types::init::system::file_path::FilePath,
    art: Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    restore_in(jm, file, art)
}

enum FetchState {
    Complete(Obj),
    Incomplete(Obj, Option<Obj>),
}

fn descrs_json(arts: &Obj) -> lean_types::lean::data::json::basic::Json {
    lean_types::lean::data::json::basic::Json::from_obj(module_output_descrs_to_json_m(
        crate::build::module_artifacts::descrs(arts.clone()),
    ))
}

fn write_outputs(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    input_hash: u64,
    arts: &Obj,
) -> Result<(), crate::util::elog::Failed> {
    let p = field(field(m, 0), 0);
    let cache = jm.lake_cache();
    let scope = crate::config::package::cache_scope(p.clone());
    jm.log.io(crate::config::cache::write_outputs_core(
        cache,
        scope,
        input_hash,
        descrs_json(arts),
        LOption::none(),
        LOption::none(),
        true,
    ))
}

/// spec 017 FR45, spec 031 FR60 (DIFFERENCES.md: Lake's artifact cache holds `.slean` files):
/// `cacheOutputArtifacts` for a module held natively. Its artifacts are computed as without the
/// cache (its parts name its `.slean`); when that file is its own, its `.ilean`, C, bitcode and
/// archive files are saved as Lake saves them, and the `.slean` in the cache's artifact directory
/// under the hashes of all it holds, those the module's record lists
/// ([`crate::build::native_slean::cached_file`]). A module held in a store (a CDN install's) is not
/// saved.
fn cache_native_artifacts_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    is_module: bool,
    use_local: bool,
    postpones: bool,
) -> Result<Obj, crate::util::elog::Failed> {
    use crate::config::module as md;
    let mut arts = compute_artifacts_in(jm, m, is_module, postpones)?;
    let Some(own) = crate::build::native_slean::own_file(m) else {
        return Ok(arts);
    };
    let cache = jm.lake_cache();
    let save = |jm: &mut crate::build::job_m::JobM<'_>,
                file: lean_types::init::system::file_path::FilePath,
                ext: &str| {
        jm.log.io(crate::build::common::save_artifact_in(
            cache.clone(),
            &file,
            LString::new(ext),
            false,
            false,
            use_local,
        ))
    };
    let ilean = save(jm, md::ilean_file(m.clone()), "ilean")?;
    let c = if eager_c(is_module, postpones) {
        Some(save(jm, md::c_file(m.clone()), "c")?)
    } else {
        None
    };
    let bc = if has_llvm() {
        Some(save(jm, md::module_bc_file(m.clone()), "bc")?)
    } else {
        None
    };
    let ltar_file = md::module_ltar_file(m.clone());
    let ltar = if slean_init::system::init::system::io::path_exists(&ltar_file) {
        Some(save(jm, ltar_file, "ltar")?)
    } else {
        None
    };
    let mut a = arts.make_mut().expect("a ModuleOutputArtifacts");
    a.set(3, ilean);
    for (i, v) in [(6, c), (7, bc), (8, ltar)] {
        if let Some(v) = v {
            a.set(i, LOption::some(v).into_obj());
        }
    }
    let dir = artifact_dir_of(cache);
    let module = json_value(&descrs_json(&arts))
        .and_then(|outputs| ModuleHash::of_outputs(&outputs))
        .expect("a module's outputs name all its parts");
    let cached = crate::build::native_slean::cached_file(&dir, &module);
    if !crate::plan::obs::is_file(&cached) {
        crate::plan::obs::mutate("write", &cached);
        slean_base::replace::replace_with(&cached, |part| std::fs::copy(&own, part).map(|_| ()))
            .map_err(|e| {
                jm.log
                    .error(&format!("failed to cache artifact {}: {e}", own.display()))
            })?;
    }
    Ok(arts)
}

/// The artifact directory of the Lake cache `cache`.
fn artifact_dir_of(cache: Obj) -> std::path::PathBuf {
    std::path::PathBuf::from(
        crate::config::cache::artifact_dir(cache)
            .to_string()
            .as_str(),
    )
}

/// Lean's `Json` object `j`, as serde's.
fn json_value(j: &lean_types::lean::data::json::basic::Json) -> Option<serde_json::Value> {
    let text = slean_lean::data::data::json::compress(j.clone());
    serde_json::from_str::<serde_json::Value>(text.as_str())
        .ok()
        .filter(serde_json::Value::is_object)
}

/// spec 017 FR45: [`fetch_from_cache`] for a module whose cache entry holds its `.slean`
/// ([`cache_native_artifacts_in`]): the outputs this input recorded (the saved trace's, else the
/// cache's), whose parts' hashes name the cached `.slean`; the log replayed or the fetch trace
/// written, as Lake restores; then the `.slean` and the other recorded files copied into the
/// build directory (a native module is read where its library directory holds it, so restored in
/// full) and the artifacts computed. `None` when the entry holds no `.slean` (stock Lake's `.olean`
/// files, which Lake's own restore copies and native mode reads) or a recorded file is missing.
fn restore_native_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    saved: &Obj,
    input_hash: u64,
    p: &Obj,
) -> Result<Option<FetchState>, crate::util::elog::Failed> {
    use crate::config::module as md;
    use lean_types::lean::data::json::basic::Json;
    let recorded = saved.ctor().filter(|c| c.tag() == 2).and_then(|c| {
        let data = c.field(0).ctor().expect("a BuildMetadata");
        if data.u64(0) == input_hash {
            LOption::<Json>::cast_ref(data.field(1)).get().cloned()
        } else {
            None
        }
    });
    let cache = jm.lake_cache();
    let out = match recorded {
        Some(o) => o,
        None => {
            let scope = crate::config::package::cache_scope(p.clone());
            // spec 031 FR128: a `.slean` is only in an entry of this build's own.
            let (f, true) = crate::config::cache::last_entry(&cache, &scope, input_hash) else {
                return Ok(None);
            };
            let Ok(text) = crate::plan::obs::read_to_string(f.to_string().as_str()) else {
                return Ok(None);
            };
            let Some(data) = serde_json::from_str::<serde_json::Value>(&text)
                .ok()
                .and_then(|v| v.get("data").cloned())
            else {
                return Ok(None);
            };
            match slean_lean::data::data::json_parse::parse(LString::new(&data.to_string())).view()
            {
                lean_types::init::prelude::ExceptView::Ok { a0 } => a0.clone(),
                lean_types::init::prelude::ExceptView::Error { .. } => return Ok(None),
            }
        }
    };
    let Some(v) = json_value(&out) else {
        return Ok(None);
    };
    let dir = artifact_dir_of(cache);
    let fp = |f: lean_types::init::system::file_path::FilePath| {
        std::path::PathBuf::from(f.to_string().as_str())
    };
    let Some(cached) = ModuleHash::of_outputs(&v)
        .map(|module| crate::build::native_slean::cached_file(&dir, &module))
        .filter(|f| crate::plan::obs::is_file(f))
    else {
        return Ok(None);
    };
    let olean = md::olean_file(m.clone());
    // The module's own `.slean`, cached under its parts' hashes, none of which is its own.
    let copies_pack = fp(crate::build::native_slean::output_file(&olean));
    let mut copies = vec![(cached, copies_pack.clone())];
    for (key, val) in v.as_object().into_iter().flatten() {
        if key == "o" || key == "m" {
            continue;
        }
        let Some(name) = val.as_str() else {
            return Ok(None);
        };
        let dest = match name.split_once('.').map(|(_, ext)| ext) {
            Some("ilean") => md::ilean_file(m.clone()),
            Some("c") => md::c_file(m.clone()),
            Some("bc") => md::module_bc_file(m.clone()),
            Some("ltar") => md::module_ltar_file(m.clone()),
            // The IR and its signature are parts of the `.slean`.
            Some("ir" | "ir.sig") => continue,
            _ => return Ok(None),
        };
        let src = dir.join(name);
        if !crate::plan::obs::is_file(&src) {
            return Ok(None);
        }
        copies.push((src, fp(dest)));
    }
    let need_fetch_trace = !crate::build::common::replay_cached_in(jm, input_hash, saved);
    if need_fetch_trace {
        jm.log
            .io(crate::build::module_misc::clear_output_artifacts(m.clone()))?;
    }
    for f in crate::build::native_slean::olean_files(&olean) {
        // spec 031 FR117: a part's hash its module's pack holds (spec 017 FR60) is cleared there.
        if slean_pack::lake_traces::clear(&f) {
            continue;
        }
        crate::plan::obs::mutate("remove", std::path::Path::new(&f));
        let _ = std::fs::remove_file(f);
    }
    let restored: Vec<std::path::PathBuf> = copies.iter().map(|(_, dst)| dst.clone()).collect();
    for (src, dst) in copies {
        crate::plan::obs::mutate("write", &dst);
        let tmp = dst.with_extension(format!("restore{}", std::process::id()));
        // spec 031 FR60: a cached artifact is named after its content's hash, which goes in the
        // hash file beside the restored one, as Lake's `restoreArtifact` writes it: a hash file
        // left by the workspace's earlier build made the jobs reading the artifact (its `.c`'s
        // object, then the executable) take the earlier content for this one (Lean's
        // tests/lake/tests/inputFile, run twice with one artifact cache: the executable kept the
        // input file's earlier content).
        let hash = src
            .file_name()
            .and_then(|n| n.to_str())
            .and_then(|n| n.split_once('.'))
            .filter(|(h, _)| h.len() == 16)
            .and_then(|(h, _)| u64::from_str_radix(h, 16).ok());
        let r = dst
            .parent()
            .map_or(Ok(()), std::fs::create_dir_all)
            .and_then(|()| std::fs::copy(&src, &tmp))
            .and_then(|_| std::fs::rename(&tmp, &dst))
            .and_then(|()| {
                let hash_file = std::path::PathBuf::from(format!("{}.hash", dst.display()));
                match hash {
                    Some(h) if dst != copies_pack => crate::build::common::write_file_hash(
                        lean_types::init::system::file_path::FilePath::mk(LString::new(
                            &dst.to_string_lossy(),
                        )),
                        h,
                    )
                    .map_err(|e| {
                        std::io::Error::other(
                            slean_init::system::init::system::io_error::to_string(e)
                                .as_str()
                                .to_string(),
                        )
                    }),
                    // No hash of its own (the module's `.slean`, cached under its parts'):
                    // none is left beside it to be read (spec 031 FR117: nor in its pack,
                    // spec 017 FR60).
                    _ if slean_pack::lake_traces::clear(&hash_file) => Ok(()),
                    _ => match std::fs::remove_file(&hash_file) {
                        Err(e) if e.kind() != std::io::ErrorKind::NotFound => Err(e),
                        _ => Ok(()),
                    },
                }
            });
        if let Err(e) = r {
            let _ = std::fs::remove_file(&tmp);
            return Err(jm.log.error(&format!(
                "failed to restore artifact {}: {e}",
                src.display()
            )));
        }
    }
    // spec 031 FR118: a restored `.slean` holding the module's `.ilean` leaves no file of it.
    for dst in &restored {
        if dst.extension().is_some_and(|x| x == "ilean") && slean_pack::ilean::held(dst) {
            crate::plan::obs::mutate("remove", dst);
            let _ = std::fs::remove_file(dst);
        }
    }
    // spec 031 FR117: write the fetch trace after restoring the `.slean` so it lands inside
    // the restored pack's `LakeTraces` slot (overwriting the saving checkout's trace and leaving no
    // loose `.trace` file on disk).
    if need_fetch_trace {
        jm.log.io(crate::build::common::write_fetch_trace(
            md::trace_file(m.clone()),
            input_hash,
            out,
        ))?;
    }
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
    saved: Obj,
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
    let inst = resolver(resolve_module_outputs);
    let got = match crate::build::common::get_artifacts_using_trace_in(
        jm, &inst, input_hash, &saved, &p,
    )? {
        Some(a) => Some(a),
        None => crate::build::common::get_artifacts_using_cache_in(jm, &inst, input_hash, &p)?,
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
        let r = crate::build::common::read_trace_file(md::trace_file(m.clone()), jm.log.take());
        let saved2 = crate::build::common::adopt_log(jm, r)?;
        let inst2 = resolver(resolve_module_output_artifacts);
        match crate::build::common::get_artifacts_using_trace_in(
            jm, &inst2, input_hash, &saved2, &p,
        )? {
            Some(arts) => {
                let mut a = arts;
                a.make_mut()
                    .expect("a ModuleOutputArtifacts")
                    .set(8, LOption::some(ltar).into_obj());
                let a = restore_all_in(jm, m, a)?;
                if crate::build::common::artifact_cache_writable(jm, &p) {
                    let a = cache_output_artifacts_in(jm, m, pc.u8(0) != 0, restore_all, postpone)?;
                    write_outputs(jm, m, input_hash, &a)?;
                    Ok(FetchState::Complete(a))
                } else {
                    Ok(FetchState::Complete(a))
                }
            }
            None => {
                let ltar = if restore_all {
                    restore_art(jm, md::module_ltar_file(m.clone()), ltar)?
                } else {
                    ltar
                };
                Ok(FetchState::Incomplete(saved2, Some(ltar)))
            }
        }
    } else {
        let arts = oc.field(0).clone();
        if !crate::build::common::replay_cached_in(jm, input_hash, &saved) {
            jm.log
                .io(crate::build::module_misc::clear_output_artifacts(m.clone()))?;
            jm.log.io(crate::build::common::write_fetch_trace(
                md::trace_file(m.clone()),
                input_hash,
                descrs_json(&arts),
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

fn restore_all_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    cached: Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    use crate::config::module as md;
    let c = cached.ctor().expect("a ModuleOutputArtifacts");
    let mut f: Vec<Obj> = (0..9).map(|i| c.field(i).clone()).collect();
    let files: [lean_types::init::system::file_path::FilePath; 9] = [
        md::olean_file(m.clone()),
        md::olean_server_file(m.clone()),
        md::olean_private_file(m.clone()),
        md::ilean_file(m.clone()),
        md::ir_sig_file(m.clone()),
        md::ir_file(m.clone()),
        md::c_file(m.clone()),
        md::module_bc_file(m.clone()),
        md::module_ltar_file(m.clone()),
    ];
    for (i, file) in files.into_iter().enumerate() {
        if i == 0 || i == 3 {
            f[i] = restore_in(jm, file, f[i].clone())?;
        } else if let Some(a) = LOption::<Obj>::cast_ref(&f[i]).get().cloned() {
            f[i] = LOption::some(restore_in(jm, file, a)?).into_obj();
        }
    }
    let arr: [Obj; 9] = std::array::from_fn(|i| f[i].clone());
    Ok(Obj::new_ctor(0, arr, 1).u8(0, c.u8(0)).finish())
}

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

/// Post-compile action after [`build_lean_in`] runs on `lake_workers`'s dedicated runner thread.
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
    let r = crate::build::common::read_trace_file(md::trace_file(m.clone()), jm.log.take());
    let saved = crate::build::common::adopt_log(jm, r)?;
    let p = field(field(m, 0), 0).clone();
    let dep_hash = crate::build::trace::fields(&dep_trace).3;
    let check_up_to_date = |jm: &mut crate::build::job_m::JobM<'_>,
                            status: u8|
     -> Result<bool, crate::util::elog::Failed> {
        if !crate::build::module_misc::check_artifacts_exist(m.clone(), is_module, postpone) {
            if status == 2 {
                // v4.37: the stale hashes of the outputs the archive restores are cleared first
                // (the `.ltar`'s own stays: it is the archive unpacked).
                jm.log
                    .io(crate::build::module_misc::clear_output_hashes_core(
                        m.clone(),
                    ))?;
                unpack_ltar_in(jm, m, &md::module_ltar_file(m.clone()), dep_hash)?;
            } else {
                return Ok(false);
            }
        }
        Ok(true)
    };
    if crate::build::common::artifact_cache_writable(jm, &p) {
        let restore = crate::build::common::restore_all_artifacts(jm, &p);
        match fetch_from_cache(jm, m, presetup, saved, restore)? {
            FetchState::Complete(arts) => Ok(ElabPlan::Ready(arts)),
            FetchState::Incomplete(saved, ltar) => {
                let status =
                    crate::build::common::replay_if_in(jm, &ce, &gm, m, &dep_trace, &saved, &old);
                let ltar_s = ltar.as_ref().map(|o| lean_obj::Shared::new(o.clone()));
                if crate::build::common::is_up_to_date(status) && check_up_to_date(jm, status)? {
                    if crate::build::common::is_cacheable(status) {
                        let arts = cache_output_artifacts_in(jm, m, is_module, restore, postpone)?;
                        let arts = with_ltar(arts, ltar.as_ref());
                        write_outputs(jm, m, dep_hash, &arts)?;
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
        let status = crate::build::common::replay_if_in(jm, &ce, &gm, m, &dep_trace, &saved, &old);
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
                    let s = crate::build::common::replay_if_in(
                        jm, &ce, &gm, m, &dep_trace, &saved, &old,
                    );
                    if crate::build::common::is_up_to_date(s) {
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

<<<<<<< branch
/// spec 043 FR16: whether the module whose dependencies' trace changed keeps its outputs (the
/// cut-off across files, [`crate::build::cutoff`]): when it does, its trace is written for its new
/// inputs (`dep_trace`) with the saved trace's outputs and log, and its log replayed.
#[allow(clippy::too_many_arguments)]
fn cut_off_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    dep_trace: &Obj,
    saved: &Obj,
    is_module: bool,
    postpone: bool,
) -> Result<bool, crate::util::elog::Failed> {
    use crate::config::module as md;
    let pc = presetup.ctor().expect("a ModulePreSetup");
    let src = lean_types::init::system::file_path::FilePath::cast_ref(pc.field(3))
        .to_string()
        .as_str()
        .to_owned();
    if crate::build::cutoff::xdir(&src).is_none() {
        return Ok(false);
    }
    let Some(c) = saved.ctor().filter(|c| c.tag() == 2) else {
        return Ok(false);
    };
    let data = c.field(0).ctor().expect("a BuildMetadata");
    let Some(outputs) =
        LOption::<lean_types::lean::data::json::basic::Json>::cast_ref(data.field(1))
            .get()
            .cloned()
    else {
        return Ok(false);
    };
    if !crate::build::module_misc::check_artifacts_exist(m.clone(), is_module, postpone) {
        return Ok(false);
    }
    let saved_log = data.field(2).clone();
    let trace_file = md::trace_file(m.clone());
    let trace = std::path::PathBuf::from(trace_file.to_string().as_str());
    let setup = std::path::PathBuf::from(md::setup_file(m.clone()).to_string().as_str());
    let new_meta =
        crate::build::common::of_build_core(dep_trace.clone(), outputs, saved_log.clone());
    let text =
        crate::build::common::pretty(&crate::build::common::metadata_to_json(new_meta.clone()));
    let closure = match crate::build::cutoff::may_cut(&trace, &src, &setup, &text) {
        Ok(closure) => closure,
        Err(why) => {
            slean_base::logln!("incr", "slean incr: {src}: elaborated again: {why}");
            return Ok(false);
        }
    };
    // Its setup file stays its last build's (Lake's input for its `lean` run, which Lake writes
    // again before every run): it names the artifacts that build read.
    jm.log
        .io(crate::build::common::write_metadata(trace_file, new_meta))?;
    crate::build::cutoff::after_cut(&trace, &src, closure);
    jm.update_action(crate::build::job_m::REPLAY);
    for e in LArray::<Obj>::cast_ref(&saved_log).iter() {
        jm.log.push_entry(e.clone());
    }
    Ok(true)
}

||||||| base
/// spec 043 FR16: whether the module whose dependencies' trace changed keeps its outputs (the
/// cut-off across files, [`crate::build::cutoff`]): when it does, its trace is written for its new
/// inputs (`dep_trace`) with the saved trace's outputs and log, and its log replayed.
#[allow(clippy::too_many_arguments)]
fn cut_off_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    dep_trace: &Obj,
    saved: &Obj,
    is_module: bool,
    postpone: bool,
) -> Result<bool, crate::util::elog::Failed> {
    use crate::config::module as md;
    let pc = presetup.ctor().expect("a ModulePreSetup");
    let src = lean_types::init::system::file_path::FilePath::cast_ref(pc.field(3))
        .to_string()
        .as_str()
        .to_owned();
    if crate::build::cutoff::xdir(&src).is_none() {
        return Ok(false);
    }
    let Some(c) = saved.ctor().filter(|c| c.tag() == 2) else {
        return Ok(false);
    };
    let data = c.field(0).ctor().expect("a BuildMetadata");
    let Some(outputs) =
        LOption::<lean_types::lean::data::json::basic::Json>::cast_ref(data.field(1))
            .get()
            .cloned()
    else {
        return Ok(false);
    };
    if !crate::build::module_misc::check_artifacts_exist(m.clone(), is_module, postpone) {
        return Ok(false);
    }
    let saved_log = data.field(2).clone();
    let trace_file = md::trace_file(m.clone());
    let trace = std::path::PathBuf::from(trace_file.to_string().as_str());
    let setup = std::path::PathBuf::from(md::setup_file(m.clone()).to_string().as_str());
    let new_meta = crate::build::common::of_build_core(dep_trace, outputs, saved_log.clone());
    let text =
        crate::build::common::pretty(&crate::build::common::metadata_to_json(new_meta.clone()));
    let closure = match crate::build::cutoff::may_cut(&trace, &src, &setup, &text) {
        Ok(closure) => closure,
        Err(why) => {
            slean_base::logln!("incr", "slean incr: {src}: elaborated again: {why}");
            return Ok(false);
        }
    };
    // Its setup file stays its last build's (Lake's input for its `lean` run, which Lake writes
    // again before every run): it names the artifacts that build read.
    jm.log
        .io(crate::build::common::write_metadata(trace_file, new_meta))?;
    crate::build::cutoff::after_cut(&trace, &src, closure);
    jm.update_action(crate::build::job_m::REPLAY);
    for e in LArray::<Obj>::cast_ref(&saved_log).iter() {
        jm.log.push_entry(e.clone());
    }
    Ok(true)
}

=======
>>>>>>> main
/// Slow phase of `recBuildElabArts.fetchCore`: runs [`build_lean_in`] and its post-compile
/// cache actions on a dedicated `lake_workers` runner thread.
fn elab_run_compile(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    presetup: &Obj,
    post: PostCompile,
) -> Result<Obj, crate::util::elog::Failed> {
    let pc = presetup.ctor().expect("a ModulePreSetup");
    let is_module = pc.u8(0) != 0;
    let postpone = presetup_postpone_compile_m(presetup.clone()) != 0;
    match post {
        PostCompile::Plain => build_lean_in(jm, m, presetup),
        PostCompile::Cacheable {
            restore,
            dep_hash,
            ltar,
        } => {
            build_lean_in(jm, m, presetup)?;
            let arts = cache_output_artifacts_in(jm, m, is_module, restore, postpone)?;
            let arts = with_ltar(arts, ltar.as_ref().map(|s| s.get()));
            write_outputs(jm, m, dep_hash, &arts)?;
            Ok(arts)
        }
        PostCompile::Uncacheable { ltar } => {
            build_lean_in(jm, m, presetup)?;
            let arts = compute_artifacts_in(jm, m, is_module, postpone)?;
            Ok(with_ltar(arts, ltar.as_ref().map(|s| s.get())))
        }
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
        let trace = crate::build::trace::build_trace_nil(LString::new("<nil>"));
        // spec 044 DEC-8: trace replay / cache lookup runs inline on the task-manager worker;
        // modules that need `lean` enqueue onto `lake_workers`'s dedicated runner pool via an
        // `IO.Promise` so no `TaskManager` worker is ever blocked waiting for a slot or running
        // an in-process `lean` session.
        let j = crate::build::job_monad::bind_job_task(
            Obj::boxed(0),
            job,
            move |c, presetup, state| {
                let m = ms.get().clone();
                let mut ready: Result<ElabPlan, crate::util::elog::Failed> =
                    Ok(ElabPlan::Ready(Obj::boxed(0)));
                let next_state = c.with_job_m(state, |jm| {
                    jm.set_trace(field(&presetup, 0).clone());
                    ready = elab_fetch_prepare(jm, &m, &presetup);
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
                        let prio = crate::build::lake_workers::schedule::priority(&mod_name);
                        let lake_session = slean_rt::session::current();
                        let m_s = lean_obj::Shared::new(m);
                        let pre_s = lean_obj::Shared::new(presetup);
                        let st_s = lean_obj::Shared::new(next_state);
                        crate::build::lake_workers::enqueue_lean_job(prio, move || {
                            let _bind = lake_session.map(slean_rt::session::bind);
                            let out = c.with_job_m(st_s.get().clone(), |jm| {
                                let m = m_s.get();
                                let r =
                                    elab_run_compile(jm, m, pre_s.get(), post).and_then(|arts| {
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
            false,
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

/// `Module.packLtar self arts` within a job: the artifacts (restored first when missing)
/// archived by `leantar -s -C <lib> -C <ir> <ltar> <name>.trace -i <idx> <file>...` (index 0 for
/// the oleans, ilean and IR, 1 for the C and bitcode); the archive saved to the cache when it is
/// writable, else hashed.
fn pack_ltar_in(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    arts: Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    use crate::config::module as md;
    let ac = arts.ctor().expect("a ModuleOutputArtifacts");
    let skip_ir = some_art(ac.field(6)).is_none();
    let arts =
        if crate::build::module_misc::check_artifacts_exist(m.clone(), ac.u8(0) != 0, skip_ir) {
            arts.clone()
        } else {
            restore_all_in(jm, m, arts.clone())?
        };
    let ac = arts.ctor().expect("a ModuleOutputArtifacts");
    let fname = |ext: &str| {
        md::module_file_name(&LString::new(ext), m)
            .as_str()
            .to_string()
    };
    let mut args = vec![
        "-s".to_string(),
        "-C".into(),
        path_s(&md::module_lean_lib_dir(m.clone())),
        "-C".into(),
        path_s(&md::module_ir_dir(m.clone())),
        path_s(&md::module_ltar_file(m.clone())),
        fname("trace"),
    ];
    // spec 017 FR45: a module held as its own `.slean` (native mode) is archived as that file, in
    // place of its `.olean` and IR files (which it holds), and restored as it.
    let own = matches!(
        crate::build::native_slean::held(m),
        Some((crate::slean_files::Held::Own(_), _, _))
    );
    if own {
        args.push("-i".into());
        args.push("0".into());
        args.push(fname("slean"));
    }
    let mut add = |idx: &str, art: &Obj| {
        let (_, ext) = crate::config::artifact::descr_fields_pub(field(art, 0));
        args.push("-i".into());
        args.push(idx.into());
        args.push(fname(ext.as_str()));
    };
    if own {
        add("0", ac.field(3));
    } else {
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
    // spec 031 FR117, FR118: leantar reads the module's trace and `.ilean` as files; those its pack
    // holds are written for it beside the module's files, and removed after.
    let lib = std::path::PathBuf::from(path_s(&md::module_lean_lib_dir(m.clone())));
    let trace = lib.join(fname("trace"));
    let ilean = lib.join(fname("ilean"));
    let mut lent = Vec::new();
    for (file, held) in [
        (&trace, slean_pack::lake_traces::get(&trace).map(|r| r.data)),
        (&ilean, slean_pack::ilean::get(&ilean)),
    ] {
        if let Some(bytes) = held.filter(|_| !file.exists()) {
            crate::plan::obs::mutate("write", file);
            if std::fs::write(file, bytes).is_ok() {
                lent.push(file.clone());
            }
        }
    }

    let cmd = leantar(jm);
    let packed = run_proc(jm, cmd, args, None);
    for file in lent {
        crate::plan::obs::mutate("remove", &file);
        let _ = std::fs::remove_file(&file);
    }
    packed?;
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
            let dep_trace = tmix(
                tmix(nil_t(&format!("{} (leanir)", mod_name_str(m))), iat),
                field(&presetup, 1).clone(),
            );
            let (ce, gm) = crate::build::common::file_instances_pub();
            let ir_file = md::ir_file(m.clone());
            let ir_trace = md::ir_trace_file(m.clone());
            let old =
                lean_types::init::system::io::SystemTime::cast_ref(field(&presetup, 2)).clone();
            let (ms2, ps2) = (
                lean_obj::Shared::new(m.clone()),
                lean_obj::Shared::new(presetup.clone()),
            );
            let build = Closure::from_fn(7, move |args| {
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
                    let (m, presetup) = (ms2.get(), ps2.get());
                    let setup_file = md::module_ir_setup_file(m.clone());
                    jm.log
                        .io(crate::util::io::create_parent_dirs(setup_file.clone()))?;
                    let (f, st, sto) = jm.fetch_ctx();
                    let setup = module_setup_in(
                        &mut jm,
                        m,
                        presetup,
                        &f,
                        &pkg_q,
                        &st,
                        Store::cast_ref(&sto),
                    )?;
                    let j = module_setup_to_json_m(setup);
                    let text = slean_lean::data::data::json::pretty(j, &Nat::from_u64(80));
                    jm.log.io(slean_init::system::init::system::io::write_file(
                        &setup_file,
                        &text,
                    )
                    .map(|_| ()))?;
                    // v4.37: `clearIROutputArtifacts` clears the IR output hashes itself.
                    jm.log
                        .io(crate::build::module_misc::clear_ir_output_artifacts(
                            m.clone(),
                        ))?;
                    let ws = field(jm.ctx, 1).clone();
                    let lean_path = crate::config::workspace::lean_path(&ws);
                    let leanir = lean_types::init::system::file_path::FilePath::cast_ref(field(
                        &field(field(&ws, 0), 1).clone(),
                        8,
                    ))
                    .clone();
                    let r = crate::build::actions::compile_lean_ir(
                        setup_file,
                        md::ir_file(m.clone()),
                        md::c_file(m.clone()),
                        lean_path,
                        leanir,
                        jm.log.take(),
                    );
                    crate::build::common::adopt_log(&mut jm, r)
                })();
                jm.finish(r)
            })
            .into_obj();
            let up_to_date = crate::build::common::build_unless_in(
                jm,
                &ce,
                &gm,
                &ir_file.clone().into_obj(),
                &dep_trace,
                &ir_trace,
                &build,
                crate::build::job_m::BUILD,
                &old,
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
            let arts = crate::build::common::adopt_log(jm, r)?;
            let arts = adjust_m_time_in(jm, arts, &ir_trace)?;
            track_outputs(jm, m, arts)
        };
        let trace = nil_t("<nil>");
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
/// the module's importAll trace, its own `.slean` included, and its setup's), kept with its records
/// as `<mod>.c.trace`. `arts` are the module's IR artifacts; the C's artifact.
pub(crate) fn compile_c(
    jm: &mut crate::build::job_m::JobM<'_>,
    m: &Obj,
    arts: Obj,
) -> Result<Obj, crate::util::elog::Failed> {
    use crate::config::module as md;
    let c_file = md::c_file(m.clone());
    if let Some((held, _, _)) = crate::build::native_slean::held(m)
        && let Some(text) = slean_pack::c_text::of(&held)
    {
        return write_held_c(jm, &c_file, &text);
    }
    let pj = jm.fetch_info(infos::presetup(m.clone()))?;
    let presetup = jm.await_job(pj)?;
    let presetup = &presetup;
    let iat = import_all_trace(jm, m, &arts)?;
    let dep_trace = tmix(
        tmix(nil_t(&format!("{} (c)", mod_name_str(m))), iat),
        field(presetup, 1).clone(),
    );
    let c_trace = slean_init::system::init::system::file_path::add_extension(
        c_file.clone(),
        &LString::new("trace"),
    );
    let old = lean_types::init::system::io::SystemTime::cast_ref(field(presetup, 2)).clone();
    let (ms, ps) = (
        lean_obj::Shared::new(m.clone()),
        lean_obj::Shared::new(presetup.clone()),
    );
    let build = Closure::from_fn(7, move |args| {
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
            let pc = presetup.ctor().expect("a ModulePreSetup");
            let mut largs: Vec<LString> = md::module_weak_lean_args(m.clone())
                .iter()
                .cloned()
                .collect();
            largs.extend(md::module_lean_args(m).iter().cloned());
            let src = lean_types::init::system::file_path::FilePath::cast_ref(pc.field(3)).clone();
            let pkg_dir = lean_types::init::system::file_path::FilePath::cast_ref(field(
                field(field(m, 0), 0),
                4,
            ))
            .clone();
            let rel = crate::util::file_path::rel_path_from_port(&pkg_dir, src.clone());
            let (f, st, sto) = jm.fetch_ctx();
            let setup =
                module_setup_in(&mut jm, m, presetup, &f, &pkg_q, &st, Store::cast_ref(&sto))?;
            // The module's source and its C: no `-o`, no `-i`.
            let none =
                || LOption::<lean_types::init::system::file_path::FilePath>::none().into_obj();
            let arts = Obj::new_ctor(
                0,
                [
                    LOption::some(src.clone()).into_obj(),
                    none(),
                    none(),
                    none(),
                    none(),
                    none(),
                    none(),
                    LOption::some(md::c_file(m.clone())).into_obj(),
                    none(),
                ],
                0,
            )
            .finish();
            let ws = field(jm.ctx, 1).clone();
            let lean_path = crate::config::workspace::lean_path(&ws);
            let lean = lean_types::init::system::file_path::FilePath::cast_ref(field(
                &field(field(&ws, 0), 1).clone(),
                7,
            ))
            .clone();
            // spec 044 FR29: in other processes than this one. This job holds a thread of this
            // process while it waits for a slot, and a session of this process would need the
            // threads that other modules' waiting `:c` jobs hold (a static library livelocked).
            let log = jm.log.take();
            let r = crate::build::lake_workers::out_of_process(|| {
                crate::build::actions::compile_lean_module(
                    src.clone(),
                    rel,
                    lean_types::lean::setup::ModuleSetup::from_obj(setup),
                    md::setup_file(m.clone()),
                    lean_types::lean::setup::ModuleArtifacts::from_obj(arts),
                    LArray::from_vec(largs),
                    lean_path,
                    lean,
                    log,
                )
            });
            crate::build::common::adopt_log(&mut jm, r)
        })();
        jm.finish(r)
    })
    .into_obj();
    crate::build::common::build_file_artifact_in(
        jm, &c_file, "c", &dep_trace, &c_trace, build, &old,
    )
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
    use lean_types::init::prelude::NameView;
    let mut comps = Vec::new();
    let mut cur = n.clone();
    loop {
        match cur.view() {
            NameView::Str { pre, str } => {
                comps.push(slean_ir::name::Comp::Str(str.as_str().into()));
                cur = pre.clone();
            }
            NameView::Num { pre, i } => {
                comps.push(slean_ir::name::Comp::Num(i.to_u64().unwrap_or(u64::MAX)));
                cur = pre.clone();
            }
            _ => break,
        }
    }
    comps.reverse();
    slean_ir::name::Name::from_comps(comps)
}

/// spec 017 FR64: the library directory of each module an object is compiled from, the module's and its
/// imports': their own packages', as Lake resolved them. A name does not say which module it is: every
/// package's executable may have the root `Main`. A module that is none of the workspace's (Lean's own)
/// is looked for by its name, as `lean` does: in the workspace's directories, then in Lean's.
struct LibDirs {
    own: std::collections::HashMap<slean_ir::name::Name, std::path::PathBuf>,
    others: Vec<std::path::PathBuf>,
}

impl LibDirs {
    /// Those of the module `m` and of `imports`, its transitive ones, in the workspace `ws` with the
    /// Lean whose library directory is `lean_lib`.
    fn of(ws: &Obj, lean_lib: &Obj, m: &Obj, imports: &Obj) -> LibDirs {
        use lean_types::containers::ListApi;
        use lean_types::init::system::file_path::FilePath;
        let path = |p: &FilePath| std::path::PathBuf::from(p.to_string().as_str());
        let own = LArray::<Obj>::cast_ref(imports)
            .iter()
            .chain([m])
            .map(|m| {
                let pkg = crate::config::module::m_pkg(m).clone();
                (
                    ir_name(Name::cast_ref(field(m, 1))),
                    path(&crate::config::package::lean_lib_dir(pkg)),
                )
            })
            .collect();
        let mut others: Vec<_> = crate::config::workspace::lean_path(ws)
            .iter()
            .map(path)
            .collect();
        others.push(path(FilePath::cast_ref(lean_lib)));
        LibDirs { own, others }
    }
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
/// (`<mod> (o)`: the module's importAll trace, its setup's, the toolchain's and the C compiler's
/// arguments, and what it is compiled from, below), kept beside it (`<mod>.c.o.export.trace`,
/// `<mod>.c.o.noexport.trace`). A module the AOT compiler refuses (a declaration with no code it
/// emits, such as an `@[extern]` it has no C implementation for) compiles its C (`compile_c`) with
/// the toolchain's cc instead, as without it. The job's trace is the object's, as `buildO`'s.
///
/// spec 017 FR64: the module's C holds none of its imports' code, so the setup's trace covers, for a
/// module of the module system, only what its imports show (their public `.olean`s): stock Lake's
/// object needs no more. This one is compiled from the module's IR and its imports', whose functions
/// and constants it holds copies of (spec 046), however far away the module defining them is and
/// whatever kind of import reaches it: its trace has the module's `.ir` and every part of every module
/// it imports (`legacyTransTrace`).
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
    let body = move |jm: &mut crate::build::job_m::JobM<'_>, arts: Obj, _: &LOption<Obj>| {
        use crate::build::common::{lean_install, strings};
        use crate::config::module as md;
        let m = ms.get();
        let pj = jm.fetch_info(infos::presetup(m.clone()))?;
        let presetup = jm.await_job(pj)?;
        let ij = jm.fetch_info(infos::module_import_info(m.clone()))?;
        let import_info = jm.await_job(ij)?;
        let iat = import_all_trace(jm, m, &arts)?;
        let weak: Vec<String> = strings(&md::module_weak_leanc_args(m.clone()));
        let mut leanc: Vec<String> = md::module_leanc_args(m)
            .iter()
            .map(|s| s.as_str().to_string())
            .collect();
        if export {
            leanc.push("-DLEAN_EXPORTING".to_string());
        }
        let args_hash = leanc.iter().fold(crate::build::trace::NIL, |acc, s| {
            let h = crate::build::trace::hash_mix(
                crate::build::trace::NIL,
                slean_rt::string::hash(&LString::new(s)),
            );
            crate::build::trace::hash_mix(acc, h)
        });
        let mut code = tmix(iat, field(&import_info, 5).clone());
        if let Some(ir) = some_art(arts.ctor().expect("a ModuleOutputArtifacts").field(5)) {
            code = tmix(code, art_trace(&ir));
        }
        // The files it is compiled from, whose newest one `--old` compares its age with, as
        // `buildO` the C file's.
        let newest = lean_types::init::system::io::SystemTime::cast_ref(field(&code, 2)).clone();
        let dep_trace = tmix(
            tmix(
                tmix(
                    tmix(nil_t(&format!("{} (o)", mod_name_str(m))), code),
                    field(&presetup, 1).clone(),
                ),
                tmix(jm.lean_trace(), crate::build::common::maker_trace()),
            ),
            tmix(
                crate::build::trace::of_hash(
                    args_hash,
                    LString::new(&format!("traceArgs: #[{}]", leanc.join(", "))),
                ),
                crate::build::common::platform_trace(),
            ),
        );
        let o_file = if export {
            md::module_co_export_file(m.clone())
        } else {
            md::module_co_no_export_file(m.clone())
        };
        let o_trace = slean_init::system::init::system::file_path::add_extension(
            o_file.clone(),
            &LString::new("trace"),
        );
        let tj = jm.fetch_info(infos::trans_imports(m.clone()))?;
        let imports = jm.await_job(tj)?;
        let (ms2, arts2, o2, imports2) = (
            lean_obj::Shared::new(m.clone()),
            lean_obj::Shared::new(arts.clone()),
            lean_obj::Shared::new(o_file.clone()),
            lean_obj::Shared::new(imports),
        );
        let build = Closure::from_fn(7, move |args| {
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
                let (m, o_file) = (ms2.get(), o2.get());
                jm.log
                    .io(crate::util::io::create_parent_dirs(o_file.clone()))?;
                let lean = lean_install(&jm);
                let l = lean.ctor().expect("a LeanInstall");
                let dirs = LibDirs::of(field(jm.ctx, 1), l.field(3), m, imports2.get());
                let out = std::path::PathBuf::from(o_file.to_string().as_str());
                // (its C says the order of its initializers: spec 015 FR82)
                let held = crate::build::native_slean::held(m);
                let c = held
                    .and_then(|(held, _, _)| slean_pack::c_text::of(&held))
                    .or_else(|| std::fs::read(steps_c_file(m)?).ok())
                    .and_then(|c| String::from_utf8(c).ok());
                let refused = match slean_ir::exe_object::module_object(
                    &ir_name(Name::cast_ref(field(m, 1))),
                    &dirs,
                    &out,
                    c.as_deref(),
                ) {
                    Ok(_) => {
                        // As Lake logs the commands it runs (`compileO`'s cc).
                        jm.log.push(
                            crate::util::elog::TRACE,
                            &format!(
                                "{}: compiled from its IR to {}",
                                mod_name_str(m),
                                out.display()
                            ),
                        );
                        return Ok(Obj::boxed(0));
                    }
                    Err(why) => why,
                };
                jm.log.push(
                    crate::util::elog::TRACE,
                    &format!("{}: compiled from its C ({refused})", mod_name_str(m)),
                );
                let c = compile_c(&mut jm, m, arts2.get().clone())?;
                let c_file =
                    lean_types::init::system::file_path::FilePath::cast_ref(field(&c, 1)).clone();
                let include_dir =
                    lean_types::init::system::file_path::FilePath::cast_ref(l.field(4)).clone();
                let mut cc_args = vec![
                    "-I".to_string(),
                    include_dir.to_string().as_str().to_string(),
                ];
                cc_args.extend(strings(LArray::<LString>::cast_ref(l.field(18))));
                cc_args.extend(weak.iter().cloned());
                cc_args.extend(leanc.iter().cloned());
                let cc =
                    lean_types::init::system::file_path::FilePath::cast_ref(l.field(14)).clone();
                crate::build::common::compile_o_in(&mut jm, o_file, &c_file, &cc_args, &cc)
            })();
            jm.finish(r)
        })
        .into_obj();
        let art = crate::build::common::build_file_artifact_in(
            jm, &o_file, "o", &dep_trace, &o_trace, build, &newest,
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
    use crate::config::module as md;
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
            let run = || -> Result<Obj, Obj> {
                let mut leanc: Vec<LString> = md::module_leanc_args(&m).iter().cloned().collect();
                if export {
                    leanc.push(LString::new("-DLEAN_EXPORTING"));
                }
                let (inc, log) = lean_include_dir(ctx, &p, log)?;
                let (cj, log) = parts(build_info_fetch(
                    infos::module_c(m.clone()),
                    fetch.clone(),
                    &cur,
                    stack,
                    store,
                    ctx,
                    log,
                ))?;
                let file = if export {
                    md::module_co_export_file(m.clone())
                } else {
                    md::module_co_no_export_file(m.clone())
                };
                let job = crate::build::common::internal_build_lean_o(
                    file,
                    cj,
                    md::module_weak_leanc_args(m.clone()),
                    LArray::from_vec(leanc),
                    LOption::from_obj(inc),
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
            let body = move |jm: &mut crate::build::job_m::JobM<'_>,
                             libs: Obj,
                             _: &LOption<Obj>| {
                let root = rs.get();
                let lib = field(root, 0).clone();
                let link_args: Vec<String> = crate::config::lean_lib::link_args(lib.clone())
                    .iter()
                    .map(|s| s.as_str().to_string())
                    .collect();
                crate::build::common::add_pure_strings_trace(jm, &link_args, "Module.moreLinkArgs");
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
                // spec 031 FR18: linked without an archive's libraries, it is never loaded.
                if imports_archived(LArray::<Obj>::cast_ref(&imps)) {
                    note_needs_archived(&md::module_dynlib_file(m.clone()));
                }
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
            let trace = crate::build::trace::trace(
                caption,
                crate::build::trace::no_inputs(),
                crate::build::trace::of_text(&contents),
                mtime.into_obj(),
            );
            jm.set_trace(trace.clone());
            let header = jm
                .log
                .io(slean_lean::elab::parse_imports_fast::parse_imports_prime(
                    contents,
                    path.to_string().clone(),
                ))?;
            let ws = field(jm.ctx, 1).clone();
            let mut imports = Vec::new();
            for imp in LArray::<Obj>::cast_ref(field(header.as_obj(), 0)).iter() {
                let name = Name::cast_ref(field(imp, 0)).clone();
                let found = crate::config::config_target::workspace_find_module_q(name, &ws);
                imports.push(Obj::new_ctor(0, [imp.clone(), found.into_obj()], 0).finish());
            }
            Ok(Obj::new_ctor(
                0,
                [
                    path.into_obj(),
                    trace,
                    header.into_obj(),
                    LArray::from_vec(imports).into_obj(),
                ],
                0,
            )
            .finish())
        })();
        jm.finish(r)
    })
    .into_obj();
    let job = crate::build::job_monad::job_async(
        Obj::boxed(0),
        act,
        Nat::from_u64(0),
        LString::new(""),
        fetch,
        pkg,
        stack,
        store,
        ctx,
        &nil_t("<nil>"),
    );
    eresult(0, job, log)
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
/// `[toImport, module?]`).
fn resolve_imports(ctx: &Obj, header: &Obj) -> LArray<Obj> {
    let ws = field(ctx, 1).clone();
    LArray::from_vec(
        LArray::<Obj>::cast_ref(field(header, 0))
            .iter()
            .map(|imp| {
                let found = crate::config::config_target::workspace_find_module_q(
                    Name::cast_ref(field(imp, 0)).clone(),
                    &ws,
                );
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
    let r = compute_module_deps(
        LArray::<Obj>::cast_ref(imp_libs),
        LArray::<Obj>::cast_ref(extern_libs).clone(),
        LArray::<Obj>::cast_ref(dynlibs),
        LArray::<Obj>::cast_ref(plugins).clone(),
        &f,
        &pkg_q,
        &st,
        Store::cast_ref(&sto),
        jm.ctx,
        jm.log.take(),
    );
    let deps = crate::build::common::adopt_log(jm, r)?;
    let is_module = header.ctor().expect("a ModuleHeader").u8(0) != 0;
    let r = trans_import_arts(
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
    let arts = match r {
        Ok((a, log)) => {
            jm.log = crate::util::elog::Log::of(log);
            a
        }
        Err(e) => {
            let c = e.ctor().expect("an EResult");
            jm.log = crate::util::elog::Log::of(c.field(1).clone());
            return Err(crate::util::elog::Failed(
                Nat::cast_ref(c.field(0)).to_u64().unwrap_or(0) as usize,
            ));
        }
    };
    let path_of = |d: &Obj| field(d, 0).clone();
    let ds = LArray::from_vec(
        LArray::<Obj>::cast_ref(field(&deps, 0))
            .iter()
            .map(path_of)
            .collect(),
    )
    .into_obj();
    // `ModuleSetup.plugins` holds `Plugin`s (`[path, initFn?]`, `Plugin.ofFilePath`).
    let ps = LArray::from_vec(
        LArray::<Obj>::cast_ref(field(&deps, 1))
            .iter()
            .map(|d| Obj::new_ctor(0, [path_of(d), Obj::boxed(0)], 0).finish())
            .collect(),
    )
    .into_obj();
    Ok(
        Obj::new_ctor(0, [name, package, Obj::boxed(0), arts, ds, ps, options], 1)
            .u8(0, u8::from(is_module))
            .finish(),
    )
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
        let imports = resolve_imports(ctx, header.as_obj());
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
        note_native_imports(
            md::setup_file(m.clone()).to_string().as_str(),
            &native_imports_of(Some(&m), LArray::<Obj>::cast_ref(&pre)),
        );
        let r = module_fetch_import_libs_traced(
            &m,
            LArray::<Obj>::cast_ref(&pre),
            md::module_should_precompile(&m),
            spi,
            true,
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        );
        let (lj, mut log) = parts(r)?;
        let imp_job = crate::build::job_monad::collect_array(
            LArray::<Obj>::cast_ref(&lj),
            LString::new("import dynlibs"),
        );
        let mut ext = Vec::new();
        if spi {
            for el in crate::config::config_target::extern_libs(p.clone()).iter() {
                let (j, l) = fetch_j(infos::extern_lib_dynlib(el.clone()), log)?;
                ext.push(j);
                log = l;
            }
        }
        let ext_job = crate::build::job_monad::collect_array(
            &LArray::from_vec(ext),
            LString::new("package external libraries"),
        );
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
        let (plug_job, log) = fetch_in(
            md::module_plugins(m.clone()).into_obj(),
            "module plugins",
            log,
        )?;
        let sh = lean_obj::Shared::new;
        let jobs = std::sync::Arc::new(vec![
            sh(extra),
            sh(info_job),
            sh(imp_job),
            sh(ext_job),
            sh(dyn_job),
            sh(plug_job),
        ]);
        let (ms, hs, is) = (
            sh(m.clone()),
            sh(header.as_obj().clone()),
            sh(imports.into_obj()),
        );
        let body: std::sync::Arc<ChainBody> = std::sync::Arc::new(move |jm, v| {
            let m = ms.get();
            let p = field(field(m, 0), 0).clone();
            let package = crate::config::package::id_q(p).into_obj();
            let options = md::module_server_options(m).into_obj();
            server_setup_body(
                jm,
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
        let imports = resolve_imports(ctx, header.as_obj());
        let local = LArray::from_vec(
            imports
                .iter()
                .filter_map(|i| LOption::<Obj>::cast_ref(field(i, 1)).get().cloned())
                .collect(),
        );
        let anon = Name::anonymous();
        let r = fetch_import_info(
            file_name.clone(),
            &anon,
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
        note_native_imports(
            file_name.as_str(),
            &native_imports_of(None, LArray::<Obj>::cast_ref(&pre)),
        );
        let (imp_job, mut log) = parts(fetch_import_libs(
            LArray::<Obj>::cast_ref(&pre),
            fetch.clone(),
            pkg,
            stack,
            store,
            ctx,
            log,
        ))?;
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
        let (plug_job, log) = fetch_in(crate::config::package::plugins(&root).into_obj(), log)?;
        let sh = lean_obj::Shared::new;
        // The original binds the extern libraries last.
        let jobs = std::sync::Arc::new(vec![
            sh(extra),
            sh(info_job),
            sh(imp_job),
            sh(dyn_job),
            sh(plug_job),
            sh(ext_job),
        ]);
        let (hs, is, os) = (
            sh(header.as_obj().clone()),
            sh(imports.into_obj()),
            sh(lean_opts.into_obj()),
        );
        let body: std::sync::Arc<ChainBody> = std::sync::Arc::new(move |jm, v| {
            let unknown = Name::str(Name::anonymous(), LString::new("_unknown"));
            server_setup_body(
                jm,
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
                let r = setup_edited_module(
                    m.clone(),
                    header.clone(),
                    fetch.clone(),
                    pkg,
                    stack,
                    store,
                    ctx,
                    l.take(),
                );
                // (named by the file, as an external one's)
                use crate::build::native_precompile::{native_imports, set_native_imports};
                let of = crate::config::module::setup_file(m.clone());
                set_native_imports(file_name.as_str(), native_imports(of.to_string().as_str()));
                r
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
fn steps_c_file(m: &Obj) -> Option<std::path::PathBuf> {
    use crate::config::module as md;
    let at = std::path::PathBuf::from(md::c_file(m.clone()).to_string().as_str());
    let c = crate::plan::obs::read(&at).ok()?;
    let trace = md::trace_file(m.clone()).to_string().as_str().to_string();
    let trace = match slean_pack::lake_traces::get(std::path::Path::new(&trace)) {
        Some(r) => String::from_utf8(r.data).ok()?,
        None => crate::plan::obs::read_to_string(&trace).ok()?,
    };
    let trace: serde_json::Value = serde_json::from_str(&trace).ok()?;
    let recorded = trace.get("outputs")?.get("c")?.as_str()?;
    let hash = format!("{:016x}", crate::build::trace::of_bytes(&c));
    (recorded.split('.').next() == Some(&hash)).then_some(at)
}

/// `prepareLeanCommand.mkSpawnArgs leanFile setup cfgArgs` within a job: the setup written
/// (compressed JSON) to a fresh temporary file, and `lean <cfgArgs> <leanFile> --setup <file>
/// <moreArgs>` in the workspace's augmented environment, both logged verbosely.
fn lean_spawn_args(
    jm: &mut crate::build::job_m::JobM<'_>,
    lean_file: &lean_types::init::system::file_path::FilePath,
    natives: &[String],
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
    let mut env = crate::config::workspace::augmented_env_vars(ws);
    // spec 015 FR78: as the module's build names them (`compile_lean_module`).
    if !natives.is_empty() {
        use lean_types::ProdApi as _;
        let file = crate::build::native_precompile::write_native_imports(natives)
            .map_err(|e| jm.log.error(&format!("writing the native imports: {e}")))?;
        let value = LString::new(&file.display().to_string());
        env = env.push(lean_types::Prod::new(
            LString::new("SLEAN_INTERNAL_NATIVE_IMPORTS"),
            LOption::some(value),
        ));
    }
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
        // What its native imports are recorded under.
        let mut setup_of = file_s.as_str().to_string();
        let (setup_job, cfg_args, log) =
            match crate::config::config_target::workspace_find_module_by_src_q(path.clone(), &ws)
                .get()
            {
                Some(m) => {
                    let of = crate::config::module::setup_file(m.clone());
                    setup_of = of.to_string().as_str().to_string();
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
            let natives = crate::build::native_precompile::checked_native_imports(&setup_of)
                .map_err(|e| jm.log.error(&e))?;
            lean_spawn_args(
                jm,
                p,
                &natives,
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
    name: &str,
) -> Result<Obj, crate::util::elog::Failed> {
    use crate::config::module as md;
    let parts = match crate::build::native_slean::part_hashes(m, held, name) {
        Ok(p) => p,
        Err(e) => return Err(jm.log.error(&e)),
    };
    let file = crate::build::native_slean::held_file(held);
    let mtime = crate::build::trace::get_file_m_time(&file).map_or_else(
        |_| crate::build::trace::mtime_zero(),
        lean_obj::Value::into_obj,
    );
    let part = |jm: &mut crate::build::job_m::JobM<'_>,
                suffix: &str|
     -> Result<Obj, crate::util::elog::Failed> {
        let Some(&h) = parts.get(suffix) else {
            return Err(jm.log.error(&format!(
                "{}: {name} has no {suffix} part",
                held.path().display()
            )));
        };
        let descr =
            crate::config::artifact::artifact_with_ext(h.lake(), LString::new(&suffix[1..]));
        Ok(crate::build::common::artifact(
            descr,
            file.clone(),
            file.to_string().clone(),
            mtime.clone(),
        ))
    };
    let opt = |jm: &mut crate::build::job_m::JobM<'_>,
               c: bool,
               suffix: &str|
     -> Result<Obj, crate::util::elog::Failed> {
        if c {
            Ok(LOption::some(part(jm, suffix)?).into_obj())
        } else {
            Ok(Obj::boxed(0))
        }
    };
    let file_opt = |jm: &mut crate::build::job_m::JobM<'_>,
                    c: bool,
                    f: lean_types::init::system::file_path::FilePath,
                    ext: &str|
     -> Result<Obj, crate::util::elog::Failed> {
        if c {
            Ok(LOption::some(crate::build::common::compute_artifact_in(
                jm,
                &f,
                &LString::new(ext),
                false,
            )?)
            .into_obj())
        } else {
            Ok(Obj::boxed(0))
        }
    };
    let olean = part(jm, ".olean")?;
    let server = opt(jm, is_module, ".olean.server")?;
    let private = opt(jm, is_module, ".olean.private")?;
    let ilean = crate::build::common::compute_artifact_in(
        jm,
        &md::ilean_file(m.clone()),
        &LString::new("ilean"),
        false,
    )?;
    let ir_sig = opt(jm, is_module && !skip_ir, ".ir.sig")?;
    let ir = opt(jm, is_module && !skip_ir, ".ir")?;
    let c = file_opt(jm, eager_c(is_module, skip_ir), md::c_file(m.clone()), "c")?;
    let bc = file_opt(jm, has_llvm(), md::module_bc_file(m.clone()), "bc")?;
    let ltar_file = md::module_ltar_file(m.clone());
    let has_ltar = slean_init::system::init::system::io::path_exists(&ltar_file);
    let ltar = file_opt(jm, has_ltar, ltar_file, "ltar")?;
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

    /// spec 031 FR18: a library linked with others is asked about once for each of them, not once for
    /// each way to reach it (64 libraries, each linked with the two before it), and is never loaded
    /// when one of them, however far below, needs an archive's.
    #[test]
    fn each_library_below_a_module_is_looked_at_once() {
        let of = |tag: &str| {
            let mut libs: Vec<Obj> = Vec::new();
            for i in 0..64usize {
                let deps: Vec<Obj> = libs[i.saturating_sub(2)..].to_vec();
                libs.push(crate::build::common::dynlib(
                    LString::new(&format!("{tag}{i}")),
                    LString::new(&format!("/no/such/{tag}{i}.so")).into_obj(),
                    LArray::from_vec(deps).into_obj(),
                    true,
                ));
            }
            libs
        };
        let (kept, needing) = (of("kept"), of("needing"));
        note_needs_archived(&lean_types::init::system::file_path::FilePath::mk(
            LString::new("/no/such/needing0.so"),
        ));
        let mut archived = Archived::default();
        assert!(!archived.has(&kept[63]));
        assert_eq!(archived.0.len(), 64);
        assert!(needing.iter().rev().all(|l| archived.has(l)));
        assert_eq!(archived.0.len(), 128);
    }
}
