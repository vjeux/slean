//! spec 015 FR77: the precompiled libraries that the `lean` of a module loads in memory
//! (`slean_ir::library`), in the place of the shared libraries stock Lake links.
//!
//! A module that imports from a library Lake precompiles has it loaded whole, with every library it
//! imports, before `lean` imports anything ([`import_libs`]). Lake says which and in what order as stock
//! Lake does, with a file for each that names its modules, their files and what their initializers do.
//! It passes them where a shared library's path goes, so `lake build`, `lake lean`, `lake setup-file` and
//! the editor all load the same.
//!
//! A library that needs C code (or link arguments) is a shared library, and so is one that the lakefile has
//! `lean` load (`plugins`, `dynlibs`), and every one that such a one imports, whose code its own is linked
//! to: the C compiler builds them, as stock Lake's does. No library is loaded both ways: the code in
//! memory calls a shared one there.

use crate::build::fetch::{build_info_fetch, fetch_beside};
use crate::build::infos;
use crate::build::job_m::{JobM, Store};
use crate::build::module_imports::{ModKey, archived_lib_job, ir_name, steps_c_file};
use crate::build::native_precompile;
use crate::build::trace::{build_trace_mix, build_trace_nil, of_hash, without_inputs};
use crate::config::{lean_lib, module as md, package};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePathApi;
use slean_ir::library::{LoadList, ModuleAt};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The extension of the files that say what to load.
const EXTENSION: &str = "slean-load";

/// Whether the library at `path` is one `lean` loads in memory.
pub(crate) fn is_list(path: &str) -> bool {
    Path::new(path).extension().is_some_and(|e| e == EXTENSION)
}

/// What a build function is given.
pub(crate) struct Cx<'a> {
    pub fetch: Obj,
    pub pkg: &'a LOption<Obj>,
    pub stack: &'a Obj,
    pub store: &'a Store,
    pub ctx: &'a Obj,
}

/// A value and the log so far, else the failed `EResult`.
type Fetched<T> = Result<(T, Obj), Obj>;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn parts(r: Obj) -> Fetched<Obj> {
    let c = r.ctor().expect("an EResult");
    match c.tag() {
        0 => Ok((c.field(0).clone(), c.field(1).clone())),
        _ => Err(r),
    }
}

impl Cx<'_> {
    /// The job of `info`.
    fn job(&self, info: Obj, log: Obj) -> Fetched<Obj> {
        parts(build_info_fetch(
            info,
            self.fetch.clone(),
            self.pkg,
            self.stack,
            self.store,
            self.ctx,
            log,
        ))
    }

    /// The array that the job of `info` gives, once it is done.
    fn array(&self, info: Obj, log: Obj) -> Fetched<LArray<Obj>> {
        let (job, log) = self.job(info, log)?;
        let (all, log) = parts(crate::build::job_monad::job_await(job, log))?;
        Ok((LArray::from_obj(all), log))
    }
}

/// What Lake links one shared library of: a library, or a module of the importer's own library.
#[derive(Clone)]
enum Unit {
    Library(Obj),
    Module(Obj),
}

impl Unit {
    fn lib(&self) -> &Obj {
        match self {
            Unit::Library(lib) => lib,
            Unit::Module(m) => field(m, 0),
        }
    }

    /// Its name (`Dynlib.name`).
    fn name(&self) -> LString {
        match self {
            Unit::Library(lib) => lean_lib::lib_name(lib.clone()),
            Unit::Module(m) => md::module_dynlib_name(m.clone()),
        }
    }

    /// The facet that builds its shared library.
    fn shared_info(&self) -> Obj {
        match self {
            Unit::Library(lib) => infos::lean_lib_shared(lib.clone()),
            Unit::Module(m) => infos::module_dynlib(m.clone()),
        }
    }

    /// The module whose initializer runs when it is loaded, if it is a plugin.
    fn plugin(&self) -> Option<Name> {
        match self {
            Unit::Library(lib) if lean_lib::is_plugin(lib.clone()) => {
                lean_lib::roots(lib).get(0).cloned()
            }
            Unit::Library(_) => None,
            Unit::Module(m) => Some(Name::cast_ref(field(m, 1)).clone()),
        }
    }

    /// Whether its package's build directory came from a downloaded archive (spec 031 FR18).
    fn is_archived(&self) -> bool {
        crate::build::package::from_archive(&lean_lib::lib_package(self.lib()))
    }

    fn modules(&self, cx: &Cx<'_>, log: Obj) -> Fetched<LArray<Obj>> {
        match self {
            Unit::Library(lib) => cx.array(infos::modules(lib.clone()), log),
            Unit::Module(m) => Ok((LArray::from_vec(vec![m.clone()]), log)),
        }
    }

    /// The other libraries its modules import, which Lake links it to, in the order it does.
    fn imports(&self, cx: &Cx<'_>, log: Obj) -> Fetched<LArray<Obj>> {
        let of = |cx: &Cx<'_>, log: Obj| {
            let own = Name::cast_ref(field(self.lib(), 1)).clone();
            let mut seen = BTreeSet::from([ModKey(own)]);
            let mut libs = Vec::new();
            let (modules, mut log) = self.modules(cx, log)?;
            for m in modules.iter() {
                let imports = match self {
                    Unit::Library(_) => infos::trans_imports(m.clone()),
                    Unit::Module(_) => infos::imports(m.clone()),
                };
                let (imports, l) = cx.array(imports, log)?;
                log = l;
                for i in imports.iter() {
                    let lib = field(i, 0);
                    if seen.insert(ModKey(Name::cast_ref(field(lib, 1)).clone())) {
                        libs.push(lib.clone());
                    }
                }
            }
            Ok((done(LArray::from_vec(libs).into_obj()), log))
        };
        let (job, log) = self.beside("imports", &|_| true, of, cx, log)?;
        let (libs, log) = parts(crate::build::job_monad::job_await(job, log))?;
        Ok((LArray::from_obj(libs), log))
    }

    /// The job `create` makes, kept in the store beside that of its shared library, named `what`; one a
    /// plan recorded is taken if it is `usable`.
    fn beside(
        &self,
        what: &str,
        usable: &dyn Fn(&Obj) -> bool,
        create: impl FnOnce(&Cx<'_>, Obj) -> Fetched<Obj>,
        cx: &Cx<'_>,
        log: Obj,
    ) -> Fetched<Obj> {
        let pkg = LOption::some(lean_lib::lib_package(self.lib()).clone());
        let info = self.shared_info();
        let run = |fetch: Obj, stack: &Obj, log: Obj| {
            let cx = Cx {
                fetch,
                pkg: &pkg,
                stack,
                ..*cx
            };
            match create(&cx, log) {
                Ok((job, log)) => Obj::new_ctor(0, [job, log], 0).finish(),
                Err(r) => r,
            }
        };
        let (stack, store) = (cx.stack, cx.store);
        parts(fetch_beside(
            &info, what, usable, stack, store, cx.ctx, log, run,
        ))
    }

    /// The job of its shared library, as stock Lake fetches it; of an archive's, which is never built, its
    /// recorded trace, if it has one.
    fn shared(&self, cx: &Cx<'_>, log: Obj) -> Fetched<Option<Obj>> {
        if self.is_archived() {
            return Ok((self.recorded(), log));
        }
        let (job, log) = cx.job(self.shared_info(), log)?;
        Ok((Some(job), log))
    }

    fn recorded(&self) -> Option<Obj> {
        let (file, plugin) = match self {
            Unit::Library(lib) => (
                lean_lib::shared_lib_file(lib.clone()),
                lean_lib::is_plugin(lib.clone()),
            ),
            Unit::Module(m) => (md::module_dynlib_file(m.clone()), true),
        };
        archived_lib_job(
            crate::build::module_imports::dynlib_kind(),
            self.name(),
            file,
            plugin,
        )
    }

    /// The job of what `lean` loads it by: a `Dynlib` whose file lists its modules, `in_shared` when their
    /// code is in its shared library, which `lean` loads too.
    fn list(&self, in_shared: bool, cx: &Cx<'_>, log: Obj) -> Fetched<Obj> {
        let what = match in_shared {
            true => "modules",
            false => "code",
        };
        // (a recorded one's file can be gone with the cache)
        let usable = |lib: &Obj| crate::plan::obs::exists(path_of(field(lib, 0)));
        let create = |cx: &Cx<'_>, log: Obj| {
            let (modules, mut log) = self.modules(cx, log)?;
            let mut jobs = Vec::new();
            for m in modules.iter() {
                let (job, l) = cx.job(infos::module_ir_arts(m.clone()), log)?;
                jobs.push(job);
                log = l;
            }
            let name = LString::new(&format!("{}:{what}", self.name().as_str()));
            let jobs =
                crate::build::job_monad::collect_array(&LArray::from_vec(jobs), name.clone());
            let (name, modules) = (lean_obj::Shared::new(name), lean_obj::Shared::new(modules));
            let library = lean_lib::shared_lib_file(self.lib().clone());
            let library = PathBuf::from(library.to_string().as_str());
            let plugin = self.plugin().filter(|_| !in_shared);
            let plugin = plugin.map(lean_obj::Shared::new);
            let body = move |jm: &mut JobM<'_>, arts: Obj, _: &LOption<Obj>| {
                let root = plugin.as_ref().map(|p| ir_name(p.get()));
                let arts = LArray::<Obj>::from_obj(arts);
                let of = (library.clone(), in_shared);
                let (list, trace) =
                    describe(modules.get(), &arts, of, root).map_err(|e| jm.log.error(&e))?;
                let file = written(&list).map_err(|e| jm.log.error(&e))?;
                jm.set_trace(trace);
                Ok(crate::build::common::dynlib(
                    name.get().clone(),
                    file_path(&file),
                    LArray::<Obj>::new().into_obj(),
                    plugin.is_some(),
                ))
            };
            let job = crate::build::common::map_job_kind_sync(
                crate::build::module_imports::dynlib_kind(),
                jobs,
                body,
                false,
                cx.fetch.clone(),
                cx.pkg,
                cx.stack,
                cx.store,
                cx.ctx,
                &build_trace_nil(LString::new("<nil>")),
            );
            Ok((job, log))
        };
        self.beside(what, &usable, create, cx, log)
    }
}

/// A job that is done, of the value `v`.
fn done(v: Obj) -> Obj {
    let state = crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        build_trace_nil(LString::new("<nil>")),
        lean_obj::Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let result = Obj::new_ctor(0, [v, state], 0).finish();
    let task = lean_obj::LTask::pure(result).into_obj();
    crate::build::job_basic::of_task(Obj::boxed(0), task, LString::new(""))
}

fn path_of(file: &Obj) -> PathBuf {
    let file = lean_types::init::system::file_path::FilePath::cast_ref(file);
    PathBuf::from(file.to_string().as_str())
}

fn file_path(file: &Path) -> Obj {
    use lean_types::init::system::file_path::FilePath;
    FilePath::mk(LString::new(&file.to_string_lossy())).into_obj()
}

/// The modules `modules`, whose artifacts are `arts` (`ModuleOutputArtifacts`), as `lean` loads them, and
/// the trace of what they are: their names, the artifacts of their code and what their initializers do,
/// in the same words wherever they are built. `library`: the shared library they are in, or would be.
fn describe(
    modules: &LArray<Obj>,
    arts: &LArray<Obj>,
    (library, in_shared): (PathBuf, bool),
    root: Option<slean_ir::name::Name>,
) -> Result<(LoadList, Obj), String> {
    let some = |o: &Obj| LOption::<Obj>::cast_ref(o).get().cloned();
    let path = |a: &Obj| path_of(field(a, 1));
    let mut files = Vec::new();
    let mut traces = Vec::new();
    for (m, a) in modules.iter().zip(arts.iter()) {
        let olean = field(a, 0);
        let [server, private, ir_sig, ir, c] = [1, 2, 4, 5, 6].map(|i| some(field(a, i)));
        let id = package::id_q(md::module_pkg(m));
        files.push((
            ir_name(Name::cast_ref(field(m, 1))),
            id.get().map(|id| id.as_str().to_string()),
            path(olean),
            ir.as_ref().map(path),
            c.as_ref().map(path).or_else(|| steps_c_file(m)),
        ));
        let code = [Some(olean.clone()), server, private, ir_sig, ir];
        let code = code
            .iter()
            .flatten()
            .map(crate::config::artifact::artifact_trace);
        traces.push(code.fold(build_trace_nil(LString::new("code")), build_trace_mix));
    }
    let list = slean_base::concurrency::par_map(files.len(), |i| {
        let (name, package, olean, ir, c) = files[i].clone();
        let ir = ir.filter(|ir| *ir != olean);
        ModuleAt::new(name, package.as_deref(), (olean, ir), c, in_shared)
    });
    let modules = list.into_iter().collect::<Result<Vec<_>, _>>()?;
    let mut trace = build_trace_nil(LString::new("loaded"));
    for (m, code) in modules.iter().zip(traces) {
        let name = m.name.to_string();
        let does = crate::build::trace::of_bytes(&m.what_it_does());
        trace = build_trace_mix(trace, of_hash(does, LString::new(&name)));
        trace = build_trace_mix(trace, code);
    }
    let plugins = root.into_iter().collect();
    let list = LoadList {
        library,
        modules,
        plugins,
    };
    Ok((list, without_inputs(trace)))
}

/// The file of `list`, in the user's cache, named after its contents: what a run loads from it stays the
/// same, and runs that load the same share it.
fn written(list: &LoadList) -> Result<PathBuf, String> {
    let bytes = list.encode();
    let dir = slean_base::cache_dir("load-lists")
        .unwrap_or_else(|| std::env::temp_dir().join("slean-load-lists"));
    let name = blake3::hash(&bytes).to_hex();
    let file = dir.join(&name[..32]).with_extension(EXTENSION);
    if std::fs::read(&file).is_ok_and(|b| b == bytes) {
        // (used now: `slean gc` removes those unused for long)
        let _ = std::fs::File::options()
            .append(true)
            .open(&file)
            .and_then(|f| f.set_modified(std::time::SystemTime::now()));
        return Ok(file);
    }
    crate::plan::obs::mutate("write", &file);
    slean_base::replace::replace_file(&file, &bytes)
        .map_err(|e| format!("{}: {e}", file.display()))?;
    slean_base::evict_lru(&dir, slean_base::lru::LOAD_LISTS_BUDGET, &[&file]);
    Ok(file)
}

/// What a run loads, each after what it imports, as Lake orders it (`mkLoadOrder`).
#[derive(Default)]
struct Order {
    units: Vec<Unit>,
    /// The places of the libraries each imports.
    imports: Vec<Vec<usize>>,
    /// The place of each library, once it has one.
    places: BTreeMap<ModKey, Option<usize>>,
}

impl Order {
    fn push(&mut self, unit: Unit, imports: Vec<usize>) -> usize {
        self.units.push(unit);
        self.imports.push(imports);
        self.units.len() - 1
    }

    fn all(&mut self, libs: &LArray<Obj>, cx: &Cx<'_>, log: Obj) -> Fetched<Vec<usize>> {
        let mut log = log;
        let mut places = Vec::new();
        for lib in libs.iter() {
            let (place, l) = self.library(lib, cx, log)?;
            places.extend(place);
            log = l;
        }
        Ok((places, log))
    }

    /// The library `lib`, after those it imports; `None` for one that imports itself through another.
    fn library(&mut self, lib: &Obj, cx: &Cx<'_>, log: Obj) -> Fetched<Option<usize>> {
        let key = || ModKey(Name::cast_ref(field(lib, 1)).clone());
        if let Some(place) = self.places.get(&key()) {
            return Ok((*place, log));
        }
        self.places.insert(key(), None);
        let unit = Unit::Library(lib.clone());
        let (libs, log) = unit.imports(cx, log)?;
        let (imports, log) = self.all(&libs, cx, log)?;
        let place = self.push(unit, imports);
        self.places.insert(key(), Some(place));
        Ok((Some(place), log))
    }
}

/// The places of `from` and of what `next` says each leads to.
fn reach(n: usize, from: impl Fn(usize) -> bool, next: &[Vec<usize>]) -> Vec<bool> {
    let mut reached = vec![false; n];
    let mut work: Vec<usize> = (0..n).filter(|i| from(*i)).collect();
    while let Some(i) = work.pop() {
        if !std::mem::replace(&mut reached[i], true) {
            work.extend(&next[i]);
        }
    }
    reached
}

/// `Module.fetchImportLibs self imps precompileModules precompileImports` and `fetchImportLibs mods`: the
/// jobs of what the `lean` of `this` (or of a file of no module) loads for its imports `imps`: for each
/// other library imported, the library, when it (or every import) precompiles; for the modules of its
/// own, each module, when they precompile.
pub(crate) fn import_libs(
    this: Option<&Obj>,
    imps: &LArray<Obj>,
    precompile_modules: bool,
    precompile_imports: bool,
    cx: &Cx<'_>,
    log: Obj,
) -> Fetched<Vec<Obj>> {
    let own = this.map(|m| ModKey(Name::cast_ref(field(field(m, 0), 1)).clone()));
    let mut order = Order::default();
    let mut wanted = Vec::new();
    let mut log = log;
    for imp in imps.iter() {
        let lib = field(imp, 0);
        let is_own = own.as_ref() == Some(&ModKey(Name::cast_ref(field(lib, 1)).clone()));
        let place = if is_own && precompile_modules {
            let unit = Unit::Module(imp.clone());
            let (libs, l) = unit.imports(cx, log)?;
            let (imports, l) = order.all(&libs, cx, l)?;
            log = l;
            Some(order.push(unit, imports))
        } else if !is_own && (precompile_imports || lean_lib::should_precompile(lib)) {
            let (place, l) = order.library(lib, cx, log)?;
            log = l;
            place
        } else {
            None
        };
        wanted.extend(place.filter(|p| !wanted.contains(p)));
    }
    // (a library the lakefile has it load, which one of these may import)
    let wanted_n = order.units.len();
    let mut in_lakefile = Vec::new();
    if !wanted.is_empty() {
        for lib in lakefiles(this, cx) {
            let (place, l) = order.library(&lib, cx, log)?;
            in_lakefile.extend(place.filter(|p| !order.units[*p].is_archived()));
            log = l;
        }
    }
    let n = order.units.len();
    // (a C function that a definition of another library loaded with it has the name of is that one)
    let c: Vec<_> = (order.units.iter())
        .map(|u| native_precompile::in_c(u.lib()))
        .collect();
    let is_lean = |f: &String| c.iter().any(|c| c.exports.contains(f));
    let needs_c = |i: usize| c[i].always || !c[i].functions.iter().all(is_lean);
    let in_c: Vec<bool> = (0..n)
        .map(|i| in_lakefile.contains(&i) || needs_c(i))
        .collect();
    let archived: Vec<bool> = order.units.iter().map(Unit::is_archived).collect();
    // The C code of an archive's library, or of one linked to an archive's, is never loaded (spec 031
    // FR18); what imports it runs as in a package that does not precompile.
    let to_archive = reach(n, |i| archived[i], &reversed(&order.imports));
    let left_out = reach(n, |i| in_c[i] && to_archive[i], &reversed(&order.imports));
    let shared = reach(n, |i| in_c[i] && !left_out[i], &order.imports);
    let in_memory = (0..wanted_n).any(|i| !shared[i] && !left_out[i]);
    let mut jobs = Vec::new();
    for (i, unit) in order.units[..wanted_n].iter().enumerate() {
        let is_wanted = wanted.contains(&i);
        if left_out[i] || shared[i] {
            if is_wanted || shared[i] && in_memory {
                let (job, l) = unit.shared(cx, log)?;
                log = l;
                jobs.extend(job);
            }
            if left_out[i] || !in_memory {
                continue;
            }
        }
        let (job, l) = unit.list(shared[i], cx, log)?;
        log = l;
        // spec 031 FR18: with an archive's library an importer's trace has what Lake recorded of it, so
        // that the archive's own modules are up to date.
        jobs.push(match archived[i] {
            true => retraced(job, unit.recorded().filter(|_| is_wanted), cx),
            false => job,
        });
    }
    Ok((jobs, log))
}

/// The libraries that the lakefile has the `lean` of `this` load (`dynlibs`, `plugins`), or of a file of no
/// module, as the root package's.
fn lakefiles(this: Option<&Obj>, cx: &Cx<'_>) -> Vec<Obj> {
    let ws = field(cx.ctx, 1);
    let (pkg, targets) = match this {
        Some(m) => (
            md::module_pkg(m),
            [
                md::module_dynlibs(m.clone()).into_obj(),
                md::module_plugins(m.clone()).into_obj(),
            ],
        ),
        None => {
            let root = crate::config::workspace::root(ws);
            let targets = [
                package::dynlibs(&root).into_obj(),
                package::plugins(&root).into_obj(),
            ];
            (root, targets)
        }
    };
    let library = |key| crate::build::target_fetch::library_of(key, &pkg, ws);
    let all = targets
        .iter()
        .flat_map(|t| LArray::<Obj>::cast_ref(t).iter());
    all.filter_map(library).collect()
}

/// The edges `edges`, the other way.
fn reversed(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut all = vec![Vec::new(); edges.len()];
    for (i, to) in edges.iter().enumerate() {
        to.iter().for_each(|&j| all[j].push(i));
    }
    all
}

/// The job `job` with the trace of the job `of`, or an empty one.
fn retraced(job: Obj, of: Option<Obj>, cx: &Cx<'_>) -> Obj {
    let of = of.map(lean_obj::Shared::new);
    let body = move |jm: &mut JobM<'_>, lib: Obj, _: &LOption<Obj>| {
        jm.set_trace(match &of {
            Some(of) => {
                let done = crate::build::job_monad::wait(of.get().clone());
                field(field(&done, 1), 1).clone()
            }
            None => build_trace_nil(LString::new("<nil>")),
        });
        Ok(lib)
    };
    crate::build::common::map_job_kind_sync(
        crate::build::module_imports::dynlib_kind(),
        job,
        body,
        false,
        cx.fetch.clone(),
        cx.pkg,
        cx.stack,
        cx.store,
        cx.ctx,
        &build_trace_nil(LString::new("<nil>")),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 015 FR77: what a library with C code imports is shared with it; what imports one is not.
    #[test]
    fn what_c_code_is_linked_to_is_shared() {
        // 0 is imported by 1 (with C) and 2; 3 imports both; 4 imports nothing.
        let imports = vec![vec![], vec![0], vec![0], vec![1, 2], vec![]];
        let shared = reach(5, |i| i == 1, &imports);
        assert_eq!(shared, [true, true, false, false, false]);
        let above = reach(5, |i| i == 1, &reversed(&imports));
        assert_eq!(above, [false, true, false, true, false]);
        assert!(is_list("/c/0f.slean-load") && !is_list("/c/libQ.so"));
    }
}
