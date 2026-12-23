//! spec 015 FR77: the precompiled libraries that the `lean` of a module loads in memory
//! (`slean_ir::library`), in the place of the shared libraries stock Lake links.
//!
//! A module that imports from a library Lake precompiles has it loaded whole, with every library it
//! imports, before `lean` imports anything ([`import_libs`]). Lake says which and in what order as stock
//! Lake does, with a file for each that names its modules, their files and what their initializers do.
//! It passes them where a shared library's path goes, so `lake build`, `lake lean`, `lake setup-file` and
//! the editor all load the same.
//!
//! Some of them are shared libraries, which are built and loaded as stock Lake's ([`roots`]): one that needs C
//! code (or link arguments), one that the lakefile has `lean` load (`plugins`, `dynlibs`), one that has a function
//! for the C code of a library that it imports or of its own, and all that these import, as they are linked to it. Each
//! module is in one place in a run, so where both kinds are loaded the files say what the shared ones have, too.

use crate::build::fetch::{build_info_fetch, fetch_beside};
use crate::build::infos;
use crate::build::job_m::{JobM, Store};
use crate::build::module_imports::{ModKey, archived_lib_job, ir_name, own_c, steps_c_file};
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

    /// The other libraries its modules import, in the order Lake links it to them: not the one that a module is
    /// said to be of which it contains itself.
    fn imports(&self, cx: &Cx<'_>, log: Obj) -> Fetched<LArray<Obj>> {
        let of = |cx: &Cx<'_>, log: Obj| {
            let own = Name::cast_ref(field(self.lib(), 1)).clone();
            let mut seen = BTreeSet::from([ModKey(own)]);
            let mut libs = Vec::new();
            let (modules, mut log) = self.modules(cx, log)?;
            let name = |m: &Obj| ModKey(Name::cast_ref(field(m, 1)).clone());
            let contained: BTreeSet<ModKey> = modules.iter().map(name).collect();
            for m in modules.iter() {
                let imports = match self {
                    Unit::Library(_) => infos::trans_imports(m.clone()),
                    Unit::Module(_) => infos::imports(m.clone()),
                };
                let (imports, l) = cx.array(imports, log)?;
                log = l;
                for i in imports.iter().filter(|i| !contained.contains(&name(i))) {
                    let lib = field(i, 0);
                    if seen.insert(ModKey(Name::cast_ref(field(lib, 1)).clone())) {
                        libs.push(lib.clone());
                    }
                }
            }
            Ok((done(LArray::from_vec(libs).into_obj()), log))
        };
        let (job, log) = self.beside("imports", of, cx, log)?;
        let (libs, log) = parts(crate::build::job_monad::job_await(job, log))?;
        Ok((LArray::from_obj(libs), log))
    }

    /// The job `create` makes, kept in the store beside that of its shared library, named `what`.
    fn beside(
        &self,
        what: &str,
        create: impl FnOnce(&Cx<'_>, Obj) -> Fetched<Obj>,
        cx: &Cx<'_>,
        log: Obj,
    ) -> Fetched<Obj> {
        let pkg = LOption::some(lean_lib::lib_package(self.lib()).clone());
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
        let info = self.shared_info();
        parts(fetch_beside(&info, what, cx.stack, cx.store, log, run))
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

    /// The job of what `lean` loads it by: a `Dynlib` whose file lists its modules; those of a shared library
    /// where `shared` is the job of that.
    fn list(&self, shared: Option<Obj>, cx: &Cx<'_>, log: Obj) -> Fetched<Obj> {
        let is_shared = shared.is_some();
        let create = |cx: &Cx<'_>, log: Obj| {
            let (modules, mut log) = self.modules(cx, log)?;
            let mut jobs: Vec<Obj> = shared.into_iter().collect();
            for m in modules.iter() {
                let (job, l) = cx.job(infos::module_lean_arts(m.clone()), log)?;
                jobs.push(job);
                log = l;
            }
            // (Lake loads one library of each name, and has one for a library and its root module)
            let what = match self {
                Unit::Library(_) => "code",
                Unit::Module(_) => "code of the module",
            };
            let name = LString::new(&format!("{}:{what}", self.name().as_str()));
            let jobs =
                crate::build::job_monad::collect_array(&LArray::from_vec(jobs), name.clone());
            let (name, modules) = (lean_obj::Shared::new(name), lean_obj::Shared::new(modules));
            let library = lean_lib::shared_lib_file(self.lib().clone());
            let library = PathBuf::from(library.to_string().as_str());
            // (a shared library runs its initializers itself)
            let plugin = self
                .plugin()
                .filter(|_| !is_shared)
                .map(lean_obj::Shared::new);
            let body = move |jm: &mut JobM<'_>, arts: Obj, _: &LOption<Obj>| {
                let root = plugin.as_ref().map(|p| ir_name(p.get()));
                let mut arts: Vec<Obj> = LArray::<Obj>::from_obj(arts).iter().cloned().collect();
                // (`Dynlib.path`: wherever Lake has it)
                let of_shared = is_shared.then(|| path_of(field(&arts.remove(0), 0)));
                let library = (of_shared.unwrap_or_else(|| library.clone()), is_shared);
                let (list, trace) =
                    describe(modules.get(), &arts, library, root).map_err(|e| jm.log.error(&e))?;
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
        self.beside(
            if is_shared { "in a file" } else { "code" },
            create,
            cx,
            log,
        )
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
/// in the same words wherever they are built. `library`: the shared library stock Lake makes of them, and
/// whether the run loads that one, which is there. An error where one in memory has an extern that the C compiler refuses, in
/// stock Lean (spec 003 FR26): it has no library to load then.
fn describe(
    modules: &LArray<Obj>,
    arts: &[Obj],
    (library, shared): (PathBuf, bool),
    root: Option<slean_ir::name::Name>,
) -> Result<(LoadList, Obj), String> {
    let some = |o: &Obj| LOption::<Obj>::cast_ref(o).get().cloned();
    let path = |a: &Obj| path_of(field(a, 1));
    let paths =
        |of: &[Option<&Obj>]| -> Vec<PathBuf> { of.iter().flatten().map(|a| path(a)).collect() };
    let mut files = Vec::new();
    let mut traces = Vec::new();
    for (m, a) in modules.iter().zip(arts.iter()) {
        let olean = field(a, 0);
        let [server, private, ir_sig, ir] = [1, 2, 4, 5].map(|i| some(field(a, i)));
        // (v4.33.1's artifacts always name a C: one that native mode has not written is none)
        let c = own_c(a).map(|(_, file)| file);
        let id = package::id_q(md::module_pkg(m));
        files.push((
            ir_name(Name::cast_ref(field(m, 1))),
            id.get().map(|id| id.as_str().to_string()),
            paths(&[Some(olean), server.as_ref(), private.as_ref()]),
            paths(&[ir_sig.as_ref(), ir.as_ref()]),
            c.or_else(|| steps_c_file(m)),
        ));
        let code = [Some(olean.clone()), server, private, ir_sig, ir];
        let code = code
            .iter()
            .flatten()
            .map(crate::config::artifact::artifact_trace);
        traces.push(code.fold(build_trace_nil(LString::new("code")), build_trace_mix));
    }
    let list = slean_base::concurrency::par_map(files.len(), |i| {
        let (name, package, mut data, mut ir, c) = files[i].clone();
        // (of one in a pack each of these is the pack)
        data.dedup();
        ir.retain(|ir| !data.contains(ir));
        if shared {
            return ModuleAt::in_shared(name, (data, ir));
        }
        let m = ModuleAt::new(name, package.as_deref(), (data, ir), c)?;
        match m.refused()?.join("\n") {
            wrong if wrong.is_empty() => Ok(m),
            wrong => Err(format!("{}: {wrong}", m.name)),
        }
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
        shared,
        modules,
        plugins,
    };
    Ok((list, without_inputs(trace)))
}

/// The file of `list`, in the user's cache, or without one beside where its shared library would be, named
/// after its contents: what a run loads from it stays the same, and runs that load the same share it. (Never
/// in a directory that others can write to: it says what code runs.)
fn written(list: &LoadList) -> Result<PathBuf, String> {
    let bytes = list.encode();
    let beside = || Some(list.library.parent()?.join("load-lists"));
    let dir = slean_base::cache_dir("load-lists").or_else(beside);
    let dir = dir.ok_or("no directory for the list of its modules")?;
    let file = dir.join(LoadList::file_name(&bytes));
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
    /// The place of each library, once it has one, and of each module that has a shared library of its own.
    places: BTreeMap<ModKey, Option<usize>>,
    modules: BTreeMap<ModKey, Option<usize>>,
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

    /// The module `m` by itself, after what its own shared library is linked to: the libraries that it imports, and of
    /// its own library the modules.
    fn module(&mut self, m: &Obj, cx: &Cx<'_>, log: Obj) -> Fetched<Option<usize>> {
        let name = |o: &Obj| ModKey(Name::cast_ref(field(o, 1)).clone());
        if let Some(place) = self.modules.get(&name(m)) {
            return Ok((*place, log));
        }
        self.modules.insert(name(m), None);
        let unit = Unit::Module(m.clone());
        let (libs, log) = unit.imports(cx, log)?;
        let (mut imports, log) = self.all(&libs, cx, log)?;
        let (all, mut log) = cx.array(infos::imports(m.clone()), log)?;
        let own = name(unit.lib());
        for import in all.iter().filter(|i| name(field(i, 0)) == own) {
            let (place, l) = self.module(import, cx, log)?;
            imports.extend(place);
            log = l;
        }
        let place = self.push(unit, imports);
        self.modules.insert(name(m), Some(place));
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

/// `Module.fetchImportLibs self imps compileSelf` (`compileSelf` both flags) and `fetchImportLibs mods`: the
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
            let (place, l) = order.module(imp, cx, log)?;
            log = l;
            place
        } else if !is_own && (precompile_imports || lean_lib::precompile_modules(lib)) {
            let (place, l) = order.library(lib, cx, log)?;
            log = l;
            place
        } else {
            None
        };
        wanted.extend(place.filter(|p| !wanted.contains(p)));
    }
    let n = order.units.len();
    let mut named = Vec::new();
    if !wanted.is_empty() {
        for (lib, module) in lakefiles(this, cx) {
            let (place, l) = match module {
                Some(m) => order.module(&m, cx, log)?,
                None => order.library(&lib, cx, log)?,
            };
            named.extend(place);
            log = l;
        }
    }
    let units = &order.units;
    let mut modules = Vec::with_capacity(n);
    for unit in units {
        let (its, l) = unit.modules(cx, log)?;
        modules.push(its);
        log = l;
    }
    let is_archived: Vec<bool> = units.iter().map(Unit::is_archived).collect();
    let roots = roots(
        &order.imports,
        |i| {
            let name = |o: &Obj, at| ModKey(Name::cast_ref(field(o, at)).clone());
            let lib = units[i].lib();
            (name(field(lib, 0), 2), name(lib, 1))
        },
        |i| is_archived[i],
        |i| named.contains(&i),
        |i| native_precompile::needs_c(units[i].lib(), &modules[i]),
        |i| native_precompile::exports_to_c(&modules[i]),
    );
    let shared = reach(units.len(), |i| roots[i], &order.imports);
    let mut jobs = Vec::new();
    // All of them shared libraries: as stock Lake, which loads what they are linked to with them.
    if (0..n).all(|i| shared[i]) {
        for unit in (0..n).filter(|i| wanted.contains(i)).map(|i| &units[i]) {
            let (job, l) = unit.shared(cx, log)?;
            log = l;
            jobs.extend(job);
        }
        return Ok((jobs, log));
    }
    // Else in the same order, each as itself or by the list of its modules, and the shared ones by both.
    let names: std::sync::Arc<BTreeSet<String>> =
        std::sync::Arc::new(units.iter().map(|u| u.name().as_str().into()).collect());
    for (i, unit) in units.iter().enumerate() {
        let mut file = None;
        if shared[i] {
            (file, log) = unit.shared(cx, log)?;
            let names = names.clone();
            let alone = move |lib| without(lib, &names);
            let job = file.clone();
            jobs.extend(job.map(|job| changed(job.clone(), alone, Some(job), cx)));
        }
        let (job, l) = unit.list(file, cx, log)?;
        log = l;
        // spec 031 FR18: with an archive's library an importer's trace has what Lake recorded of it, so
        // that the archive's own modules are up to date.
        jobs.push(match is_archived[i] {
            true => retraced(job, unit.recorded().filter(|_| wanted.contains(&i)), cx),
            false => job,
        });
    }
    Ok((jobs, log))
}

/// Which libraries are shared libraries for a reason of their own, `imports` saying what each imports: one that needs C
/// code (`needs_c`) or that the lakefile names (`is_named`), and one that has a function for C code (`exports`) where
/// one that it imports needs C code, or a module of its own library (`library`, its package's too, as two may have a
/// library of one name, which Lake then takes for one): that code may call it. Not where any
/// other needs C code: an extern there would get what this one happens to export under its name. What they import is
/// shared with them. An archive's library (`is_archived`) is never linked, nor is what imports it: all of
/// those are in memory (spec 031 FR18).
fn roots<K: Ord>(
    imports: &[Vec<usize>],
    library: impl Fn(usize) -> K,
    is_archived: impl Fn(usize) -> bool,
    is_named: impl Fn(usize) -> bool,
    needs_c: impl Fn(usize) -> bool,
    exports: impl Fn(usize) -> bool,
) -> Vec<bool> {
    let n = imports.len();
    let importers = reversed(imports);
    let above_archive = reach(n, is_archived, &importers);
    let in_c: Vec<bool> = (0..n).map(|i| !above_archive[i] && needs_c(i)).collect();
    let above_c = reach(n, |i| in_c[i], &importers);
    let with_c: BTreeSet<K> = (0..n).filter(|i| in_c[*i]).map(&library).collect();
    let may_be_called = |i| (above_c[i] || with_c.contains(&library(i))) && exports(i);
    let is_root = |i| in_c[i] || is_named(i) || may_be_called(i);
    (0..n).map(|i| !above_archive[i] && is_root(i)).collect()
}

/// The `Dynlib` `lib` without those of the libraries `listed` that it is linked to: `lean` loads them, or their modules,
/// in their own turn.
fn without(lib: Obj, listed: &BTreeSet<String>) -> Obj {
    let c = lib.ctor().expect("a Dynlib");
    let of = |i: usize| {
        let linked = LArray::<Obj>::cast_ref(c.field(i)).iter();
        let linked = linked.filter(|l| !listed.contains(LString::cast_ref(field(l, 1)).as_str()));
        LArray::from_vec(linked.cloned().collect()).into_obj()
    };
    Obj::new_ctor(0, [c.field(0).clone(), c.field(1).clone(), of(2), of(3)], 1)
        .u8(0, c.u8(0))
        .finish()
}

/// The libraries that the lakefile has the `lean` of `this` load (`dynlibs`, `plugins`), or of a file of no
/// module, as the root package's; with a module where it is that one's own shared library.
fn lakefiles(this: Option<&Obj>, cx: &Cx<'_>) -> Vec<(Obj, Option<Obj>)> {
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
    changed(job, |lib| lib, of, cx)
}

/// The job of what `to` makes of the job `job`'s value, with the trace of the job `of`, or an empty one.
fn changed(
    job: Obj,
    to: impl Fn(Obj) -> Obj + Send + Sync + 'static,
    of: Option<Obj>,
    cx: &Cx<'_>,
) -> Obj {
    let of = of.map(lean_obj::Shared::new);
    let body = move |jm: &mut JobM<'_>, value: Obj, _: &LOption<Obj>| {
        jm.set_trace(match &of {
            Some(of) => {
                let done = crate::build::job_monad::wait(of.get().clone());
                field(field(&done, 1), 1).clone()
            }
            None => build_trace_nil(LString::new("<nil>")),
        });
        Ok(to(value))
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

    /// spec 015 FR77: the shared libraries of a run are those that need C code or are named, those with a function
    /// for the C code below them or in their own library, and what these import; none of an archive's, nor what imports
    /// one. One that exports beside C code that it doesn't import (`OTHER`) stays in memory.
    #[test]
    fn a_shared_library_shares_what_it_imports() {
        // `C` imports `base`; `above` imports `C`; `pure` imports `base`; `other` imports nothing.
        const BASE: usize = 0;
        const C: usize = 1;
        const ABOVE: usize = 2;
        const PURE: usize = 3;
        const OTHER: usize = 4;
        let imports = vec![vec![], vec![BASE], vec![C], vec![BASE], vec![]];
        let own = |i: usize| i;
        let of = |library: fn(usize) -> usize,
                  archived: &[usize],
                  named: &[usize],
                  c: &[usize],
                  exports: &[usize]| {
            let roots = roots(
                &imports,
                library,
                |i| archived.contains(&i),
                |i| named.contains(&i),
                |i| c.contains(&i),
                |i| exports.contains(&i),
            );
            let shared = reach(5, |i| roots[i], &imports);
            let places = |of: Vec<bool>| (0..5).filter(|i| of[*i]).collect::<Vec<_>>();
            (places(roots), places(shared))
        };
        assert_eq!(of(own, &[], &[], &[C], &[]), (vec![C], vec![BASE, C]));
        assert_eq!(
            of(own, &[], &[], &[C], &[ABOVE, PURE, OTHER]),
            (vec![C, ABOVE], vec![BASE, C, ABOVE])
        );
        assert_eq!(of(own, &[], &[], &[], &[ABOVE, OTHER]), (vec![], vec![]));
        assert_eq!(
            of(own, &[], &[PURE], &[C], &[]),
            (vec![C, PURE], vec![BASE, C, PURE])
        );
        assert_eq!(
            of(own, &[BASE], &[PURE], &[C], &[ABOVE, OTHER]),
            (vec![], vec![])
        );
        // `C` and `other` are modules of one library, `pure` of another
        let of_c = |i: usize| if i == OTHER { C } else { i };
        assert_eq!(
            of(of_c, &[], &[], &[C], &[PURE, OTHER]),
            (vec![C, OTHER], vec![BASE, C, OTHER])
        );
    }
}
