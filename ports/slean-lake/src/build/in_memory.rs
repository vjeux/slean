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
//!
//! Whether a library needs C code, its configuration says ([`links_c`]), or the IR of its modules once they are built
//! ([`Unit::in_c`]), never their sources, where a macro may write an `@[extern]`. So which are shared is decided in
//! a job that waits for the modules, as whatever is loaded waits for them.
//!
//! A library of a package that a downloaded archive built (spec 031 FR18) has no native code in that archive any more. Where it
//! needs C code, its shared library is made here of the package's sources, as anybody's is ([`Unit::made`]), once a run loads it.
//! Where that fails, the build says why and goes on without it: its modules, and those of what imports it, are in memory then, and
//! a call of the code that isn't there ends the `lean` that makes it, with the reason ([`Unit::list`]). The archive's own modules
//! are taken as they came as long as the libraries that they loaded are the ones that these would load here ([`recorded`]).

use crate::build::fetch::{build_info_fetch, fetch_beside, fetch_content};
use crate::build::infos;
use crate::build::job_m::{JobM, Store};
use crate::build::job_monad::Ctx;
use crate::build::module_imports::{Archived, ModKey, ir_name, is_placeholder_c, steps_c_file};
use crate::build::trace::{build_trace_mix, build_trace_nil, of_hash, without_inputs};
use crate::build::why::{self, Said};
use crate::config::{config_target, lean_lib, module as md, package};
use crate::util::elog::{Failed, parts};
use lean_obj::{LArray, LString, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePathApi;
use slean_base::install::Tool;
use slean_ir::library::{LoadList, ModuleAt};
use slean_ir::precompile::InC;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

mod recorded;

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

impl Cx<'_> {
    /// The job of `info`.
    pub(crate) fn job(&self, info: Obj, log: Obj) -> Fetched<Obj> {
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

    /// The job of the content of `file` ([`fetch_content`]).
    pub(crate) fn content(
        &self,
        file: &lean_types::init::system::file_path::FilePath,
        log: Obj,
    ) -> Fetched<Obj> {
        parts(fetch_content(file, self.stack, self.store, self.ctx, log))
    }

    /// The job of what `body` makes of the value of `job`.
    fn map(&self, job: Obj, body: impl Body) -> Obj {
        crate::build::common::map_job_kind_sync(
            crate::build::module_imports::dynlib_kind(),
            job,
            move |jm: &mut JobM<'_>, value: Obj, _: &LOption<Obj>| body(jm, value),
            false,
            self.fetch.clone(),
            self.pkg,
            self.stack,
            self.store,
            self.ctx,
            &build_trace_nil(LString::new("<nil>")),
        )
    }

    /// The job that `body` makes, once the value of `job` is there.
    fn bind(&self, job: Obj, body: impl Body) -> Obj {
        crate::build::common::bind_job(
            job,
            body,
            self.fetch.clone(),
            self.pkg,
            self.stack,
            self.store,
            self.ctx,
            &build_trace_nil(LString::new("<nil>")),
        )
    }
}

/// What a job does once the value of the one it waits for is there.
trait Body: Fn(&mut JobM<'_>, Obj) -> Result<Obj, Failed> + Send + Sync + 'static {}
impl<F: Fn(&mut JobM<'_>, Obj) -> Result<Obj, Failed> + Send + Sync + 'static> Body for F {}

/// What Lake links one shared library of: a library, or a module of the importer's own library.
#[derive(Clone)]
enum Unit {
    Library(Shared<Obj>),
    Module(Shared<Obj>),
}

impl Unit {
    fn lib(&self) -> &Obj {
        match self {
            Unit::Library(lib) => lib.get(),
            Unit::Module(m) => field(m.get(), 0),
        }
    }

    /// Its name (`Dynlib.name`).
    fn name(&self) -> LString {
        match self {
            Unit::Library(lib) => lean_lib::lib_name(lib.get().clone()),
            Unit::Module(m) => md::module_dynlib_name(m.get().clone()),
        }
    }

    /// The facet that builds its shared library.
    fn shared_info(&self) -> Obj {
        match self {
            Unit::Library(lib) => infos::lean_lib_shared(lib.get().clone()),
            Unit::Module(m) => infos::module_dynlib(m.get().clone()),
        }
    }

    /// The module whose initializer runs when it is loaded, if it is a plugin.
    fn plugin(&self) -> Option<Name> {
        match self {
            Unit::Library(lib) if lean_lib::is_plugin(lib.get().clone()) => {
                lean_lib::roots(lib.get()).get(0).cloned()
            }
            Unit::Library(_) => None,
            Unit::Module(m) => Some(Name::cast_ref(field(m.get(), 1)).clone()),
        }
    }

    /// The module whose initializer `lean` runs where the lakefile has it load the shared library as a plugin: the one that
    /// the library's file is named after (`loadPlugin`), whether or not Lake takes the library for a plugin by itself
    /// ([`Unit::plugin`]).
    fn as_plugin(&self, cx: &Cx<'_>, log: Obj) -> Fetched<Option<Name>> {
        use slean_lean::compiler_ir::compiler::name_mangling::mk_module_initialization_function_name as of;
        let (modules, log) = self.modules(cx, log)?;
        let runs = slean_lean::env::load_dynlib::default_init_fn(&self.library_file()).ok();
        let name = |m: &Obj| Name::cast_ref(field(m, 1)).clone();
        let is_its = |m: &Name| {
            let id = package::id_q(lean_lib::lib_package(self.lib()));
            let phases = lean_types::lean::setup::IRPhases::All;
            runs.as_ref()
                .is_some_and(|f| of(m.clone(), &id, phases).as_str() == f.as_str())
        };
        Ok((modules.iter().map(name).find(is_its), log))
    }

    /// Whether its package's build directory came from a downloaded archive (spec 031 FR18).
    fn is_archived(&self) -> bool {
        crate::build::package::from_archive(&lean_lib::lib_package(self.lib()))
    }

    fn modules(&self, cx: &Cx<'_>, log: Obj) -> Fetched<LArray<Obj>> {
        match self {
            Unit::Library(lib) => cx.array(infos::modules(lib.get().clone()), log),
            Unit::Module(m) => Ok((LArray::from_vec(vec![m.get().clone()]), log)),
        }
    }

    /// Its modules, and the jobs that build them.
    fn built(&self, cx: &Cx<'_>, log: Obj) -> Fetched<(LArray<Obj>, Vec<Obj>)> {
        let (modules, mut log) = self.modules(cx, log)?;
        let mut jobs = Vec::with_capacity(modules.len());
        for m in modules.iter() {
            let (job, l) = cx.job(infos::module_lean_arts(m.clone()), log)?;
            jobs.push(job);
            log = l;
        }
        Ok(((modules, jobs), log))
    }

    /// [`Unit::in_c`] of a plugin that the lakefile names. What the text of its modules names that needs a process of its own (spec
    /// 044 FR48, FR50: `unsafe` code, the process's id) counts as what needs C: a run that loads a shared library has one from the start.
    fn in_c_of_plugin(&self, cx: &Cx<'_>, log: Obj) -> Fetched<Obj> {
        let (modules, log) = self.modules(cx, log)?;
        let (in_c, log) = self.in_c(cx, log)?;
        let create = |cx: &Cx<'_>, log: Obj| {
            let files = modules
                .iter()
                .map(|m| path_of(md::lean_file(m.clone()).as_obj()));
            let files: Vec<PathBuf> = files.collect();
            let body = move |jm: &mut JobM<'_>, in_c: Obj| {
                let mut in_c = in_c_of(&in_c);
                for file in &files {
                    let of = |e| format!("{}: {e}", file.display());
                    let text = std::fs::read_to_string(file).map_err(of);
                    let text = text.map_err(|e| jm.log.error(&e))?;
                    let alone = slean_base::own_process::named_in(&text);
                    in_c.needs.extend(alone.map(str::to_string));
                }
                Ok(in_c_obj(in_c))
            };
            Ok((cx.map(in_c, body), log))
        };
        self.beside("what is in C of the plugin", create, cx, log)
    }

    /// The job of what its modules, once they are built, have to do with C ([`in_c_of`]).
    fn in_c(&self, cx: &Cx<'_>, log: Obj) -> Fetched<Obj> {
        let create = |cx: &Cx<'_>, log: Obj| {
            let ((modules, jobs), log) = self.built(cx, log)?;
            let name = LString::new(&format!("{}:C", self.name().as_str()));
            let jobs = crate::build::job_monad::collect_array(&LArray::from_vec(jobs), name);
            let modules = Shared::new(modules);
            let body = move |jm: &mut JobM<'_>, arts: Obj| {
                let in_c = in_c(modules.get(), &LArray::from_obj(arts));
                Ok(in_c_obj(in_c.map_err(|e| jm.log.error(&e))?))
            };
            Ok((cx.map(jobs, body), log))
        };
        self.beside("what is in C", create, cx, log)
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
        parts(fetch_beside(
            &info, what, cx.stack, cx.store, cx.ctx, log, run,
        ))
    }

    /// The job of its shared library, as stock Lake fetches it.
    fn shared(&self, cx: &Cx<'_>, log: Obj) -> Fetched<Obj> {
        cx.job(self.shared_info(), log)
    }

    /// spec 031 FR18: the job that makes the shared library of a downloaded archive's here, of the package's sources, once its modules
    /// are there. It gives why that failed, or "", and doesn't fail itself: the build goes on without the library, and warns. So its
    /// jobs are apart until they are done, and the build's monitor doesn't take one that failed for the build's failure
    /// ([`crate::build::register::Apart`]).
    fn made(&self, cx: &Cx<'_>, log: Obj) -> Fetched<Obj> {
        let create = |cx: &Cx<'_>, log: Obj| {
            let ((_, jobs), log) = self.built(cx, log)?;
            let name = LString::new(&format!("{}:built", self.name().as_str()));
            let built = crate::build::job_monad::collect_array(&LArray::from_vec(jobs), name);
            let unit = self.clone();
            let body = move |jm: &mut JobM<'_>, _: Obj| {
                let (may_build, unit) = (!jm.no_build(), unit.clone());
                jm.run_fetch(|cx, log| Ok((unit.made_of_sources(may_build, cx), log)))
            };
            let made = cx.bind(built, body);
            if let Unit::Library(lib) = self {
                let library = Name::cast_ref(field(lib.get(), 1));
                crate::build::register::show(cx.ctx, &format!("{library}:shared"), &made);
            }
            Ok((made, log))
        };
        self.beside("made here", create, cx, log)
    }

    /// [`Unit::made`], its modules built: first the libraries that it's linked with, as the modules' objects are compiled for
    /// nothing where one of those isn't to be had.
    fn made_of_sources(&self, may_build: bool, cx: &Cx<'_>) -> Obj {
        let making = Making::new(self, "", may_build, cx);
        let empty = || LArray::<Obj>::new().into_obj();
        let libraries = making.own.with_cx(|cx| {
            let of = LOption::some(lean_lib::lib_package(self.lib()).clone());
            let cx = crate::build::library::FCx {
                fetch: &cx.fetch,
                pkg: &of,
                stack: cx.stack,
                store: cx.store,
                ctx: cx.ctx,
            };
            let jobs = crate::build::library::linked_libraries(&cx, self.lib(), empty());
            let caption = LString::new("link libraries");
            jobs.map_or_else(failed, |(jobs, _)| {
                crate::build::job_monad::collect_array(&LArray::from_vec(jobs), caption)
            })
        });
        let not_made = |making: &Making, r: &Obj, why: &str| {
            let said = making.not_made(r, why);
            said.map_or_else(ended, |why| done(LString::new(&why).into_obj()))
        };
        let why = |r: &Obj| why_it_failed(&why::said(r));
        let end = move |r: &Obj| {
            // (one that the lakefile gives by its file isn't linked, but loaded before what needs it, but for Windows)
            let gone = value_of(r).map(|all| {
                let mut archived = Archived::default();
                let all = LArray::<Obj>::cast_ref(all).iter();
                all.filter_map(|l| archived.lacks(l)).next()
            });
            match gone {
                None => return not_made(&making, r, &why(r)),
                Some(Some(file)) => return not_made(&making, r, &only_downloaded(&file)),
                Some(None) => {}
            }
            let whole = making.own.with_cx(|cx| {
                match cx.job(making.unit.shared_info(), empty()) {
                    Ok((job, _)) => job,
                    // (a target that the lakefile names isn't there)
                    Err(r) => failed(r),
                }
            });
            let making = making.clone();
            crate::build::job_monad::after(&whole, move |r: &Obj| match value_of(r) {
                Some(_) => {
                    making.is_made();
                    done(LString::new("").into_obj())
                }
                None => not_made(&making, r, &why(r)),
            })
        };
        crate::build::job_monad::after(&libraries, end)
    }

    /// Where its shared library is.
    fn library_file(&self) -> lean_types::init::system::file_path::FilePath {
        match self {
            Unit::Library(lib) => lean_lib::shared_lib_file(lib.get().clone()),
            Unit::Module(m) => md::module_dynlib_file(m.get().clone()),
        }
    }

    /// The job of what `lean` loads it by: a `Dynlib` whose file lists its modules; those of a shared library
    /// where `shared` is the job of that. An error for one in memory with an extern that the C compiler
    /// refuses, in stock Lean (spec 003 FR26): it has no library to load then. `lacks`: why the shared library that it needs
    /// isn't there, or "" ([`Unit::made`]). `as_plugin`: the module whose initializer runs as it's loaded, of a plugin that the
    /// lakefile names; else that's the library's own word ([`Unit::plugin`]).
    fn list(
        &self,
        shared: Option<Obj>,
        lacks: &str,
        as_plugin: Option<&Name>,
        cx: &Cx<'_>,
        log: Obj,
    ) -> Fetched<Obj> {
        let is_shared = shared.is_some();
        let lacks = lacks.to_string();
        let create = |cx: &Cx<'_>, log: Obj| {
            // (where the shared library is, or what the modules have to do with C)
            let (first, log) = match shared {
                Some(job) => (job, log),
                None => self.in_c(cx, log)?,
            };
            let ((modules, arts), log) = self.built(cx, log)?;
            let jobs = std::iter::once(first).chain(arts).collect();
            // (Lake loads one library of each name, and has one for a library and its root module)
            let what = match self {
                Unit::Library(_) if as_plugin.is_some() => "code of the plugin",
                Unit::Library(_) => "code",
                Unit::Module(_) => "code of the module",
            };
            let name = LString::new(&format!("{}:{what}", self.name().as_str()));
            let jobs =
                crate::build::job_monad::collect_array(&LArray::from_vec(jobs), name.clone());
            let (name, modules) = (Shared::new(name), Shared::new(modules));
            let library = lean_lib::shared_lib_file(self.lib().clone());
            let library = PathBuf::from(library.to_string().as_str());
            // (a shared library runs its initializers itself)
            let plugin = as_plugin.cloned().or_else(|| self.plugin());
            let plugin = plugin.filter(|_| !is_shared).map(Shared::new);
            let by_c = as_plugin.is_some();
            let body = move |jm: &mut JobM<'_>, arts: Obj| {
                let root = plugin.as_ref().map(|p| ir_name(p.get()));
                let mut arts: Vec<Obj> = LArray::<Obj>::from_obj(arts).iter().cloned().collect();
                let first = arts.remove(0);
                let library = match is_shared {
                    // (`Dynlib.path`: wherever Lake has it)
                    true => path_of(field(&first, 0)),
                    false => {
                        let refused = in_c_of(&first).refused;
                        // (what its C compiler says is among the reasons already)
                        if !refused.is_empty() && lacks.is_empty() {
                            return Err(jm.log.error(&refused.join("\n")));
                        }
                        library.clone()
                    }
                };
                let arts = LArray::from_vec(arts);
                let library = (library, is_shared);
                let (mut list, trace) = describe(modules.get(), &arts, library, root, by_c)
                    .map_err(|e| jm.log.error(&e))?;
                list.lacks = lacks.clone();
                let file = written(&list).map_err(|e| jm.log.error(&e))?;
                jm.set_trace(trace);
                if !lacks.is_empty() {
                    jm.add_trace(lacking_trace());
                }
                Ok(crate::build::common::dynlib(
                    name.get().clone(),
                    file_path(&file),
                    LArray::<Obj>::new().into_obj(),
                    plugin.is_some(),
                ))
            };
            Ok((cx.map(jobs, body), log))
        };
        let what = match (is_shared, as_plugin) {
            (true, _) => "in a file",
            (false, None) => "code",
            (false, Some(_)) => "code of the plugin",
        };
        self.beside(what, create, cx, log)
    }
}

/// Native code of a downloaded archive's package that is made here, by jobs that the build's monitor doesn't know until they are done.
#[derive(Clone)]
struct Making {
    /// Whose: a library's, or for what else its modules load (`part`).
    unit: Unit,
    part: &'static str,
    may_build: bool,
    apart: crate::build::register::Apart,
    /// What a build function is given that registers its jobs apart.
    own: Ctx,
}

impl Making {
    fn new(unit: &Unit, part: &'static str, may_build: bool, cx: &Cx<'_>) -> Making {
        let apart = crate::build::register::Apart::of(cx.ctx);
        Making {
            unit: unit.clone(),
            part,
            may_build,
            own: Ctx::new(cx.fetch.clone(), cx.pkg, cx.stack, cx.store, &apart.ctx()),
            apart,
        }
    }

    /// It's there.
    fn is_made(&self) {
        self.apart.tell(false);
        self.keep_reason("");
    }

    /// Why it isn't made here, where the reason is `why` and `r` what failed; the build's monitor says it, too, once of each library
    /// (whose modules' own libraries fail for the same reason). Where nothing may be built, the reason is that of the build that tried;
    /// if none did, `r` stays a failure, as of anything else that isn't up to date. And so it does where the build was ended for
    /// another failure (`--fail-fast`): nobody tried to the end.
    fn not_made(&self, r: &Obj, why: &str) -> Result<String, Obj> {
        let kept = || slean_base::observe::read_to_string(self.reason_file()).ok();
        let known = if self.may_build { None } else { kept() };
        if self.own.canceled() || (!self.may_build && known.is_none()) {
            self.apart.tell(self.own.canceled());
            return Err(r.clone());
        }
        let package = package::pretty_name(lean_lib::lib_package(self.unit.lib()));
        let package = package.as_str();
        let library = Name::cast_ref(field(self.unit.lib(), 1)).to_string();
        let why = known.unwrap_or_else(|| {
            format!("the native part of the package `{package}` can't be made here, as {why}")
        });
        if self.may_build {
            self.apart.tell(true);
            self.keep_reason(&why);
            // (no warning: with `--wfail` the build ends as with stock Lake)
            let note = format!("{why}\nThe build goes on without it, and what calls it fails.");
            let say = |_: &Cx<'_>, log: Obj| {
                self.apart.note(&format!("{library}:shared"), &note);
                Ok((done(LString::new("").into_obj()), log))
            };
            let whole = Unit::Library(Shared::new(self.unit.lib().clone()));
            let empty = LArray::<Obj>::new().into_obj();
            let once = "said not to be made here";
            let _ = self.own.with_cx(|cx| whole.beside(once, say, cx, empty));
        }
        Ok(why)
    }

    /// The file beside its shared library's place that says why that isn't there, for a run that may not build, as the editor's.
    fn reason_file(&self) -> PathBuf {
        let file = path_of(self.unit.library_file().as_obj());
        file.with_added_extension(format!("{}why", self.part))
    }

    /// Keeps `why`, or that nothing is lacking ("").
    fn keep_reason(&self, why: &str) {
        let file = self.reason_file();
        let kept = slean_base::observe::read_to_string(&file).unwrap_or_default();
        if kept != why {
            slean_base::observe::mutate("write", &file);
            // (without it the next one that may not build is told to build)
            let _ = match why.is_empty() {
                true => std::fs::remove_file(&file),
                false => std::fs::create_dir_all(file.parent().unwrap_or(&file))
                    .and_then(|()| slean_base::replace::replace_file(&file, why.as_bytes())),
            };
        }
    }
}

/// The job of the extern libraries (`extern_lib`) of the package of `lib`, which the `lean` of its modules loads where they load native
/// code: `Dynlib`s. spec 031 FR18: of a downloaded archive's package those that can be made here, and why the others can't is said as of
/// a library ([`Unit::made`]).
pub(crate) fn extern_libs(lib: &Obj, cx: &Cx<'_>, log: Obj) -> Fetched<Obj> {
    let all = config_target::extern_libs(lean_lib::lib_package(lib));
    let fetched = |cx: &Cx<'_>, log: Obj| {
        let (mut jobs, mut log) = (Vec::new(), log);
        for el in all.iter() {
            let (job, l) = cx.job(infos::extern_lib_dynlib(el.clone()), log)?;
            jobs.push(job);
            log = l;
        }
        Ok((LArray::from_vec(jobs), log))
    };
    let whole = |jobs: &LArray<Obj>| {
        let caption = LString::new("package external libraries");
        crate::build::job_monad::collect_array(jobs, caption)
    };
    let unit = Unit::Library(Shared::new(lib.clone()));
    if all.is_empty() || !unit.is_archived() {
        let (jobs, log) = fetched(cx, log)?;
        return Ok((whole(&jobs), log));
    }
    let create = |cx: &Cx<'_>, log: Obj| {
        let may_build = field(cx.ctx, 0).ctor().expect("a BuildConfig").u8(2) == 0;
        let making = Making::new(&unit, "package.", may_build, cx);
        let (jobs, log) = making.own.with_cx(|cx| fetched(cx, log))?;
        let job = whole(&jobs);
        let jobs = Shared::new(jobs);
        let end = move |r: &Obj| {
            if value_of(r).is_some() {
                making.is_made();
                return ended(r.clone());
            }
            if let Err(r) = making.not_made(r, &why_it_failed(&why::said(r))) {
                return ended(r);
            }
            // (all of them have ended by now)
            let results = jobs
                .get()
                .iter()
                .map(|j| crate::build::job_monad::wait(j.clone()));
            let made: Vec<Obj> = results.filter(|r| value_of(r).is_some()).collect();
            let trace = |r: &Obj| field(field(r, 1), 1).clone();
            let all = made
                .iter()
                .map(trace)
                .fold(lacking_trace(), build_trace_mix);
            let value = |r: &Obj| value_of(r).expect("it's made").clone();
            let made = LArray::from_vec(made.iter().map(value).collect());
            done_with(made.into_obj(), all)
        };
        let made = crate::build::job_monad::after(&job, end);
        // (the monitor waits for it, and so learns of what it tells)
        let package = package::pretty_name(lean_lib::lib_package(unit.lib()));
        let caption = format!("{}: extern libraries", package.as_str());
        crate::build::register::show(cx.ctx, &caption, &made);
        Ok((made, log))
    };
    unit.beside("its package's libraries", create, cx, log)
}

/// What the trace of a module has that is built without native code it loads elsewhere: it may go another way without it (`first |
/// native_decide | …`), and is built again once the code is there.
fn lacking_trace() -> Obj {
    let said = "without its native code";
    of_hash(
        crate::build::trace::of_bytes(said.as_bytes()),
        LString::new(said),
    )
}

/// A job that is done, of the value `v`.
fn done(v: Obj) -> Obj {
    done_with(v, build_trace_nil(LString::new("<nil>")))
}

/// [`done`], with the trace `trace`.
pub(crate) fn done_with(v: Obj, trace: Obj) -> Obj {
    let state = crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        trace,
        lean_obj::Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    ended(Obj::new_ctor(0, [v, state], 0).finish())
}

/// A job that is done, of the result `r`.
fn ended(r: Obj) -> Obj {
    crate::build::job_basic::of_result(Obj::boxed(0), r, LString::new(""))
}

fn path_of(file: &Obj) -> PathBuf {
    let file = lean_types::init::system::file_path::FilePath::cast_ref(file);
    PathBuf::from(file.to_string().as_str())
}

fn file_path(file: &Path) -> Obj {
    use lean_types::init::system::file_path::FilePath;
    FilePath::mk(LString::new(&file.to_string_lossy())).into_obj()
}

/// The artifacts of a module's code: its data and its IR (of one in a pack each of these is the pack).
fn code_of(arts: &Obj) -> [Vec<Obj>; 2] {
    let some = |i: usize| LOption::<Obj>::cast_ref(field(arts, i)).get().cloned();
    let data = [Some(field(arts, 0).clone()), some(1), some(2)];
    let ir = [some(4), some(5)];
    [
        data.into_iter().flatten().collect(),
        ir.into_iter().flatten().collect(),
    ]
}

/// What `of` says of each of the modules `modules`, whose artifacts are `arts`: of its place, its name and the files
/// of its code ([`ModuleAt`]'s).
fn each<T: Send>(
    modules: &LArray<Obj>,
    arts: &LArray<Obj>,
    of: impl Fn(usize, slean_ir::name::Name, (Vec<PathBuf>, Vec<PathBuf>)) -> Result<T, String> + Sync,
) -> Result<Vec<T>, String> {
    let files = |(m, a): (&Obj, &Obj)| {
        let paths = |of: &Vec<Obj>| of.iter().map(|a| path_of(field(a, 1))).collect();
        let [mut data, mut ir]: [Vec<PathBuf>; 2] = code_of(a).each_ref().map(paths);
        data.dedup();
        ir.retain(|ir| !data.contains(ir));
        (ir_name(Name::cast_ref(field(m, 1))), (data, ir))
    };
    let files: Vec<_> = modules.iter().zip(arts.iter()).map(files).collect();
    let said = slean_base::desks::each(files.len(), |i| {
        let (name, files) = files[i].clone();
        of(i, name, files)
    });
    said.into_iter().collect()
}

/// What the modules `modules`, whose artifacts are `arts`, have to do with C, by their IR.
fn in_c(modules: &LArray<Obj>, arts: &LArray<Obj>) -> Result<InC, String> {
    let said = each(modules, arts, |_, name, files| {
        let mut in_c = ModuleAt::by_files(name.clone(), files)?.in_c()?;
        let in_module = |why: &mut String| *why = format!("{name}: {why}");
        in_c.refused.iter_mut().for_each(in_module);
        Ok(in_c)
    })?;
    Ok(said.into_iter().sum())
}

/// `in_c` as the value of a job, and what one of those says.
fn in_c_obj(in_c: InC) -> Obj {
    let list = |l: Vec<String>| LArray::from_vec(l.iter().map(|s| LString::new(s)).collect());
    let lists = [in_c.needs, in_c.exports, in_c.refused].map(|l| list(l).into_obj());
    Obj::new_ctor(0, lists, 0).finish()
}

fn in_c_of(value: &Obj) -> InC {
    let list = |i| LArray::<LString>::cast_ref(field(value, i)).iter();
    let [needs, exports, refused] =
        [0, 1, 2].map(|i| list(i).map(|s| s.as_str().to_string()).collect());
    InC {
        needs,
        exports,
        refused,
    }
}

/// Whether `SLEAN_TUNE=precompile=clang` asks for Lake's precompilation with clang.
fn clang_wanted() -> bool {
    clang_wanted_by(slean_base::tune::<String>("precompile").as_deref())
}

/// [`clang_wanted`] for `SLEAN_TUNE`'s `precompile` value: `clang` asks.
fn clang_wanted_by(value: Option<&str>) -> bool {
    value == Some("clang")
}

/// Whether the configuration of the library `lib` says that its shared library has C code: clang is asked for, its
/// package declares an `extern_lib` (Lake links that native code into its shared libraries), or it or its
/// package links native code (`moreLinkObjs`, `moreLinkLibs`, `moreLinkArgs`).
fn links_c(lib: &Obj) -> bool {
    clang_wanted()
        || lean_lib::links_native_code(lib)
        || !config_target::extern_libs(lean_lib::lib_package(lib)).is_empty()
}

/// The modules `modules`, whose artifacts are `arts` (`ModuleOutputArtifacts`), as `lean` loads them, and
/// the trace of what they are: their names, the artifacts of their code and what their initializers do,
/// in the same words wherever they are built. `library`: the shared library stock Lake makes of them, and
/// whether the run loads that one, which is there. `by_c`: of a plugin that a lakefile names, whose modules those that load it
/// needn't import, the trace has the C of each where there is one, which is what stock Lake goes by; so an edit of a comment or a
/// proof there builds none of them again.
fn describe(
    modules: &LArray<Obj>,
    arts: &LArray<Obj>,
    (library, shared): (PathBuf, bool),
    root: Option<slean_ir::name::Name>,
    by_c: bool,
) -> Result<(LoadList, Obj), String> {
    let mut whose = Vec::new();
    let mut traces = Vec::new();
    for (m, a) in modules.iter().zip(arts.iter()) {
        let c = Some(field(a, 6)).filter(|c| !is_placeholder_c(c));
        let c = c.map(|c| path_of(field(c, 1))).or_else(|| steps_c_file(m));
        let id = package::id_q(md::module_pkg(m));
        whose.push((id.get().map(|id| id.as_str().to_string()), c));
        let [data, ir] = code_of(a);
        let code = data.iter().chain(&ir);
        let code = code.map(crate::config::artifact::artifact_trace);
        traces.push(code.fold(build_trace_nil(LString::new("code")), build_trace_mix));
    }
    let modules = each(modules, arts, |i, name, files| {
        let (package, c) = &whose[i];
        match shared {
            true => ModuleAt::by_files(name, files),
            false => ModuleAt::new(name, package.as_deref(), files, c.clone()),
        }
    })?;
    let mut trace = build_trace_nil(LString::new("loaded"));
    for (m, code) in modules.iter().zip(traces) {
        let name = m.name.to_string();
        if let Some(c) = m.c_text().filter(|_| by_c) {
            let c = crate::build::trace::of_bytes(&c);
            trace = build_trace_mix(trace, of_hash(c, LString::new(&name)));
            continue;
        }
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
        lacks: String::new(),
    };
    Ok((list, without_inputs(trace)))
}

/// The file of `list`, in the user's cache, or without one beside where its shared library would be, named
/// after its contents: what a run loads from it stays the same, and runs that load the same share it. (Never
/// in a directory that others can write to: it says what code runs.)
fn written(list: &LoadList) -> Result<PathBuf, String> {
    let bytes = list.encode();
    let lists = slean_base::Cache::LoadLists;
    let beside = || Some(list.library.parent()?.join(lists.name()));
    let dir = lists.dir().or_else(beside);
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
    lists.trim(&dir, &[&file]);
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
        let unit = Unit::Library(Shared::new(lib.clone()));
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
        let unit = Unit::Module(Shared::new(m.clone()));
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

/// What a run loads, each after what it imports, and what is known of it before its modules are built.
#[derive(Clone)]
struct Loads {
    units: Vec<Unit>,
    /// The places of the libraries each imports.
    imports: Vec<Vec<usize>>,
    /// The places of those that the run imports from, and how many of all its imports bring: the rest are here
    /// because the lakefile names one.
    wanted: Vec<usize>,
    imported: usize,
    /// The places of those that the lakefile names and that have to be shared libraries, whatever is in them.
    named: Vec<usize>,
    /// The targets that the lakefile names as plugins (`plugins`), in their order.
    plugins: Vec<Plugin>,
    /// Whether each is an archive's, and whether its configuration says that it has C code ([`links_c`]).
    archived: Vec<bool>,
    links_c: Vec<bool>,
    /// Whether the run is of a module of an archive's package.
    of_archive: bool,
}

/// A target that the lakefile has `lean` load as a plugin.
#[derive(Clone)]
struct Plugin {
    /// The package whose lakefile it is, and the target.
    of: Shared<Obj>,
    target: Shared<Obj>,
    /// Of the shared library of one that can be in memory: its place, and the module whose initializer runs.
    in_memory: Option<(usize, Shared<Name>)>,
}

/// Of each library that a run loads, why its shared library, which it needs, isn't there: "" for all others.
type Lacks = Vec<String>;

impl Loads {
    /// [`Lacks`] where all are there.
    fn lacks_none(&self) -> Lacks {
        vec![String::new(); self.units.len()]
    }

    /// What the modules of each have to do with C, by the value of the job that asked it of those whose configuration doesn't say it.
    fn said_of(&self, said: Obj) -> Vec<InC> {
        let said = LArray::<Obj>::from_obj(said);
        let mut said = said.iter().map(in_c_of);
        let of = |links: &bool| (!links).then(|| said.next()).flatten().unwrap_or_default();
        self.links_c.iter().map(of).collect()
    }

    /// Which are shared libraries, where `in_c` says what the modules of each have to do with C, and `lacks` which of them can't be.
    fn shared(&self, in_c: &[InC], lacks: &Lacks) -> Vec<bool> {
        let roots = roots(
            &self.imports,
            |i| {
                let name = |o: &Obj, at| ModKey(Name::cast_ref(field(o, at)).clone());
                let lib = self.units[i].lib();
                (name(field(lib, 0), 2), name(lib, 1))
            },
            |i| !lacks[i].is_empty(),
            |i| self.named.contains(&i) || (self.is_plugin(i) && !in_c[i].exports.is_empty()),
            |i| self.links_c[i] || !in_c[i].needs.is_empty(),
            |i| !in_c[i].exports.is_empty(),
        );
        reach(self.units.len(), |i| roots[i], &self.imports)
    }

    /// Whether the library at the place `i` is one of the lakefile's plugins that can be in memory.
    fn is_plugin(&self, i: usize) -> bool {
        let places = self.plugins.iter().filter_map(|p| p.in_memory.as_ref());
        places.into_iter().any(|(place, _)| *place == i)
    }

    /// The job of the lakefile's plugins, where `shared` says which libraries are shared: each as stock Lake fetches it, but for those in
    /// memory.
    fn plugins(&self, shared: &[bool], cx: &Cx<'_>, log: Obj) -> Fetched<Obj> {
        let (mut jobs, mut log) = (Vec::new(), log);
        for p in &self.plugins {
            let in_memory = p.in_memory.as_ref().filter(|(i, _)| !shared[*i]);
            let (job, l) = match in_memory {
                Some((i, module)) => self.units[*i].list(None, "", Some(module.get()), cx, log)?,
                None => parts(crate::build::target_fetch::target_fetch_in_port(
                    crate::build::module_imports::dynlib_kind(),
                    p.of.get().clone(),
                    p.target.get().clone(),
                    cx.fetch.clone(),
                    cx.pkg,
                    cx.stack,
                    cx.store,
                    cx.ctx,
                    log,
                ))?,
            };
            jobs.push(job);
            log = l;
        }
        let caption = LString::new("module plugins");
        let jobs = crate::build::job_monad::collect_array(&LArray::from_vec(jobs), caption);
        Ok((jobs, log))
    }

    /// The job of the `Dynlib`s that `lean` loads, where `shared` says which are shared libraries. Those among them of downloaded
    /// archives are made first ([`Unit::made`]); where one can't be made, it's asked again which are shared, without it.
    fn job(&self, shared: Vec<bool>, in_c: Vec<InC>, cx: &Cx<'_>, log: Obj) -> Fetched<Obj> {
        let is_made = |i: &usize| self.archived[*i] && shared[*i];
        let of: Vec<usize> = (0..self.units.len()).filter(is_made).collect();
        let none = self.lacks_none();
        if of.is_empty() {
            return self.loaded(&shared, &none, cx, log);
        }
        let (mut made, mut log) = (Vec::new(), log);
        // (what these are linked to, where that is nobody's archive's: its failure is the build's)
        let above = reach(
            self.units.len(),
            |i| self.archived[i],
            &reversed(&self.imports),
        );
        for i in (0..self.units.len()).filter(|i| shared[*i] && !above[*i]) {
            (_, log) = self.units[i].shared(cx, log)?;
        }
        for &i in &of {
            let (job, l) = self.units[i].made(cx, log)?;
            made.push(job);
            log = l;
        }
        let name = LString::new("made here");
        let made = crate::build::job_monad::collect_array(&LArray::from_vec(made), name);
        let loads = self.clone();
        let body = move |jm: &mut JobM<'_>, made: Obj| {
            let mut lacks = none.clone();
            for (&i, why) in of.iter().zip(LArray::<LString>::cast_ref(&made).iter()) {
                lacks[i] = why.as_str().to_string();
            }
            jm.run_fetch(|cx, log| {
                let shared = loads.shared(&in_c, &lacks);
                // (what needs one that can't be made says why, too)
                let above = loads.above(&lacks);
                loads.loaded(&shared, &above, cx, log)
            })
        };
        Ok((cx.bind(made, body), log))
    }

    /// `lacks`, with the reason of each that lacks its shared library said of what imports it, too: neither is one.
    fn above(&self, lacks: &Lacks) -> Lacks {
        let mut all = lacks.clone();
        // (each comes after what it imports)
        for i in 0..all.len() {
            if all[i].is_empty() {
                let of = self.imports[i].iter().find(|j| !all[**j].is_empty());
                all[i] = of.map(|j| all[*j].clone()).unwrap_or_default();
            }
        }
        all
    }

    /// The job of the `Dynlib`s, where `shared` says which are shared libraries, all of which are there or can be built, and `lacks` of the
    /// others which lack one.
    fn loaded(&self, shared: &[bool], lacks: &Lacks, cx: &Cx<'_>, log: Obj) -> Fetched<Obj> {
        let mut jobs = Vec::new();
        let mut log = log;
        // All of them shared libraries: as stock Lake, which loads what they are linked to with them.
        let is_there = |i: usize| !shared[i] && self.is_plugin(i);
        let all = shared[..self.imported].iter().all(|s| *s)
            && !(self.imported..shared.len()).any(is_there);
        let own = |i: &usize| all && self.wanted.contains(i);
        for i in (0..self.imported).filter(own) {
            let (job, l) = self.units[i].shared(cx, log)?;
            log = l;
            jobs.push(job);
        }
        // Else in the same order, each as itself or by the list of its modules, and the shared ones by both.
        let names = self.units.iter().map(|u| u.name().as_str().to_string());
        let names: std::sync::Arc<BTreeSet<String>> = std::sync::Arc::new(names.collect());
        // (a plugin in memory that no import brings is with the lakefile's plugins: [`Loads::plugins`])
        let is_here = |i: usize| !all && (i < self.imported || !is_there(i));
        for (i, unit) in self.units.iter().enumerate().filter(|(i, _)| is_here(*i)) {
            let mut file = None;
            if shared[i] {
                let (job, l) = unit.shared(cx, log)?;
                log = l;
                let names = names.clone();
                let without_them = move |lib| without(lib, &names);
                jobs.push(changed(job.clone(), without_them, job.clone(), cx));
                file = Some(job);
            }
            let (job, l) = unit.list(file, &lacks[i], None, cx, log)?;
            log = l;
            jobs.push(job);
        }
        let caption = LString::new("import dynlibs");
        let jobs = crate::build::job_monad::collect_array(&LArray::from_vec(jobs), caption);
        // spec 031 FR18: an importer's trace has the code that the run loads, of an archive's library, too: a module of it may have been built
        // again since. A module of an archive has there what Lake recorded, as long as that says the same.
        let in_memory = !shared.contains(&true) && lacks.iter().all(String::is_empty);
        match self.of_archive && in_memory && !self.wanted.is_empty() {
            true => self.as_recorded(jobs, cx, log),
            false => Ok((jobs, log)),
        }
    }
}

/// The jobs of what the `lean` of a file loads, each of an array of `Dynlib`s.
pub(crate) struct Libraries {
    /// For its imports.
    pub imports: Obj,
    /// What the lakefile names as plugins (`plugins`).
    pub plugins: Obj,
}

/// `Module.fetchImportLibs self imps precompileModules precompileImports` and `fetchImportLibs mods`: the
/// job of what the `lean` of `this` (or of a file of no module) loads for its imports `imps`, an array of
/// `Dynlib`s: for each other library imported, the library, when it (or every import) precompiles; for the
/// modules of its own, each module, when they precompile. Which of them are shared libraries is known
/// once the modules are built, unless their configuration makes all of them that.
pub(crate) fn import_libs(
    this: Option<&Obj>,
    imps: &LArray<Obj>,
    precompile_modules: bool,
    precompile_imports: bool,
    cx: &Cx<'_>,
    log: Obj,
) -> Fetched<Libraries> {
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
        } else if !is_own && (precompile_imports || lean_lib::should_precompile(lib)) {
            let (place, l) = order.library(lib, cx, log)?;
            log = l;
            place
        } else {
            None
        };
        wanted.extend(place.filter(|p| !wanted.contains(p)));
    }
    let imported = order.units.len();
    let of_archive = this.is_some_and(|m| crate::build::package::from_archive(&md::module_pkg(m)));
    let (package, targets) = lakefiles(this, cx);
    let workspace = field(cx.ctx, 1);
    let mut plugins = Vec::new();
    for target in LArray::<Obj>::cast_ref(&targets[1]).iter() {
        let lib = crate::build::target_fetch::shared_library_of(target, &package, workspace);
        let is_lean =
            |lib: &Obj| !links_c(lib) && !Unit::Library(Shared::new(lib.clone())).is_archived();
        let mut in_memory = None;
        if let Some(lib) = lib.filter(|lib| !of_archive && is_lean(lib)) {
            let (place, l) = order.library(&lib, cx, log)?;
            log = l;
            // (stock Lean loads no plugin that calls what isn't there yet, so one that imports another library is left to the loader)
            if let Some(i) = place.filter(|i| order.imports[*i].is_empty()) {
                let (module, l) = order.units[i].as_plugin(cx, log)?;
                log = l;
                in_memory = module.map(|m| (i, Shared::new(m)));
            }
        }
        plugins.push(Plugin {
            of: Shared::new(package.clone()),
            target: Shared::new(target.clone()),
            in_memory,
        });
    }
    let mut named = Vec::new();
    let has_one = plugins.iter().any(|p| p.in_memory.is_some());
    if !wanted.is_empty() || has_one {
        let is_shared = plugins.iter().map(|p| p.in_memory.is_none());
        let dynlibs = LArray::<Obj>::cast_ref(&targets[0]).iter().cloned();
        let of_plugins = plugins.iter().zip(is_shared).filter(|(_, s)| *s);
        let of_plugins = of_plugins.map(|(p, _)| p.target.get().clone());
        for target in dynlibs.chain(of_plugins) {
            let of = crate::build::target_fetch::library_of(&target, &package, workspace);
            let Some((lib, module)) = of else { continue };
            let (place, l) = match module {
                Some(m) => order.module(&m, cx, log)?,
                None => order.library(&lib, cx, log)?,
            };
            named.extend(place);
            log = l;
        }
    }
    let Order { units, imports, .. } = order;
    let loads = Loads {
        archived: units.iter().map(Unit::is_archived).collect(),
        links_c: units.iter().map(|u| links_c(u.lib())).collect(),
        units,
        imports,
        wanted,
        imported,
        named,
        plugins,
        of_archive,
    };
    // (with an archive's library in the run everything that the lakefile names is a shared library: which are is asked twice there)
    let mut loads = loads;
    if loads.archived.contains(&true) {
        for p in &mut loads.plugins {
            loads.named.extend(p.in_memory.take().map(|(i, _)| i));
        }
    }
    let has_one = loads.plugins.iter().any(|p| p.in_memory.is_some());
    let unknown: Vec<InC> = loads.units.iter().map(|_| InC::default()).collect();
    let known = loads.shared(&unknown, &loads.lacks_none());
    if known[..imported].iter().all(|s| *s) && !loads.archived.contains(&true) && !has_one {
        let (plugins, log) = loads.plugins(&known, cx, log)?;
        let (imports, log) = loads.job(known, unknown, cx, log)?;
        return Ok((Libraries { imports, plugins }, log));
    }
    let mut said = Vec::new();
    for (i, unit) in loads.units.iter().enumerate() {
        // (its modules' C is compiled while the others' modules are built)
        if known[i] {
            (_, log) = match loads.archived[i] {
                true => unit.made(cx, log)?,
                false => unit.shared(cx, log)?,
            };
        }
        if !loads.links_c[i] {
            let (job, l) = match loads.is_plugin(i) {
                true => unit.in_c_of_plugin(cx, log)?,
                false => unit.in_c(cx, log)?,
            };
            said.push(job);
            log = l;
        }
    }
    let said =
        crate::build::job_monad::collect_array(&LArray::from_vec(said), LString::new("import C"));
    let plugins = match has_one {
        // (nothing to wait for)
        false => {
            let (plugins, l) = loads.plugins(&known, cx, log)?;
            log = l;
            plugins
        }
        true => {
            let loads = loads.clone();
            let body = move |jm: &mut JobM<'_>, said: Obj| {
                let shared = loads.shared(&loads.said_of(said), &loads.lacks_none());
                jm.run_fetch(|cx, log| loads.plugins(&shared, cx, log))
            };
            cx.bind(said.clone(), body)
        }
    };
    let body = move |jm: &mut JobM<'_>, said: Obj| {
        let in_c = loads.said_of(said);
        let shared = loads.shared(&in_c, &loads.lacks_none());
        jm.run_fetch(|cx, log| loads.job(shared, in_c, cx, log))
    };
    let imports = cx.bind(said, body);
    Ok((Libraries { imports, plugins }, log))
}

/// The job of the failure `r` (an `EResult`): it failed before it was a job.
fn failed(r: Obj) -> Obj {
    let c = r.ctor().expect("an EResult");
    let state = crate::build::job_basic::job_state(
        c.field(1).clone(),
        build_trace_nil(LString::new("<nil>")),
        lean_obj::Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    ended(Obj::new_ctor(1, [c.field(0).clone(), state], 0).finish())
}

/// The value of the job's result `r`, unless it failed.
fn value_of(r: &Obj) -> Option<&Obj> {
    let c = r.ctor().expect("a JobResult");
    (c.tag() == 0).then(|| c.field(0))
}

impl Said {
    /// What isn't installed here, by what the commands said: a program, or LLVM's C++ library, which a package asks for by
    /// `-stdlib=libc++`, where a header of it isn't found (C++'s own have no extension: `string`).
    fn lacks(&self) -> Option<String> {
        let quoted = |after: &str| Some(self.text.split_once(after)?.1.split_once('\'')?.0);
        let of_llvms = self.commands.contains("-stdlib=libc++");
        let (what, tools) = match quoted("could not execute external process '") {
            Some(program) => {
                let mut tools: Vec<Tool> = Tool::named(program).into_iter().collect();
                tools.extend((of_llvms && tools == [Tool::Clang]).then_some(Tool::Libcxx));
                (format!("`{program}`"), tools)
            }
            None => {
                let header = quoted("fatal error: '")?;
                if !of_llvms || header.contains(['.', '/']) {
                    return None;
                }
                ("LLVM's C++ library".to_string(), vec![Tool::Libcxx])
            }
        };
        let how = (!tools.is_empty()).then(|| format!(" ({})", slean_base::install::how(&tools)));
        Some(format!("{what} isn't installed{}", how.unwrap_or_default()))
    }
}

/// spec 031 FR18: why a package's native part couldn't be made, `said` what its jobs said: what isn't installed, with the command that
/// installs it, or else the words of what failed.
fn why_it_failed(said: &[Said]) -> String {
    said.iter().find_map(Said::lacks).unwrap_or_else(|| {
        let mut seen = BTreeSet::new();
        let text = |s: &Said| match s.caption.is_empty() {
            true => s.text.clone(),
            false => format!("{}: {}", s.caption, s.text),
        };
        let said = said.iter().map(text).filter(|s| seen.insert(s.clone()));
        let said: Vec<String> = said.map(|s| format!("\n{}", indented(&s))).collect();
        match said.is_empty() {
            true => "its build fails".to_string(),
            false => format!("its build fails:{}", said.concat()),
        }
    })
}

/// The same where nothing makes the file `file`.
fn only_downloaded(file: &str) -> String {
    let name = Path::new(file).file_name().unwrap_or_default();
    let name = name.to_string_lossy();
    format!("only its download has `{name}`, and slean runs no native code of a download")
}

/// `text`, each line of it two characters further in, and only its first lines if there are many.
fn indented(text: &str) -> String {
    const MOST: usize = 12;
    let lines: Vec<&str> = text.lines().collect();
    let shown = lines.iter().take(MOST).map(|l| format!("  {l}"));
    let left = lines.len().saturating_sub(MOST);
    let more = (left > 0).then(|| format!("  … ({left} more lines)"));
    shown.chain(more).collect::<Vec<_>>().join("\n")
}

/// Whether a file with the imports `imports` (`ModuleImport`s) has attributes, extensions or commands of Lake's in it: whether they name a module of
/// the toolchain's `Lake` that initializes something, or a module of anybody's that imports one, directly or through others. (Asked once those are
/// built. Of one that has no input, whoever builds it says why.)
pub(crate) fn is_on_lake(imports: &LArray<Obj>, cx: &Cx<'_>, log: Obj) -> Fetched<bool> {
    let env = field(field(cx.ctx, 1), 0);
    // (`LeanInstall.leanLibDir`)
    let lib = path_of(field(field(env, 1), 3));
    let is_lakes =
        |i: &Obj| initializes_lake(&ir_name(Name::cast_ref(field(field(i, 0), 0))), &lib);
    if imports.iter().any(is_lakes) {
        return Ok((true, log));
    }
    let mut log = log;
    for m in imports
        .iter()
        .filter_map(|i| LOption::<Obj>::cast_ref(field(i, 1)).get())
    {
        let of = |fetch: Obj, stack: &Obj, log: Obj| {
            let cx = Cx {
                fetch,
                stack,
                ..*cx
            };
            let asked = cx
                .job(infos::input(m.clone()), log.clone())
                .and_then(|(job, log)| {
                    let (input, _) = parts(crate::build::job_monad::job_await(job, log.clone()))?;
                    is_on_lake(LArray::<Obj>::cast_ref(field(&input, 3)), &cx, log)
                });
            let (is_on, log) = asked.unwrap_or((false, log));
            Obj::new_ctor(0, [done(Obj::boxed(is_on.into())), log], 0).finish()
        };
        let input = infos::input(m.clone());
        let (job, l) = parts(fetch_beside(
            &input, "on Lake", cx.stack, cx.store, cx.ctx, log, of,
        ))?;
        let (is_on, l) = parts(crate::build::job_monad::job_await(job, l))?;
        log = l;
        if is_on.unbox() == Some(1) {
            return Ok((true, log));
        }
    }
    Ok((false, log))
}

/// Whether `m` is one of Lake's own modules, `Lake` or below it, in the toolchain's library `lib`, and initializes something or imports one of these
/// that does. (Most of them don't: `Lake.Toml`, say, or `Lake.Util.Version`.)
fn initializes_lake(m: &slean_ir::name::Name, lib: &Path) -> bool {
    type Known = BTreeMap<(PathBuf, slean_ir::name::Name), bool>;
    static KNOWN: slean_base::sync::Mutex<Known> = slean_base::sync::Mutex::new(BTreeMap::new());
    if m.parts().next().and_then(|p| p.as_str()) != Some("Lake") {
        return false;
    }
    let key = (lib.to_path_buf(), m.clone());
    let known = || KNOWN.lock().unwrap_or_else(|e| e.into_inner());
    let already = known().get(&key).copied();
    already.unwrap_or_else(|| {
        let does = || {
            let there = slean_ir::fileenv::OnDisk::find(m, &[lib.to_path_buf()])?;
            let (_, imports) = there.imports()?;
            let through = imports.iter().any(|(i, _)| initializes_lake(i, lib));
            Ok::<_, String>(through || there.initializes()?)
        };
        let does = does().unwrap_or(false);
        known().insert(key, does);
        does
    })
}

/// Which libraries are shared libraries for a reason of their own, `imports` saying what each imports: one that needs C
/// code (`needs_c`) or that the lakefile names (`is_named`), and one that has a function for C code (`exports`) where
/// one that it imports needs C code, or a module of its own library (`library`, its package's too, as two may have a
/// library of one name, which Lake then takes for one): that code may call it. Not where any
/// other needs C code: an extern there would get what this one happens to export under its name. What they import is
/// shared with them. One that lacks the code it needs (`lacks`) can't be linked, nor can what imports it: all of
/// those are in memory (spec 031 FR18).
fn roots<K: Ord>(
    imports: &[Vec<usize>],
    library: impl Fn(usize) -> K,
    lacks: impl Fn(usize) -> bool,
    is_named: impl Fn(usize) -> bool,
    needs_c: impl Fn(usize) -> bool,
    exports: impl Fn(usize) -> bool,
) -> Vec<bool> {
    let n = imports.len();
    let importers = reversed(imports);
    let above_lack = reach(n, lacks, &importers);
    let in_c: Vec<bool> = (0..n).map(|i| !above_lack[i] && needs_c(i)).collect();
    let above_c = reach(n, |i| in_c[i], &importers);
    let with_c: BTreeSet<K> = (0..n).filter(|i| in_c[*i]).map(&library).collect();
    let may_be_called = |i| (above_c[i] || with_c.contains(&library(i))) && exports(i);
    let is_root = |i| in_c[i] || is_named(i) || may_be_called(i);
    (0..n).map(|i| !above_lack[i] && is_root(i)).collect()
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

/// The targets that the lakefile has the `lean` of `this` load, `dynlibs` and `plugins`, or of a file of no module the root package's;
/// and whose lakefile that is.
fn lakefiles(this: Option<&Obj>, cx: &Cx<'_>) -> (Obj, [Obj; 2]) {
    match this {
        Some(m) => (
            md::module_pkg(m),
            [
                md::module_dynlibs(m.clone()).into_obj(),
                md::module_plugins(m.clone()).into_obj(),
            ],
        ),
        None => {
            let root = crate::config::workspace::root(field(cx.ctx, 1));
            let targets = [
                package::dynlibs(&root).into_obj(),
                package::plugins(&root).into_obj(),
            ];
            (root, targets)
        }
    }
}

/// The edges `edges`, the other way.
fn reversed(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut all = vec![Vec::new(); edges.len()];
    for (i, to) in edges.iter().enumerate() {
        to.iter().for_each(|&j| all[j].push(i));
    }
    all
}

/// The job of what `to` makes of the job `job`'s value, with the trace of the job `of`.
fn changed(job: Obj, to: impl Fn(Obj) -> Obj + Send + Sync + 'static, of: Obj, cx: &Cx<'_>) -> Obj {
    let of = Shared::new(of);
    let body = move |jm: &mut JobM<'_>, value: Obj| {
        let done = crate::build::job_monad::wait(of.get().clone());
        jm.set_trace(field(field(&done, 1), 1).clone());
        Ok(to(value))
    };
    cx.map(job, body)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR18: a lacking compiler, or a lacking C++ library, is one sentence; anything else is what the build said.
    #[test]
    fn what_a_package_lacks_is_said_in_one_sentence() {
        let why = |text: &str, commands: &str| {
            let (text, commands) = (text.to_string(), commands.to_string());
            let caption = String::new();
            why_it_failed(&[Said {
                caption,
                text,
                commands,
                wants_rebuild: false,
            }])
        };
        let how = |tools: &[Tool]| format!(" ({})", slean_base::install::how(tools));
        let no = |program: &str| {
            format!(
                "cvc5/ffi.o: stderr:\ncould not execute external process '{program}'\nexternal command '{program}' exited with code 255"
            )
        };
        let ffi = ".> clang -c -o ffi.o ffi/ffi.cpp -std=c++17 -stdlib=libc++";
        assert_eq!(
            why(&no("clang"), ffi),
            format!(
                "`clang` isn't installed{}",
                how(&[Tool::Clang, Tool::Libcxx])
            )
        );
        assert_eq!(
            why(&no("clang"), ".> clang -c -o a.o a.c"),
            format!("`clang` isn't installed{}", how(&[Tool::Clang]))
        );
        assert_eq!(why(&no("cmake"), ".> cmake ."), "`cmake` isn't installed");
        let header = "ffi.o: stderr:\nffi/ffi.cpp:8:10: fatal error: 'string' file not found\n    8 | #include <string>";
        assert_eq!(
            why(header, ffi),
            format!("LLVM's C++ library isn't installed{}", how(&[Tool::Libcxx]))
        );
        for (text, commands) in [
            (header, ".> clang++ -c -o ffi.o ffi/ffi.cpp"),
            (
                "a.o: stderr:\na.c:1:10: fatal error: 'gmp.h' file not found",
                ffi,
            ),
            ("a.o: stderr:\na.c:1:1: error: unknown type name 'x'", ffi),
        ] {
            let said = why(text, commands);
            let all = text.lines().map(|l| format!("\n  {l}")).collect::<String>();
            assert_eq!(said, format!("its build fails:{all}"));
        }
    }

    /// spec 015 FR21: `SLEAN_TUNE=precompile=clang` keeps Lake's precompilation with clang; unset
    /// or any other value, a pure-Lean precompiled library runs on slean's JIT/AOT.
    #[test]
    fn precompilation_goes_to_clang_only_when_asked() {
        assert!(clang_wanted_by(Some("clang")));
        for other in [Some("1"), Some(""), None] {
            assert!(!clang_wanted_by(other));
        }
    }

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
