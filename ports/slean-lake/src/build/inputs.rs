//! spec 031 FR136: what each job that slean does itself is made of, as one value ([`Inputs`]): objects, libraries,
//! programs, a module's C and its postponed code, a downloaded archive. The job's trace is made from that value, and
//! its work gets that value and nothing else, no job and no workspace, so a file can't be made of something that its
//! trace doesn't say. Stock Lake writes the two one beside the other (`Lake/Build/Common.lean`), and so did slean, in
//! 14 places: a job whose trace had forgotten an input would have kept a file made of the old one.
//!
//! The trace has what stock Lake's has, in its order, and slean's build at the end ([`By`]). What stock Lake leaves
//! out on purpose is a field too, and is left out by name ([`Traces::left_out`]).
//!
//! Two kinds of jobs aren't here. `lean` on a module runs the user's code, which may read anything, in stock Lake
//! too. And a lakefile's own targets give Lake an action of theirs (`buildFileUnlessUpToDate'`,
//! `buildArtifactUnlessUpToDate`).

#![forbid(unsafe_code)]
// `Inputs::trace` takes its value apart. A field that it neither traces nor leaves out by name doesn't compile.
#![deny(unused_variables)]

use crate::build::job_m::{JobM, Store};
use crate::build::{actions, common, module_imports as mi, module_misc as misc, trace};
use crate::config::module as md;
use crate::util::elog::{Failed, Log, TRACE};
use crate::util::proc::{NoAnswer, answer_to};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Shared, Value as _};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::init::system::io::OutputApi as _;
use lean_types::{Option as LOption, containers::OptionApi as _};

pub(crate) use door::{Traces, Work};

/// All that a job makes its file of.
pub(crate) trait Inputs: Send + Sync + 'static {
    /// How the file says which slean made it.
    const BY: By;

    /// Adds every input to the job's trace, in stock Lake's order: `let Self { … } = self;`, each field by its name. It
    /// fails only where the package's own action does ([`Traces::run`]).
    fn trace(&self, t: &mut Traces<'_, '_>) -> Result<(), Failed>;

    /// Makes `file` of them.
    fn make(&self, file: &FilePath, w: &mut Work<'_, '_>) -> Result<(), Failed>;
}

/// How the file of a job says which slean made it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum By {
    /// Its trace has slean's build (spec 017 FR64): a file that another build makes otherwise, native code above all.
    Build,
    /// The same, but one that stock Lake has made of the same inputs serves as well ([`made_by_stock`]): what's compiled of C, or an archive of that. Not what's linked, which slean does in
    /// its own way (spec 035 FR10).
    BuildOrStock,
    /// The file that keeps its trace has slean's number (spec 017 FR73), where this slean's own `lean` makes modules.
    Number,
    /// It needn't: slean has no part in what's in it.
    NotSaid,
}

/// What a value gets of its job.
mod door {
    use super::*;

    /// A trace in the making.
    pub(crate) struct Traces<'t, 'a> {
        m: &'t mut JobM<'a>,
        so_far: Option<Obj>,
    }

    impl<'t, 'a> Traces<'t, 'a> {
        /// One of the job `m`, which goes on from `so_far`; from nothing, it's the first input's own.
        pub(super) fn of(m: &'t mut JobM<'a>, so_far: Option<Obj>) -> Self {
            Traces { m, so_far }
        }

        pub(super) fn finish(self) -> Obj {
            let nil = || trace::build_trace_nil(LString::new("<nil>"));
            self.so_far.unwrap_or_else(nil)
        }

        /// An input's own trace: a file's, or another job's.
        pub(crate) fn add(&mut self, t: &Obj) {
            self.so_far = Some(match self.so_far.take() {
                Some(so_far) => trace::build_trace_mix(so_far, t.clone()),
                None => t.clone(),
            });
        }

        /// `addPureTrace args caption`, `args` strings.
        pub(crate) fn strings(&mut self, caption: &str, args: &[String]) {
            self.add(&trace::of_pure_strings(caption, args));
        }

        /// `addPureTrace s caption`, `s` a string.
        pub(crate) fn string(&mut self, caption: &str, s: &str) {
            self.add(&trace::of_pure_string(caption, s));
        }

        /// `addLeanTrace`. `_of_it` is of the Lean that the workspace builds with, which its commit stands for: not where
        /// that is, nor which C compiler it runs (`LEAN_CC`, `CC`, `PATH`) or what slean tells that one of the CPU and the linker.
        pub(crate) fn lean<T>(&mut self, _of_it: T) {
            let lean = self.m.lean_trace();
            self.add(&lean);
        }

        /// `addTrace (← action)`, `action` the package's own. The job's trace is what's here so far while it runs: it
        /// may read that or add to it.
        pub(crate) fn run(&mut self, action: &Obj) -> Result<(), Failed> {
            let of_job = self.m.trace().clone();
            if let Some(so_far) = self.so_far.take() {
                self.m.set_trace(so_far);
            }
            let t = self.m.run(action)?;
            self.so_far = Some(self.m.trace().clone());
            self.m.set_trace(of_job);
            self.add(&t);
            Ok(())
        }

        /// `addPlatformTrace`.
        pub(crate) fn platform(&mut self) {
            self.add(&common::platform_trace());
        }

        /// What the jobs gave that this one waited for (`mapM`, `bindM`): its trace begins with theirs.
        pub(crate) fn waited<T>(&mut self, _given: T) {}

        /// An input that the trace doesn't have, and why not: the function of stock Lake's that leaves it out, or the
        /// input that says it already.
        pub(crate) fn left_out<T>(&mut self, _input: T, _why: &'static str) {}
    }

    /// What the work of a job may use besides its value: the job's log, and what Lake works out from a value only
    /// once a file has to be made.
    pub(crate) struct Work<'w, 'a>(&'w mut JobM<'a>);

    impl Work<'_, '_> {
        pub(super) fn of<'w, 'a>(m: &'w mut JobM<'a>) -> Work<'w, 'a> {
            Work(m)
        }

        pub(crate) fn log(&mut self) -> &mut Log {
            &mut self.0.log
        }

        /// Calls a function of Lake's that writes to the log it's given.
        pub(crate) fn run(&mut self, f: impl FnOnce(Obj) -> Obj) -> Result<Obj, Failed> {
            let r = f(self.0.log.take());
            self.0.log.adopt(r)
        }

        /// `mkModuleSetup`, of the module `m` and its pre-setup.
        pub(crate) fn setup(&mut self, m: &Obj, presetup: &Obj) -> Result<Obj, Failed> {
            mi::module_setup_of(self.0, m, presetup).map(|(setup, _)| setup)
        }

        /// The C file of the module `m`, a job of its own ([`super::ModuleC`]) where nothing holds its C yet.
        pub(crate) fn c_of(&mut self, m: &Obj, arts: Obj) -> Result<FilePath, Failed> {
            let c = mi::compile_c(self.0, m, arts)?;
            Ok(FilePath::cast_ref(field(&c, 1)).clone())
        }
    }
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn text(p: &FilePath) -> String {
    p.to_string().as_str().to_string()
}

/// spec 017 FR64: the build of slean that makes a native file, in the trace of every one it makes (an object, a
/// library, a program). One that another build of slean made is made again, and so is what stock Lake linked; and stock Lake, whose
/// traces have no such part, makes slean's again.
fn maker() -> Obj {
    let id = LString::new(&format!("slean: {}", slean_ir::jit::aot::build_id()));
    trace::of_hash(slean_rt::string::hash(&id), id)
}

/// The trace of a job of `inputs` that goes on from `so_far`.
fn trace_of<I: Inputs>(m: &mut JobM<'_>, inputs: &I, so_far: Option<Obj>) -> Result<Obj, Failed> {
    let mut t = Traces::of(m, so_far);
    inputs.trace(&mut t)?;
    Ok(by_slean::<I>(t.finish()))
}

/// The trace `inputs` of the inputs of a job, with slean's build where that's in it.
fn by_slean<I: Inputs>(inputs: Obj) -> Obj {
    match I::BY {
        By::Build | By::BuildOrStock => trace::build_trace_mix(inputs, maker()),
        By::Number | By::NotSaid => inputs,
    }
}

/// The trace that stock Lake gives a job of `inputs` that goes on from `so_far`: slean's build isn't in it.
pub(crate) fn as_stock<I: Inputs>(
    m: &mut JobM<'_>,
    inputs: &I,
    so_far: Obj,
) -> Result<Obj, Failed> {
    let mut t = Traces::of(m, Some(so_far));
    inputs.trace(&mut t)?;
    Ok(t.finish())
}

/// spec 017 FR64: the artifact `file` of extension `ext`, where stock Lake has made it here of the inputs that it would make it of now, whose trace is `of_stock` ([`as_stock`]). It stays as it is, as in
/// stock Lake, and nothing is written: so a store of packages that stock Lake has built serves slean's builds, too, where nobody may write to it; and where both may, neither has the other's compile
/// them all again. (To a program or a library such an object is what C compiled here is, of a module that slean's own compiler refuses.) None where a downloaded archive was
/// unpacked into the package's build directory: what came in it isn't told from what was made here, nor what stock Lake has made of its C (spec 031 FR18).
pub(crate) fn made_by_stock(
    m: &mut JobM<'_>,
    (file, ext): (&FilePath, &str),
    of_stock: &Obj,
) -> Result<Option<Obj>, Failed> {
    let pkg = m.pkg_q();
    match pkg
        .get()
        .filter(|p| !crate::build::package::may_be_an_archive_s(p))
    {
        Some(pkg) => common::built_already(m, pkg, (file, ext), of_stock),
        None => Ok(None),
    }
}

/// The trace that stock Lake gives the object of module `m` whose C has the hash `c`: the job of the C first, then that of the object.
pub(crate) fn stock_object_trace(
    jm: &mut JobM<'_>,
    m: &Obj,
    c: u64,
    export: bool,
) -> Result<Obj, Failed> {
    let c = trace::of_hash(c, LString::new("c"));
    let c = crate::build::consts::facet_lambdas::trace_of_art("c", c, Some(jm.lean_trace()));
    let object = LeanObject {
        src: Shared::new(md::c_file(m.clone())),
        include: None,
        args: Args::default().traced("traceArgs", mi::leanc_args(m, export)),
        of_a_module: true,
        lean: Lean::of(jm),
    };
    let nil = trace::build_trace_nil(LString::new("<nil>"));
    as_stock(jm, &object, trace::build_trace_mix(nil, c))
}

/// The action that makes `file` of `inputs`, a value of `JobM Unit`: a closure of the job's context and its state.
fn action_of<I: Inputs>(inputs: I, file: &FilePath) -> Obj {
    let file = Shared::new(file.clone());
    Closure::from_fn(7, move |args| {
        let pkg = LOption::<Obj>::cast_ref(&args[1]);
        let store = Store::cast_ref(&args[3]);
        let mut m = JobM::of(&args[0], pkg, &args[2], store, &args[4], args[5].clone());
        // (it makes its file anew, however far it came before: spec 044 FR51)
        let _again = slean_rt::runs::repeatable();
        // (each of them has its file put in place whole, and looks at others alone: spec 017 FR77)
        let made = slean_base::goes::apart(|| inputs.make(file.get(), &mut Work::of(&mut m)));
        m.finish(made.map(|()| Obj::boxed(0)))
    })
    .into_obj()
}

/// How [`artifact`] keeps the file: its extension in Lake's artifact cache, whether it has to stand at its own place
/// too when it's taken from there, and whether it's a program.
#[derive(Clone, Copy)]
pub(crate) struct Kept {
    pub ext: &'static str,
    pub restore: bool,
    pub exe: bool,
}

/// `buildArtifactUnlessUpToDate file`: the path of `file`, made of `inputs`, whose traces go on from the job's.
pub(crate) fn artifact<I: Inputs>(
    m: &mut JobM<'_>,
    file: &FilePath,
    inputs: I,
    kept: Kept,
) -> Result<Obj, Failed> {
    let so_far = m.trace().clone();
    let of_stock = as_stock(m, &inputs, so_far)?;
    if I::BY == By::BuildOrStock
        && let Some(art) = made_by_stock(m, (file, kept.ext), &of_stock)?
    {
        return Ok(field(&art, 1).clone());
    }
    m.set_trace(by_slean::<I>(of_stock));
    let make = action_of(inputs, file);
    let pkg_q = m.pkg_q();
    let ext = LString::new(kept.ext);
    let art = common::build_artifact_in(
        m,
        file,
        &make,
        false,
        &ext,
        kept.restore,
        kept.exe,
        false,
        &pkg_q,
    )?;
    Ok(field(&art, 1).clone())
}

/// `buildFileUnlessUpToDate' file`, made of `inputs`, whose traces go on from the job's.
pub(crate) fn file<I: Inputs>(m: &mut JobM<'_>, file: &FilePath, inputs: I) -> Result<(), Failed> {
    let so_far = m.trace().clone();
    let t = trace_of(m, &inputs, Some(so_far))?;
    m.set_trace(t);
    common::build_file_prime_in(m, file.clone(), action_of(inputs, file), false).map(drop)
}

/// The artifact `file` of extension `ext`, made of `inputs` under a trace of its own, `<caption>`, kept in the file
/// `trace_file`. Under `--old` its age counts against `old`.
pub(crate) fn own_artifact<I: Inputs>(
    m: &mut JobM<'_>,
    (file, ext): (&FilePath, &str),
    (caption, trace_file): (&str, &FilePath),
    inputs: I,
    old: &Obj,
) -> Result<Obj, Failed> {
    let of = trace::build_trace_nil(LString::new(caption));
    let t = trace_of(m, &inputs, Some(of))?;
    let make = action_of(inputs, file);
    common::build_file_artifact_in(m, file, ext, &t, trace_file, make, &mtime(old))
}

/// `buildUnlessUpToDate? file` for a file that is no artifact, made of `inputs` under a trace of its own, `<caption>`
/// or that of its one input, kept in the file `trace_file`; whether it was up to date. Under `--old` its age counts
/// against `old`.
pub(crate) fn own_file<I: Inputs>(
    m: &mut JobM<'_>,
    file: &FilePath,
    (caption, trace_file): (Option<&str>, &FilePath),
    inputs: I,
    action: u8,
    old: &Obj,
) -> Result<bool, Failed> {
    let of = caption.map(|c| trace::build_trace_nil(LString::new(c)));
    let t = trace_of(m, &inputs, of)?;
    let make = action_of(inputs, file);
    let (exists, time) = common::file_instances(false);
    let numbered = I::BY == By::Number && crate::build::native_slean::own_lean();
    common::build_unless_in(
        m,
        &exists,
        &time,
        &file.clone().into_obj(),
        &t,
        trace_file,
        &make,
        action,
        &mtime(old),
        numbered,
    )
}

fn mtime(t: &Obj) -> lean_types::init::system::io::SystemTime {
    lean_types::init::system::io::SystemTime::cast_ref(t).clone()
}

// ----- Of the Lean that the workspace builds with.

/// The Lean that the workspace builds with (`getLeanInstall`), for whoever compiles C or links.
pub(crate) struct Lean(Shared<Obj>);

impl Lean {
    pub(crate) fn of(m: &JobM<'_>) -> Lean {
        Lean(Shared::new(common::lean_install(m)))
    }

    fn trace(&self, t: &mut Traces<'_, '_>) {
        let Lean(install) = self;
        t.lean(install);
    }

    /// Its C compiler, which links too.
    fn cc(&self) -> &FilePath {
        FilePath::cast_ref(field(self.0.get(), 14))
    }

    /// Where its own modules and libraries are.
    fn lib(&self) -> &FilePath {
        FilePath::cast_ref(field(self.0.get(), 3))
    }

    /// `src`, a module's C if so, compiled to `file` with the header directory `include`, its own when there's none
    /// ([`common::lean_cc`], [`common::as_clang`]).
    fn compile(
        &self,
        file: &FilePath,
        (src, of_a_module): (&FilePath, bool),
        include: Option<&FilePath>,
        own: Vec<String>,
        w: &mut Work<'_, '_>,
    ) -> Result<(), Failed> {
        let lean = self.0.get();
        let include = include.unwrap_or(FilePath::cast_ref(field(lean, 4)));
        let (cc, mut args) = common::lean_cc(lean, include, own);
        if of_a_module {
            match common::as_clang(&cc, src) {
                Ok(told) => args.extend(told),
                Err(why) => {
                    return Err(actions::not_compiled(w.log(), file, src, args, &cc, &why));
                }
            }
        }
        compile(file, src, args, &cc, w)
    }

    /// spec 003 FR26: what the C compiler has against the C `text`, told what it's told for a module's C (`own` among it): nothing, or
    /// what it says. An error where it gives no answer.
    fn refuses(&self, text: &str, own: Vec<String>) -> Result<Option<String>, NoAnswer> {
        let lean = self.0.get();
        let include = FilePath::cast_ref(field(lean, 4));
        let (cc, mut args) = common::lean_cc(lean, include, own);
        args.extend(["-fsyntax-only", "-x", "c", "-"].map(String::from));
        let cc = cc.to_string();
        let says = answer_to(cc.as_str(), &args, &LOption::some(LString::new(text)))?;
        if says.exit_code() == 0 {
            return Ok(None);
        }
        let said = says.stderr().as_str().to_string();
        let error = said.lines().find(|l| l.contains("error"));
        Ok(Some(error.unwrap_or("the C compiler says no").to_string()))
    }

    /// `mkLeanLinkArgs`, after the files' own: `args`, the directory of its libraries, and its flags for linking with
    /// its shared library (`shared`) or with its static ones.
    fn link_args(&self, args: Vec<String>, shared: bool) -> Vec<String> {
        let lean = self.0.get();
        let flags = crate::config::install_path::lean_install_cc_link_flags(shared, lean);
        let mut all = args;
        all.extend(["-L".to_string(), text(self.lib())]);
        all.extend(common::strings(&flags));
        all
    }
}

/// `compileO file src args compiler`.
fn compile(
    file: &FilePath,
    src: &FilePath,
    args: Vec<String>,
    compiler: &FilePath,
    w: &mut Work<'_, '_>,
) -> Result<(), Failed> {
    let args = common::la(args);
    w.run(|log| actions::compile_o(file.clone(), src.clone(), &args, compiler.clone(), log))
        .map(drop)
}

/// What a library or a program is linked of: the objects and the libraries that its job waited for, and whether it's
/// told of the libraries' own (`linkDeps`).
pub(crate) struct Linked {
    pub objs: Shared<LArray<FilePath>>,
    pub libs: Shared<LArray<Obj>>,
    pub link_deps: bool,
}

impl Linked {
    pub(crate) fn of(objs: LArray<FilePath>, libs: LArray<Obj>, link_deps: bool) -> Linked {
        Linked {
            objs: Shared::new(objs),
            libs: Shared::new(libs),
            link_deps,
        }
    }

    fn trace(&self, t: &mut Traces<'_, '_>) {
        let Linked {
            objs,
            libs,
            link_deps,
        } = self;
        t.waited((objs, libs));
        t.left_out(link_deps, "`buildSharedLibSync` and its like");
    }

    /// `mkLinkArgs`, then `more`.
    fn args(&self, more: Vec<String>, w: &mut Work<'_, '_>) -> Result<LArray<LString>, Failed> {
        let (objs, libs) = (self.objs.get(), self.libs.get());
        let of_files =
            crate::build::job_monad::mk_link_args_in(w.log(), objs, libs, self.link_deps)?;
        let mut all = common::strings(&of_files);
        all.extend(more);
        Ok(common::la(all))
    }
}

/// The arguments of a compiler or a linker, in the order that it gets them: each group with the caption that the
/// trace has it under, or none.
#[derive(Default)]
pub(crate) struct Args(Vec<(Option<&'static str>, Vec<String>)>);

impl Args {
    pub(crate) fn traced(mut self, caption: &'static str, args: Vec<String>) -> Args {
        self.0.push((Some(caption), args));
        self
    }

    /// Those that stock Lake's trace leaves out: a package's `weak…Args`, and what a function of Lake's is given that
    /// leaves tracing them to its caller (`buildSharedLibSync` and its like).
    pub(crate) fn weak(mut self, args: Vec<String>) -> Args {
        self.0.push((None, args));
        self
    }

    fn trace(&self, t: &mut Traces<'_, '_>) {
        for (caption, args) in &self.0 {
            match caption {
                Some(caption) => t.strings(caption, args),
                None => t.left_out(
                    args,
                    "`weakArgs`, and `args` of the functions named `…Sync`",
                ),
            }
        }
    }

    fn all(&self) -> Vec<String> {
        self.0.iter().flat_map(|(_, args)| args.clone()).collect()
    }
}

/// `MACOSX_DEPLOYMENT_TARGET`, for whoever links.
type Target = Shared<LOption<LString>>;

/// The one given, else the build's (`getMacOSXDeploymentTarget?`: `BuildConfig`'s field 4).
pub(crate) fn target(m: &JobM<'_>, given: &LOption<LString>) -> Target {
    let of_build = || LOption::<LString>::cast_ref(field(field(m.ctx, 0), 4)).clone();
    Shared::new(match given.get() {
        Some(_) => given.clone(),
        None => of_build(),
    })
}

fn trace_target(target: &Target, t: &mut Traces<'_, '_>) {
    if let Some(v) = target.get().get() {
        t.string("MACOSX_DEPLOYMENT_TARGET", v.as_str());
    }
}

// ----- The jobs.

/// An object file, by a C compiler that the package names (`buildO`). Lean inlines Lake's function wherever it's
/// written, so that a lakefile's own code does this. Here comes only who asks for it by its name (`evalConst`), and
/// both leave the same trace.
pub(crate) struct Object {
    pub src: Shared<FilePath>,
    pub args: Args,
    pub compiler: Shared<FilePath>,
    /// The package's `extraDepTrace`, an action that gives a trace.
    pub extra: Shared<Obj>,
}

impl Inputs for Object {
    const BY: By = By::NotSaid;

    fn trace(&self, t: &mut Traces<'_, '_>) -> Result<(), Failed> {
        let Object {
            src,
            args,
            compiler,
            extra,
        } = self;
        t.waited(src);
        t.platform();
        args.trace(t);
        t.run(extra.get())?;
        t.left_out(compiler, "`buildO`");
        Ok(())
    }

    fn make(&self, file: &FilePath, w: &mut Work<'_, '_>) -> Result<(), Failed> {
        compile(
            file,
            self.src.get(),
            self.args.all(),
            self.compiler.get(),
            w,
        )
    }
}

/// An object file, by Lean's C compiler (`buildLeanO`).
pub(crate) struct LeanObject {
    pub src: Shared<FilePath>,
    /// Another directory for `lean/lean.h`, and its trace (a package that builds Lean).
    pub include: Option<(Shared<FilePath>, Shared<Obj>)>,
    pub args: Args,
    /// Whether it's C that Lean's compiler wrote: slean tells gcc more then ([`common::lean_cc`]).
    pub of_a_module: bool,
    pub lean: Lean,
}

impl Inputs for LeanObject {
    const BY: By = By::BuildOrStock;

    fn trace(&self, t: &mut Traces<'_, '_>) -> Result<(), Failed> {
        let LeanObject {
            src,
            include,
            args,
            of_a_module,
            lean,
        } = self;
        t.waited(src);
        lean.trace(t);
        if let Some((_, of_include)) = include {
            t.add(of_include.get());
        }
        args.trace(t);
        t.platform();
        t.left_out(of_a_module, "slean's build says what it tells the compiler");
        Ok(())
    }

    fn make(&self, file: &FilePath, w: &mut Work<'_, '_>) -> Result<(), Failed> {
        let include = self.include.as_ref().map(|(dir, _)| dir.get());
        let c = (self.src.get(), self.of_a_module);
        self.lean.compile(file, c, include, self.args.all(), w)
    }
}

/// A static library (`buildStaticLib`, `LeanLib.recBuildStatic`).
pub(crate) struct StaticLibrary {
    pub objs: Shared<LArray<FilePath>>,
    pub ar: Shared<FilePath>,
    pub thin: bool,
    /// By macOS's `libtool`, as Lean's own build does there.
    pub libtool: bool,
}

impl StaticLibrary {
    pub(crate) fn of(m: &JobM<'_>, objs: Obj, thin: bool) -> StaticLibrary {
        let lean = common::lean_install(m);
        StaticLibrary {
            objs: Shared::new(LArray::<FilePath>::from_obj(objs)),
            ar: Shared::new(FilePath::cast_ref(field(&lean, 13)).clone()),
            thin,
            libtool: false,
        }
    }
}

impl Inputs for StaticLibrary {
    const BY: By = By::BuildOrStock;

    fn trace(&self, t: &mut Traces<'_, '_>) -> Result<(), Failed> {
        let StaticLibrary {
            objs,
            ar,
            thin,
            libtool,
        } = self;
        t.waited(objs);
        t.left_out((ar, thin, libtool), "`buildStaticLib`");
        Ok(())
    }

    fn make(&self, file: &FilePath, w: &mut Work<'_, '_>) -> Result<(), Failed> {
        let (file, objs) = (file.clone(), self.objs.get());
        w.run(|log| match self.libtool {
            true => actions::libtool_static(file, objs, log),
            false => {
                let ar = self.ar.get().clone();
                actions::compile_static_lib(file, objs.clone(), ar, self.thin, log)
            }
        })
        .map(drop)
    }
}

/// A shared library, by a linker that the package names (`buildSharedLib`, `buildSharedLibSync`).
pub(crate) struct SharedLibrary {
    pub of: Linked,
    /// The package's `extraDepTrace` (`buildSharedLibSync` has none).
    pub extra: Option<Shared<Obj>>,
    pub args: Args,
    pub linker: Shared<FilePath>,
    pub target: Target,
}

impl Inputs for SharedLibrary {
    const BY: By = By::Build;

    fn trace(&self, t: &mut Traces<'_, '_>) -> Result<(), Failed> {
        let SharedLibrary {
            of,
            extra,
            args,
            linker,
            target,
        } = self;
        of.trace(t);
        if let Some(extra) = extra {
            t.run(extra.get())?;
        }
        args.trace(t);
        t.platform();
        trace_target(target, t);
        t.left_out(linker, "`buildSharedLibSync`");
        Ok(())
    }

    fn make(&self, file: &FilePath, w: &mut Work<'_, '_>) -> Result<(), Failed> {
        let args = self.of.args(self.args.all(), w)?;
        let (linker, target) = (self.linker.get().clone(), self.target.get().clone());
        w.run(|log| actions::compile_shared_lib(file.clone(), &args, linker, target, log))
            .map(drop)
    }
}

/// A shared library linked with Lean's (`buildLeanSharedLib`, `buildLeanSharedLibSync`).
pub(crate) struct LeanSharedLibrary {
    pub of: Linked,
    pub args: Args,
    pub lean: Lean,
    pub target: Target,
}

impl Inputs for LeanSharedLibrary {
    const BY: By = By::Build;

    fn trace(&self, t: &mut Traces<'_, '_>) -> Result<(), Failed> {
        let LeanSharedLibrary {
            of,
            args,
            lean,
            target,
        } = self;
        of.trace(t);
        args.trace(t);
        lean.trace(t);
        t.platform();
        t.left_out(target, "`buildLeanSharedLibSync`");
        Ok(())
    }

    fn make(&self, file: &FilePath, w: &mut Work<'_, '_>) -> Result<(), Failed> {
        let args = self
            .of
            .args(self.lean.link_args(self.args.all(), true), w)?;
        let (cc, target) = (self.lean.cc().clone(), self.target.get().clone());
        w.run(|log| actions::compile_shared_lib(file.clone(), &args, cc, target, log))
            .map(drop)
    }
}

/// A program (`buildLeanExe`, `buildLeanExeSync`).
pub(crate) struct Program {
    pub of: Linked,
    pub args: Args,
    pub lean: Lean,
    /// Whether it's linked with Lean's shared library, rather than with its static ones (`sharedLean`).
    pub shared: bool,
    pub target: Target,
}

impl Inputs for Program {
    const BY: By = By::Build;

    fn trace(&self, t: &mut Traces<'_, '_>) -> Result<(), Failed> {
        let Program {
            of,
            args,
            lean,
            shared,
            target,
        } = self;
        of.trace(t);
        args.trace(t);
        lean.trace(t);
        t.platform();
        trace_target(target, t);
        t.left_out(shared, "`buildLeanExeSync`");
        Ok(())
    }

    fn make(&self, file: &FilePath, w: &mut Work<'_, '_>) -> Result<(), Failed> {
        let args = self.lean.link_args(self.args.all(), self.shared);
        let args = self.of.args(args, w)?;
        let (cc, target) = (self.lean.cc().clone(), self.target.get().clone());
        w.run(|log| actions::compile_exe(file.clone(), &args, cc, target, log))
            .map(drop)
    }
}

/// A static library as a shared one, all of it (`buildLeanSharedLibOfStatic`).
pub(crate) struct SharedOfStatic {
    pub lib: Shared<FilePath>,
    pub args: Args,
    pub lean: Lean,
}

impl Inputs for SharedOfStatic {
    const BY: By = By::Build;

    fn trace(&self, t: &mut Traces<'_, '_>) -> Result<(), Failed> {
        let SharedOfStatic { lib, args, lean } = self;
        t.waited(lib);
        lean.trace(t);
        args.trace(t);
        t.platform();
        Ok(())
    }

    fn make(&self, file: &FilePath, w: &mut Work<'_, '_>) -> Result<(), Failed> {
        let lib = text(self.lib.get());
        let mut args = match cfg!(target_os = "macos") {
            true => vec![format!("-Wl,-force_load,{lib}")],
            false => vec![
                "-Wl,--whole-archive".into(),
                lib,
                "-Wl,--no-whole-archive".into(),
            ],
        };
        args.extend(self.args.all());
        let args = common::la(self.lean.link_args(args, true));
        let cc = self.lean.cc().clone();
        w.run(|log| actions::compile_shared_lib(file.clone(), &args, cc, LOption::none(), log))
            .map(drop)
    }
}

/// A module, with what its own jobs before this one gave: what [`ModuleObject`], [`ModuleC`] and [`ModuleCode`] are
/// made of.
pub(crate) struct Module {
    pub module: Shared<Obj>,
    /// Its `ModulePreSetup`, whose `irSigTrace` says what its imports show of their code.
    pub presetup: Shared<Obj>,
    /// `importAllTrace`: of all that's in its own `.olean` files, or in its `.slean`.
    pub own: Shared<Obj>,
}

impl Module {
    /// `<own> |>.mix presetup.irSigTrace`, the trace that all three begin with.
    fn trace(&self, t: &mut Traces<'_, '_>) {
        let Module {
            module,
            presetup,
            own,
        } = self;
        t.add(own.get());
        t.add(field(presetup.get(), 1));
        t.left_out(module, "`recBuildIRArts`, for which its own files stand");
    }
}

/// spec 017 FR64: a module's object from its IR and its imports', by slean's compiler, or from its C where that one
/// refuses it. Stock Lake's is made of the module's C, which holds none of its imports' code, and the trace of its
/// setup covers, for a module of the module system, only what its imports show. This one holds copies of their
/// functions and constants (spec 046), however far away the module defining them is and whatever kind of import
/// reaches it: so the trace has every part of every module it imports, and the `.ir` of its own.
pub(crate) struct ModuleObject {
    pub of: Module,
    /// Its C, for the order of its initializers. Two that differ in nothing else may have the same `.olean`.
    pub c: mi::HeldC,
    /// The module's artifacts (`<mod>:irArts`).
    pub arts: Shared<Obj>,
    /// The modules it imports, directly or not, and the trace of all their parts (`legacyTransTrace`).
    pub imports: Shared<Obj>,
    pub of_imports: Shared<Obj>,
    /// The workspace's packages: a module that none of them has is looked for in the directories of all, and of Lean.
    pub packages: Shared<LArray<Obj>>,
    /// The modules that other objects were made of.
    pub modules: std::sync::Arc<slean_ir::fileenv::Modules>,
    pub args: Args,
    pub lean: Lean,
}

impl Inputs for ModuleObject {
    const BY: By = By::Build;

    fn trace(&self, t: &mut Traces<'_, '_>) -> Result<(), Failed> {
        let ModuleObject {
            of,
            c,
            arts,
            imports,
            of_imports,
            packages,
            modules,
            args,
            lean,
        } = self;
        of.trace(t);
        // (without a trace of its own it's what `lean` wrote or will write under the module's)
        let of_c = c.trace(of.module.get());
        t.add(of_c.as_ref().unwrap_or(field(of.presetup.get(), 0)));
        t.add(of_imports.get());
        if let Some(ir) = LOption::<Obj>::cast_ref(field(arts.get(), 5)).get() {
            t.add(&crate::config::artifact::artifact_trace(ir));
        }
        lean.trace(t);
        args.trace(t);
        t.platform();
        t.left_out(imports, "where they are: the trace has what they hold");
        t.left_out(
            packages,
            "`fetchImportInfo`, for a module that no package has",
        );
        t.left_out(modules, "the trace has what the imports hold");
        Ok(())
    }

    fn make(&self, file: &FilePath, w: &mut Work<'_, '_>) -> Result<(), Failed> {
        let m = self.of.module.get();
        w.log()
            .io(crate::util::io::create_parent_dirs(file.clone()))?;
        let dirs = mi::LibDirs::of(m, self.imports.get(), self.packages.get(), self.lean.lib());
        let out = std::path::PathBuf::from(text(file));
        let unanswered = std::cell::Cell::new(None);
        let asks = |of: &slean_ir::c_types::OfPackages| match self
            .lean
            .refuses(&of.question(), self.args.all())
        {
            Ok(None) => Ok(()),
            Ok(Some(why)) => Err(why),
            Err(no) => {
                let why = no.why.clone();
                unanswered.set(Some(no));
                Err(why)
            }
        };
        let made = mi::object_from_ir(m, &self.c, &dirs, &self.modules, &out, &asks);
        // spec 031 FR141: an object of the module's C, made for want of an answer, would stay
        if let Some(no) = unanswered.take() {
            return Err(no.say(w.log()));
        }
        let name = mi::mod_name_str(m);
        let Err(refused) = made else {
            // As Lake logs the commands it runs (`compileO`'s cc).
            let said = format!("{name}: compiled from its IR to {}", out.display());
            w.log().push(TRACE, &said);
            return Ok(());
        };
        let said = format!("{name}: compiled from its C ({refused})");
        w.log().push(TRACE, &said);
        let c = w.c_of(m, self.arts.get().clone())?;
        self.lean
            .compile(file, (&c, true), None, self.args.all(), w)
    }
}

/// spec 017 FR69: a module's C, by a `lean -c` that writes nothing else.
pub(crate) struct ModuleC {
    pub of: Module,
    pub lean: Shared<FilePath>,
    pub lean_path: Shared<Obj>,
}

impl Inputs for ModuleC {
    const BY: By = By::Build;

    fn trace(&self, t: &mut Traces<'_, '_>) -> Result<(), Failed> {
        let ModuleC {
            of,
            lean,
            lean_path,
        } = self;
        of.trace(t);
        t.add(field(of.presetup.get(), 0));
        t.left_out((lean, lean_path), "`Module.buildLean`");
        Ok(())
    }

    fn make(&self, file: &FilePath, w: &mut Work<'_, '_>) -> Result<(), Failed> {
        let (m, presetup) = (self.of.module.get(), self.of.presetup.get());
        let setup = w.setup(m, presetup)?;
        let mut args = common::strings(&md::module_weak_lean_args(m.clone()));
        args.extend(common::strings(&md::module_lean_args(m)));
        let src = FilePath::cast_ref(field(presetup, 3)).clone();
        let dir = FilePath::cast_ref(field(md::m_pkg(m), 4)).clone();
        let rel = crate::util::file_path::rel_path_from_port(&dir, src.clone());
        // `ModuleArtifacts`: the source, and the C the only file to write.
        let none = || LOption::<FilePath>::none().into_obj();
        let some = |f: &FilePath| LOption::some(f.clone()).into_obj();
        let mut files = vec![some(&src)];
        files.extend((0..6).map(|_| none()));
        files.extend([some(file), none()]);
        let files = Obj::new_ctor_from(0, files, &[]);
        let (lean, path) = (self.lean.get().clone(), self.lean_path.get().clone());
        // spec 044 FR29: in other processes than this one. This job holds a thread of this process while it waits
        // for a slot, and a session of this process would need the threads that other modules' waiting `:c`
        // jobs hold (a static library livelocked).
        w.run(|log| {
            let setup = lean_types::lean::setup::ModuleSetup::from_obj(setup);
            let files = lean_types::lean::setup::ModuleArtifacts::from_obj(files);
            let of = (src, rel, setup, md::setup_file(m.clone()), files);
            let (args, path) = (common::la(args), lean_types::List::from_obj(path));
            let own = Some(actions::ByLake::default());
            crate::build::lake_workers::out_of_process(|| {
                actions::compile_lean_module_at(of, args, path, lean, own, log)
            })
        })
        .map(drop)
    }
}

/// A module's code that its `lean` left to `leanir` (`compiler.postponeCompile`): the `.ir` file, the C beside it
/// (`recBuildIRArts`).
pub(crate) struct ModuleCode {
    pub of: Module,
    pub leanir: Shared<FilePath>,
    pub lean_path: Shared<Obj>,
}

impl Inputs for ModuleCode {
    const BY: By = By::Number;

    fn trace(&self, t: &mut Traces<'_, '_>) -> Result<(), Failed> {
        let ModuleCode {
            of,
            leanir,
            lean_path,
        } = self;
        of.trace(t);
        t.left_out((leanir, lean_path), "`recBuildIRArts`");
        Ok(())
    }

    fn make(&self, file: &FilePath, w: &mut Work<'_, '_>) -> Result<(), Failed> {
        let (m, presetup) = (self.of.module.get(), self.of.presetup.get());
        let setup_file = md::module_ir_setup_file(m.clone());
        w.log()
            .io(crate::util::io::create_parent_dirs(setup_file.clone()))?;
        let setup = w.setup(m, presetup)?;
        let log = w.log();
        let given = log.io(actions::setup_given(&setup_file, (&setup, false), false))?;
        // (since v4.37 `clearIROutputArtifacts` clears the IR's hashes, too)
        log.io(misc::clear_ir_output_artifacts(m.clone()))?;
        let (leanir, path) = (self.leanir.get().clone(), self.lean_path.get().clone());
        let (file, c) = (file.clone(), md::c_file(m.clone()));
        let path = lean_types::List::from_obj(path);
        let files = [setup_file, file, c];
        w.run(|log| actions::compile_lean_ir_of(given.as_ref(), files, path, leanir, log))
            .map(drop)
    }
}

/// A package's build archive, downloaded (`fetchBuildArchive`).
pub(crate) struct Archive {
    pub url: Shared<LString>,
    pub headers: Shared<LArray<LString>>,
}

impl Inputs for Archive {
    const BY: By = By::NotSaid;

    fn trace(&self, t: &mut Traces<'_, '_>) -> Result<(), Failed> {
        let Archive { url, headers } = self;
        let hash = trace::of_string(url.get());
        t.add(&trace::of_hash(hash, LString::new("<hash>")));
        t.left_out(headers, "`fetchBuildArchive`");
        Ok(())
    }

    fn make(&self, file: &FilePath, w: &mut Work<'_, '_>) -> Result<(), Failed> {
        let (url, headers) = (self.url.get().clone(), self.headers.get());
        w.run(|log| actions::download(url, file.clone(), headers, log))
            .map(drop)
    }
}
