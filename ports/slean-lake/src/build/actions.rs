//! Port of Lake's `Lake.Build.Actions` (`src/lake/Lake/Build/Actions.lean`): the external
//! commands that build Lean artifacts (`leanir`, the C compiler and linker, `ar`, `curl`, `tar`)
//! and the response files of long command lines. `compileLeanModule` (Lean's JSON messages) is
//! the original's. Lake code is not under a heartbeat budget.
//!
//! `LogIO` functions take the log and return the `EResult` (crate::util::elog).

#![forbid(unsafe_code)]

use crate::util::elog::{Failed, Log, TRACE};
use crate::util::native_lib::search_path_string;
use crate::util::path_ops::add_extension;
use crate::util::proc::{NoAnswer, cmd_log, proc_if_it_ends_well, proc_in};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::{OptionApi, ProdApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::{
    OutputApi, SpawnArgs, SpawnArgsApi, Stdio, StdioConfig, StdioConfigApi,
};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use lean_types::{List, Prod};
use slean_base::replace;
use slean_ir::exe_link::bundled::{self, Asked};
use slean_ir::exe_link::{Stopped, is_of_one_file, planned};
use std::path::{Path, PathBuf};

fn s(p: &FilePath) -> String {
    p.to_string().as_str().to_string()
}

/// `{cmd, args, env}` with the other `SpawnArgs` fields at their defaults (inherited standard
/// streams and environment, no working directory, no new session).
pub(crate) fn spawn(cmd: &str, args: Vec<String>, env: Vec<(&str, String)>) -> SpawnArgs {
    let cfg = StdioConfig::mk(Stdio::Inherit, Stdio::Inherit, Stdio::Inherit);
    let args = LArray::from_vec(args.iter().map(|a| LString::new(a)).collect());
    let env = env
        .into_iter()
        .map(|(k, v)| Prod::new(LString::new(k), LOption::some(LString::new(&v))))
        .collect();
    SpawnArgs::mk(
        cfg,
        LString::new(cmd),
        args,
        LOption::none(),
        LArray::from_vec(env),
        true,
        false,
    )
}

/// spec 031 FR66, spec 044 FR1: `lean args` with `env` run as a session of a worker, as
/// `IO.Process.output` reports it; `None` when the module's `lean` must be spawned: no worker ran
/// it, or its output is not UTF-8 (which `IO.Process.output` reports as an error, which the spawned `lean` then
/// gives), or `lean` isn't this slean's own (spec 031 FR130: stock Lean's is no worker).
fn worker_output(
    lean: &str,
    args: &[String],
    env: &[(&str, String)],
) -> Option<lean_types::init::system::io::Output> {
    if !crate::build::native_slean::own_lean() {
        return None;
    }
    let ran = crate::build::lake_workers::run(lean, args, env)?;
    let stdout = String::from_utf8(ran.stdout).ok()?;
    let stderr = String::from_utf8(ran.stderr).ok()?;
    Some(lean_types::init::system::io::Output::mk(
        ran.exit,
        LString::new(&stdout),
        LString::new(&stderr),
    ))
}

fn create_parent_dirs(log: &mut Log, p: &FilePath) -> Result<(), Failed> {
    log.io(crate::util::io::create_parent_dirs(p.clone()))
}

fn run(log: Obj, body: impl FnOnce(&mut Log) -> Result<Obj, Failed>) -> Obj {
    // (each makes a file or a directory anew, and whoever calls it says when that's done: spec 044 FR51)
    let _again = slean_rt::runs::repeatable();
    let mut log = Log::of(log);
    let r = body(&mut log);
    log.finish(r)
}

/// What a tool may write besides the file that it's to make.
#[derive(Clone, Copy, PartialEq)]
enum Writes {
    /// Nothing: an archiver, `curl`.
    OneFile,
    /// Nothing, by its options; but it may be a script, which does what it likes.
    Others,
    /// Others by that file's name, or that name elsewhere; or it reads others by it: a compiler what it includes (`-MMD`), or what it
    /// counted before (`-fprofile-use`).
    ByItsName,
}

impl Writes {
    /// What a compiler or a linker that's given `args` may write.
    fn given(args: &LArray<LString>) -> Writes {
        let args: Vec<String> = args.iter().map(|a| a.as_str().to_string()).collect();
        match is_of_one_file(&args) {
            true => Writes::Others,
            false => Writes::ByItsName,
        }
    }
}

/// [`run`] for a `body` that has a compiler, a linker, an archiver or `curl` make `file`, under the name that it's given, in a directory
/// that is there.
///
/// spec 017 FR77: that name is another one ([`Own`]), and what's made under it is put in place once `body` says that it's right. Another
/// `lake`, an editor's say, loads or hashes the file meanwhile, and the system's `ld` and `as` write theirs piece by piece. The log says
/// `file`'s own name, and so does the tool where one of its options may go by that. Where it has written others besides, or put the other
/// name into its file, and no option said so, it runs again with `file`'s.
///
/// Where `body` failed, a file of before that it has touched goes, as after stock Lean's own tools: the system's leave a part when they're
/// killed, and the trace of before, which stands again then, would vouch for it. One that it hasn't touched stays, as in stock Lake.
fn makes(
    file: &FilePath,
    log: Obj,
    writes: Writes,
    body: impl Fn(&mut Log, &FilePath) -> Result<Obj, Failed>,
) -> Obj {
    run(log, |log| {
        create_parent_dirs(log, file)?;
        let at = PathBuf::from(s(file));
        let own = Own::of(&at, writes);
        if let Some(made) = own.and_then(|own| own.makes(log, &at, &body)) {
            return made;
        }
        let touched = touches(&at);
        let made = body(log, file);
        if made.is_err() && touched() {
            let _ = std::fs::remove_file(&at);
        }
        made
    })
}

/// Tells later whether somebody has written, made or removed the file `at` since.
fn touches(at: &Path) -> impl Fn() -> bool {
    let is = |at: &Path| slean_base::file::FileId::at(at, true);
    let before = is(at).filter(|f| f.settled(std::time::SystemTime::now()));
    let at = at.to_path_buf();
    move || before.is_none() || is(&at) != before
}

/// Another name for a file, which nobody else has ([`replace::beside`]), while a tool makes it.
struct Own {
    path: PathBuf,
    /// The directory that is there for that file alone, where the tool may write others, and has the same name: a linker puts that name,
    /// without its directory, into a library that has a version script and no other. (None for an archive: one that's `--thin` names its
    /// members by where it lies itself.)
    dir: Option<PathBuf>,
    /// What to leave out of a text that says `path`, so that it says the file's own name.
    more: String,
}

/// What stands under the other name while the file of before is there: a tool that fails changes or removes it if it would have done so with
/// that file.
const OF_BEFORE: &[u8] = b"the file of before";

impl Own {
    /// One for the file `at`. None on another system than Linux: a Mac's linker puts its file's name into a library, and that of Windows
    /// writes others beside it. None either where something else than a file stands there (a device), where nothing new can be put beside it,
    /// and where its name is so long or so odd that a text wouldn't say it as it is.
    fn of(at: &Path, writes: Writes) -> Option<Own> {
        let there = std::fs::symlink_metadata(at).ok();
        let is_a_file = |md: &std::fs::Metadata| md.is_file() || md.is_symlink();
        if !cfg!(target_os = "linux") || !there.as_ref().is_none_or(is_a_file) {
            return None;
        }
        let name = at.file_name()?.to_str()?;
        let beside = replace::beside(at);
        let more = beside.file_name()?.to_str()?.strip_prefix(name)?;
        if name.len() + more.len() + ".rsp".len() > 255 || name.contains(['\\', '"']) {
            return None;
        }
        let own = match writes {
            Writes::ByItsName => return None,
            Writes::OneFile => Own {
                more: more.to_string(),
                path: beside,
                dir: None,
            },
            Writes::Others => {
                std::fs::create_dir(&beside).ok()?;
                Own {
                    more: format!("{name}{more}/"),
                    path: beside.join(name),
                    dir: Some(beside),
                }
            }
        };
        if there.is_some() {
            std::fs::write(&own.path, OF_BEFORE).ok()?;
        }
        Some(own)
    }

    /// [`makes`] the file `at` under this name. None where the name matters: then the log is as it was.
    fn makes(
        self,
        log: &mut Log,
        at: &Path,
        body: &impl Fn(&mut Log, &FilePath) -> Result<Obj, Failed>,
    ) -> Option<Result<Obj, Failed>> {
        let from = log.pos();
        let made = body(log, &FilePath::mk(LString::new(self.path.to_str()?)));
        // (stock Lake leaves the response file there)
        let rsp = |file: &Path| PathBuf::from(add_extension(&file.to_string_lossy(), "rsp"));
        if let Ok(said) = std::fs::read_to_string(rsp(&self.path)) {
            let said = said.replace(&self.more, "");
            let _ = replace::replace_file(&rsp(at), said.as_bytes());
            let _ = std::fs::remove_file(rsp(&self.path));
        }
        let is_of_before = std::fs::read(&self.path).is_ok_and(|text| text == OF_BEFORE);
        if made.is_err() {
            if !is_of_before {
                let _ = std::fs::remove_file(at);
            }
        } else if is_of_before || !self.is_alone() || self.is_named_in_its_file() {
            log.cut(from);
            return None;
        }
        log.says(from, &self.more, "");
        Some(made.and_then(|r| {
            let put = replace::place(&self.path, at);
            let why = |e| IoError::user_error(LString::new(&format!("{}: {e}", at.display())));
            log.io(put.map_err(why)).map(|()| r)
        }))
    }

    /// Whether the file is there, and no other that the tool wrote.
    fn is_alone(&self) -> bool {
        let there = self
            .dir
            .as_ref()
            .and_then(|dir| std::fs::read_dir(dir).ok());
        self.path.is_file() && there.is_none_or(|files| files.count() == 1)
    }

    /// Whether the file has its directory's name in it: with `--coverage` an object says where to write what it counts.
    fn is_named_in_its_file(&self) -> bool {
        let dir = self.dir.as_ref().and_then(|dir| dir.file_name());
        let Some((dir, mut file)) = dir.zip(std::fs::File::open(&self.path).ok()) else {
            return false;
        };
        let dir = dir.as_encoded_bytes();
        let (mut part, mut kept) = (vec![0; 1 << 20], 0);
        loop {
            let n = std::io::Read::read(&mut file, &mut part[kept..]).unwrap_or(0);
            let read = &part[..kept + n];
            if n == 0 || memchr::memmem::find(read, dir).is_some() {
                return n != 0;
            }
            // (it may lie across two parts)
            let end = read.len();
            kept = end.min(dir.len() - 1);
            part.copy_within(end - kept..end, 0);
        }
    }
}

impl Drop for Own {
    fn drop(&mut self) {
        // (put in place, the file has this name no more)
        let _ = match &self.dir {
            Some(dir) => std::fs::remove_dir_all(dir),
            None => std::fs::remove_file(&self.path),
        };
    }
}

fn unit(r: Result<(), Failed>) -> Result<Obj, Failed> {
    r.map(|()| Obj::boxed(0))
}

/// `Lake.compileLeanIR setupFile irFile cFile leanPath leanir`.
#[lean_obj::lean_export("Lake.compileLeanIR", world, boxed)]
pub fn compile_lean_ir(
    setup: FilePath,
    ir: FilePath,
    c: FilePath,
    lean_path: List<FilePath>,
    leanir: FilePath,
    log: Obj,
) -> Obj {
    run(log, |log| {
        create_parent_dirs(log, &ir)?;
        create_parent_dirs(log, &c)?;
        let args = spawn(
            &s(&leanir),
            vec![s(&setup), s(&ir), s(&c)],
            vec![("LEAN_PATH", search_path_string(&lean_path))],
        );
        unit(proc_in(log, &args, false, &LOption::none()))
    })
}

/// `Lake.compileO oFile srcFile moreArgs compiler`.
#[lean_obj::lean_export("Lake.compileO", world, boxed)]
pub fn compile_o(
    o: FilePath,
    src: FilePath,
    more: &LArray<LString>,
    compiler: FilePath,
    log: Obj,
) -> Obj {
    makes(&o, log, Writes::given(more), |log, o| {
        let more = more.iter().map(|a| a.as_str().to_string());
        let command = compiles(o, &src, more, &compiler);
        unit(proc_in(log, &command, false, &LOption::none()))
    })
}

/// [`compile_o`]'s command.
fn compiles(
    o: &FilePath,
    src: &FilePath,
    more: impl IntoIterator<Item = String>,
    compiler: &FilePath,
) -> SpawnArgs {
    let mut args = vec!["-c".to_string(), "-o".to_string(), s(o), s(src)];
    args.extend(more);
    spawn(&s(compiler), args, vec![])
}

/// What [`compile_o`] says where its command ends as a question before it did (`why`), for one that isn't run.
pub(crate) fn not_compiled(
    log: &mut Log,
    o: &FilePath,
    src: &FilePath,
    more: Vec<String>,
    compiler: &FilePath,
    why: &NoAnswer,
) -> Failed {
    log.push(TRACE, &cmd_log(&compiles(o, src, more, compiler)));
    why.say(log)
}

/// `mkArgs`: the arguments in a response file `basePath.rsp`, each quoted with `\` and `"`
/// escaped, and `@` it as the only argument.
fn mk_args_in<'a>(
    log: &mut Log,
    base: &FilePath,
    args: impl Iterator<Item = &'a str>,
) -> Result<Vec<String>, Failed> {
    let rsp = add_extension(&s(base), "rsp");
    let rsp_path = FilePath::mk(LString::new(&rsp));
    let h = log.io(lean_types::externs::init::system::io::mk(&rsp_path, 1))?;
    for arg in args {
        let mut line = String::from("\"");
        for c in arg.chars() {
            if c == '\\' || c == '"' {
                line.push('\\');
            }
            line.push(c);
        }
        line.push_str("\"\n");
        log.io(lean_types::externs::init::system::io::put_str(
            &h,
            &LString::new(&line),
        ))?;
    }
    Ok(vec![format!("@{rsp}")])
}

/// `Lake.mkArgs basePath args`.
#[lean_obj::lean_export("Lake.mkArgs", world, boxed)]
pub fn mk_args(base: FilePath, args: &LArray<LString>, log: Obj) -> Obj {
    run(log, |log| {
        let r = mk_args_in(log, &base, args.iter().map(|a| a.as_str()))?;
        let r: Vec<LString> = r.iter().map(|a| LString::new(a)).collect();
        Ok(LArray::from_vec(r).into_obj())
    })
}

/// `Lake.compileStaticLib libFile oFiles ar thin`: `ar rcs [--thin]` of a fresh archive.
#[lean_obj::lean_export("Lake.compileStaticLib", world, boxed)]
pub fn compile_static_lib(
    lib: FilePath,
    o_files: LArray<FilePath>,
    ar: FilePath,
    thin: bool,
    log: Obj,
) -> Obj {
    makes(&lib, log, Writes::OneFile, |log, lib| {
        log.io(crate::util::io::remove_file_if_exists(lib))?;
        let mut args = vec!["rcs".to_string()];
        if thin {
            args.push("--thin".to_string());
        }
        args.push(s(lib));
        let files: Vec<String> = o_files.iter().map(s).collect();
        args.extend(mk_args_in(log, lib, files.iter().map(String::as_str))?);
        unit(proc_in(
            log,
            &spawn(&s(&ar), args, vec![]),
            false,
            &LOption::none(),
        ))
    })
}

fn deployment_env(ver: &LOption<LString>) -> Vec<(&'static str, String)> {
    match ver.get() {
        Some(v) => vec![("MACOSX_DEPLOYMENT_TARGET", v.as_str().to_string())],
        None => vec![],
    }
}

/// The link by `linker` that makes `out`, whose arguments are `head`, then `link_args` in a response file: planned for slean's toolchain
/// first (`planned`: spec 035 FR10, FR44), and run by `run`, which is given what comes before the response file and what's in it.
fn link(
    log: &mut Log,
    out: &FilePath,
    head: Vec<String>,
    link_args: &LArray<LString>,
    linker: &FilePath,
    ver: &LOption<LString>,
    run: impl FnOnce(&mut Log, &[String], &[String]) -> Result<(), Failed>,
) -> Result<Obj, Failed> {
    let before = head.len();
    let mut raw = head;
    raw.extend(link_args.iter().map(|a| a.as_str().to_string()));
    let mut compile = |args: Vec<String>, quiet: bool| {
        let args = spawn(&s(linker), args, deployment_env(ver));
        proc_in(log, &args, quiet, &LOption::none())
    };
    let planned = match planned(&s(linker), &raw, &mut compile) {
        Ok(planned) => planned,
        Err(Stopped::Compiling(failed)) => return Err(failed),
        Err(Stopped::Why(why)) => return Err(log.error(&why)),
    };
    let (head, rest) = planned.args.split_at(before);
    let ran = run(log, head, rest);
    if let Err(failed) = ran {
        let made = s(out);
        let asked = Asked::ByLake(Some(Path::new(&made)));
        if let Some(why) = planned.when_it_fails(&s(linker), asked) {
            log.error(&why);
        }
        return Err(failed);
    }
    match planned.made() {
        Ok(()) => Ok(Obj::boxed(0)),
        Err(why) => Err(log.error(&why)),
    }
}

/// `Lake.compileSharedLib libFile linkArgs linker macosxDeploymentTarget?`.
#[lean_obj::lean_export("Lake.compileSharedLib", world, boxed)]
pub fn compile_shared_lib(
    lib: FilePath,
    link_args: &LArray<LString>,
    linker: FilePath,
    ver: LOption<LString>,
    log: Obj,
) -> Obj {
    makes(&lib, log, Writes::given(link_args), |log, lib| {
        let head = vec!["-shared".to_string(), "-o".to_string(), s(lib)];
        link(
            log,
            lib,
            head,
            link_args,
            &linker,
            &ver,
            |log, head, rest| {
                let mut args = head.to_vec();
                args.extend(mk_args_in(log, lib, rest.iter().map(String::as_str))?);
                let args = spawn(&s(&linker), args, deployment_env(&ver));
                proc_in(log, &args, false, &LOption::none())
            },
        )
    })
}

/// `Lake.compileExe binFile linkArgs linker macosxDeploymentTarget?`, the link planned for slean's
/// toolchain first (spec 035 FR10: a program importing Lean or Lake on slean's `libleanshared`,
/// with its shim beside it).
#[lean_obj::lean_export("Lake.compileExe", world, boxed)]
pub fn compile_exe(
    bin: FilePath,
    link_args: &LArray<LString>,
    linker: FilePath,
    ver: LOption<LString>,
    log: Obj,
) -> Obj {
    makes(&bin, log, Writes::given(link_args), |log, bin| {
        let head = vec!["-o".to_string(), s(bin)];
        link(
            log,
            bin,
            head,
            link_args,
            &linker,
            &ver,
            |log, head, rest| {
                let all = [head, rest].concat();
                let get_env = &crate::config::install_path::get_env;
                // spec 017 DEC-10: on Linux the toolchain's `ld.lld` links it, as its C compiler runs it.
                let cc = s(&linker);
                let by_itself =
                    slean_ir::exe_link::lld_link(std::path::Path::new(&cc), &all, get_env);
                if let Some(argv) = by_itself {
                    let args = mk_args_in(log, bin, argv[1..].iter().map(String::as_str))?;
                    let args = spawn(&argv[0], args, deployment_env(&ver));
                    return proc_in(log, &args, false, &LOption::none());
                }
                let command = |log: &mut Log, told: &[&'static str]| {
                    let mut args = head.to_vec();
                    let rest = rest.iter().map(String::as_str);
                    args.extend(mk_args_in(log, bin, told.iter().copied().chain(rest))?);
                    Ok(spawn(&s(&linker), args, deployment_env(&ver)))
                };
                // spec 035 FR43: `lld` links it, where the host has one, as it links stock Lean's programs
                let told = slean_ir::exe_link::by_lld(&s(&linker), &all, get_env)
                    .map_err(|why| log.error(&why))?;
                let mut refused = None;
                if !told.is_empty() {
                    let args = command(log, told)?;
                    refused = proc_if_it_ends_well(log, &args)?;
                    if refused.is_none() {
                        return Ok(());
                    }
                }
                let args = command(log, &[])?;
                proc_in(log, &args, false, &LOption::none())?;
                if let Some(said) = refused {
                    let said = said.stderr().as_str();
                    log.push(TRACE, &format!("`lld` didn't link it:\n{said}"));
                }
                Ok(())
            },
        )
    })
}

/// `Lake.download url file headers`: `curl` (or `CURL`) into a fresh file.
#[lean_obj::lean_export("Lake.download", world, boxed)]
pub fn download(url: LString, file: FilePath, headers: &LArray<LString>, log: Obj) -> Obj {
    makes(&file, log, Writes::OneFile, |log, file| {
        if crate::util::io::on_disk(file) {
            log.io(lean_types::externs::init::system::io::remove_file(file))?;
        }
        let mut args: Vec<String> = ["-s", "-S", "-f", "-o"].map(String::from).to_vec();
        args.extend([s(file), "-L".to_string(), url.as_str().to_string()]);
        for h in headers.iter() {
            args.extend(["-H".to_string(), h.as_str().to_string()]);
        }
        let curl = lean_types::externs::init::system::io::get_env(&LString::new("CURL"))
            .get()
            .map_or("curl".to_string(), |c| c.as_str().to_string());
        unit(proc_in(
            log,
            &spawn(&curl, args, vec![]),
            true,
            &LOption::none(),
        ))
    })
}

/// `Lake.untar file dir gzip`.
#[lean_obj::lean_export("Lake.untar", world, boxed)]
pub fn untar(file: FilePath, dir: FilePath, gzip: bool, log: Obj) -> Obj {
    run(log, |log| {
        log.io(slean_init::system::init::system::io::create_dir_all(
            dir.clone(),
        ))?;
        let opts = if gzip { "-xvvz" } else { "-xvv" };
        let args = vec![
            opts.to_string(),
            "-f".to_string(),
            s(&file),
            "-C".to_string(),
            s(&dir),
        ];
        unit(proc_in(
            log,
            &spawn("tar", args, vec![]),
            true,
            &LOption::none(),
        ))
    })
}

/// `Lake.tar dir file gzip excludePaths`.
#[lean_obj::lean_export("Lake.tar", world, boxed)]
pub fn tar(dir: FilePath, file: FilePath, gzip: bool, exclude: &LArray<FilePath>, log: Obj) -> Obj {
    run(log, |log| {
        create_parent_dirs(log, &file)?;
        let mut args = vec!["-cvv".to_string()];
        if gzip {
            args.push("-z".to_string());
        }
        args.extend(exclude.iter().map(|p| format!("--exclude={}", s(p))));
        args.extend([
            "-f".to_string(),
            s(&file),
            "-C".to_string(),
            s(&dir),
            ".".to_string(),
        ]);
        let env = if cfg!(target_os = "macos") {
            vec![("COPYFILE_DISABLE", "true".to_string())]
        } else {
            vec![]
        };
        unit(proc_in(
            log,
            &spawn("tar", args, env),
            true,
            &LOption::none(),
        ))
    })
}

lean_obj::import! {
    /// `Lean.LeanOptions.toOptions`.
    fn lean_options_to_options(o: Obj) -> lean_types::lean::data::options::Options = "l_Lean_LeanOptions_toOptions";
    /// `ToJson ModuleSetup` (derived).
    fn module_setup_to_json(s: Obj) -> lean_types::lean::data::json::basic::Json = "l_Lean_instToJsonModuleSetup_toJson";
}

/// The module setup `setup` written to `file`, as `lean` and `leanir` read it: what was written.
pub(crate) fn write_setup(
    file: &FilePath,
    setup: &Obj,
    for_a_pack: bool,
) -> Result<LString, lean_types::init::system::io_error::Error> {
    let json = module_setup_to_json(setup.clone());
    let text = slean_lean::data::data::json::pretty(json, &lean_obj::Nat::from_u64(80));
    let text = match for_a_pack {
        true => LString::new(&slean_base::made::signed(text.as_str())),
        false => text,
    };
    slean_init::system::init::system::io::write_file(file, &text).map(|_| text)
}

/// `Lake.compileLeanModule leanFile relLeanFile setup setupFile arts leanArgs leanPath lean`:
/// write the module's setup file, run `lean` on the file with the artifacts' output options and
/// `--json`, and log its messages (with the file shown by its relative path) and any other
/// output. A `ModuleSetup` holds `name`, `package?`, `imports?`, `importArts`, `dynlibs`,
/// `plugins` and `options`, then the byte `isModule`; `ModuleArtifacts` its optional `lean?`,
/// `olean?`, `oleanServer?`, `oleanPrivate?`, `ilean?`, `irSig?`, `ir?`, `c?` and `bc?` paths.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.compileLeanModule", world, boxed)]
pub fn compile_lean_module(
    lean_file: FilePath,
    rel_lean_file: FilePath,
    setup: lean_types::lean::setup::ModuleSetup,
    setup_file: FilePath,
    arts: lean_types::lean::setup::ModuleArtifacts,
    lean_args: LArray<LString>,
    lean_path: List<FilePath>,
    lean: FilePath,
    log: Obj,
) -> Obj {
    let of = (lean_file, rel_lean_file, setup, setup_file, arts);
    compile_lean_module_at(of, lean_args, lean_path, lean, None, log)
}

/// [`compile_lean_module`]; spec 017 FR88: a module's pack is written as `making` says, if that's given, and the caller puts it in place.
pub(crate) fn compile_lean_module_at(
    (lean_file, rel_lean_file, setup, setup_file, arts): (
        FilePath,
        FilePath,
        lean_types::lean::setup::ModuleSetup,
        FilePath,
        lean_types::lean::setup::ModuleArtifacts,
    ),
    lean_args: LArray<LString>,
    lean_path: List<FilePath>,
    lean: FilePath,
    making: Option<&crate::build::native_slean::Making>,
    log: Obj,
) -> Obj {
    run(log, |log| {
        let mut args: Vec<String> = lean_args.iter().map(|a| a.as_str().to_string()).collect();
        args.push(s(&lean_file));
        let art = |i: usize| -> Option<FilePath> {
            LOption::<FilePath>::cast_ref(arts.as_obj().ctor().expect("ModuleArtifacts").field(i))
                .get()
                .cloned()
        };
        let out_arg = |log: &mut Log, args: &mut Vec<String>, i: usize, flag: &str| {
            if let Some(f) = art(i) {
                create_parent_dirs(log, &f)?;
                args.push(flag.to_string());
                args.push(s(&f));
            }
            Ok::<(), Failed>(())
        };
        // spec 017 FR45: in native mode `lean` writes the module as its own `.slean` (all its parts),
        // in place of the `.olean` files, which are removed (`lean` reads a module's own `.slean`
        // only when its `.olean` does not exist).
        let native = matches!(art(1), Some(_) if crate::build::native_slean::enabled());
        match art(1) {
            Some(o) if native => {
                for f in crate::build::native_slean::left_of_before(
                    &o,
                    &setup_file,
                    &slean_base::part::Part::LEVELS,
                ) {
                    // spec 031 FR117: a part's hash its module's pack holds (spec 017 FR60)
                    // is cleared there.
                    if slean_pack::lake_traces::clear(&f) {
                        continue;
                    }
                    crate::plan::obs::mutate("remove", std::path::Path::new(&f));
                    let _ = std::fs::remove_file(f);
                }
                let out = crate::build::native_slean::output_file(&o);
                create_parent_dirs(log, &out)?;
                args.push("-o".to_string());
                args.push(s(&out));
            }
            _ => out_arg(log, &mut args, 1, "-o")?,
        }
        out_arg(log, &mut args, 4, "-i")?;
        let sc = setup.as_obj().ctor().expect("a ModuleSetup");
        let is_module = sc.u8(0) != 0;
        let postpone = is_module && {
            let opts = lean_options_to_options(sc.field(6).clone());
            slean_lean::data::data::options::get(
                &opts,
                slean_lean::lean_globals::lean::compiler::options::POSTPONE_COMPILE.get(),
            )
        };
        // spec 017 FR69: in native mode `lean` keeps the C in the module's `.slean`
        // (`C_IN_SLEAN`, below), and a target that asks for it has the file written from there
        // (`module_imports::compile_c`).
        if !postpone {
            out_arg(log, &mut args, 7, "-c")?;
        }
        out_arg(log, &mut args, 8, "-b")?;
        create_parent_dirs(log, &setup_file)?;
        // (a run for the C alone, too, whose module may be in a pack: the module stays slean's)
        let signed = native || (art(1).is_none() && crate::build::native_slean::enabled());
        let wrote = log.io(write_setup(&setup_file, setup.as_obj(), signed))?;
        if let Some(making) = making {
            making.has_setup(wrote.as_str());
        }
        args.push("--setup".to_string());
        args.push(s(&setup_file));
        args.push("--json".to_string());
        crate::util::elog::with_log_error_pos(log, |log| {
            let mut env = vec![("LEAN_PATH", search_path_string(&lean_path))];
            if native {
                env.push((slean_base::env::SLEAN_INTERNAL_C_IN_SLEAN.name, "1".into()));
            }
            if let Some(at) = making.and_then(|making| making.made.to_str()) {
                env.push((slean_base::env::SLEAN_INTERNAL_MADE_AT.name, at.into()));
            }
            // spec 031 FR147
            let imports = slean_rt::containers::tree_map::raw::size(sc.field(3));
            let imports = imports.low_u64();
            if let Some(making) = making {
                making.is_run_by((&s(&lean), &args, &env), imports);
            }
            let spawn_args = spawn(&s(&lean), args.clone(), env.clone());
            // spec 031 FR66: in a worker (logged as the command it stands for);
            // as a new process otherwise, or when the worker leaves it.
            // spec 031 FR115: its process slot goes first to the module the longest chain of
            // the build's modules waits on.
            let module = lean_types::names::kept(lean_types::init::prelude::Name::cast_ref(
                setup.as_obj().ctor().expect("a ModuleSetup").field(0),
            ));
            let priority = crate::build::lake_workers::schedule::priority(&module);
            let out =
                crate::build::lake_workers::schedule::with_priority(
                    priority,
                    || match worker_output(&s(&lean), &args, &env) {
                        Some(out) => {
                            log.push(
                                crate::util::elog::TRACE,
                                &crate::util::proc::cmd_log(&spawn_args),
                            );
                            Ok(out)
                        }
                        None => {
                            let run = || {
                                let nothing = LOption::none();
                                crate::util::proc::raw_proc_in(log, &spawn_args, false, &nothing)
                            };
                            crate::build::lake_workers::with_imports(imports, run)
                        }
                    },
                )?;
            let out_log_pos = log.pos();
            say_what_lean_said(log, &out, &rel_lean_file);
            let stderr = out.stderr().as_str();
            let has_errors = log.has_error_from(out_log_pos);
            let code = out.exit_code();
            if code == 1 && has_errors {
                making.iter().for_each(|making| making.refuse());
                Err(Failed(log.pos()))
            } else if code != 0 || has_errors {
                let failed = log.error(&format!("Lean exited with code {code}"));
                // spec 035 FR48: it loads the package's own libraries, which nobody made sure of
                let cc = slean_ir::leanc::host_cc(&crate::config::install_path::get_env);
                if let Some(why) = bundled::of_a_load(&cc, stderr) {
                    log.error(&why);
                }
                Err(failed)
            } else {
                Ok(Obj::boxed(0))
            }
        })
    })
}

/// What the `lean` of the module whose source is `rel_lean_file` has written (`out`), as entries of the log.
fn say_what_lean_said(
    log: &mut Log,
    out: &lean_types::init::system::io::Output,
    rel_lean_file: &FilePath,
) {
    let stdout = out.stdout().as_str().to_string();
    if !stdout.is_empty() {
        let mut txt = String::new();
        for ln in stdout.split('\n') {
            let msg = serial_message_of_line(ln);
            if let Some(msg) = msg {
                if !txt.is_empty() {
                    log.push(crate::util::elog::INFO, &format!("stdout:\n{txt}"));
                }
                let msg = with_file_name(
                    msg,
                    crate::util::file_path::mk_rel_path_string(rel_lean_file.clone()),
                );
                // `logSerialMessage`: silent messages are not logged.
                let silent = msg
                    .as_obj()
                    .ctor()
                    .expect("a SerialMessage")
                    .field(0)
                    .ctor()
                    .expect("a BaseMessage")
                    .u8(2)
                    != 0;
                if !silent {
                    log.push_entry(crate::util::log::entry_of_serial_message(msg));
                }
            } else if !(txt.is_empty() && ln.is_empty()) {
                txt.push_str(ln);
                txt.push('\n');
            }
        }
        if !txt.is_empty() {
            log.push(crate::util::elog::INFO, &format!("stdout:\n{txt}"));
        }
    }
    let stderr = out.stderr().as_str().to_string();
    if !stderr.is_empty() {
        log.push(
            crate::util::elog::INFO,
            &format!("stderr:\n{}", slean_base::chars::trim_ascii(&stderr)),
        );
    }
}

/// Runs the module's `lean` as `making` says, in a process of its own (`alone`) or as the build runs any other: what it says, as the entries of an empty log; an error where
/// it finds errors in the module. None where nobody can say what became of it. The module is where `making` has it made, and nobody else hears of this run.
pub(crate) fn run_again(
    making: &crate::build::native_slean::Making,
    alone: bool,
    rel_lean_file: &FilePath,
) -> Option<Result<Obj, ()>> {
    let ((lean, args, env), imports) = making.by()?;
    let env: Vec<(&str, String)> = (env.iter())
        .map(|(name, value)| (name.as_str(), value.clone()))
        .collect();
    let mut log = Log::of(LArray::<Obj>::new().into_obj());
    let in_a_worker = || worker_output(lean, args, &env);
    let out = (!alone).then(in_a_worker).flatten().or_else(|| {
        let spawn_args = spawn(lean, args.to_vec(), env.clone());
        let nothing = LOption::none();
        let run = || crate::util::proc::raw_proc_in(&mut log, &spawn_args, true, &nothing);
        crate::build::lake_workers::with_imports(imports, run).ok()
    })?;
    say_what_lean_said(&mut log, &out, rel_lean_file);
    match (out.exit_code(), log.has_error_from(0)) {
        (0, false) => Some(Ok(log.take())),
        (1, true) => Some(Err(())),
        _ => None,
    }
}

/// `{msg with fileName}`: a `SerialMessage` holds its `BaseMessage String` (whose field 0 is
/// the file name) and its kind.
fn with_file_name(
    msg: lean_types::lean::message::SerialMessage,
    file: LString,
) -> lean_types::lean::message::SerialMessage {
    let mut m = msg.into_obj();
    {
        let mut c = m.make_mut().expect("a SerialMessage");
        let mut base = c.take(0);
        base.make_mut()
            .expect("a BaseMessage")
            .set(0, file.into_obj());
        c.set(0, base);
    }
    lean_types::lean::message::SerialMessage::from_obj(m)
}

/// `Json.parse ln >>= fromJson?` of a `SerialMessage`.
fn serial_message_of_line(ln: &str) -> Option<lean_types::lean::message::SerialMessage> {
    use lean_types::init::prelude::ExceptView;
    let j = match slean_lean::data::data::json_parse::parse(LString::new(ln)).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { .. } => return None,
    };
    match lean_types::lean::message::lean_inst_from_json_serial_message_from_json::<
        slean_lean::data::derive_rt::Rt,
    >(j)
    .view()
    {
        ExceptView::Ok { a0 } => Some(a0.clone()),
        ExceptView::Error { .. } => None,
    }
}

/// The macOS bootstrap branch of `LeanLib.recBuildStatic`'s archive: the object files listed one
/// per line in `<lib>.filelist`, then `libtool -static -o <lib> -filelist <lib>.filelist`.
pub(crate) fn libtool_static(lib: FilePath, o_files: &LArray<FilePath>, log: Obj) -> Obj {
    run(log, |log| {
        create_parent_dirs(log, &lib)?;
        let lib_s = lib.to_string().as_str().to_string();
        let filelist = format!("{lib_s}.filelist");
        let mut contents = String::new();
        for f in o_files.iter() {
            contents.push_str(f.to_string().as_str());
            contents.push('\n');
        }
        let fl = FilePath::mk(LString::new(&filelist));
        log.io(
            slean_init::system::init::system::io::write_file(&fl, &LString::new(&contents))
                .map(|_| ()),
        )?;
        let args = spawn(
            "libtool",
            vec![
                "-static".into(),
                "-o".into(),
                lib_s,
                "-filelist".into(),
                filelist,
            ],
            vec![],
        );
        let r = crate::util::proc::proc(args, false, &lean_types::Option::none(), log.take());
        log.adopt(r)
    })
}

/// `{cmd, args}` spawn arguments with inherited streams and no extra environment.
pub(crate) fn spawn_args(cmd: &str, args: Vec<String>) -> SpawnArgs {
    spawn(cmd, args, vec![])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR77: a file that a tool makes has its name once it's whole: whoever reads it before that finds the one from before. What the log
    /// and the response file say is that name, and nothing is left beside it. A tool that writes another file by the name, or puts it into
    /// its own, has the right one. And where one fails, the file of before is gone if the tool had touched it.
    #[test]
    #[cfg(target_os = "linux")]
    fn a_tools_file_has_its_name_once_it_is_whole() {
        let dir = std::env::temp_dir().join(format!("slean-tools-file-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for writes in [Writes::OneFile, Writes::Others, Writes::ByItsName] {
            let at = dir.join("made/a.o");
            let name = at.to_str().unwrap();
            let there = || std::fs::read_to_string(&at).ok();
            let all = || {
                let all = std::fs::read_dir(dir.join("made")).unwrap();
                let mut all: Vec<_> = all.map(|f| f.unwrap().file_name()).collect();
                all.sort();
                all
            };
            let make = |tool: &dyn Fn(&str) -> bool| {
                let log = LArray::<Obj>::from_vec(vec![]).into_obj();
                let r = makes(
                    &FilePath::mk(LString::new(name)),
                    log,
                    writes,
                    |log, out| {
                        log.push(TRACE, &format!("makes {}!", s(out)));
                        std::fs::write(format!("{}.rsp", s(out)), format!("-o {}", s(out)))
                            .unwrap();
                        match tool(&s(out)) {
                            true => Ok(Obj::boxed(0)),
                            false => Err(log.error("fails")),
                        }
                    },
                );
                let is_right = r.ctor().unwrap().tag() == 0;
                let log = LArray::<Obj>::from_obj(r.ctor().unwrap().field(1).clone());
                let first = LString::cast_ref(log.iter().next().unwrap().ctor().unwrap().field(0));
                assert_eq!(first.as_str(), format!("makes {name}!"));
                assert_eq!(log.len(), if is_right { 1 } else { 2 });
                let rsp = std::fs::read_to_string(format!("{name}.rsp")).unwrap();
                assert_eq!(rsp, format!("-o {name}"));
                is_right
            };
            let write = |out: &str, text: &str| std::fs::write(out, text).unwrap();
            // the first one, and another one in its place, in two pieces
            for (before, text) in [(None, "one"), (Some("one"), "another")] {
                assert!(make(&|out| {
                    assert_eq!(out == name, writes == Writes::ByItsName);
                    if out != name {
                        write(out, &text[..2]);
                        assert_eq!(there().as_deref(), before);
                    }
                    write(out, text);
                    true
                }));
                assert_eq!(there().as_deref(), Some(text));
                assert_eq!(all(), ["a.o", "a.o.rsp"]);
            }
            // one that fails before it begins, and one that has begun (with the file's own name, a file this young goes either way)
            assert!(!make(&|_| false));
            let stays = writes != Writes::ByItsName;
            assert_eq!(there().as_deref(), stays.then_some("another"));
            assert!(!make(&|out| {
                write(out, "part");
                false
            }));
            assert_eq!(all(), ["a.o.rsp"]);
            if writes == Writes::ByItsName {
                continue;
            }
            // one that makes nothing: that's for whoever asked to see
            assert!(make(&|_| true));
            assert_eq!(all(), ["a.o.rsp"]);
            if writes == Writes::Others {
                // one that puts the name into its file, far behind, and one that writes another by it
                let far = " ".repeat((1 << 20) - 5);
                assert!(make(&|out| {
                    write(out, &format!("{far}{out}"));
                    true
                }));
                assert_eq!(there(), Some(format!("{far}{name}")));
                assert!(make(&|out| {
                    write(out, "one");
                    write(&format!("{out}.d"), out);
                    true
                }));
                assert_eq!(all(), ["a.o", "a.o.d", "a.o.rsp"]);
                let other = std::fs::read_to_string(format!("{name}.d")).unwrap();
                assert_eq!(other, name);
            }
            std::fs::remove_dir_all(&dir).unwrap();
        }
    }
}
