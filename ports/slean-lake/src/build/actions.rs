//! Port of Lake's `Lake.Build.Actions` (`src/lake/Lake/Build/Actions.lean`): the external
//! commands that build Lean artifacts (`leanir`, the C compiler and linker, `ar`, `curl`, `tar`)
//! and the response files of long command lines. `compileLeanModule` (Lean's JSON messages) is
//! the original's. Lake code is not under a heartbeat budget.
//!
//! `LogIO` functions take the log and return the `EResult` (crate::util::elog).

#![forbid(unsafe_code)]

use crate::build::lake_workers::setup::Setup;
use crate::util::elog::{Failed, INFO, Log, TRACE};
use crate::util::native_lib::search_path_string;
use crate::util::path_ops::add_extension;
use crate::util::proc::{
    NoAnswer, cmd_log, has_ended, proc_if_it_ends_well, proc_in, proc_unnamed,
};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::{OptionApi, ProdApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::{
    OutputApi, SpawnArgs, SpawnArgsApi, Stdio, StdioConfig, StdioConfigApi,
};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use lean_types::{List, Prod};
use slean_base::goes::{self, Goes};
use slean_base::replace;
use slean_base::sync::Arc;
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
    setup: Option<&Setup>,
) -> Option<lean_types::init::system::io::Output> {
    if !crate::build::native_slean::own_lean() {
        return None;
    }
    let ran = crate::build::lake_workers::run((lean, args, setup), env)?;
    let of_it = |text| match setup {
        Some(setup) => setup.said(text),
        None => text,
    };
    let stdout = of_it(String::from_utf8(ran.stdout).ok()?);
    let stderr = of_it(String::from_utf8(ran.stderr).ok()?);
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
/// One that Lake is to take away before (`slean_base::goes`) stays there until then, for that other `lake`, and `body` finds none, as in stock Lake.
///
/// Where `body` failed, a file of before that it has touched goes, as after stock Lean's own tools: the system's leave a part when they're
/// killed, and the trace of before, which stands again then, would vouch for it. One that it hasn't touched stays, as in stock Lake, unless Lake was to take it away.
fn makes(
    file: &FilePath,
    log: Obj,
    writes: Writes,
    body: impl Fn(&mut Log, &FilePath) -> Result<Obj, Failed>,
) -> Obj {
    run(log, |log| {
        let at = PathBuf::from(s(file));
        // (first: who looks at anything has it go)
        let mut goes = goes::take(&at);
        create_parent_dirs(log, file)?;
        let own = Own::of(&at, writes, goes.is_some());
        if let Some(made) = own.and_then(|own| own.makes(log, &at, &mut goes, &body)) {
            return made;
        }
        goes.into_iter().for_each(Goes::now);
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
    /// Whether the file of before is there for the tool, too ([`OF_BEFORE`]).
    is_there: bool,
}

/// What stands under the other name while the file of before is there: a tool that fails changes or removes it if it would have done so with
/// that file.
const OF_BEFORE: &[u8] = b"the file of before";

impl Own {
    /// One for the file `at`, which the tool finds as if it weren't there where it `goes`. None where something else than a file stands there (a device), where nothing new
    /// can be put beside it, and where its name is so long or so odd that a text wouldn't say it as it is.
    fn of(at: &Path, writes: Writes, goes: bool) -> Option<Own> {
        let there = std::fs::symlink_metadata(at).ok();
        let is_a_file = |md: &std::fs::Metadata| md.is_file() || md.is_symlink();
        if !there.as_ref().is_none_or(is_a_file) {
            return None;
        }
        let name = at.file_name()?.to_str()?;
        let beside = replace::beside(at);
        let more = beside.file_name()?.to_str()?.strip_prefix(name)?;
        if name.len() + more.len() + ".rsp".len() > 255 || name.contains(['\\', '"']) {
            return None;
        }
        // (nor may a path be longer than this for every tool on Windows)
        let longest = beside.as_os_str().len() + name.len() + "/.rsp".len();
        if cfg!(windows) && longest >= 260 {
            return None;
        }
        let is_there = there.is_some() && !goes;
        let own = match writes {
            Writes::ByItsName => return None,
            Writes::OneFile => Own {
                more: more.to_string(),
                path: beside,
                dir: None,
                is_there,
            },
            Writes::Others => {
                std::fs::create_dir(&beside).ok()?;
                Own {
                    more: format!("{name}{more}{}", std::path::MAIN_SEPARATOR),
                    path: beside.join(name),
                    dir: Some(beside),
                    is_there,
                }
            }
        };
        if is_there {
            std::fs::write(&own.path, OF_BEFORE).ok()?;
        }
        Some(own)
    }

    /// [`makes`] the file `at` under this name, in the place of the one that `goes`, if there's one. None where the name matters: then the log is as it was.
    fn makes(
        self,
        log: &mut Log,
        at: &Path,
        goes: &mut Option<Goes>,
        body: &impl Fn(&mut Log, &FilePath) -> Result<Obj, Failed>,
    ) -> Option<Result<Obj, Failed>> {
        let from = log.pos();
        let made = body(log, &FilePath::mk(LString::new(self.path.to_str()?)));
        // (stock Lake leaves these files there)
        let told = in_a_file(told(at).iter().map(String::as_str));
        for ext in ["rsp", "filelist"] {
            let list = |file: &Path| PathBuf::from(add_extension(&file.to_string_lossy(), ext));
            if let Ok(said) = std::fs::read_to_string(list(&self.path)) {
                let said = said.strip_prefix(&told).unwrap_or(&said);
                let said = said.replace(&quoted(&self.more), "");
                let _ = replace::replace_file(&list(at), said.as_bytes());
                let _ = std::fs::remove_file(list(&self.path));
            }
        }
        let is_of_before =
            self.is_there && std::fs::read(&self.path).is_ok_and(|text| text == OF_BEFORE);
        let mut along = Some(Vec::new());
        if made.is_err() {
            if self.is_there && !is_of_before {
                let _ = std::fs::remove_file(at);
            }
        } else {
            along = self
                .along()
                .filter(|_| !is_of_before && !self.is_named_in_its_file());
        }
        let Some(along) = along else {
            log.cut(from);
            return None;
        };
        log.says(from, &self.more, "");
        Some(made.and_then(|r| {
            // (a program's shims first: whoever starts it finds them)
            let put = || {
                for file in along {
                    replace::replace_other(&file, &at.with_file_name(file.file_name().unwrap()))?;
                }
                replace::place_or_same(&self.path, at)
            };
            let put = match goes.take() {
                Some(goes) => goes.replaced_by(put),
                None => put(),
            };
            let why = |e| IoError::user_error(LString::new(&format!("{}: {e}", at.display())));
            log.io(put.map_err(why)).map(|()| r)
        }))
    }

    /// What was put beside the file: a program's shims (spec 035 FR10), whose names go by what's in them. None where the file isn't there, or the tool wrote another one, which may
    /// go by its name.
    fn along(&self) -> Option<Vec<PathBuf>> {
        if !self.path.is_file() {
            return None;
        }
        let there = self.dir.as_ref().map(std::fs::read_dir);
        let mut along = Vec::new();
        for file in there.into_iter().flatten().flatten().flatten() {
            let file = file.path();
            if slean_ir::jit::shim::is_an_exe_shim(&file) {
                along.push(file);
            } else if file != self.path {
                return None;
            }
        }
        Some(along)
    }

    /// Whether the file has its directory's name in it: with `--coverage` an object says where to write what it counts, and a library on a Mac says where it lies itself,
    /// if no option says that.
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

/// `text` as a response file says it between quotes, where `\` and `"` have a `\` before them.
fn quoted(text: &str) -> String {
    let mut quoted = String::new();
    for c in text.chars() {
        if c == '\\' || c == '"' {
            quoted.push('\\');
        }
        quoted.push(c);
    }
    quoted
}

/// `args` as a response file has them.
fn in_a_file<'a>(args: impl Iterator<Item = &'a str>) -> String {
    args.map(|arg| format!("\"{}\"\n", quoted(arg))).collect()
}

/// What a linker that makes the library `at` under another name is told besides, so that it makes the same file: what a Mac's library is called, which would have the other
/// name in it otherwise, by which whoever is linked with it finds it; and on Windows to leave out when it was made, as another system's library doesn't say that.
fn told(at: &Path) -> Vec<String> {
    let at = at.to_string_lossy();
    let args: &[&str] = if cfg!(target_vendor = "apple") {
        &["-install_name", &at]
    } else if cfg!(windows) {
        &["--no-insert-timestamp"]
    } else {
        &[]
    };
    let each = args.iter().flat_map(|arg| ["-Xlinker", arg]);
    each.map(String::from).collect()
}

/// The archive `lib` without what says when, by whom and with whose rights its members were made: the same objects make the same archive, whoever makes it and whenever.
/// The `llvm-ar` that stock Lean has with it writes none of that; the archivers of some systems do, and all that's linked with such an archive was linked
/// again each time it was made. A file that isn't an archive as all of these write it is left as it is.
fn without_dates(lib: &Path) -> std::io::Result<()> {
    use std::io::{Read as _, Seek as _, SeekFrom, Write as _};
    let mut file = std::fs::File::options().read(true).write(true).open(lib)?;
    let end = file.metadata()?.len();
    let mut kind = [0; 8];
    if end < 8 || file.read_exact(&mut kind).is_err() {
        return Ok(());
    }
    let is_thin = match &kind {
        b"!<arch>\n" => false,
        b"!<thin>\n" => true,
        _ => return Ok(()),
    };
    let mut at = 8;
    while at + 60 <= end {
        file.seek(SeekFrom::Start(at))?;
        let mut head = [0; 60];
        file.read_exact(&mut head)?;
        // name, time, user, group, mode, size, end
        let size = std::str::from_utf8(&head[48..58]).ok();
        let size = size.and_then(|size| size.trim_end().parse::<u64>().ok());
        let Some(size) = size.filter(|_| head[58..] == *b"`\n") else {
            return Ok(());
        };
        let is_a_table = head[0] == b'/' && !head[1].is_ascii_digit();
        // (the table of long names says nothing there)
        if head[16] != b' ' {
            head[16..40].copy_from_slice(b"0           0     0     ");
            if !head[40..48].starts_with(b"0 ") {
                head[40..48].copy_from_slice(b"644     ");
            }
        }
        file.seek(SeekFrom::Start(at))?;
        file.write_all(&head)?;
        // (a thin one has only its tables in it)
        let there = if is_thin && !is_a_table { 0 } else { size };
        at = at
            .saturating_add(60)
            .saturating_add(there.next_multiple_of(2));
    }
    Ok(())
}

/// [`without_dates`] of what an archiver has `made` as `lib`.
fn archived(log: &mut Log, lib: &FilePath, made: Result<(), Failed>) -> Result<Obj, Failed> {
    made?;
    let lib = s(lib);
    let done = without_dates(Path::new(&lib));
    let why = |e| IoError::user_error(LString::new(&format!("{lib}: {e}")));
    log.io(done.map_err(why)).map(|()| Obj::boxed(0))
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
    let text = LString::new(&in_a_file(args));
    log.io(lean_types::externs::init::system::io::put_str(&h, &text))?;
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
        let (ar, command) = (s(&ar), spawn(&s(&ar), args, vec![]));
        let made = if slean_os::AR_READS_A_LIST {
            proc_in(log, &command, false, &LOption::none())
        } else {
            // (the log says the command that stock Lake runs, whose own archiver reads such a list on macOS, too)
            log.push(TRACE, &cmd_log(&command));
            archive(log, (&ar, &s(lib)), &files, slean_os::room_for_arguments())
        };
        archived(log, lib, made)
    })
}

/// Has the archiver `ar` make the archive `lib` of `files`, whose names it's given itself: as many at a time as have `room` in a command.
fn archive(
    log: &mut Log,
    (ar, lib): (&str, &str),
    files: &[String],
    room: usize,
) -> Result<(), Failed> {
    // (it makes none of nothing, which stock Lean's does)
    if files.is_empty() {
        let none = std::fs::write(lib, b"!<arch>\n");
        let why = |e| IoError::user_error(LString::new(&format!("{lib}: {e}")));
        return log.io(none.map_err(why));
    }
    let mut left = files;
    while !left.is_empty() {
        let mut size = 0;
        let fits = left.iter().take_while(|file| {
            size += file.len() + 1 + size_of::<usize>();
            size <= room
        });
        let (now, later) = left.split_at(fits.count().max(1));
        // (`q` puts each behind what's there, also one that's called as another. Beside an `s` or an `S` it doesn't for GNU's, but the table of all that they define is made without.)
        let args = ["qc", lib].map(String::from).into_iter();
        let args = args.chain(now.iter().cloned()).collect();
        proc_unnamed(log, &spawn(ar, args, vec![]))?;
        left = later;
    }
    Ok(())
}

fn deployment_env(ver: &LOption<LString>) -> Vec<(&'static str, String)> {
    match ver.get() {
        Some(v) => vec![("MACOSX_DEPLOYMENT_TARGET", v.as_str().to_string())],
        // spec 036 FR4: Lean v4.33 `Lake.Build.Actions.getMacOSXDeploymentEnv` sets
        // `MACOSX_DEPLOYMENT_TARGET=99.0` on macOS when unset in the environment.
        None if cfg!(target_os = "macos")
            && std::env::var_os("MACOSX_DEPLOYMENT_TARGET").is_none() =>
        {
            vec![("MACOSX_DEPLOYMENT_TARGET", "99.0".to_string())]
        }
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

/// `Lake.compileSharedLib libFile linkArgs linker`.
#[lean_obj::lean_export("Lake.compileSharedLib", world, boxed)]
pub fn compile_shared_lib(
    lib: FilePath,
    link_args: &LArray<LString>,
    linker: FilePath,
    log: Obj,
) -> Obj {
    let at = PathBuf::from(s(&lib));
    let is_said = link_args
        .iter()
        .any(|arg| arg.as_str().contains("install_name"));
    makes(&lib, log, Writes::given(link_args), |log, lib| {
        let is_another = Path::new(&s(lib)) != at;
        let told = (is_another && !is_said).then(|| told(&at));
        let head = vec!["-shared".to_string(), "-o".to_string(), s(lib)];
        link(
            log,
            lib,
            head,
            link_args,
            &linker,
            &LOption::none(),
            |log, head, rest| {
                let mut args = head.to_vec();
                let rest = told.iter().flatten().chain(rest).map(String::as_str);
                args.extend(mk_args_in(log, lib, rest)?);
                let args = spawn(&s(&linker), args, deployment_env(&LOption::none()));
                proc_in(log, &args, false, &LOption::none())
            },
        )
    })
}

/// `Lake.compileExe binFile linkArgs linker`, the link planned for slean's toolchain first
/// (spec 035 FR10: a program importing Lean or Lake on slean's `libleanshared`, with its shim
/// beside it).
#[lean_obj::lean_export("Lake.compileExe", world, boxed)]
pub fn compile_exe(bin: FilePath, link_args: &LArray<LString>, linker: FilePath, log: Obj) -> Obj {
    makes(&bin, log, Writes::given(link_args), |log, bin| {
        let head = vec!["-o".to_string(), s(bin)];
        link(
            log,
            bin,
            head,
            link_args,
            &linker,
            &LOption::none(),
            |log, head, rest| {
                let all = [head, rest].concat();
                let get_env = &crate::config::install_path::get_env;
                // spec 017 DEC-10: on Linux the toolchain's `ld.lld` links it, as its C compiler runs it.
                let cc = s(&linker);
                let by_itself =
                    slean_ir::exe_link::lld_link(std::path::Path::new(&cc), &all, get_env);
                if let Some(argv) = by_itself {
                    let args = mk_args_in(log, bin, argv[1..].iter().map(String::as_str))?;
                    let args = spawn(&argv[0], args, deployment_env(&LOption::none()));
                    return proc_in(log, &args, false, &LOption::none());
                }
                let command = |log: &mut Log, told: &[&'static str]| {
                    let mut args = head.to_vec();
                    let rest = rest.iter().map(String::as_str);
                    args.extend(mk_args_in(log, bin, told.iter().copied().chain(rest))?);
                    Ok(spawn(&s(&linker), args, deployment_env(&LOption::none())))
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

/// `Lake.download url file headers`: `curl` into a fresh file.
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
        unit(proc_in(
            log,
            &spawn("curl", args, vec![]),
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

/// The text of the module setup `setup`, as `lean` and `leanir` read it.
pub(crate) fn setup_text(setup: &Obj, for_a_pack: bool) -> LString {
    let json = module_setup_to_json(setup.clone());
    let text = slean_lean::data::data::json::pretty(json, &lean_obj::Nat::from_u64(80));
    match for_a_pack {
        true => LString::new(&slean_base::made::signed(text.as_str())),
        false => text,
    }
}

/// The module setup `setup`, which `lean` or `leanir` is given as the file `file`: that file where the modules are Lean's files, and where it's `asked` for; none where they're packs (spec
/// 017 FR102). What's there by that name then is an earlier build's, stock Lake's or that of a command that didn't end well, and goes.
pub(crate) fn setup_given(
    file: &FilePath,
    (setup, reads_back): (&Obj, bool),
    asked: bool,
) -> Result<Option<Setup>, lean_types::init::system::io_error::Error> {
    let for_a_pack = crate::build::native_slean::enabled();
    let name = s(file);
    // (what a build that was stopped just then has left goes with an hour, as a pack's does)
    if let Some(dir) = Path::new(&name).parent() {
        super::native_slean::clear_once(dir);
    }
    if asked || !for_a_pack {
        return crate::util::io::write_text(file, &setup_text(setup, for_a_pack)).map(|()| None);
    }
    crate::build::module_imports::clear_away(Path::new(&name))
        .map_err(|e| IoError::user_error(LString::new(&format!("{name}: {e}"))))?;
    Ok(Some(setup_called((setup, reads_back), &name)))
}

/// The setup `setup` of a module that's a pack, which the command calls `name`. `reads_back`: whether `lean` would read it so from its text, as far as somebody knows.
pub(crate) fn setup_called((setup, reads_back): (&Obj, bool), name: &str) -> Setup {
    let setup = lean_types::lean::setup::ModuleSetup::from_obj(setup.clone());
    let text = |its: &lean_types::lean::setup::ModuleSetup| {
        setup_text(its.as_obj(), true).as_str().to_string()
    };
    Setup::new((setup, reads_back), text, name)
}

/// Runs the command `args`, which is in the log already, in a process of its own, with the setup that it reads.
fn apart(
    log: &mut Log,
    args: &SpawnArgs,
    setup: Option<&Setup>,
) -> Result<lean_types::init::system::io::Output, Failed> {
    let ran = apart_by(log, args, setup, |log, args| {
        let out = crate::util::proc::raw_proc_in(log, args, true, &LOption::none())?;
        Ok((out, ()))
    })?;
    Ok(ran.0)
}

/// The same by `run`, which says something of the run besides.
fn apart_by<T>(
    log: &mut Log,
    args: &SpawnArgs,
    setup: Option<&Setup>,
    run: impl FnOnce(&mut Log, &SpawnArgs) -> Result<(lean_types::init::system::io::Output, T), Failed>,
) -> Result<(lean_types::init::system::io::Output, T), Failed> {
    let Some(setup) = setup else {
        return run(log, args);
    };
    let its: Vec<String> = args.args().iter().map(|a| a.as_str().into()).collect();
    let its = setup.for_another_process(&its);
    let its = its.map_err(|e| log.error(&format!("{}: {e}", setup.name())))?;
    let its = its.iter().map(|a| LString::new(a)).collect();
    let args = args.clone().with_args(LArray::from_vec(its));
    let (out, its) = run(log, &args)?;
    let of_it = |text: &LString| LString::new(&setup.said(text.as_str().to_string()));
    let (stdout, stderr) = (of_it(out.stdout()), of_it(out.stderr()));
    let out = lean_types::init::system::io::Output::mk(out.exit_code(), stdout, stderr);
    Ok((out, its))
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
    leanir: FilePath,
    log: Obj,
) -> Obj {
    let of = (lean_file, rel_lean_file, setup, setup_file, arts);
    compile_lean_module_at(of, lean_args, (lean_path, lean, leanir), None, log)
}

/// spec 031 FR151: what this `lean`, with these arguments and variables, has said by now, in a run ahead of its turn, whose module lies where [`Making`] says.
///
/// [`Making`]: crate::build::native_slean::Making
pub(crate) type Ahead<'a> =
    &'a dyn Fn(&str, &[String], &[(&str, String)]) -> Option<lean_types::init::system::io::Output>;

/// The path of the `i`th of a module's artifacts, if it's to have that.
fn artifact_path(arts: &lean_types::lean::setup::ModuleArtifacts, i: usize) -> Option<FilePath> {
    let its = arts.as_obj().ctor().expect("ModuleArtifacts").field(i);
    LOption::<FilePath>::cast_ref(its).get().cloned()
}

/// Whether the code of the module with this setup is made after it, by `leanir`.
fn is_postponed(setup: &lean_types::lean::setup::ModuleSetup) -> bool {
    let sc = setup.as_obj().ctor().expect("a ModuleSetup");
    sc.u8(0) != 0 && {
        let opts = lean_options_to_options(sc.field(6).clone());
        slean_lean::data::data::options::get(
            &opts,
            slean_lean::lean_globals::lean::compiler::options::POSTPONE_COMPILE.get(),
        )
    }
}

/// The command that makes a module.
pub(crate) struct Command {
    pub(crate) args: Vec<String>,
    /// The files that it's to write.
    files: Vec<FilePath>,
    pub(crate) env: Vec<(&'static str, String)>,
}

/// The arguments and the variables of the `lean` that makes a module of `lean_file` with the setup `setup`, which it reads in `setup_file`; `arts` says which files it's to write, and `made` where its pack is
/// written, if Lake puts that in place itself.
pub(crate) fn command_of(
    (lean_file, setup, setup_file, arts): (
        &FilePath,
        &lean_types::lean::setup::ModuleSetup,
        &FilePath,
        &lean_types::lean::setup::ModuleArtifacts,
    ),
    (lean_args, lean_path): (&LArray<LString>, &List<FilePath>),
    made: Option<&str>,
) -> Command {
    let art = |i: usize| artifact_path(arts, i);
    let mut args: Vec<String> = lean_args.iter().map(|a| a.as_str().to_string()).collect();
    args.push(s(lean_file));
    let mut files = Vec::new();
    let mut writes = |flag: &str, file: Option<FilePath>| {
        if let Some(file) = file {
            args.push(flag.to_string());
            args.push(s(&file));
            files.push(file);
        }
    };
    let native = art(1).is_some() && crate::build::native_slean::enabled();
    let in_a_pack = |o: FilePath| match native {
        true => crate::build::native_slean::output_file(&o),
        false => o,
    };
    writes("-o", art(1).map(in_a_pack));
    writes("-i", art(4));
    // spec 017 FR69: in native mode `lean` keeps the C in the module's `.slean`
    // (`C_IN_SLEAN`, below), and a target that asks for it has the file written from there
    // (`module_imports::compile_c`).
    writes("-c", art(7).filter(|_| !is_postponed(setup)));
    writes("-b", art(8));
    args.extend(["--setup".to_string(), s(setup_file), "--json".to_string()]);
    let mut env = vec![("LEAN_PATH", search_path_string(lean_path))];
    if native {
        env.push((slean_base::env::SLEAN_INTERNAL_C_IN_SLEAN.name, "1".into()));
    }
    if let Some(at) = made {
        env.push((slean_base::env::SLEAN_INTERNAL_MADE_AT.name, at.into()));
    }
    Command { args, files, env }
}

/// What Lake has for a module that it makes itself.
#[derive(Default)]
pub(crate) struct ByLake<'a> {
    /// spec 017 FR88: its pack is written as this says, and the caller puts it in place.
    pub(crate) making: Option<&'a crate::build::native_slean::Making>,
    /// Where this has it already it isn't run once more.
    pub(crate) ahead: Option<Ahead<'a>>,
    /// Whether `lean` would read the setup from its text as it is, as far as the caller knows.
    pub(crate) reads_back: bool,
}

/// [`compile_lean_module`], with what Lake has for a module of its own (`by_lake`). (None: a lakefile calls it, and finds the setup file there as with stock Lake.)
pub(crate) fn compile_lean_module_at(
    (lean_file, rel_lean_file, setup, setup_file, arts): (
        FilePath,
        FilePath,
        lean_types::lean::setup::ModuleSetup,
        FilePath,
        lean_types::lean::setup::ModuleArtifacts,
    ),
    lean_args: LArray<LString>,
    (lean_path, lean, leanir): (List<FilePath>, FilePath, FilePath),
    by_lake: Option<ByLake<'_>>,
    log: Obj,
) -> Obj {
    let asked = by_lake.is_none();
    let ByLake {
        making,
        ahead,
        reads_back,
    } = by_lake.unwrap_or_default();
    run(log, |log| {
        let art = |i: usize| artifact_path(&arts, i);
        // spec 017 FR45: in native mode `lean` writes the module as its own `.slean` (all its parts),
        // in place of the `.olean` files, which are removed (`lean` reads a module's own `.slean`
        // only when its `.olean` does not exist).
        let native = matches!(art(1), Some(_) if crate::build::native_slean::enabled());
        match art(1) {
            Some(o) if native => {
                let left = crate::build::native_slean::left_of_before(
                    &o,
                    &setup_file,
                    &slean_base::part::Part::LEVELS,
                );
                // (the setup file goes below. And spec 017 FR77: what a pack says that's there by now is another build's.)
                let setup = PathBuf::from(s(&setup_file));
                for f in left.into_iter().filter(|f| *f != setup) {
                    crate::plan::obs::mutate("remove", std::path::Path::new(&f));
                    let _ = std::fs::remove_file(f);
                }
            }
            _ => {}
        }
        let Command { args, files, env } = command_of(
            (&lean_file, &setup, &setup_file, &arts),
            (&lean_args, &lean_path),
            making.and_then(|making| making.made.to_str()),
        );
        for file in files.iter().chain([&setup_file]) {
            create_parent_dirs(log, file)?;
        }
        let sc = setup.as_obj().ctor().expect("a ModuleSetup");
        let given = log
            .io(setup_given(
                &setup_file,
                (setup.as_obj(), reads_back),
                asked,
            ))?
            .map(Arc::new);
        if let (Some(making), Some(given)) = (making, &given) {
            making.has_setup(given);
        }
        let given = given.as_deref();
        let made = crate::util::elog::with_log_error_pos(log, |log| {
            // spec 031 FR147
            let imports = slean_rt::containers::tree_map::raw::size(sc.field(3));
            let imports = imports.low_u64();
            if let Some(making) = making {
                making.is_run_by((&s(&lean), &args, &env), imports);
            }
            let commands = making.and_then(|making| making.commands());
            let spawn_args = spawn(&s(&lean), args.clone(), env.clone());
            log.push(TRACE, &cmd_log(&spawn_args));
            // spec 031 FR66: in a worker (logged as the command it stands for);
            // as a new process otherwise, or when the worker leaves it.
            // spec 031 FR115: its process slot goes first to the module the longest chain of
            // the build's modules waits on.
            let module = lean_types::names::kept(lean_types::init::prelude::Name::cast_ref(
                setup.as_obj().ctor().expect("a ModuleSetup").field(0),
            ));
            let priority = crate::build::lake_workers::schedule::priority(&module);
            let out = crate::build::lake_workers::schedule::with_priority(priority, || {
                let ahead = ahead.and_then(|ahead| ahead(&s(&lean), &args, &env));
                // (what's there already goes first)
                let back = match (&ahead, commands) {
                    (None, Some(file)) => {
                        let command = (&*s(&lean), &*args, &*env);
                        given_its_commands(log, command, given, file, imports)
                    }
                    _ => None,
                };
                if let Some(out) = back {
                    return out;
                }
                match ahead.or_else(|| worker_output(&s(&lean), &args, &env, given)) {
                    Some(out) => Ok(out),
                    None => {
                        let run = || apart(log, &spawn_args, given);
                        crate::build::lake_workers::with_imports(imports, run)
                    }
                }
            })?;
            let out_log_pos = log.pos();
            say_what_lean_said(log, &out, &rel_lean_file);
            let stderr = out.stderr().as_str();
            if out.exit_code() == 1 && log.has_error_from(out_log_pos) {
                making.iter().for_each(|making| making.refuse());
            }
            // (v4.33.1 looks at the exit code alone: v4.34 keeps quiet about code 1 after an error
            // `lean` reported, and fails for one it reported with code 0)
            let code = out.exit_code();
            if code != 0 {
                let failed = log.error(&format!("Lean exited with code {code}"));
                // spec 035 FR48: it loads the package's own libraries, which nobody made sure of
                let cc = slean_ir::leanc::host_cc(&crate::config::install_path::get_env);
                if let Some(why) = bundled::of_a_load(&cc, stderr) {
                    log.error(&why);
                }
                return Err(failed);
            }
            // v4.33.1 runs `leanir` here (from v4.36.0, `compileLeanIR` does).
            if is_postponed(&setup)
                && let (Some(ir_file), Some(c_file)) = (art(6), art(7))
            {
                // (it finds the module by its name)
                if let Some(making) = making {
                    let own = making.own.display().to_string();
                    making
                        .is_seen()
                        .map_err(|e| log.error(&format!("{own}: {e}")))?;
                }
                create_parent_dirs(log, &ir_file)?;
                create_parent_dirs(log, &c_file)?;
                let ir_args = spawn(
                    &s(&leanir),
                    vec![s(&setup_file), s(&ir_file), s(&c_file)],
                    vec![("LEAN_PATH", search_path_string(&lean_path))],
                );
                let made = crate::util::elog::with_log_error_pos(log, |log| {
                    log.push(TRACE, &cmd_log(&ir_args));
                    let out = apart(log, &ir_args, given)?;
                    has_ended(log, &ir_args, &out, INFO)
                });
                if let Err(e) = made {
                    if let Some(olean_file) = art(1) {
                        let _ = crate::util::io::remove_file_if_exists(&olean_file);
                    }
                    return Err(e);
                }
            }
            Ok(Obj::boxed(0))
        });
        if let (Err(_), Some(given)) = (&made, given) {
            given.stays();
        }
        made
    })
}

/// spec 043 FR39: what the module's `lean` answers that's given what the module's commands left when it was built last, in the pack `file`, and keeps its own in the new one. One that gave something back
/// and ended before it was through, for whatever reason, counts for nothing: it runs once more, with nothing to give back. None where that can't be taken out of the file. (It has a process of its own:
/// code that other runs have had compiled in this one tells nobody what it reads.)
fn given_its_commands(
    log: &mut Log,
    (lean, args, env): (&str, &[String], &[(&str, String)]),
    setup: Option<&Setup>,
    file: &Path,
    imports: u64,
) -> Option<Result<lean_types::init::system::io::Output, Failed>> {
    use slean_base::imported::GoesBy;
    let commands = slean_base::env::SLEAN_INTERNAL_COMMANDS.name;
    let env: Vec<(&str, String)> = (env.iter().cloned())
        .chain([(commands, file.to_str()?.to_string())])
        .collect();
    let spawn_args = spawn(lean, args.to_vec(), env);
    let mut run = || {
        let run = || apart_by(log, &spawn_args, setup, crate::util::proc::run_module);
        crate::build::lake_workers::with_imports(imports, run)
    };
    let mut ran = run();
    if let Ok((_, goes_by @ (GoesBy::Them | GoesBy::Refused))) = &ran {
        if *goes_by == GoesBy::Refused {
            slean_base::eprintln!(
                "warning: what the commands of {} had left when it was built last is no good, and it's built from nothing. \
                 Please tell us: https://github.com/vjeux/slean/issues",
                file.display()
            );
        }
        let none = slean_pack::made_of::Commands::none();
        none.put_into(file).ok()?;
        ran = run();
    }
    Some(ran.map(|(out, _)| out))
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
    let setup = making.setup();
    let in_a_worker = || worker_output(lean, args, &env, setup);
    let out = (!alone).then(in_a_worker).flatten().or_else(|| {
        let spawn_args = spawn(lean, args.to_vec(), env.clone());
        let run = || apart(&mut log, &spawn_args, setup);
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
    makes(&lib, log, Writes::OneFile, |log, lib| {
        let lib_s = s(lib);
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
        let made = proc_in(log, &args, false, &LOption::none());
        archived(log, lib, made)
    })
}

/// `{cmd, args}` spawn arguments with inherited streams and no extra environment.
pub(crate) fn spawn_args(cmd: &str, args: Vec<String>) -> SpawnArgs {
    spawn(cmd, args, vec![])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR4: an archiver that reads no list of its files, as macOS' own, makes the same archive of them where they're more than a command can name at once: all of them, in their order, two of one name both,
    /// and a program is linked with what they define. Of no file it's an empty one, as stock Lean's makes it.
    #[test]
    #[cfg(unix)]
    fn an_archive_is_made_in_as_many_parts_as_it_takes() {
        let dir = std::env::temp_dir().join(format!("slean-archive-{}", std::process::id()));
        let at = |name: &str| dir.join(name).to_str().unwrap().to_string();
        let runs = |program: &str, args: &[&str]| {
            let out = std::process::Command::new(program).args(args).output();
            let out = out.unwrap();
            let said = String::from_utf8_lossy(&out.stdout).into_owned();
            assert_eq!(out.status.code(), Some(0), "{program} {args:?}: {out:?}");
            said
        };
        let mut objects = Vec::new();
        for (n, name) in ["a/Basic", "b/Basic", "Last"].into_iter().enumerate() {
            let (source, object) = (at(&format!("{name}.c")), at(&format!("{name}.o")));
            std::fs::create_dir_all(Path::new(&source).parent().unwrap()).unwrap();
            std::fs::write(&source, format!("int f{n}(void) {{ return {n} + 1; }}\n")).unwrap();
            runs("cc", &["-c", "-o", &object, &source]);
            objects.push(object);
        }
        let main = "int f0(void), f1(void), f2(void);\nint main(void) { return f0() + f1() + f2() - 6; }\n";
        std::fs::write(at("main.c"), main).unwrap();
        // (all at once; one by one, as no two have room)
        for room in [slean_os::room_for_arguments(), 1] {
            let lib = at(&format!("lib{room}.a"));
            let mut log = Log::of(LArray::<Obj>::new().into_obj());
            assert!(archive(&mut log, ("ar", &lib), &objects, room).is_ok());
            assert_eq!(log.pos(), 0, "nothing said");
            let members = runs("ar", &["t", &lib]);
            let members = members.lines().filter(|m| !m.starts_with("__.SYMDEF"));
            assert_eq!(
                members.collect::<Vec<_>>(),
                ["Basic.o", "Basic.o", "Last.o"]
            );
            runs("cc", &["-o", &at("main"), &at("main.c"), &lib]);
            runs(&at("main"), &[]);
        }
        let none = at("none.a");
        let mut log = Log::of(LArray::<Obj>::new().into_obj());
        assert!(archive(&mut log, ("ar", &none), &[], 1).is_ok());
        assert_eq!(std::fs::read(none).unwrap(), b"!<arch>\n");
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// spec 017 FR77: a file that Lake is to take away first is none to the tool, and stands there for everybody else until the new one takes its place; where the tool fails,
    /// or does nothing, it's gone. (Red first: it was gone all the while that the tool ran.)
    #[test]
    fn the_file_of_before_stays_while_a_tool_makes_the_new_one() {
        let dir = std::env::temp_dir().join(format!("slean-file-stays-{}", std::process::id()));
        for writes in [Writes::OneFile, Writes::Others, Writes::ByItsName] {
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let at = dir.join("a.o");
            let there = || std::fs::read_to_string(&at).ok();
            let make = |tool: &dyn Fn(&Path) -> bool| {
                std::fs::write(&at, "before").unwrap();
                let gone = at.clone();
                let gone = move || std::fs::remove_file(gone).unwrap();
                let made = || {
                    let log = LArray::<Obj>::from_vec(vec![]).into_obj();
                    let file = FilePath::mk(LString::new(at.to_str().unwrap()));
                    makes(&file, log, writes, |log, out| {
                        let out = PathBuf::from(s(out));
                        assert!(!out.exists(), "the tool finds none");
                        // (with its own name, as one gets it too that has made nothing, there's no other place for it)
                        assert!(out == at || writes != Writes::ByItsName);
                        assert_eq!(there().as_deref(), (out != at).then_some("before"));
                        match tool(&out) {
                            true => Ok(Obj::boxed(0)),
                            false => Err(log.error("fails")),
                        }
                    })
                };
                goes::gone_for(&at, gone, made).ctor().unwrap().tag() == 0
            };
            let writes_it = |out: &Path| std::fs::write(out, "new").is_ok();
            assert!(make(&writes_it));
            assert_eq!(there().as_deref(), Some("new"));
            assert!(!make(&|_| false));
            assert_eq!(there(), None);
            assert!(!make(&|out| !writes_it(out)));
            assert_eq!(there(), None);
            assert!(make(&|_| true));
            assert_eq!(there(), None);
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 017 FR77: an archive says nothing of when, by whom and with whose rights its members were made, a thin one neither, and holds what it held.
    #[test]
    fn an_archive_of_the_same_objects_is_the_same() {
        let file = std::env::temp_dir().join(format!("slean-dates-{}.a", std::process::id()));
        let head = |name: &str, of: [u64; 3], mode: &str, size: usize| {
            let [time, user, group] = of;
            format!("{name:<16}{time:<12}{user:<6}{group:<6}{mode:<8}{size:<10}`\n")
        };
        let archive = |of: [u64; 3], mode: &str, thin: bool| {
            let mut text = String::from(if thin { "!<thin>\n" } else { "!<arch>\n" });
            let table = if of[0] == 0 {
                [0; 3]
            } else {
                [of[0] + 1, 0, 0]
            };
            text += &(head("/", table, "0", 4) + "abcd");
            text += &format!("{:<48}{:<10}`\nx/\n\n", "//", 3);
            for (name, bytes) in [("a.o/", "one"), ("/0", "four"), ("#1/8", "a longer name")] {
                text += &head(name, of, mode, bytes.len());
                if !thin {
                    text += bytes;
                    text += &"\n"[..bytes.len() % 2];
                }
            }
            text
        };
        for thin in [false, true] {
            for (of, mode) in [
                ([1798566392, 0, 0], "100644"),
                ([1798566445, 1000, 100], "100444"),
                ([0; 3], "644"),
            ] {
                std::fs::write(&file, archive(of, mode, thin)).unwrap();
                without_dates(&file).unwrap();
                let made = std::fs::read_to_string(&file).unwrap();
                assert_eq!(made, archive([0; 3], "644", thin));
            }
        }
        // none, or cut off
        let whole = archive([5; 3], "100644", false);
        for text in [
            "",
            "!<arch>",
            "no archive at all",
            &whole[..70],
            &whole[..30],
        ] {
            std::fs::write(&file, text).unwrap();
            without_dates(&file).unwrap();
            assert_eq!(std::fs::metadata(&file).unwrap().len(), text.len() as u64);
        }
        std::fs::remove_file(&file).unwrap();
    }

    /// spec 017 FR77: a file that a tool makes has its name once it's whole: whoever reads it before that finds the one from before. What the log
    /// and the response file say is that name, and nothing is left beside it. A tool that writes another file by the name, or puts it into
    /// its own, has the right one. And where one fails, the file of before is gone if the tool had touched it.
    #[test]
    fn a_tools_file_has_its_name_once_it_is_whole() {
        let dir = std::env::temp_dir().join(format!("slean-tools-file-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for writes in [Writes::OneFile, Writes::Others, Writes::ByItsName] {
            let at = dir.join("made").join("a.o");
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
                        let says = format!("-o {}", quoted(&s(out)));
                        std::fs::write(format!("{}.rsp", s(out)), says).unwrap();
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
                assert_eq!(rsp, format!("-o {}", quoted(name)));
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
                // a program with its shim, which comes along: it's made once (red first: twice, wherever a shim is a file of its own)
                let (shim, runs) = ("SleanExeShim_0f.dll", std::cell::Cell::new(0));
                assert!(make(&|out| {
                    runs.set(runs.get() + 1);
                    assert_ne!(out, name);
                    write(out, "a program");
                    write(
                        &Path::new(out).with_file_name(shim).to_string_lossy(),
                        "its shim",
                    );
                    true
                }));
                assert_eq!((runs.get(), there().as_deref()), (1, Some("a program")));
                assert_eq!(all(), ["SleanExeShim_0f.dll", "a.o", "a.o.d", "a.o.rsp"]);
                assert_eq!(
                    std::fs::read_to_string(at.with_file_name(shim)).unwrap(),
                    "its shim"
                );
            }
            std::fs::remove_dir_all(&dir).unwrap();
        }
    }
}
