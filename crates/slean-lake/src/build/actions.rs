//! Port of Lake's `Lake.Build.Actions` (`src/lake/Lake/Build/Actions.lean`): the external
//! commands that build Lean artifacts (`leanir`, the C compiler and linker, `ar`, `curl`, `tar`)
//! and the response files of long command lines. `compileLeanModule` (Lean's JSON messages) is
//! the original's. Lake code is not under a heartbeat budget.
//!
//! `LogIO` functions take the log and return the `EResult` (crate::util::elog).

#![forbid(unsafe_code)]

use crate::config::module::add_extension;
use crate::util::elog::{Failed, Log};
use crate::util::proc::proc_in;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::{ListApi, OptionApi, ProdApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::{SpawnArgs, SpawnArgsApi, Stdio, StdioConfig, StdioConfigApi};
use lean_types::{List, Prod};

fn s(p: &FilePath) -> String {
    p.to_string().as_str().to_string()
}

/// `{cmd, args, env}` with the other `SpawnArgs` fields at their defaults (inherited standard
/// streams and environment, no working directory, no new session).
fn spawn(cmd: &str, args: Vec<String>, env: Vec<(&str, String)>) -> SpawnArgs {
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

/// `SearchPath.toString`: the directories joined with the platform's separator.
fn search_path(dirs: &List<FilePath>) -> String {
    let sep = if cfg!(windows) { ";" } else { ":" };
    dirs.iter().map(s).collect::<Vec<_>>().join(sep)
}

fn create_parent_dirs(log: &mut Log, p: &FilePath) -> Result<(), Failed> {
    log.io(crate::util::io::create_parent_dirs(p.clone()))
}

fn run(log: Obj, body: impl FnOnce(&mut Log) -> Result<Obj, Failed>) -> Obj {
    let mut log = Log::of(log);
    let r = body(&mut log);
    log.finish(r)
}

fn unit(r: Result<(), Failed>) -> Result<Obj, Failed> {
    r.map(|()| Obj::boxed(0))
}

/// `Lake.compileLeanIR setupFile irFile cFile leanPath leanir`.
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
            vec![("LEAN_PATH", search_path(&lean_path))],
        );
        unit(proc_in(log, &args, false, &LOption::none()))
    })
}

/// `Lake.compileO oFile srcFile moreArgs compiler`.
pub fn compile_o(
    o: FilePath,
    src: FilePath,
    more: &LArray<LString>,
    compiler: FilePath,
    log: Obj,
) -> Obj {
    run(log, |log| {
        create_parent_dirs(log, &o)?;
        let mut args = vec!["-c".to_string(), "-o".to_string(), s(&o), s(&src)];
        args.extend(more.iter().map(|a| a.as_str().to_string()));
        unit(proc_in(
            log,
            &spawn(&s(&compiler), args, vec![]),
            false,
            &LOption::none(),
        ))
    })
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
    let h = log.io(lean_calls::init::system::io::mk(&rsp_path, 1))?;
    for arg in args {
        let mut line = String::from("\"");
        for c in arg.chars() {
            if c == '\\' || c == '"' {
                line.push('\\');
            }
            line.push(c);
        }
        line.push_str("\"\n");
        log.io(lean_calls::init::system::io::put_str(
            &h,
            &LString::new(&line),
        ))?;
    }
    Ok(vec![format!("@{rsp}")])
}

/// `Lake.mkArgs basePath args`.
pub fn mk_args(base: FilePath, args: &LArray<LString>, log: Obj) -> Obj {
    run(log, |log| {
        let r = mk_args_in(log, &base, args.iter().map(|a| a.as_str()))?;
        let r: Vec<LString> = r.iter().map(|a| LString::new(a)).collect();
        Ok(LArray::from_vec(r).into_obj())
    })
}

/// `Lake.compileStaticLib libFile oFiles ar thin`: `ar rcs [--thin]` of a fresh archive.
pub fn compile_static_lib(
    lib: FilePath,
    o_files: LArray<FilePath>,
    ar: FilePath,
    thin: bool,
    log: Obj,
) -> Obj {
    run(log, |log| {
        create_parent_dirs(log, &lib)?;
        log.io(crate::util::io::remove_file_if_exists(&lib))?;
        let mut args = vec!["rcs".to_string()];
        if thin {
            args.push("--thin".to_string());
        }
        args.push(s(&lib));
        let files: Vec<String> = o_files.iter().map(s).collect();
        args.extend(mk_args_in(log, &lib, files.iter().map(String::as_str))?);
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

fn link(
    log: &mut Log,
    out: &FilePath,
    head: Vec<String>,
    link_args: &LArray<LString>,
    linker: &FilePath,
    ver: &LOption<LString>,
) -> Result<Obj, Failed> {
    create_parent_dirs(log, out)?;
    let mut args = head;
    args.extend(mk_args_in(log, out, link_args.iter().map(|a| a.as_str()))?);
    let args = spawn(&s(linker), args, deployment_env(ver));
    unit(proc_in(log, &args, false, &LOption::none()))
}

/// `Lake.compileSharedLib libFile linkArgs linker macosxDeploymentTarget?`.
pub fn compile_shared_lib(
    lib: FilePath,
    link_args: &LArray<LString>,
    linker: FilePath,
    ver: LOption<LString>,
    log: Obj,
) -> Obj {
    run(log, |log| {
        let head = vec!["-shared".to_string(), "-o".to_string(), s(&lib)];
        link(log, &lib, head, link_args, &linker, &ver)
    })
}

/// `Lake.compileExe binFile linkArgs linker macosxDeploymentTarget?`.
pub fn compile_exe(
    bin: FilePath,
    link_args: &LArray<LString>,
    linker: FilePath,
    ver: LOption<LString>,
    log: Obj,
) -> Obj {
    run(log, |log| {
        let head = vec!["-o".to_string(), s(&bin)];
        link(log, &bin, head, link_args, &linker, &ver)
    })
}

/// `Lake.download url file headers`: `curl` (or `CURL`) into a fresh file.
pub fn download(url: LString, file: FilePath, headers: &LArray<LString>, log: Obj) -> Obj {
    run(log, |log| {
        if lean_calls::init::system::io::path_exists(&file) {
            log.io(lean_calls::init::system::io::remove_file(&file))?;
        } else {
            create_parent_dirs(log, &file)?;
        }
        let mut args: Vec<String> = ["-s", "-S", "-f", "-o"].map(String::from).to_vec();
        args.extend([s(&file), "-L".to_string(), url.as_str().to_string()]);
        for h in headers.iter() {
            args.extend(["-H".to_string(), h.as_str().to_string()]);
        }
        let curl = lean_calls::init::system::io::get_env(&LString::new("CURL"))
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
pub fn untar(file: FilePath, dir: FilePath, gzip: bool, log: Obj) -> Obj {
    run(log, |log| {
        log.io(lean_calls::init::system::io::create_dir_all(dir.clone()))?;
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
