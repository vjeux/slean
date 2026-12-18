//! Port of Lake's `Lake.CLI.Actions` (`src/lake/Lake/CLI/Actions.lean`): running a command in
//! Lake's environment, an executable, the test and lint drivers (`pkg/driver` or `driver`: a
//! script, an executable or, for tests, a library), `lean` on a file, and packing, unpacking and
//! uploading a package's build archive. Lake code is not under a heartbeat budget.
//!
//! Layouts: a `Package` holds `baseName` (1), `buildArchive` (22) among its 25 fields; a `LogIO`
//! result is an `EResult` (see `crate::util::elog`); `LakeT IO` takes the `Lake.Context`, which
//! is the workspace (an `Opaque` single-field structure).

#![forbid(unsafe_code)]

use crate::util::elog::{INFO, Log};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::{SpawnArgs, SpawnArgsApi, StdioConfig, StdioConfigApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};

lean_obj::import! {
    /// `Lake.tar` (LogIO)
    fn tar(dir: FilePath, file: FilePath, gzip: u8, exclude: &Obj, log: Obj) -> Obj = "l_Lake_tar";
    /// `Lake.untar` (LogIO)
    fn untar(file: FilePath, dir: FilePath, gzip: u8, log: Obj) -> Obj = "l_Lake_untar";
    /// `Lake.proc` (LogIO; v4.37 takes `input?` owned)
    fn proc(args: SpawnArgs, quiet: u8, input: Obj, log: Obj) -> Obj = "l_Lake_proc";
    /// `Lake.Package.buildDir`
    fn pkg_build_dir(pkg: Obj) -> FilePath = "l_Lake_Package_buildDir";
    /// `Lake.Package.buildArchiveFile`
    fn pkg_build_archive_file(pkg: Obj) -> FilePath = "l_Lake_Package_buildArchiveFile";
    /// `Lake.Package.releaseRepo?`
    fn pkg_release_repo(pkg: &Obj) -> Obj = "l_Lake_Package_releaseRepo_x3f";
    /// `Lake.Workspace.findPackageByName?`
    fn ws_find_package(name: Obj, ws: Obj) -> Obj = "l_Lake_Workspace_findPackageByName_x3f";
    /// `String.toName`
    fn string_to_name(s: LString) -> Obj = "l_String_toName";
    /// `Lean.Name.toString`
    fn name_to_string(n: Name, escape: u8) -> LString = "l_Lean_Name_toString";
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor object").field(i)
}

fn path_str(p: &FilePath) -> String {
    p.to_string().as_str().to_string()
}

/// `pkg.prettyName`: its base name, unescaped.
fn pretty_name(pkg: &Obj) -> String {
    name_to_string(Name::cast_ref(field(pkg, 1)).clone(), 0)
        .as_str()
        .to_string()
}

/// A `LogIO` result's failure (an `EResult.error`).
fn failed(r: &Obj) -> bool {
    r.ctor().is_some_and(|c| c.tag() != 0)
}

/// The log after an `ok` `LogIO` result.
fn log_of(r: &Obj) -> Obj {
    field(r, 1).clone()
}

/// `Lake.Package.pack pkg file`: the build directory archived into `file`, a `LogIO` computation.
#[lean_obj::lean_export("Lake.Package.pack", world, boxed)]
pub fn pack(pkg: Obj, file: FilePath, log: Obj) -> Obj {
    let mut l = Log::of(log);
    l.push(INFO, &format!("packing {}", path_str(&file)));
    tar(
        pkg_build_dir(pkg),
        file,
        1,
        &LArray::<Obj>::new().into_obj(),
        l.take(),
    )
}

/// `Lake.Package.unpack pkg file`: `file` unpacked into the build directory.
#[lean_obj::lean_export("Lake.Package.unpack", world, boxed)]
pub fn unpack(pkg: Obj, file: FilePath, log: Obj) -> Obj {
    let mut l = Log::of(log);
    l.push(INFO, &format!("unpacking {}", path_str(&file)));
    untar(file, pkg_build_dir(pkg), 1, l.take())
}

/// `Lake.Package.uploadRelease pkg tag`: the package packed, then its archive uploaded to the
/// GitHub release `tag` (`gh release upload`).
#[lean_obj::lean_export("Lake.Package.uploadRelease", world, boxed)]
pub fn upload_release(pkg: Obj, tag: LString, log: Obj) -> Obj {
    let file = pkg_build_archive_file(pkg.clone());
    let r = pack(pkg.clone(), file.clone(), log);
    if failed(&r) {
        return r;
    }
    let mut l = Log::of(log_of(&r));
    l.push(
        INFO,
        &format!(
            "uploading {}:{}",
            tag.as_str(),
            LString::cast_ref(field(&pkg, 22)).as_str()
        ),
    );
    let mut args: Vec<LString> = [
        "release",
        "upload",
        tag.as_str(),
        &path_str(&file),
        "--clobber",
    ]
    .iter()
    .map(|s| LString::new(s))
    .collect();
    let repo = pkg_release_repo(&pkg);
    if let Some(repo) = LOption::<Obj>::cast_ref(&repo).get() {
        args.push(LString::new("-R"));
        args.push(LString::cast_ref(repo).clone());
    }
    let stdio = StdioConfig::mk(inherit(), inherit(), inherit());
    let spawn = SpawnArgs::mk(
        stdio,
        LString::new("gh"),
        LArray::from_vec(args),
        LOption::none(),
        LArray::new(),
        true,
        false,
    );
    proc(spawn, 0, LOption::<Obj>::none().into_obj(), l.take())
}

fn inherit() -> lean_types::init::system::io::Stdio {
    lean_types::init::system::io::Stdio::Inherit
}

/// `Lake.Package.resolveDriver pkg kind driver`: the package and name of a `pkg/driver` or
/// `driver` specifier, in `LakeT IO` (`ctx` is the workspace).
#[lean_obj::lean_export("Lake.Package.resolveDriver", io, boxed)]
pub fn resolve_driver(
    pkg: Obj,
    kind: &LString,
    driver: LString,
    ctx: &Obj,
) -> Result<Obj, IoError> {
    let pretty = pretty_name(&pkg);
    let kind = kind.as_str();
    let d = driver.as_str();
    let err = |msg: String| Err(IoError::user_error(LString::new(&msg)));
    if d.is_empty() {
        return err(format!("{pretty}: no {kind} driver configured"));
    }
    let pair =
        |p: Obj, name: &str| Obj::new_ctor(0, [p, LString::new(name).into_obj()], 0).finish();
    let parts: Vec<&str> = d.split('/').collect();
    match parts.as_slice() {
        [driver_pkg, name] => {
            let found = ws_find_package(string_to_name(LString::new(driver_pkg)), ctx.clone());
            match LOption::<Obj>::cast_ref(&found).get() {
                Some(p) => Ok(pair(p.clone(), name)),
                None => err(format!(
                    "{pretty}: unknown {kind} driver package '{driver_pkg}'"
                )),
            }
        }
        [name] => Ok(pair(pkg, name)),
        _ => err(format!(
            "{pretty}: invalid {kind} driver '{d}' (too many '/')"
        )),
    }
}

// ----- The actions that build: `env`, `exe`, `Package.test`, `Package.lint`,
// `Workspace.evalLeanFile` (`LakeT IO`: the context, the workspace, borrowed).

lean_obj::import! {
    /// `Lake.Workspace.augmentedEnvVars`
    fn augmented_env_vars(ws: Obj) -> Obj = "l_Lake_Workspace_augmentedEnvVars";
    /// `Lake.Workspace.findLeanExe?`
    fn ws_find_lean_exe_q(name: &Name, ws: &Obj) -> Obj = "l_Lake_Workspace_findLeanExe_x3f";
    /// `Lake.Package.findLeanExe?`
    fn pkg_find_lean_exe_q(name: &Name, pkg: Obj) -> Obj = "l_Lake_Package_findLeanExe_x3f";
    /// `Lake.Package.findLeanLib?`
    fn pkg_find_lean_lib_q(name: &Name, pkg: Obj) -> Obj = "l_Lake_Package_findLeanLib_x3f";
    /// `Lake.Package.testDriverArgs`
    fn pkg_test_driver_args(pkg: &Obj) -> LArray<LString> = "l_Lake_Package_testDriverArgs";
    /// `Lake.Package.lintDriverArgs`
    fn pkg_lint_driver_args(pkg: &Obj) -> LArray<LString> = "l_Lake_Package_lintDriverArgs";
    /// `Lake.Script.run` (ScriptM: `LakeT IO`)
    fn script_run(args: Obj, script: Obj, ctx: &Obj) -> Result<u32, IoError> = "l_Lake_Script_run";
    /// `Lake.Workspace.runBuild` (IO)
    fn ws_run_build(erased: Obj, ws: Obj, build: Obj, cfg: Obj) -> Result<Obj, IoError> = "l_Lake_Workspace_runBuild";
    /// `Lake.LeanExe.fetch` (FetchM), its argument fixed
    pap fn lean_exe_fetch_pap(exe: Obj) -> lean_obj::closure::Closure = "l_Lake_LeanExe_fetch___boxed" / 8;
    /// `Lake.LeanLib.fetch` (FetchM), its argument fixed
    pap fn lean_lib_fetch_pap(lib: Obj) -> lean_obj::closure::Closure = "l_Lake_LeanLib_fetch___boxed" / 8;
    /// `Lake.prepareLeanCommand` (FetchM), its arguments fixed
    pap fn prepare_lean_command_pap(file: Obj, args: Obj) -> lean_obj::closure::Closure = "l_Lake_prepareLeanCommand___boxed" / 9;
    /// `Lean.NameMap.find?` (`Std.TreeMap.get?`)
    fn name_map_find_q(e: Obj, m: &Obj, k: &Name) -> Obj = "l_Lean_NameMap_find_x3f";
}

/// The default `SpawnArgs` of `cmd args` in the environment `env`.
fn spawn_in_env(cmd: LString, args: LArray<LString>, env: Obj) -> (SpawnArgs, StdioConfig) {
    let stdio = StdioConfig::mk(inherit(), inherit(), inherit());
    let s = SpawnArgs::mk(
        stdio.clone(),
        cmd,
        args,
        LOption::none(),
        LArray::from_obj(env),
        true,
        false,
    );
    (s, stdio)
}

/// `Lake.env cmd args`: the command run in the workspace's augmented environment, its exit
/// code.
#[lean_obj::lean_export("Lake.env", io, boxed)]
pub fn env(cmd: LString, args: LArray<LString>, ctx: &Obj) -> Result<u32, IoError> {
    let (spawn, stdio) = spawn_in_env(cmd, args, augmented_env_vars(ctx.clone()));
    let child = lean_types::externs::init::system::io::spawn(spawn)?;
    lean_types::externs::init::system::io::child_wait(&stdio, &child)
}

/// `runBuild build cfg` in `LakeT IO`.
fn run_build(ctx: &Obj, build: lean_obj::closure::Closure, cfg: Obj) -> Result<Obj, IoError> {
    ws_run_build(Obj::boxed(0), ctx.clone(), build.into_obj(), cfg)
}

/// `Lake.exe name args buildConfig`: the workspace's executable built and run.
#[lean_obj::lean_export("Lake.exe", io, boxed)]
pub fn exe(
    name: Name,
    args: LArray<LString>,
    build_config: Obj,
    ctx: &Obj,
) -> Result<u32, IoError> {
    let found = ws_find_lean_exe_q(&name, ctx);
    let Some(e) = LOption::<Obj>::cast_ref(&found).get() else {
        let n = name_to_string(name, 1);
        return Err(IoError::user_error(LString::new(&format!(
            "unknown executable `{}`",
            n.as_str()
        ))));
    };
    let exe_file = run_build(ctx, lean_exe_fetch_pap(e.clone()), build_config)?;
    env(FilePath::cast_ref(&exe_file).to_string().clone(), args, ctx)
}

/// What a driver names: a script, an executable or a library of the package.
enum Driver {
    Script(Obj),
    Exe(Obj),
    Lib(Obj),
}

/// The driver `driver` of `pkg` (a script, then an executable, then, when `lib`, a library).
fn find_driver(pkg: &Obj, driver: &LString, lib: bool) -> Option<Driver> {
    let n = Name::from_obj(string_to_name(driver.clone()));
    let script = name_map_find_q(Obj::boxed(0), field(pkg, 19), &n);
    if let Some(s) = LOption::<Obj>::cast_ref(&script).get() {
        return Some(Driver::Script(s.clone()));
    }
    let e = pkg_find_lean_exe_q(&n, pkg.clone());
    if let Some(e) = LOption::<Obj>::cast_ref(&e).get() {
        return Some(Driver::Exe(e.clone()));
    }
    if lib {
        let l = pkg_find_lean_lib_q(&n, pkg.clone());
        if let Some(l) = LOption::<Obj>::cast_ref(&l).get() {
            return Some(Driver::Lib(l.clone()));
        }
    }
    None
}

fn user_error<T>(msg: String) -> Result<T, IoError> {
    Err(IoError::user_error(LString::new(&msg)))
}

/// `Package.test` and `Package.lint`: the driver run with its configured arguments and `args`.
fn run_driver(
    pkg: Obj,
    kind: &str,
    driver: LString,
    cfg_args: LArray<LString>,
    args: lean_types::List<LString>,
    build_config: Obj,
    ctx: &Obj,
) -> Result<u32, IoError> {
    use lean_types::containers::ListApi;
    let pair = resolve_driver(pkg, &LString::new(kind), driver, ctx)?;
    let pkg = field(&pair, 0).clone();
    let driver = LString::cast_ref(field(&pair, 1)).clone();
    let args: Vec<LString> = args.iter().cloned().collect();
    let all: Vec<LString> = cfg_args
        .iter()
        .cloned()
        .chain(args.iter().cloned())
        .collect();
    match find_driver(&pkg, &driver, kind == "test") {
        Some(Driver::Script(s)) => {
            let l = lean_types::List::from_vec(all).into_obj();
            script_run(l, s, ctx)
        }
        Some(Driver::Exe(e)) => {
            let exe_file = run_build(ctx, lean_exe_fetch_pap(e), build_config)?;
            let cmd = FilePath::cast_ref(&exe_file).to_string().clone();
            env(cmd, LArray::from_vec(all), ctx)
        }
        Some(Driver::Lib(l)) => {
            if !(cfg_args.is_empty() && args.is_empty()) {
                return user_error(format!(
                    "{}: arguments cannot be passed to a library test driver",
                    pretty_name(&pkg)
                ));
            }
            // `{buildConfig with out := .stdout}`: the `LogConfig`'s stream.
            let mut cfg = build_config;
            let log_cfg = cfg.make_mut().expect("a BuildConfig").take(0);
            let mut log_cfg = log_cfg;
            log_cfg
                .make_mut()
                .expect("a LogConfig")
                .set(0, Obj::boxed(0));
            cfg.make_mut().expect("a BuildConfig").set(0, log_cfg);
            run_build(ctx, lean_lib_fetch_pap(l), cfg)?;
            Ok(0)
        }
        None if kind == "test" => user_error(format!(
            "{}: invalid test driver: unknown script, executable, or library '{}'",
            pretty_name(&pkg),
            driver.as_str()
        )),
        None => user_error(format!(
            "{}: invalid lint driver: unknown script or executable '{}'",
            pretty_name(&pkg),
            driver.as_str()
        )),
    }
}

/// `Lake.Package.test pkg args buildConfig`: the package's test driver run.
#[lean_obj::lean_export("Lake.Package.test", io, boxed)]
pub fn package_test(
    pkg: Obj,
    args: lean_types::List<LString>,
    build_config: Obj,
    ctx: &Obj,
) -> Result<u32, IoError> {
    let cfg_args = pkg_test_driver_args(&pkg);
    let driver = LString::cast_ref(field(&pkg, 23)).clone();
    run_driver(pkg, "test", driver, cfg_args, args, build_config, ctx)
}

/// `Lake.Package.lint pkg args buildConfig`: the package's lint driver run.
#[lean_obj::lean_export("Lake.Package.lint", io, boxed)]
pub fn package_lint(
    pkg: Obj,
    args: lean_types::List<LString>,
    build_config: Obj,
    ctx: &Obj,
) -> Result<u32, IoError> {
    let cfg_args = pkg_lint_driver_args(&pkg);
    let driver = LString::cast_ref(field(&pkg, 24)).clone();
    run_driver(pkg, "lint", driver, cfg_args, args, build_config, ctx)
}

/// `Lake.Workspace.evalLeanFile ws leanFile moreArgs buildConfig`: `lean` run on the file with
/// the workspace's configuration, its dependencies built first.
#[lean_obj::lean_export("Lake.Workspace.evalLeanFile", io, boxed)]
pub fn workspace_eval_lean_file(
    ws: Obj,
    lean_file: FilePath,
    more_args: LArray<LString>,
    build_config: Obj,
) -> Result<u32, IoError> {
    let build = prepare_lean_command_pap(lean_file.into_obj(), more_args.into_obj());
    let spawn = ws_run_build(Obj::boxed(0), ws, build.into_obj(), build_config)?;
    let spawn = SpawnArgs::from_obj(spawn);
    let stdio = spawn.to_stdio_config().clone();
    let child = lean_types::externs::init::system::io::spawn(spawn)?;
    lean_types::externs::init::system::io::child_wait(&stdio, &child)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.Package.test._boxed_const_1", module = "Lake.CLI.Actions")] pub c_l_lake_package_test_boxed_const_1 "Lake.Package.test._boxed_const_1" = { let x_1 = 0u32; boxed(x_1 as usize) } }
}
