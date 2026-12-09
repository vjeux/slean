//! Port of Lake's `Lake.CLI.Check` (`src/lake/Lake/CLI/Check.lean`): the sandbox in which
//! `lake check` and `lake comparator` build, export and resolve the code they judge (`bwrap`
//! command lines, the sandboxed runs) and its dependency resolution and builds. The exports, the
//! kernels, the comparisons and the commands themselves are the original's. Lake code is not
//! under a heartbeat budget.
//!
//! `M` is `ReaderT Context IO`: its functions take the context after their arguments. A `Context`
//! holds `projectDir` (0), `legalAxioms` (5), `leanPrefix` (6), `whichSandbox` (9: 0 `noSandbox`,
//! boxed, or 1 `path p`), `whichLake` (10), `lakeHome` (11) and `whichEnvBin` (14), among others.
//! A `SandboxArgs` holds `cmd`, `args`, `envPass`, `envOverride`, `readablePaths`,
//! `writablePaths`, `tmpfsPaths`, `cwd?` (fields 0–7) and the `network` byte.

#![forbid(unsafe_code)]

use crate::util::elog::trim_ascii;
use crate::util::proc::spawn_args;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::containers::{OptionApi, ProdApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::{OutputApi, SpawnArgs, SpawnArgsApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use lean_types::{Option as LOption, Prod};

lean_obj::global! {
    pub static INST_TO_STRING_STRING: lean_types::init::data::to_string::basic::ToString<LString> = "l_instToStringString";
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn path_str(o: &Obj) -> String {
    FilePath::cast_ref(o).to_string().as_str().to_string()
}

fn str_of(o: &Obj) -> &str {
    LString::cast_ref(o).as_str()
}

fn println(s: &str) -> Result<(), IoError> {
    let out = lean_calls::init::system::io::get_stdout();
    lean_calls::init::system::io::stream_put_str_ln(out, LString::new(s)).map(|_| ())
}

fn eprint(s: LString) -> Result<(), IoError> {
    lean_calls::init::system::io::eprint(INST_TO_STRING_STRING.get().clone(), s).map(|_| ())
}

fn user_error(msg: &str) -> IoError {
    IoError::user_error(LString::new(msg))
}

/// The context's `projectDir`.
fn project_dir(ctx: &Obj) -> FilePath {
    FilePath::cast_ref(field(ctx, 0)).clone()
}

/// `Lake.Check.getProjectDir`.
pub fn get_project_dir(ctx: &Obj) -> Result<FilePath, IoError> {
    Ok(project_dir(ctx))
}

/// `Lake.Check.getLegalAxioms`.
pub fn get_legal_axioms(ctx: &Obj) -> Result<LArray<lean_types::init::prelude::Name>, IoError> {
    Ok(LArray::cast_ref(field(ctx, 5)).clone())
}

/// The context's `leanPrefix`.
fn lean_prefix(ctx: &Obj) -> FilePath {
    FilePath::cast_ref(field(ctx, 6)).clone()
}

/// `Lake.Check.getLeanPrefix`.
pub fn get_lean_prefix(ctx: &Obj) -> Result<FilePath, IoError> {
    Ok(lean_prefix(ctx))
}

/// The context's `lakeHome`.
fn lake_home(ctx: &Obj) -> FilePath {
    FilePath::cast_ref(field(ctx, 11)).clone()
}

/// `Lake.Check.getLakeHome`.
pub fn get_lake_home(ctx: &Obj) -> Result<FilePath, IoError> {
    Ok(lake_home(ctx))
}

/// `Lake.Check.whichExe exe`: `which exe`'s trimmed answer, nothing when it fails or is empty.
pub fn which_exe(exe: LString) -> Result<LOption<FilePath>, IoError> {
    let args = spawn_args("which", &[exe.as_str().to_string()], None, vec![]);
    let Ok(out) = lean_calls::init::system::io::output(args, &LOption::none()) else {
        return Ok(LOption::none());
    };
    if out.exit_code() != 0 {
        return Ok(LOption::none());
    }
    let p = trim_ascii(out.stdout().as_str());
    if p.is_empty() {
        Ok(LOption::none())
    } else {
        Ok(LOption::some(FilePath::mk(LString::new(p))))
    }
}

/// `Lake.Check.missingSandboxError cmd exe`.
pub fn missing_sandbox_error(cmd: &LString, exe: &LString) -> LString {
    let (cmd, exe) = (cmd.as_str(), exe.as_str());
    LString::new(&format!(
        "`lake {cmd}` needs `{exe}` to sandbox the code it checks, and it was not found.\n\n  \
         Install `bubblewrap` from your distribution and put `bwrap` on PATH, or set\n  \
         COMPARATOR_BWRAP to its full path. It needs either unprivileged user\n  \
         namespaces or a `bwrap` installed setuid root, which is how distributions\n  \
         that disable them ship it."
    ))
}

/// `sandboxEnv spawnArgs`: the passed-through variables that are set, then the overrides (each
/// replacing a passed one of its name, a `none` override removing it).
fn sandbox_env(sa: &Obj) -> Vec<(String, String)> {
    let mut env: Vec<(String, String)> = Vec::new();
    for name in LArray::<LString>::cast_ref(field(sa, 2)).iter() {
        if let Some(v) = lean_calls::init::system::io::get_env(name).get() {
            env.push((name.as_str().to_string(), v.as_str().to_string()));
        }
    }
    for kv in LArray::<Prod<LString, LOption<LString>>>::cast_ref(field(sa, 3)).iter() {
        let name = kv.fst().as_str();
        env.retain(|(n, _)| n != name);
        if let Some(v) = kv.snd().get() {
            env.push((name.to_string(), v.as_str().to_string()));
        }
    }
    env
}

fn env_array(env: &[(String, String)]) -> LArray<Prod<LString, LString>> {
    let v = env
        .iter()
        .map(|(k, v)| Prod::new(LString::new(k), LString::new(v)))
        .collect();
    LArray::from_vec(v)
}

/// `Lake.Check.sandboxEnv spawnArgs`.
pub fn sandbox_env_port(sa: &Obj) -> Result<LArray<Prod<LString, LString>>, IoError> {
    Ok(env_array(&sandbox_env(sa)))
}

/// The `bwrap` arguments of `buildSandboxArgs`.
fn sandbox_args(sa: &Obj, env: &[(String, String)], project_dir: &str) -> Vec<String> {
    let mut a: Vec<String> = [
        "--ro-bind",
        "/",
        "/",
        "--tmpfs",
        "/home",
        "--tmpfs",
        "/root",
        "--tmpfs",
        "/run/user",
        "--tmpfs",
        "/tmp",
        "--dir",
        "/tmp/home",
        "--dev",
        "/dev",
        "--proc",
        "/proc",
        "--clearenv",
    ]
    .map(String::from)
    .to_vec();
    let paths = |i| LArray::<FilePath>::cast_ref(field(sa, i));
    for p in paths(6).iter() {
        a.extend(["--tmpfs".to_string(), p.to_string().as_str().to_string()]);
    }
    for p in paths(4).iter() {
        let p = p.to_string().as_str().to_string();
        a.extend(["--ro-bind".to_string(), p.clone(), p]);
    }
    for p in paths(5).iter() {
        let p = p.to_string().as_str().to_string();
        a.extend(["--bind".to_string(), p.clone(), p]);
    }
    for (k, v) in env {
        a.extend(["--setenv".to_string(), k.clone(), v.clone()]);
    }
    a.extend(
        [
            "--setenv",
            "HOME",
            "/tmp/home",
            "--unshare-all",
            "--die-with-parent",
            "--new-session",
        ]
        .map(String::from),
    );
    if sa.ctor().expect("a SandboxArgs").u8(0) != 0 {
        a.push("--share-net".to_string());
    }
    let cwd = match LOption::<FilePath>::cast_ref(field(sa, 7)).get() {
        Some(c) => c.to_string().as_str().to_string(),
        None => project_dir.to_string(),
    };
    a.extend([
        "--chdir".to_string(),
        cwd,
        "--".to_string(),
        str_of(field(sa, 0)).to_string(),
    ]);
    a.extend(
        LArray::<LString>::cast_ref(field(sa, 1))
            .iter()
            .map(|x| x.as_str().to_string()),
    );
    a
}

/// `Lake.Check.buildSandboxArgs spawnArgs env projectDir`: the `bwrap` command line.
pub fn build_sandbox_args(
    sa: Obj,
    env: &LArray<Prod<LString, LString>>,
    project_dir: FilePath,
) -> LArray<LString> {
    let env: Vec<(String, String)> = env
        .iter()
        .map(|kv| (kv.fst().as_str().to_string(), kv.snd().as_str().to_string()))
        .collect();
    let a = sandbox_args(&sa, &env, project_dir.to_string().as_str());
    LArray::from_vec(a.iter().map(|x| LString::new(x)).collect())
}

/// `sandboxSpawnArgs spawnArgs`: the command itself without a sandbox, else `env -i bwrap …`.
fn sandbox_spawn(sa: &Obj, ctx: &Obj) -> SpawnArgs {
    let project_dir = path_str(field(ctx, 0));
    let args: Vec<String> = LArray::<LString>::cast_ref(field(sa, 1))
        .iter()
        .map(|x| x.as_str().to_string())
        .collect();
    match field(ctx, 9).ctor() {
        None => {
            let cwd = match LOption::<FilePath>::cast_ref(field(sa, 7)).get() {
                Some(c) => c.clone(),
                None => FilePath::cast_ref(field(ctx, 0)).clone(),
            };
            let spawn = spawn_args(str_of(field(sa, 0)), &args, Some(&cwd), vec![]);
            let env = LArray::<Prod<LString, LOption<LString>>>::cast_ref(field(sa, 3)).clone();
            spawn.with_env(env)
        }
        Some(c) => {
            let bwrap = str_of(c.field(0)).to_string();
            let mut all = vec!["-i".to_string(), bwrap];
            all.extend(sandbox_args(sa, &sandbox_env(sa), &project_dir));
            let env_bin = path_str(field(ctx, 14));
            spawn_args(
                &env_bin,
                &all,
                Some(FilePath::cast_ref(field(ctx, 0))),
                vec![],
            )
        }
    }
}

/// `Lake.Check.sandboxSpawnArgs spawnArgs`.
pub fn sandbox_spawn_args(sa: Obj, ctx: &Obj) -> Result<SpawnArgs, IoError> {
    Ok(sandbox_spawn(&sa, ctx))
}

/// `Lake.Check.runSandBoxedWithStdout spawnArgs`: the run's output (its stderr passed through),
/// a non-zero exit an error.
pub fn run_sandboxed_with_stdout(sa: Obj, ctx: &Obj) -> Result<LString, IoError> {
    let out = lean_calls::init::system::io::output(sandbox_spawn(&sa, ctx), &LOption::none())?;
    eprint(out.stderr().clone())?;
    if out.exit_code() != 0 {
        return Err(user_error(&format!(
            "Child exited with {}",
            out.exit_code()
        )));
    }
    Ok(out.stdout().clone())
}

fn exit_code(sa: &Obj, ctx: &Obj) -> Result<u32, IoError> {
    let spawn = sandbox_spawn(sa, ctx);
    let cfg = spawn.to_stdio_config().clone();
    let child = lean_calls::init::system::io::spawn(spawn)?;
    lean_calls::init::system::io::child_wait(&cfg, &child)
}

/// `Lake.Check.runSandBoxedExitCode spawnArgs`: the run's exit code, its output let through.
pub fn run_sandboxed_exit_code(sa: Obj, ctx: &Obj) -> Result<u32, IoError> {
    exit_code(&sa, ctx)
}

/// `Lake.Check.runSandBoxed spawnArgs`: a non-zero exit is an error.
pub fn run_sandboxed(sa: Obj, ctx: &Obj) -> Result<(), IoError> {
    let ret = exit_code(&sa, ctx)?;
    if ret != 0 {
        return Err(user_error(&format!("Child exited with {ret}")));
    }
    Ok(())
}

/// A `SandboxArgs` without tmpfs paths or a working directory.
fn sandbox(
    cmd: String,
    args: Vec<String>,
    env_pass: &[&str],
    env_override: &[(&str, &str)],
    readable: Vec<FilePath>,
    writable: Vec<FilePath>,
    tmpfs: Vec<FilePath>,
    network: bool,
) -> Obj {
    let strings = |v: Vec<String>| LArray::from_vec(v.iter().map(|x| LString::new(x)).collect());
    let pass = strings(env_pass.iter().map(|s| s.to_string()).collect());
    let over: Vec<Prod<LString, LOption<LString>>> = env_override
        .iter()
        .map(|(k, v)| Prod::new(LString::new(k), LOption::some(LString::new(v))))
        .collect();
    let paths = |v: Vec<FilePath>| LArray::from_vec(v).into_obj();
    let fields = [
        LString::new(&cmd).into_obj(),
        strings(args).into_obj(),
        pass.into_obj(),
        LArray::from_vec(over).into_obj(),
        paths(readable),
        paths(writable),
        paths(tmpfs),
        LOption::<FilePath>::none().into_obj(),
    ];
    Obj::new_ctor(0, fields, 1).u8(0, network as u8).finish()
}

fn join(p: &FilePath, sub: &str) -> FilePath {
    FilePath::mk(LString::new(&crate::config::module::join(
        p.to_string().as_str(),
        sub,
    )))
}

/// `.lake` under the project directory, created when missing.
fn ensure_dot_lake(ctx: &Obj) -> Result<FilePath, IoError> {
    let dot_lake = join(&project_dir(ctx), ".lake");
    if !lean_calls::init::system::io::path_exists(&dot_lake) {
        lean_calls::init::system::io::create_dir(&dot_lake)?;
    }
    Ok(dot_lake)
}

fn grants(ctx: &Obj) -> Vec<FilePath> {
    vec![project_dir(ctx), lean_prefix(ctx), lake_home(ctx)]
}

/// `Lake.Check.safeResolveWorkspace`: `lake env` in the sandbox (with the network), its
/// `LEAN_PATH` and `PATH`.
pub fn safe_resolve_workspace(ctx: &Obj) -> Result<Prod<LString, LString>, IoError> {
    println("Resolving dependencies")?;
    let dot_lake = ensure_dot_lake(ctx)?;
    let sa = sandbox(
        path_str(field(ctx, 10)),
        vec!["env".to_string()],
        &["PATH", "LEAN_ABORT_ON_PANIC"],
        &[("LEAN_ABORT_ON_PANIC", "1")],
        grants(ctx),
        vec![dot_lake],
        vec![],
        true,
    );
    let out = run_sandboxed_with_stdout(sa, ctx)?;
    let (mut lean_path, mut bin_path) = (String::new(), String::new());
    for line in out.as_str().split('\n') {
        if let Some(rest) = line.strip_prefix("LEAN_PATH=") {
            lean_path = rest.to_string();
        } else if let Some(rest) = line.strip_prefix("PATH=") {
            bin_path = rest.to_string();
        }
    }
    if lean_path.is_empty() || bin_path.is_empty() {
        return Err(user_error(
            "`lake env` did not report the project's search path",
        ));
    }
    Ok(Prod::new(LString::new(&lean_path), LString::new(&bin_path)))
}

/// `Lake.Check.safeResolveDeps`: `lake resolve-deps` in the sandbox (with the network).
pub fn safe_resolve_deps(ctx: &Obj) -> Result<(), IoError> {
    println("Resolving dependencies")?;
    let dot_lake = ensure_dot_lake(ctx)?;
    let sa = sandbox(
        path_str(field(ctx, 10)),
        vec!["resolve-deps".to_string()],
        &["PATH", "HOME", "LEAN_ABORT_ON_PANIC"],
        &[("LEAN_ABORT_ON_PANIC", "1")],
        grants(ctx),
        vec![dot_lake],
        vec![],
        true,
    );
    run_sandboxed(sa, ctx)
}

fn forbidden_paths() -> Vec<FilePath> {
    ["/run", "/var"]
        .map(|p| FilePath::mk(LString::new(p)))
        .to_vec()
}

/// `Lake.Check.safeLakeBuild targets`: `lake build targets` in the sandbox (no network).
pub fn safe_lake_build(
    targets: LArray<lean_types::init::prelude::Name>,
    ctx: &Obj,
) -> Result<(), IoError> {
    let names: Vec<String> = targets
        .iter()
        .map(|n| {
            lean_calls::init::data::to_string::name::to_string(n.clone(), true)
                .as_str()
                .to_string()
        })
        .collect();
    println(&format!("Building {}", names.join(" ")))?;
    let dot_lake = ensure_dot_lake(ctx)?;
    let mut args = vec!["build".to_string()];
    args.extend(names);
    let sa = sandbox(
        path_str(field(ctx, 10)),
        args,
        &["PATH", "LEAN_ABORT_ON_PANIC"],
        &[("LEAN_ABORT_ON_PANIC", "1")],
        grants(ctx),
        vec![dot_lake],
        forbidden_paths(),
        false,
    );
    run_sandboxed(sa, ctx)
}
