//! Port of Lake's `Lake.CLI.Check` (`src/lake/Lake/CLI/Check.lean`, Lean v4.37.0): the sandbox in which
//! `lake check` and `lake comparator` build, export and resolve the code they judge (`bwrap`
//! command lines, the sandboxed runs), its dependency resolution and builds (build agent's
//! port), and the exports, the kernels, the comparison, the steps' reports and the commands
//! (`runComparator`, `runCheck`). Lake code is not under a heartbeat budget.
//!
//! `M` is `ReaderT Context (StateRefT State IO)`: its functions take the context and the run's
//! state cell (an `ST.Ref State`), both borrowed, after their arguments. A `Context` holds
//! `projectDir` (0), `legalAxioms` (5), `leanPrefix` (6), `whichSandbox` (9: 0 `noSandbox`,
//! boxed, or 1 `path p`), `whichLake` (10), `lakeHome` (11) and `whichEnvBin` (14), among others,
//! and the byte `json`. A `State` holds `steps` (a `HashMap Step StepReport`) and `output?`.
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
use lean_types::lake::cli::check::{
    CheckReport, CheckReportApi, CompareReport, CompareReportApi, Config, Judgement, ModuleKind,
    Output as StepOutput, OutputApi as StepOutputApi, OutputView as StepOutputView, Report,
    ReportApi, Step, StepApi, StepJudgement, StepReport, StepReportApi,
};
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
    let out = lean_types::externs::init::system::io::get_stdout();
    slean_init::system::init::system::io::stream_put_str_ln(out, LString::new(s)).map(|_| ())
}

fn eprint(s: LString) -> Result<(), IoError> {
    slean_init::system::init::system::io::eprint(
        ::lean_obj::retype(INST_TO_STRING_STRING.get().clone()),
        ::lean_obj::retype(s),
    )
    .map(|_| ())
}

fn user_error(msg: &str) -> IoError {
    IoError::user_error(LString::new(msg))
}

/// The context's `projectDir`.
fn project_dir(ctx: &Obj) -> FilePath {
    FilePath::cast_ref(field(ctx, 0)).clone()
}

/// `Lake.Check.getProjectDir`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.getProjectDir",
    io,
    boxed,
    red_arg(x0 borrowed, void),
    red_arg_boxed
)]
pub fn get_project_dir(ctx: &Obj, _st: &Obj) -> Result<FilePath, IoError> {
    Ok(project_dir(ctx))
}

/// `Lake.Check.getLegalAxioms`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.getLegalAxioms",
    io,
    boxed,
    red_arg(x0 borrowed, void),
    red_arg_boxed
)]
pub fn get_legal_axioms(
    ctx: &Obj,
    _st: &Obj,
) -> Result<LArray<lean_types::init::prelude::Name>, IoError> {
    Ok(LArray::cast_ref(field(ctx, 5)).clone())
}

/// The context's `leanPrefix`.
fn lean_prefix(ctx: &Obj) -> FilePath {
    FilePath::cast_ref(field(ctx, 6)).clone()
}

/// `Lake.Check.getLeanPrefix`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.getLeanPrefix",
    io,
    boxed,
    red_arg(x0 borrowed, void),
    red_arg_boxed
)]
pub fn get_lean_prefix(ctx: &Obj, _st: &Obj) -> Result<FilePath, IoError> {
    Ok(lean_prefix(ctx))
}

/// The context's `lakeHome`.
fn lake_home(ctx: &Obj) -> FilePath {
    FilePath::cast_ref(field(ctx, 11)).clone()
}

/// `Lake.Check.getLakeHome`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.getLakeHome",
    io,
    boxed,
    red_arg(x0 borrowed, void),
    red_arg_boxed
)]
pub fn get_lake_home(ctx: &Obj, _st: &Obj) -> Result<FilePath, IoError> {
    Ok(lake_home(ctx))
}

/// The context's `json` byte: the run prints a JSON report instead of its progress.
fn json(ctx: &Obj) -> bool {
    ctx.ctor().expect("a Context").u8(0) != 0
}

/// `Lake.Check.progress msg`: `msg` printed, unless the run prints a JSON report.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.progress",
    io,
    boxed,
    red_arg(x0, x1 borrowed, void),
    red_arg_boxed
)]
pub fn progress(msg: LString, ctx: &Obj, _st: &Obj) -> Result<(), IoError> {
    if !json(ctx) {
        println(msg.as_str())?;
    }
    Ok(())
}

/// `progress msg` on a Rust string.
fn progress_str(msg: &str, ctx: &Obj) -> Result<(), IoError> {
    if !json(ctx) {
        println(msg)?;
    }
    Ok(())
}

/// The run's state cell (`StateRefT State`'s `ST.Ref`).
fn state_ref(st: &Obj) -> lean_obj::monad::LeanRef<Obj> {
    lean_obj::monad::LeanRef::new(st.clone()).expect("the run's `ST.Ref State`")
}

/// `State.mk steps output?`.
fn mk_state(steps: Obj, output: Option<StepOutput>) -> Obj {
    let output = match output {
        Some(o) => LOption::some(o).into_obj(),
        None => LOption::<StepOutput>::none().into_obj(),
    };
    Obj::new_ctor(0, [steps, output], 0).finish()
}

/// A `State`'s `steps` and `output?`, the state consumed.
fn state_parts(s: Obj) -> (Obj, Option<StepOutput>) {
    let steps = field(&s, 0).clone();
    let output = LOption::<StepOutput>::cast_ref(field(&s, 1)).get().cloned();
    (steps, output)
}

/// The key operations of `Step` in a `State`'s `steps`: its derived `Hashable` and `BEq`.
struct StepOps;

impl slean_rt::containers::key::KeyOps for StepOps {
    fn hash(&self, k: &Obj) -> u64 {
        <Step as lean_types::derive::Hashable>::hash(Step::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        step_beq(Step::cast_ref(a), Step::cast_ref(b))
    }
}

/// `instBEqStep.beq` (derived; lean-derive cannot write it, abi-gen's model refuses it): the same
/// constructor with equal fields.
fn step_beq(a: &Step, b: &Step) -> bool {
    use lean_types::lake::cli::check::StepView;
    match (a.view(), b.view()) {
        (StepView::ResolveDependencies, StepView::ResolveDependencies)
        | (StepView::CheckAxioms, StepView::CheckAxioms) => true,
        (StepView::BuildModule { kind: k1 }, StepView::BuildModule { kind: k2 })
        | (StepView::ExportModule { kind: k1 }, StepView::ExportModule { kind: k2 }) => k1 == k2,
        (StepView::CompareStatements { name: n1 }, StepView::CompareStatements { name: n2 })
        | (StepView::Kernel { name: n1 }, StepView::Kernel { name: n2 }) => {
            n1.as_str() == n2.as_str()
        }
        _ => false,
    }
}

/// `Lake.Check.State.get s step`: the report of `step`, skipped (with no output) if it never ran.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.State.get", boxed)]
pub fn state_get(s: &Obj, step: &Step) -> StepReport {
    match slean_rt::containers::hash_map::raw::find_entry(&StepOps, field(s, 0), step.as_obj()) {
        Some((_, r)) => StepReport::cast_ref(r).clone(),
        None => StepReport::mk(StepJudgement::Skipped, StepOutput::str(LString::new(""))),
    }
}

/// `Lake.Check.Output.append`: the outputs concatenated, a string joining a process's standard
/// output.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.Output.append")]
pub fn output_append(a: StepOutput, b: StepOutput) -> StepOutput {
    let cat = |x: &LString, y: &LString| LString::new(&format!("{}{}", x.as_str(), y.as_str()));
    match (a.view(), b.view()) {
        (StepOutputView::Str { string: x }, StepOutputView::Str { string: y }) => {
            StepOutput::str(cat(x, y))
        }
        (
            StepOutputView::Proc {
                stdout: o,
                stderr: e,
            },
            StepOutputView::Proc {
                stdout: o2,
                stderr: e2,
            },
        ) => StepOutput::proc(cat(o, o2), cat(e, e2)),
        (
            StepOutputView::Str { string: x },
            StepOutputView::Proc {
                stdout: o,
                stderr: e,
            },
        ) => StepOutput::proc(cat(x, o), e.clone()),
        (
            StepOutputView::Proc {
                stdout: o,
                stderr: e,
            },
            StepOutputView::Str { string: y },
        ) => StepOutput::proc(cat(o, y), e.clone()),
    }
}

/// `Lake.Check.appendOutput output`: `output` added to what the step running now has output so
/// far.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.appendOutput",
    io,
    boxed,
    red_arg(x0, x2 borrowed, void),
    red_arg_boxed
)]
pub fn append_output(output: StepOutput, _ctx: &Obj, st: &Obj) -> Result<(), IoError> {
    state_ref(st).modify(|s| {
        let (steps, prev) = state_parts(s);
        let next = match prev {
            None => output,
            Some(o) => output_append(o, output),
        };
        mk_state(steps, Some(next))
    });
    Ok(())
}

/// `Lake.Check.passStderr stderr`: a child's standard error, passed on, or into the step's output
/// when the run prints a JSON report.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.passStderr", io, boxed)]
pub fn pass_stderr(stderr: LString, ctx: &Obj, st: &Obj) -> Result<(), IoError> {
    if json(ctx) {
        append_output(StepOutput::proc(LString::new(""), stderr), ctx, st)
    } else {
        eprint(stderr)
    }
}

/// `record step judgement msg`: `step`'s report, its output what the step output, else `msg`;
/// the output reset.
fn record_in(st: &Obj, step: Step, judgement: StepJudgement, msg: LString) {
    state_ref(st).modify(|s| {
        let (steps, output) = state_parts(s);
        let output = output.unwrap_or_else(|| StepOutput::str(msg));
        let report = StepReport::mk(judgement, output);
        let steps = slean_rt::containers::hash_map::raw::insert(
            &StepOps,
            steps,
            step.into_obj(),
            report.into_obj(),
            true,
        );
        mk_state(steps, None)
    });
}

/// `Lake.Check.record step judgement msg`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.record",
    io,
    boxed,
    red_arg(x0, x1, x2, x4 borrowed, void),
    red_arg_boxed
)]
pub fn record(
    step: Step,
    judgement: u8,
    msg: LString,
    _ctx: &Obj,
    st: &Obj,
) -> Result<(), IoError> {
    record_in(st, step, StepJudgement::from_repr(judgement), msg);
    Ok(())
}

/// `step s x` on a Rust `x`: recorded as `s`, a success, or a failure with its error (then
/// thrown).
fn run_step<T>(s: Step, st: &Obj, x: impl FnOnce() -> Result<T, IoError>) -> Result<T, IoError> {
    match x() {
        Ok(a) => {
            record_in(st, s, StepJudgement::Success, LString::new(""));
            Ok(a)
        }
        Err(e) => {
            record_in(
                st,
                s,
                StepJudgement::Failure,
                LString::new(&io_error_str(e.clone())),
            );
            Err(e)
        }
    }
}

/// A Lean `M α` run: applied to the context, the state cell and the world.
fn run_m(x: &Obj, ctx: &Obj, st: &Obj) -> Result<Obj, IoError> {
    let r =
        lean_obj::closure::Closure::cast_ref(x).apply(vec![ctx.clone(), st.clone(), Obj::boxed(0)]);
    lean_obj::closure::decode_est_out(r).map_err(IoError::from_obj)
}

/// `Lake.Check.step s x`: `x` run as the step `s`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.step",
    erased = [0],
    io,
    boxed,
    red_arg(x1, x2, x3 borrowed, x4 borrowed, void),
    red_arg_boxed
)]
pub fn step(s: Step, x: Obj, ctx: &Obj, st: &Obj) -> Result<Obj, IoError> {
    run_step(s, st, || run_m(&x, ctx, st))
}

/// `Lake.Check.whichExe exe`: `which exe`'s trimmed answer, nothing when it fails or is empty.
pub fn which_exe(exe: LString) -> Result<LOption<FilePath>, IoError> {
    let args = spawn_args("which", &[exe.as_str().to_string()], None, vec![]);
    let Ok(out) = slean_init::system::init::system::io::output(args, LOption::none()) else {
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
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.missingSandboxError", boxed)]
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
        if let Some(v) = lean_types::externs::init::system::io::get_env(name).get() {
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
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.sandboxEnv", io, boxed)]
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
            // spec 017 DEC-8: slean's proof-term cache stays off in the sandbox: an audit
            // elaborates every proof.
            "--setenv",
            "SLEAN_PROOF_CACHE",
            "0",
            // spec 017 FR45: the sandbox builds `.olean` files, which the audit's tools read (Lake's
            // tests/lake/tests/challenge-numeric-namespace).
            "--setenv",
            "SLEAN_OLEAN",
            "1",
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
pub fn sandbox_spawn_args(sa: Obj, ctx: &Obj, _st: &Obj) -> Result<SpawnArgs, IoError> {
    Ok(sandbox_spawn(&sa, ctx))
}

/// `Lake.Check.runSandBoxedWithStdout spawnArgs`: the run's output (its stderr passed on by
/// `passStderr`), a non-zero exit an error.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.runSandBoxedWithStdout",
    io,
    boxed
)]
pub fn run_sandboxed_with_stdout(sa: Obj, ctx: &Obj, st: &Obj) -> Result<LString, IoError> {
    let out =
        slean_init::system::init::system::io::output(sandbox_spawn(&sa, ctx), LOption::none())?;
    pass_stderr(out.stderr().clone(), ctx, st)?;
    if out.exit_code() != 0 {
        return Err(user_error(&format!(
            "Child exited with {}",
            out.exit_code()
        )));
    }
    Ok(out.stdout().clone())
}

/// `runSandBoxedExitCode spawnArgs`: in JSON mode the run's output captured into the step's
/// (`IO.Process.output`), else let through.
fn exit_code(sa: &Obj, ctx: &Obj, st: &Obj) -> Result<u32, IoError> {
    let spawn = sandbox_spawn(sa, ctx);
    if json(ctx) {
        let out = slean_init::system::init::system::io::output(spawn, LOption::none())?;
        append_output(
            StepOutput::proc(out.stdout().clone(), out.stderr().clone()),
            ctx,
            st,
        )?;
        return Ok(out.exit_code());
    }
    let cfg = spawn.to_stdio_config().clone();
    let child = lean_types::externs::init::system::io::spawn(spawn)?;
    lean_types::externs::init::system::io::child_wait(&cfg, &child)
}

/// `Lake.Check.runSandBoxedExitCode spawnArgs`: the run's exit code, its output recorded either to
/// stdout or into the JSON report.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.runSandBoxedExitCode", io, boxed)]
pub fn run_sandboxed_exit_code(sa: Obj, ctx: &Obj, st: &Obj) -> Result<u32, IoError> {
    exit_code(&sa, ctx, st)
}

/// `Lake.Check.runSandBoxed spawnArgs`: a non-zero exit is an error.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.runSandBoxed", io, boxed)]
pub fn run_sandboxed(sa: Obj, ctx: &Obj, st: &Obj) -> Result<(), IoError> {
    let ret = exit_code(&sa, ctx, st)?;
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
    if !slean_init::system::init::system::io::path_exists(&dot_lake) {
        lean_types::externs::init::system::io::create_dir(&dot_lake)?;
    }
    Ok(dot_lake)
}

fn grants(ctx: &Obj) -> Vec<FilePath> {
    vec![project_dir(ctx), lean_prefix(ctx), lake_home(ctx)]
}

/// `Lake.Check.safeResolveWorkspace`: `lake env` in the sandbox (with the network), its
/// `LEAN_PATH` and `PATH`.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.safeResolveWorkspace", io, boxed)]
pub fn safe_resolve_workspace(ctx: &Obj, st: &Obj) -> Result<Prod<LString, LString>, IoError> {
    run_step(Step::resolve_dependencies(), st, || {
        progress_str("Resolving dependencies", ctx)?;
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
        let out = run_sandboxed_with_stdout(sa, ctx, st)?;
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
    })
}

/// `Lake.Check.safeResolveDeps`: `lake resolve-deps` in the sandbox (with the network), as the
/// step `resolveDependencies`.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.safeResolveDeps", io, boxed)]
pub fn safe_resolve_deps(ctx: &Obj, st: &Obj) -> Result<(), IoError> {
    run_step(Step::resolve_dependencies(), st, || {
        progress_str("Resolving dependencies", ctx)?;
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
        run_sandboxed(sa, ctx, st)
    })
}

fn forbidden_paths() -> Vec<FilePath> {
    ["/run", "/var"]
        .map(|p| FilePath::mk(LString::new(p)))
        .to_vec()
}

/// `Lake.Check.safeLakeBuild kind targets`: `lake build targets` in the sandbox (no network), as
/// the step `buildModule kind`.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.safeLakeBuild", io, boxed)]
pub fn safe_lake_build(
    kind: u8,
    targets: LArray<lean_types::init::prelude::Name>,
    ctx: &Obj,
    st: &Obj,
) -> Result<(), IoError> {
    run_step(Step::build_module(ModuleKind::from_repr(kind)), st, || {
        let names: Vec<String> = targets
            .iter()
            .map(|n| {
                slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
                    .as_str()
                    .to_string()
            })
            .collect();
        progress_str(&format!("Building {}", names.join(" ")), ctx)?;
        let dot_lake = ensure_dot_lake(ctx)?;
        let mut args = vec!["build".to_string()];
        args.extend(names);
        let sa = sandbox(
            path_str(field(ctx, 10)),
            args,
            &["PATH", "LEAN_ABORT_ON_PANIC", "LEAN_NUM_THREADS"],
            &[("LEAN_ABORT_ON_PANIC", "1")],
            grants(ctx),
            vec![dot_lake],
            forbidden_paths(),
            false,
        );
        run_sandboxed(sa, ctx, st)
    })
}

// ----- `lake check` and `lake comparator` themselves (lake-config's port): the module store,
// the exports, the kernels, the comparison and the commands.
//
// A `Context` holds, in order: `projectDir`, `challengeModule`, `solutionModule`,
// `theoremNames`, `definitionNames`, `legalAxioms`, `leanPrefix`, `leanPath`, `binPath`,
// `whichSandbox`, `whichLake`, `lakeHome`, `whichLean4Export`, `whichLeanChecker`,
// `whichEnvBin`, `externalKernels`, `bundledKernels`, `moduleStore` (fields 0–17). A
// `ModuleKind` is 0 `check`, 1 `solution`, 2 `challenge`; a `Config` holds `challenge_module`,
// `solution_module`, `theorem_names`, `definition_names`, `permitted_axioms`, `enable_nanoda?`,
// `external_kernels?`. A `LeanInstall` holds `sysroot` (0) and `binDir` (6); a `LakeInstall`
// `home` (0) and `lake` (5).

mod ctx_field {
    pub const CHALLENGE_MODULE: usize = 1;
    pub const SOLUTION_MODULE: usize = 2;
    pub const THEOREM_NAMES: usize = 3;
    pub const DEFINITION_NAMES: usize = 4;
    pub const LEGAL_AXIOMS: usize = 5;
    pub const LEAN_PATH: usize = 7;
    pub const BIN_PATH: usize = 8;
    pub const WHICH_LAKE: usize = 10;
    pub const WHICH_LEAN4_EXPORT: usize = 12;
    pub const WHICH_LEAN_CHECKER: usize = 13;
    pub const EXTERNAL_KERNELS: usize = 15;
    pub const BUNDLED_KERNELS: usize = 16;
    pub const MODULE_STORE: usize = 17;
}

const MK_CHECK: u8 = 0;
const MK_SOLUTION: u8 = 1;
const MK_CHALLENGE: u8 = 2;

/// `IO.FS.Mode.read`.
const READ: u8 = 0;

lean_obj::import! {
    /// `Lake.Check.compareAt` (`Except String Unit`)
    fn compare_at(challenge: Obj, solution: Obj, targets: &LArray<Name>, defs: &LArray<Name>, prims: LArray<Name>) -> Obj = "l_Lake_Check_compareAt";
    /// `Lake.Check.checkAxioms` (`Except String Unit`)
    fn check_axioms(solution: Obj, theorems: &LArray<Name>, defs: &LArray<Name>, axioms: &LArray<Name>) -> Obj = "l_Lake_Check_checkAxioms";
    /// `Lake.Check.usedAxioms`
    fn used_axioms(exported: Obj) -> LArray<Obj> = "l_Lake_Check_usedAxioms";
    /// `FromJson Lake.Check.Config` (derived)
    fn config_from_json(j: lean_types::lean::data::json::basic::Json) -> Obj = "l_Lake_Check_instFromJsonConfig_fromJson";
    /// `hash` of a `ModuleKind` (derived)
    fn module_kind_hash(k: u8) -> u64 = "l___private_Lake_CLI_Check_0__Lake_Check_instHashableModuleKind_hash";
    /// `IO.FS.Stream.ofHandle`
    fn stream_of_handle(h: Obj) -> Obj = "lean_stream_of_handle";
    /// `Std.Internal.UV.System.osTmpdir`
    fn os_tmpdir() -> Result<LString, IoError> = "lean_uv_os_tmpdir";
}

type Name = lean_types::init::prelude::Name;

/// `TreeMap String (Array String)` (`compare` on strings: their UTF-8 bytes).
type KernelMap = lean_types::lean_std::data::tree_map::basic::TreeMap<LString, Obj>;

/// `TreeMap String StepReport`: the kernels' reports.
type ReportMap = lean_types::lean_std::data::tree_map::basic::TreeMap<LString, StepReport>;

fn str_cmp(a: &LString, b: &LString) -> std::cmp::Ordering {
    a.as_str().as_bytes().cmp(b.as_str().as_bytes())
}

fn names(ctx: &Obj, i: usize) -> LArray<Name> {
    LArray::<Name>::cast_ref(field(ctx, i)).clone()
}

fn name_str(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `toString` of an `Array Name`: `#[a, b]`.
fn names_str(ns: &LArray<Name>) -> String {
    let v: Vec<String> = ns.iter().map(name_str).collect();
    format!("#[{}]", v.join(", "))
}

/// `"A.b".toName`-style literals: a name from its dotted components.
fn name_lit(s: &str) -> Name {
    use lean_types::init::prelude::NameApi;
    s.split('.')
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)))
}

fn string_to_name(s: &LString) -> Name {
    slean_init::core_data::init::meta::defs::string_to_name(s.clone())
}

fn eprintln(s: &str) -> Result<(), IoError> {
    slean_init::system::init::system::io::eprintln(
        ::lean_obj::retype(INST_TO_STRING_STRING.get().clone()),
        ::lean_obj::retype(LString::new(s)),
    )
    .map(|_| ())
}

fn io_error_str(e: IoError) -> String {
    slean_init::system::init::system::io_error::to_string(e)
        .as_str()
        .to_string()
}

/// `IO.ofExcept` of an `Except String Unit`: its error thrown as a user error.
fn of_except(r: Obj) -> Result<(), IoError> {
    let c = r.ctor().expect("an Except");
    if c.tag() == 0 {
        Err(user_error(str_of(c.field(0))))
    } else {
        Ok(())
    }
}

/// `Except.error e` (constructor 0) and `Except.ok a` (constructor 1).
fn except(r: Result<Obj, Obj>) -> Obj {
    match r {
        Err(e) => Obj::new_ctor(0, [e], 0).finish(),
        Ok(a) => Obj::new_ctor(1, [a], 0).finish(),
    }
}

/// An exit code (`UInt32`) boxed.
fn boxed_rc(rc: u32) -> Obj {
    Obj::boxed(rc as usize)
}

/// The key operations of `ModuleKind` (a boxed enumeration): its derived hash, the
/// constructors' equality.
struct ModuleKindOps;

impl slean_rt::containers::key::KeyOps for ModuleKindOps {
    fn hash(&self, k: &Obj) -> u64 {
        module_kind_hash(k.unbox().expect("a ModuleKind") as u8)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        a.unbox() == b.unbox()
    }
}

/// `store[kind]?`.
fn store_get(store: &Obj, kind: u8) -> Option<FilePath> {
    let k = Obj::boxed(usize::from(kind));
    slean_rt::containers::hash_map::raw::find_entry(&ModuleKindOps, store, &k)
        .map(|(_, v)| FilePath::cast_ref(v).clone())
}

/// `(← read).moduleStore[kind]?`.
fn module_store_get(ctx: &Obj, kind: u8) -> Option<FilePath> {
    store_get(field(ctx, ctx_field::MODULE_STORE), kind)
}

/// `{ ctx with <field i> := v }`.
fn ctx_with(mut ctx: Obj, i: usize, v: Obj) -> Obj {
    ctx.make_mut().expect("a Context").set(i, v);
    ctx
}

/// `IO.FS.withTempFile f`: `f` on a new temporary file, the file removed afterwards (the
/// removal's error first).
fn with_temp_file<T>(f: impl FnOnce(&Obj, &FilePath) -> Result<T, IoError>) -> Result<T, IoError> {
    use lean_types::containers::ProdApi;
    let p = lean_types::externs::init::system::io::create_temp_file()?;
    let (h, path) = (p.fst().clone(), p.snd().clone());
    let r = f(&h, &path);
    drop(h);
    match lean_types::externs::init::system::io::remove_file(&path) {
        Err(e) => Err(e),
        Ok(_) => r,
    }
}

/// A Lean `FilePath → M α` applied (`M` is `ReaderT Context IO`).
fn call_m(f: &Obj, path: FilePath, ctx: &Obj, st: &Obj) -> Result<Obj, IoError> {
    let r = lean_obj::closure::Closure::cast_ref(f).apply(vec![
        path.into_obj(),
        ctx.clone(),
        st.clone(),
        Obj::boxed(0),
    ]);
    lean_obj::closure::decode_est_out(r).map_err(IoError::from_obj)
}

/// The export of `path` parsed (`LeanExport.parseStream` of the file: slean-leanexport's port,
/// called by its Rust path so the crate is linked; by name, its symbol came from the compiled
/// LeanExport object, which the all-Rust binary has no more).
fn parse_export(path: &FilePath) -> Result<Obj, IoError> {
    let h = lean_types::externs::init::system::io::mk(path, READ)?;
    let stream = lean_types::init::system::io::Stream::from_obj(stream_of_handle(h));
    slean_leanexport::parse::parse_stream(stream).map(Value::into_obj)
}

/// `Lake.Check.getExternalKernels`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.getExternalKernels",
    io,
    boxed,
    red_arg(x0 borrowed, void),
    red_arg_boxed
)]
pub fn get_external_kernels(ctx: &Obj, _st: &Obj) -> Result<Obj, IoError> {
    Ok(field(ctx, ctx_field::EXTERNAL_KERNELS).clone())
}

/// `Lake.Check.getTheoremNames`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.getTheoremNames",
    io,
    boxed,
    red_arg(x0 borrowed, void),
    red_arg_boxed
)]
pub fn get_theorem_names(ctx: &Obj, _st: &Obj) -> Result<LArray<Name>, IoError> {
    Ok(names(ctx, ctx_field::THEOREM_NAMES))
}

/// `Lake.Check.getDefinitionNames`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.getDefinitionNames",
    io,
    boxed,
    red_arg(x0 borrowed, void),
    red_arg_boxed
)]
pub fn get_definition_names(ctx: &Obj, _st: &Obj) -> Result<LArray<Name>, IoError> {
    Ok(names(ctx, ctx_field::DEFINITION_NAMES))
}

/// `Lake.Check.getChallengeModule`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.getChallengeModule",
    io,
    boxed,
    red_arg(x0 borrowed, void),
    red_arg_boxed
)]
pub fn get_challenge_module(ctx: &Obj, _st: &Obj) -> Result<Name, IoError> {
    Ok(Name::cast_ref(field(ctx, ctx_field::CHALLENGE_MODULE)).clone())
}

/// `Lake.Check.getSolutionModule`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.getSolutionModule",
    io,
    boxed,
    red_arg(x0 borrowed, void),
    red_arg_boxed
)]
pub fn get_solution_module(ctx: &Obj, _st: &Obj) -> Result<Name, IoError> {
    Ok(Name::cast_ref(field(ctx, ctx_field::SOLUTION_MODULE)).clone())
}

/// `Lake.Check.runSandBoxedWithStdoutTo handle spawnArgs`: the run's standard output copied
/// to `handle`, its standard error passed on by `passStderr`, a non-zero exit an error.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.runSandBoxedWithStdoutTo",
    io,
    boxed
)]
pub fn run_sandboxed_with_stdout_to(
    handle: Obj,
    sa: Obj,
    ctx: &Obj,
    st: &Obj,
) -> Result<(), IoError> {
    let (stderr, rc) = piped_output(&handle, sandbox_spawn(&sa, ctx))?;
    pass_stderr(stderr, ctx, st)?;
    if rc != 0 {
        return Err(user_error(&format!("Child exited with {rc}")));
    }
    Ok(())
}

/// `runSandBoxedWithStdoutTo.pipedOutput.loop`: the child's output copied in 4096-byte reads
/// until its end, then the handle flushed.
fn piped_output_loop(out: &Obj, handle: &Obj) -> Result<Obj, IoError> {
    loop {
        let buf = lean_types::externs::init::system::io::handle_read(out, 4096)?;
        if lean_obj::LByteArray::cast_ref(buf.as_obj()).is_empty() {
            lean_types::externs::init::system::io::flush(handle)?;
            return Ok(Obj::boxed(0));
        }
        lean_types::externs::init::system::io::write(handle, &buf)?;
    }
}

/// `Lake.Check.runSandBoxedWithStdoutTo.pipedOutput.loop handle child` as an entry (the second
/// argument, the spawn arguments, is unused).
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.runSandBoxedWithStdoutTo.pipedOutput.loop", io, boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed, types(x1 = "&lean_types::init::system::io::SpawnArgs", x2 = "&lean_types::init::system::io::Child"))]
pub fn piped_output_loop_port<A: Value, C: Value>(
    handle: &Obj,
    _args: &A,
    child: &C,
) -> Result<(), IoError> {
    piped_output_loop(field(child.as_obj(), 1), handle).map(drop)
}

/// `runSandBoxedWithStdoutTo.pipedOutput handle args`: the child run with piped output, its
/// standard output copied to `handle` by a dedicated task while its standard error is read;
/// the standard error and the exit code.
fn piped_output(handle: &Obj, args: SpawnArgs) -> Result<(LString, u32), IoError> {
    use lean_types::init::system::io::{ChildApi, Stdio, StdioConfig, StdioConfigApi};
    let stdio = StdioConfig::mk(Stdio::Null, Stdio::Piped, Stdio::Piped);
    let args = SpawnArgs::mk(
        stdio.clone(),
        args.cmd().clone(),
        args.args().clone(),
        args.cwd().clone(),
        args.env().clone(),
        args.inherit_env(),
        args.setsid(),
    );
    let child = lean_types::externs::init::system::io::spawn(args)?;
    let out = lean_obj::Shared::new(child.stdout().clone());
    let target = lean_obj::Shared::new(handle.clone());
    let body = lean_obj::closure::Closure::from_fn(1, move |_world| {
        lean_obj::closure::est_out(
            piped_output_loop(out.get(), target.get()).map_err(Value::into_obj),
        )
    });
    // `IO.asTask (prio := .dedicated)`
    let task = slean_init::system::init::system::io::io_as_task(
        body.into_obj(),
        lean_obj::Nat::from_u64(9),
    );
    let stderr = slean_init::system::init::system::io::handle_read_to_end(child.stderr())?;
    let rc = lean_types::externs::init::system::io::child_wait(&stdio, &child)?;
    // `discard <| IO.ofExcept stdout.get`
    let task = lean_obj::LTask::<Obj>::from_obj(task.into_obj());
    let r = task.get().ctor().expect("an Except");
    if r.tag() == 0 {
        return Err(IoError::from_obj(r.field(0).clone()));
    }
    Ok((stderr, rc))
}

/// `Lake.Check.runSandBoxedWithStdoutTo.pipedOutput` as an entry.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.runSandBoxedWithStdoutTo.pipedOutput",
    io,
    boxed
)]
pub fn piped_output_port(handle: Obj, args: SpawnArgs) -> Result<Prod<LString, Obj>, IoError> {
    let (stderr, rc) = piped_output(&handle, args)?;
    Ok(Prod::new(stderr, boxed_rc(rc)))
}

/// `Lake.Check.forbiddenPaths`: masked with a tmpfs in every sandbox.
pub fn forbidden_paths_array() -> LArray<FilePath> {
    LArray::from_vec(forbidden_paths())
}

/// `withSafeCheckExport f`, `f` a Rust function.
fn safe_check_export<T>(
    ctx: &Obj,
    st: &Obj,
    f: impl FnOnce(FilePath) -> Result<T, IoError>,
) -> Result<T, IoError> {
    if let Some(check_path) = module_store_get(ctx, MK_CHECK) {
        return f(check_path);
    }
    progress_str("Building and exporting", ctx)?;
    let project_dir = project_dir(ctx);
    with_temp_file(|h, path| {
        let sa = sandbox(
            path_str(field(ctx, ctx_field::WHICH_LAKE)),
            vec!["check".to_string()],
            &["PATH", "HOME", "LEAN_ABORT_ON_PANIC", "LEAN_NUM_THREADS"],
            &[("LEAN_ABORT_ON_PANIC", "1"), ("LAKE_CHECK_EXPORT", "1")],
            vec![project_dir.clone(), lean_prefix(ctx), lake_home(ctx)],
            vec![join(&project_dir, ".lake")],
            forbidden_paths(),
            false,
        );
        run_step(Step::build_module(ModuleKind::Check), st, || {
            run_sandboxed_with_stdout_to(h.clone(), sa, ctx, st)
        })?;
        f(path.clone())
    })
}

/// `Lake.Check.withSafeCheckExport f`: the export of the check, the module store's or built and
/// exported by `lake check` in the sandbox (`LAKE_CHECK_EXPORT`) as the step `buildModule .check`.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.withSafeCheckExport", erased = [0], io, boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn with_safe_check_export(f: Obj, ctx: &Obj, st: &Obj) -> Result<Obj, IoError> {
    safe_check_export(ctx, st, |p| call_m(&f, p, ctx, st))
}

/// `withRunExporter kind args f`, `f` a Rust function.
fn run_exporter<T>(
    kind: ModuleKind,
    args: &LArray<LString>,
    ctx: &Obj,
    st: &Obj,
    f: impl FnOnce(FilePath) -> Result<T, IoError>,
) -> Result<T, IoError> {
    let project_dir = project_dir(ctx);
    let exporter = FilePath::cast_ref(field(ctx, ctx_field::WHICH_LEAN4_EXPORT)).clone();
    with_temp_file(|h, path| {
        let lean_path = str_of(field(ctx, ctx_field::LEAN_PATH)).to_string();
        let bin_path = str_of(field(ctx, ctx_field::BIN_PATH)).to_string();
        let sa = sandbox(
            exporter.to_string().as_str().to_string(),
            args.iter().map(|a| a.as_str().to_string()).collect(),
            &[
                "PATH",
                "LEAN_PATH",
                "LEAN_ABORT_ON_PANIC",
                "LEAN_NUM_THREADS",
            ],
            &[
                ("LEAN_ABORT_ON_PANIC", "1"),
                ("LEAN_PATH", &lean_path),
                ("PATH", &bin_path),
            ],
            vec![
                project_dir.clone(),
                join(&project_dir, ".lake"),
                lean_prefix(ctx),
                exporter.clone(),
            ],
            vec![],
            forbidden_paths(),
            false,
        );
        run_step(Step::export_module(kind), st, || {
            run_sandboxed_with_stdout_to(h.clone(), sa, ctx, st)
        })?;
        f(path.clone())
    })
}

/// `Lake.Check.withRunExporter kind args f`: the bundled exporter run in the sandbox as the step
/// `exportModule kind`, `f` on its export.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.withRunExporter", erased = [0], io, boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn with_run_exporter(
    kind: u8,
    args: LArray<LString>,
    f: Obj,
    ctx: &Obj,
    st: &Obj,
) -> Result<Obj, IoError> {
    run_exporter(ModuleKind::from_repr(kind), &args, ctx, st, |p| {
        call_m(&f, p, ctx, st)
    })
}

/// `withSafeExport kind module decls f`, `f` a Rust function.
fn safe_export<T>(
    kind: ModuleKind,
    module: &Name,
    decls: &LArray<Name>,
    ctx: &Obj,
    st: &Obj,
    f: impl FnOnce(FilePath) -> Result<T, IoError>,
) -> Result<T, IoError> {
    progress_str(
        &format!("Exporting {} from {}", names_str(decls), name_str(module)),
        ctx,
    )?;
    let mut args = vec![LString::new(&name_str(module)), LString::new("--")];
    args.extend(decls.iter().map(|d| LString::new(&name_str(d))));
    run_exporter(kind, &LArray::from_vec(args), ctx, st, f)
}

/// `Lake.Check.withSafeExport kind module decls f`: the declarations of the module exported.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.withSafeExport", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn with_safe_export(
    kind: u8,
    module: Name,
    decls: LArray<Name>,
    f: Obj,
    ctx: &Obj,
    st: &Obj,
) -> Result<Obj, IoError> {
    safe_export(ModuleKind::from_repr(kind), &module, &decls, ctx, st, |p| {
        call_m(&f, p, ctx, st)
    })
}

/// `withSafeBuildAndExport kind module decls f`, `f` a Rust function.
fn safe_build_and_export<T>(
    kind: u8,
    module: &Name,
    decls: &LArray<Name>,
    ctx: &Obj,
    st: &Obj,
    f: impl FnOnce(FilePath) -> Result<T, IoError>,
) -> Result<T, IoError> {
    if let Some(module_path) = module_store_get(ctx, kind) {
        return f(module_path);
    }
    safe_lake_build(kind, LArray::from_vec(vec![module.clone()]), ctx, st)?;
    safe_export(ModuleKind::from_repr(kind), module, decls, ctx, st, f)
}

/// `Lake.Check.withSafeBuildAndExport kind module decls f`: the module's export, the module
/// store's or built and exported in the sandbox.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.withSafeBuildAndExport", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn with_safe_build_and_export(
    kind: u8,
    module: Name,
    decls: LArray<Name>,
    f: Obj,
    ctx: &Obj,
    st: &Obj,
) -> Result<Obj, IoError> {
    safe_build_and_export(kind, &module, &decls, ctx, st, |p| call_m(&f, p, ctx, st))
}

/// `Lake.Check.runExternalKernel.isNanodaKernel kernelName`: a heuristic (`noda` in the name).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.runExternalKernel.isNanodaKernel",
    boxed
)]
pub fn is_nanoda_kernel(kernel_name: LString) -> bool {
    kernel_name.as_str().contains("noda")
}

/// The JSON number of a natural number.
fn json_nat(n: u64) -> lean_types::lean::data::json::basic::Json {
    use lean_types::lean::data::json::basic::{Json, JsonApi, JsonNumber, JsonNumberApi};
    Json::num(JsonNumber::mk(
        lean_obj::Int::from_i64(n as i64),
        lean_obj::Nat::from_u64(0),
    ))
}

/// `Lake.Check.runExternalKernel kernelName kernelCommand solutionPath`: the kernel run in the
/// sandbox on the solution (with a nanoda-like configuration file), its verdict recorded as the
/// step `kernel kernelName`; why it rejected it.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.runExternalKernel", io, boxed)]
pub fn run_external_kernel(
    kernel_name: LString,
    kernel: Obj,
    solution_path: FilePath,
    _challenge_path_q: LOption<FilePath>,
    ctx: &Obj,
    st: &Obj,
) -> Result<LOption<LString>, IoError> {
    use lean_types::lake::cli::check::{ExternalKernel, ExternalKernelApi as _};
    use lean_types::lean::data::json::basic::{Json, JsonApi};
    let kernel_command = ExternalKernel::cast_ref(&kernel).command().clone();
    let name = kernel_name.as_str().to_string();
    progress_str(&format!("Running {name} kernel on solution"), ctx)?;
    with_temp_file(|config_handle, config_path| {
        let legal = names(ctx, ctx_field::LEGAL_AXIOMS);
        let axioms: Vec<Json> = legal
            .iter()
            .map(|n| Json::str(LString::new(&name_str(n))))
            .collect();
        let solution = solution_path.to_string().clone();
        let fields: Vec<Prod<LString, Json>> = vec![
            Prod::new(LString::new("use_stdin"), Json::bool(false)),
            Prod::new(
                LString::new("export_file_path"),
                Json::str(solution.clone()),
            ),
            Prod::new(
                LString::new("permitted_axioms"),
                Json::arr(LArray::from_vec(axioms)),
            ),
            Prod::new(
                LString::new("unpermitted_axiom_hard_error"),
                Json::bool(false),
            ),
            Prod::new(LString::new("num_threads"), json_nat(4)),
            Prod::new(LString::new("nat_extension"), Json::bool(true)),
            Prod::new(LString::new("string_extension"), Json::bool(true)),
        ];
        let obj = {
            use lean_types::containers::ListApi;
            slean_lean::data::data::json::mk_obj(&lean_types::List::from_vec(fields))
        };
        let text = slean_lean::data::data::json::compress(obj);
        lean_types::externs::init::system::io::put_str(config_handle, &text)?;
        lean_types::externs::init::system::io::flush(config_handle)?;
        let cmd: Vec<String> = kernel_command
            .iter()
            .map(|a| a.as_str().to_string())
            .collect();
        let mut kernel_args: Vec<String> = cmd.iter().skip(1).cloned().collect();
        if is_nanoda_kernel(kernel_name.clone()) {
            kernel_args.push(config_path.to_string().as_str().to_string());
        } else {
            kernel_args.push(solution.as_str().to_string());
        }
        // `kernelCommand[0]!`
        let exe0 = cmd.first().expect("a kernel command").clone();
        let kernel_exe = match which_exe(LString::new(&exe0))?.get() {
            Some(p) => p.clone(),
            None => FilePath::mk(LString::new(&exe0)),
        };
        let mut sa = sandbox(
            kernel_exe.to_string().as_str().to_string(),
            kernel_args,
            &["LEAN_ABORT_ON_PANIC", "LEAN_NUM_THREADS"],
            &[("LEAN_ABORT_ON_PANIC", "1")],
            vec![
                config_path.clone(),
                FilePath::mk(solution.clone()),
                kernel_exe.clone(),
                lean_prefix(ctx),
            ],
            vec![],
            forbidden_paths(),
            false,
        );
        let tmp = os_tmpdir()?;
        sa.make_mut()
            .expect("a SandboxArgs")
            .set(7, LOption::some(FilePath::mk(tmp)).into_obj());
        let kernel_step = || Step::kernel(kernel_name.clone());
        let attempt = || -> Result<Option<String>, IoError> {
            let ret = run_sandboxed_exit_code(sa, ctx, st)?;
            if ret != 0 {
                progress_str(&format!("{name} kernel rejected the solution"), ctx)?;
                let msg = format!("{name} exited with {ret}");
                record_in(
                    st,
                    kernel_step(),
                    StepJudgement::Failure,
                    LString::new(&msg),
                );
                Ok(Some(msg))
            } else {
                progress_str(&format!("{name} kernel accepts the solution"), ctx)?;
                record_in(st, kernel_step(), StepJudgement::Success, LString::new(""));
                Ok(None)
            }
        };
        let r = match attempt() {
            Ok(r) => r,
            Err(e) => {
                progress_str(&format!("Error while interacting with {name} kernel"), ctx)?;
                let msg = format!(
                    "Error while interacting with {name} kernel: {}",
                    io_error_str(e)
                );
                record_in(
                    st,
                    kernel_step(),
                    StepJudgement::Failure,
                    LString::new(&msg),
                );
                Some(msg)
            }
        };
        Ok(match r {
            Some(msg) => LOption::some(LString::new(&msg)),
            None => LOption::none(),
        })
    })
}

/// `Lake.Check.builtinKernelName`: the name Lean's own kernel reports under.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.builtinKernelName",
    module = "Lake.CLI.Check"
)]
pub fn builtin_kernel_name() -> LString {
    LString::new("Lean default")
}

/// `Lake.Check.runBuiltinKernel solutionPath`: `leanchecker` on the export.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.runBuiltinKernel", io, boxed)]
pub fn run_builtin_kernel(
    solution_path: FilePath,
    ctx: &Obj,
    st: &Obj,
) -> Result<LOption<LString>, IoError> {
    let checker = path_str(field(ctx, ctx_field::WHICH_LEAN_CHECKER));
    let cmd = LArray::from_vec(vec![
        LString::new(&checker),
        LString::new("--silent"),
        LString::new("--from-export"),
    ]);
    use lean_types::lake::cli::check::{ExternalKernel, ExternalKernelApi as _};
    run_external_kernel(
        builtin_kernel_name(),
        ExternalKernel::mk(cmd, false).into_obj(),
        solution_path,
        LOption::none(),
        ctx,
        st,
    )
}

/// `Lake.Check.runKernels exportPath`: every checker the context names over the export, Lean's
/// own kernel last; the first rejection thrown.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.runKernels", io, boxed)]
pub fn run_kernels(
    export_path: FilePath,
    challenge_path_q: LOption<FilePath>,
    ctx: &Obj,
    st: &Obj,
) -> Result<(), IoError> {
    use lean_types::containers::ProdApi;
    use slean_rt::containers::TreeMapExt;
    let mut result: Option<LString> = None;
    let external = KernelMap::from_obj(field(ctx, ctx_field::EXTERNAL_KERNELS).clone());
    let entries: Vec<(LString, Obj)> = external.foldl(Vec::new(), |mut v, k, c| {
        v.push((k.clone(), c.clone()));
        v
    });
    for (name, cmd) in entries {
        let r = run_external_kernel(
            name,
            cmd,
            export_path.clone(),
            challenge_path_q.clone(),
            ctx,
            st,
        )?;
        result = result.or(r.get().cloned());
    }
    let bundled =
        LArray::<Prod<LString, Obj>>::cast_ref(field(ctx, ctx_field::BUNDLED_KERNELS)).clone();
    for k in bundled.iter() {
        let r = run_external_kernel(
            k.fst().clone(),
            k.snd().clone(),
            export_path.clone(),
            challenge_path_q.clone(),
            ctx,
            st,
        )?;
        result = result.or(r.get().cloned());
    }
    let r = run_builtin_kernel(export_path, ctx, st)?;
    result = result.or(r.get().cloned());
    match result {
        Some(error) => Err(user_error(error.as_str())),
        None => Ok(()),
    }
}

/// `Lake.Check.primitiveTargets`: the kernel's built-in constants, which the challenge must
/// have (from `git grep new_persistent_expr_const src/kernel/`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.primitiveTargets",
    io,
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn primitive_targets(_ctx: &Obj, _st: &Obj) -> Result<LArray<Name>, IoError> {
    Ok(LArray::from_vec(
        [
            "Nat.add",
            "Nat.sub",
            "Nat.mul",
            "Nat.pow",
            "Nat.gcd",
            "Nat.div",
            "Nat.mod",
            "Nat.beq",
            "Nat.ble",
            "Nat.land",
            "Nat.lor",
            "Nat.xor",
            "Nat.shiftLeft",
            "Nat.shiftRight",
            "String.ofList",
            "Char.ofNat",
            "List",
            "eagerReduce",
            "Nat",
            "String",
            "String.mk",
            "Char",
            "optParam",
            "autoParam",
            "semiOutParam",
            "outParam",
        ]
        .map(name_lit)
        .to_vec(),
    ))
}

/// `Lake.Check.builtinTargets`: the quotient constants when `Quot.sound` is permitted.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.builtinTargets",
    io,
    boxed,
    red_arg(x0 borrowed, void),
    red_arg_boxed
)]
pub fn builtin_targets(ctx: &Obj, _st: &Obj) -> Result<LArray<Name>, IoError> {
    let legal = names(ctx, ctx_field::LEGAL_AXIOMS);
    let sound = name_lit("Quot.sound");
    let mut additional = Vec::new();
    if legal.iter().any(|n| *n == sound) {
        additional.extend(["Quot", "Quot.mk", "Quot.lift", "Quot.ind"].map(name_lit));
    }
    Ok(LArray::from_vec(additional))
}

/// `Lake.Check.verifyMatch.verifyCompare`: the solution's statements against the challenge's (the
/// step `compareStatements`, parsing the exports included), and its axioms (`checkAxioms`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.verifyMatch.verifyCompare",
    io,
    boxed
)]
pub fn verify_compare(
    challenge_path: FilePath,
    solution_path: FilePath,
    ctx: &Obj,
    st: &Obj,
) -> Result<(), IoError> {
    let theorem_names = names(ctx, ctx_field::THEOREM_NAMES);
    let definition_names = names(ctx, ctx_field::DEFINITION_NAMES);
    let solution = run_step(
        Step::compare_statements(LString::new("comparator")),
        st,
        || {
            let challenge = parse_export(&challenge_path)?;
            let solution = parse_export(&solution_path)?;
            let legal = names(ctx, ctx_field::LEGAL_AXIOMS);
            let targets: Vec<Name> = theorem_names.iter().chain(legal.iter()).cloned().collect();
            let targets = LArray::from_vec(targets);
            let prims = primitive_targets(ctx, st)?;
            of_except(compare_at(
                challenge,
                solution.clone(),
                &targets,
                &definition_names,
                prims,
            ))?;
            Ok(solution)
        },
    )?;
    run_step(Step::check_axioms(), st, || {
        let legal = names(ctx, ctx_field::LEGAL_AXIOMS);
        of_except(check_axioms(
            solution,
            &theorem_names,
            &definition_names,
            &legal,
        ))
    })
}

/// `Lake.Check.verifyMatch challengeExportPath solutionExportPath`: the comparison, then the
/// kernels on the solution.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.verifyMatch", io, boxed)]
pub fn verify_match(
    challenge_path: FilePath,
    solution_path: FilePath,
    ctx: &Obj,
    st: &Obj,
) -> Result<(), IoError> {
    verify_compare(challenge_path.clone(), solution_path.clone(), ctx, st)?;
    run_kernels(solution_path, LOption::some(challenge_path), ctx, st)
}

/// `Lake.Check.compareIt`: the challenge and the solution exported, then judged.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.compareIt", io, boxed)]
pub fn compare_it(ctx: &Obj, st: &Obj) -> Result<(), IoError> {
    let mut export_targets: Vec<Name> = Vec::new();
    export_targets.extend(builtin_targets(ctx, st)?.iter().cloned());
    export_targets.extend(names(ctx, ctx_field::THEOREM_NAMES).iter().cloned());
    export_targets.extend(names(ctx, ctx_field::LEGAL_AXIOMS).iter().cloned());
    export_targets.extend(primitive_targets(ctx, st)?.iter().cloned());
    export_targets.extend(names(ctx, ctx_field::DEFINITION_NAMES).iter().cloned());
    let export_targets = LArray::from_vec(export_targets);
    let challenge_module = get_challenge_module(ctx, st)?;
    safe_build_and_export(
        MK_CHALLENGE,
        &challenge_module,
        &export_targets,
        ctx,
        st,
        |cpath| {
            let solution_module = get_solution_module(ctx, st)?;
            safe_build_and_export(
                MK_SOLUTION,
                &solution_module,
                &export_targets,
                ctx,
                st,
                |spath| {
                    verify_match(cpath, spath, ctx, st)?;
                    progress_str("Your solution is okay!", ctx)
                },
            )
        },
    )
}

/// `Lake.Check.State.kernelReports s ctx`: every kernel the run is to check with, including those
/// it skipped (the external ones, the bundled ones, Lean's own), each with its report.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.State.kernelReports", boxed)]
pub fn state_kernel_reports(s: &Obj, ctx: Obj) -> ReportMap {
    use lean_types::containers::ProdApi;
    use slean_rt::containers::TreeMapExt;
    let external = KernelMap::from_obj(field(&ctx, ctx_field::EXTERNAL_KERNELS).clone());
    // `ctx.externalKernels.keys.toArray ++ ctx.bundledKernels.map (·.1) |>.push builtinKernelName`
    let mut kernels: Vec<LString> = external.foldl(Vec::new(), |mut v, k, _| {
        v.push(k.clone());
        v
    });
    let bundled =
        LArray::<Prod<LString, LArray<LString>>>::cast_ref(field(&ctx, ctx_field::BUNDLED_KERNELS));
    kernels.extend(bundled.iter().map(|k| k.fst().clone()));
    kernels.push(builtin_kernel_name());
    kernels
        .into_iter()
        .fold(ReportMap::empty(), |reports, name| {
            let report = state_get(s, &Step::kernel(name.clone()));
            reports.insert(str_cmp, name, report)
        })
}

/// `Lake.Check.State.toCompareReport s ctx config`.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.State.toCompareReport", boxed)]
pub fn state_to_compare_report(s: &Obj, ctx: Obj, config: Config) -> CompareReport {
    use slean_rt::containers::TreeMapExt as _;
    let get = |step: Step| state_get(s, &step);
    let cmp_name = LString::new("comparator");
    let compare_statements = lean_types::lean_std::data::tree_map::basic::TreeMap::empty().insert(
        |a: &LString, b: &LString| a.as_str().cmp(b.as_str()),
        cmp_name.clone(),
        get(Step::compare_statements(cmp_name)),
    );
    CompareReport::mk(
        get(Step::resolve_dependencies()),
        get(Step::build_module(ModuleKind::Challenge)),
        get(Step::export_module(ModuleKind::Challenge)),
        get(Step::build_module(ModuleKind::Solution)),
        get(Step::export_module(ModuleKind::Solution)),
        compare_statements,
        get(Step::check_axioms()),
        state_kernel_reports(s, ctx),
        config,
    )
}

/// `Lake.Check.State.toCheckReport s ctx`.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.State.toCheckReport", boxed)]
pub fn state_to_check_report(s: &Obj, ctx: Obj) -> CheckReport {
    let get = |step: Step| state_get(s, &step);
    CheckReport::mk(
        get(Step::resolve_dependencies()),
        get(Step::build_module(ModuleKind::Check)),
        get(Step::check_axioms()),
        state_kernel_reports(s, ctx),
    )
}

/// `Lake.Check.Report.currentVersion`: the version of the layout of `Report`, `0.1.0`.
#[lean_obj::lean_export("Lake.Check.Report.currentVersion", module = "Lake.CLI.Check")]
pub fn report_current_version() -> lean_types::lake::util::version::StdVer {
    use lean_types::lake::util::version::{SemVerCore, SemVerCoreApi, StdVer, StdVerApi};
    let n = lean_obj::Nat::from_u64;
    StdVer::mk(SemVerCore::mk(n(0), n(1), n(0)), LString::new(""))
}

/// `runReporting ctx mkReport x`, `report` the command's report's JSON (`toJson (mkReport s)`)
/// from the final state: `x` run as the whole run on a new state, its error printed unless the
/// run prints a JSON report; in JSON mode the `Report` printed (`Json.pretty`, width 80). 0 if
/// accepted, else 1.
fn run_reporting(
    ctx: &Obj,
    report: impl FnOnce(&Obj) -> lean_types::lean::data::json::basic::Json,
    x: impl FnOnce(&Obj, &Obj) -> Result<(), IoError>,
) -> Result<u32, IoError> {
    let json = json(ctx);
    // `run.run ctx |>.run {}`
    let cell = lean_obj::monad::LeanRef::<Obj>::alloc(mk_state(
        slean_rt::containers::hash_map::raw::empty(8),
        None,
    ));
    let accepted = match x(ctx, cell.as_obj()) {
        Ok(()) => true,
        Err(e) => {
            if !json {
                eprintln(&format!("error: {}", io_error_str(e)))?;
            }
            false
        }
    };
    let state = cell.get();
    if json {
        let judgement = if accepted {
            Judgement::Accepted
        } else {
            Judgement::Failure
        };
        // `sandboxed := ctx.whichSandbox matches .path _`
        let sandboxed = field(ctx, 9).ctor().is_some();
        // `toJson report`, `report` the command's report as JSON already: `Report α`'s derived
        // instance gives `report`'s field `toJson`, which is the identity on `Json`.
        let r = Report::<lean_types::lean::data::json::basic::Json>::mk(
            report_current_version(),
            judgement,
            report(&state),
            sandboxed,
        );
        let j = lean_types::derive::ToJson::to_json::<slean_lean::data::derive_rt::Rt>(&r);
        let text = slean_lean::data::data::json::pretty(j, &lean_obj::Nat::from_u64(80));
        println(text.as_str())?;
    }
    Ok(if accepted { 0 } else { 1 })
}

/// `Lake.Check.runReporting ctx mkReport x` (`[ToJson α]`, its instance `toJson` itself): `x` run
/// as the whole run, reported.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.runReporting",
    erased = [0],
    io,
    boxed,
    red_arg(x1, x2, x3, x4, void),
    red_arg_boxed
)]
pub fn run_reporting_port(inst: Obj, ctx: Obj, mk_report: Obj, x: Obj) -> Result<u32, IoError> {
    use lean_obj::closure::Closure;
    run_reporting(
        &ctx,
        |s| {
            let report = Closure::cast_ref(&mk_report).apply1(s.clone());
            lean_types::lean::data::json::basic::Json::from_obj(
                Closure::cast_ref(&inst).apply1(report),
            )
        },
        |ctx, st| run_m(&x, ctx, st).map(drop),
    )
}

/// `Lake.Check.cannotRun msg`: a failure to even start (distinct from a judgment), exit code 2.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.cannotRun", io, boxed)]
pub fn cannot_run(msg: &LString) -> Result<u32, IoError> {
    eprintln(&format!("error: {}", msg.as_str()))?;
    Ok(2)
}

fn cannot_run_str(msg: &str) -> Result<u32, IoError> {
    cannot_run(&LString::new(msg))
}

/// `Lake.Check.checkManifest cmd projectDir`: why sandboxed resolution cannot run without the
/// project's `lake-manifest.json` (the sandbox cannot write it).
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.checkManifest", io, boxed)]
pub fn check_manifest(cmd: &LString, project_dir: FilePath) -> Result<LOption<Obj>, IoError> {
    if slean_init::system::init::system::io::path_exists(&join(&project_dir, "lake-manifest.json"))
    {
        return Ok(LOption::none());
    }
    let rc = cannot_run_str(&format!(
        "'{}' has no `lake-manifest.json`, and `lake {}` resolves dependencies inside a sandbox that cannot write to the project directory. Run `lake build` there first.",
        project_dir.to_string().as_str(),
        cmd.as_str()
    ))?;
    Ok(LOption::some(boxed_rc(rc)))
}

/// `Lake.Check.bundledKernels lean compare`: the checkers release toolchains bundle besides
/// `leanchecker` (`System.FilePath.exeExtension` is empty here).
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.bundledKernels", boxed)]
pub fn bundled_kernels(
    lean: Obj,
    _compare: bool,
) -> LArray<Prod<LString, lean_types::lake::cli::check::ExternalKernel>> {
    use lean_types::lake::cli::check::{ExternalKernel, ExternalKernelApi as _};
    let bin_dir = FilePath::cast_ref(field(&lean, 6)).clone();
    let exe = |name: &str| LString::new(join(&bin_dir, name).to_string().as_str());
    let kernel = |name: &str, cmd: Vec<LString>| {
        Prod::new(
            LString::new(name),
            ExternalKernel::mk(LArray::from_vec(cmd), false),
        )
    };
    LArray::from_vec(vec![
        kernel(
            "Lean paranoid",
            vec![
                exe("leanchecker-paranoid"),
                LString::new("--silent"),
                LString::new("--from-export"),
            ],
        ),
        kernel(
            "lean4lean",
            vec![exe("lean4lean"), LString::new("--import")],
        ),
        kernel("nanoda", vec![exe("nanoda_bin")]),
        kernel("con-leche", vec![exe("con-leche")]),
        kernel("con-ron", vec![exe("con-ron")]),
    ])
}

/// `resolveModuleStore cmd entries` on Rust entries: the store, or the exit code of the error.
fn module_store(
    cmd: &str,
    entries: &[(&str, u8, Option<&Obj>)],
) -> Result<Result<Obj, u32>, IoError> {
    let mut store = slean_rt::containers::hash_map::raw::empty(8);
    for (flag, kind, path) in entries {
        let Some(path) = path else {
            continue;
        };
        let path = FilePath::cast_ref(path).clone();
        let shown = path.to_string().as_str().to_string();
        if !slean_init::system::init::system::io::path_exists(&path) {
            let rc = cannot_run_str(&format!("`lake {cmd} {flag}`: '{shown}' does not exist"))?;
            return Ok(Err(rc));
        }
        if slean_init::system::init::system::io::is_dir(&path) {
            let rc = cannot_run_str(&format!("`lake {cmd} {flag}`: '{shown}' is a directory"))?;
            return Ok(Err(rc));
        }
        let real = lean_types::externs::init::system::io::real_path(path)?;
        store = slean_rt::containers::hash_map::raw::insert(
            &ModuleKindOps,
            store,
            Obj::boxed(usize::from(*kind)),
            real.into_obj(),
            true,
        );
    }
    Ok(Ok(store))
}

/// `Lake.Check.resolveModuleStore cmd entries`: the exports given on the command line, each
/// checked to be a file, by kind (their real paths).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.resolveModuleStore",
    io,
    boxed,
    types(
        x1 = "&lean_obj::LArray<lean_types::Prod<lean_obj::LString, lean_types::Prod<lean_obj::Obj, lean_types::Option<lean_types::init::system::file_path::FilePath>>>>"
    )
)]
pub fn resolve_module_store<T: Value>(cmd: &LString, entries: &LArray<T>) -> Result<Obj, IoError> {
    let es: Vec<(String, u8, Option<Obj>)> = entries
        .iter()
        .map(|e| {
            let e = e.as_obj();
            let rest = field(e, 1);
            (
                str_of(field(e, 0)).to_string(),
                field(rest, 0).unbox().expect("a ModuleKind") as u8,
                opt_obj(field(rest, 1)),
            )
        })
        .collect();
    let refs: Vec<(&str, u8, Option<&Obj>)> = es
        .iter()
        .map(|(f, k, p)| (f.as_str(), *k, p.as_ref()))
        .collect();
    let r = module_store(cmd.as_str(), &refs)?;
    Ok(except(r.map_err(boxed_rc)))
}

fn opt_obj(o: &Obj) -> Option<Obj> {
    LOption::<Obj>::cast_ref(o).get().cloned()
}

/// `mkContext cmd paranoid inadvisablyNoSandbox json lean lake projectDir moduleStore` in Rust:
/// the context, or the exit code of the error.
#[allow(clippy::too_many_arguments)]
fn context(
    cmd: &str,
    paranoid: bool,
    no_sandbox: bool,
    json: bool,
    lean: Obj,
    lake: &Obj,
    project_dir: FilePath,
    module_store: Obj,
) -> Result<Result<Obj, u32>, IoError> {
    let which_sandbox = if no_sandbox {
        // The JSON report says so instead.
        if !json {
            eprintln("WARNING: Sandbox disabled, this run is not trustworthy.")?;
        }
        Obj::boxed(0)
    } else {
        if !cfg!(target_os = "linux") {
            let rc = cannot_run_str(&format!(
                "`lake {cmd}` sandboxes the code it checks with `bwrap`, which needs Linux namespaces."
            ))?;
            return Ok(Err(rc));
        }
        let which =
            lean_types::externs::init::system::io::get_env(&LString::new("COMPARATOR_BWRAP"));
        let which = which
            .get()
            .cloned()
            .unwrap_or_else(|| LString::new("bwrap"));
        let Some(sandbox_path) = which_exe(which.clone())?.get().cloned() else {
            let msg = missing_sandbox_error(&LString::new(cmd), &which);
            return Ok(Err(cannot_run(&msg)?));
        };
        // `SandboxLocation.path p` (constructor 1).
        Obj::new_ctor(1, [sandbox_path.to_string().clone().into_obj()], 0).finish()
    };
    let bin_dir = FilePath::cast_ref(field(&lean, 6)).clone();
    let which_lean4_export = join(&bin_dir, "leanexport");
    let which_lean_checker = join(&bin_dir, "leanchecker");
    if which_exe(LString::new("git"))?.get().is_none() {
        let rc = cannot_run_str(&format!(
            "`lake {cmd}` needs `git` on PATH to build inside the sandbox"
        ))?;
        return Ok(Err(rc));
    }
    let Some(env_bin_path) = which_exe(LString::new("env"))?.get().cloned() else {
        let rc = cannot_run_str(&format!(
            "`lake {cmd}` needs `env` on PATH to build inside the sandbox"
        ))?;
        return Ok(Err(rc));
    };
    let bundled = if paranoid {
        bundled_kernels(lean.clone(), false)
    } else {
        LArray::new()
    };
    let project_dir = lean_types::externs::init::system::io::real_path(project_dir)?;
    let empty_names = || LArray::<Name>::new().into_obj();
    let kernels = {
        use slean_rt::containers::TreeMapExt;
        KernelMap::empty().into_obj()
    };
    use lean_types::init::prelude::NameApi;
    let fields = [
        project_dir.into_obj(),
        Name::anonymous().into_obj(),
        Name::anonymous().into_obj(),
        empty_names(),
        empty_names(),
        empty_names(),
        field(&lean, 0).clone(),
        LString::new("").into_obj(),
        LString::new("").into_obj(),
        which_sandbox,
        field(lake, 5).clone(),
        field(lake, 0).clone(),
        which_lean4_export.into_obj(),
        which_lean_checker.into_obj(),
        env_bin_path.into_obj(),
        kernels,
        bundled.into_obj(),
        module_store,
    ];
    // 18 objects, then the `json` byte.
    Ok(Ok(Obj::new_ctor(0, fields, 1)
        .u8(0, u8::from(json))
        .finish()))
}

/// `Lake.Check.mkContext cmd paranoid inadvisablyNoSandbox json lean lake projectDir
/// moduleStore`: the external tools resolved and the shared context, or why that is not possible.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.mkContext",
    io,
    boxed,
    types(
        x7 = "lean_types::lean_std::data::hash_map::basic::HashMap<lean_obj::Obj, lean_types::init::system::file_path::FilePath>"
    )
)]
pub fn mk_context<M: Value>(
    cmd: &LString,
    paranoid: bool,
    no_sandbox: bool,
    json: bool,
    lean: Obj,
    lake: &Obj,
    project_dir: FilePath,
    module_store: M,
) -> Result<Obj, IoError> {
    let module_store = module_store.into_obj();
    let r = context(
        cmd.as_str(),
        paranoid,
        no_sandbox,
        json,
        lean,
        lake,
        project_dir,
        module_store,
    )?;
    Ok(except(r.map_err(boxed_rc)))
}

/// `resolveExternalKernels cfg` in Rust: the kernels, or the exit code of the error.
fn external_kernels(cfg: &Obj) -> Result<Result<Obj, u32>, IoError> {
    use slean_rt::containers::TreeMapExt;
    let mut kernels = match opt_obj(field(cfg, 6)) {
        Some(m) => KernelMap::from_obj(m),
        None => KernelMap::empty(),
    };
    let nanoda = opt_obj(field(cfg, 5)).is_some_and(|b| b.unbox() == Some(1));
    let entries = |m: &KernelMap| -> Vec<(LString, LArray<LString>)> {
        m.foldl(Vec::new(), |mut v, k, c| {
            v.push((k.clone(), LArray::<LString>::cast_ref(c).clone()));
            v
        })
    };
    if nanoda && !kernels.is_empty() {
        let rc = cannot_run_str(
            "cannot use `enable_nanoda` and `external_kernels` at the same time; register nanoda in the list instead",
        )?;
        return Ok(Err(rc));
    }
    for (name, cmd) in entries(&kernels) {
        if cmd.is_empty() {
            let rc = cannot_run_str(&format!("`{}` has an empty command", name.as_str()))?;
            return Ok(Err(rc));
        }
    }
    if nanoda {
        let cmd = LArray::from_vec(vec![LString::new("nanoda_bin")]).into_obj();
        kernels = kernels.insert(str_cmp, LString::new("nanoda"), cmd);
    }
    for (name, cmd) in entries(&kernels) {
        // `kernelCommand[0]!`
        let exe = cmd.iter().next().expect("a kernel command").clone();
        if which_exe(exe.clone())?.get().is_none() {
            let rc = cannot_run_str(&format!(
                "`{}` kernel `{}` was not found",
                name.as_str(),
                exe.as_str()
            ))?;
            return Ok(Err(rc));
        }
    }
    Ok(Ok(kernels.into_obj()))
}

/// `Lake.Check.resolveExternalKernels cfg`: the external kernels the configuration asks for,
/// each found on `PATH`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.resolveExternalKernels",
    io,
    boxed
)]
pub fn resolve_external_kernels(cfg: Obj) -> Result<Obj, IoError> {
    let r = external_kernels(&cfg)?;
    Ok(except(r.map_err(boxed_rc)))
}

/// `Lake.Check.standardAxioms`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Check.0.Lake.Check.standardAxioms",
    module = "Lake.CLI.Check"
)]
pub fn standard_axioms() -> LArray<Name> {
    LArray::from_vec(
        ["propext", "Classical.choice", "Quot.sound"]
            .map(name_lit)
            .to_vec(),
    )
}

/// `Lake.Check.checkUsedAxioms exported`: the axioms the checked modules rest on reported, any
/// beyond `standardAxioms` rejected, as the step `checkAxioms` (whose output is the report).
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.checkUsedAxioms", io, boxed)]
pub fn check_used_axioms(
    exported: lean_types::lean_export::parse::ExportedEnv,
    ctx: &Obj,
    st: &Obj,
) -> Result<(), IoError> {
    let exported = lean_obj::Value::into_obj(exported);
    run_step(Step::check_axioms(), st, || {
        let used = used_axioms(exported);
        // `(axiom, user)` pairs.
        let pairs: Vec<(Name, Name)> = used
            .iter()
            .map(|p| {
                (
                    Name::cast_ref(field(p, 0)).clone(),
                    Name::cast_ref(field(p, 1)).clone(),
                )
            })
            .collect();
        let msg = if pairs.is_empty() {
            "Uses no axioms".to_string()
        } else {
            let v: Vec<String> = pairs.iter().map(|(a, _)| name_str(a)).collect();
            format!("Uses axioms: {}", v.join(", "))
        };
        progress_str(&msg, ctx)?;
        let standard = standard_axioms();
        let illegal: Vec<String> = pairs
            .iter()
            .filter(|(ax, _)| !standard.iter().any(|s| s == ax))
            .map(|(ax, r)| {
                format!(
                    "Axiom '{}' is not permitted; it is used by '{}'",
                    name_str(ax),
                    name_str(r)
                )
            })
            .collect();
        if !illegal.is_empty() {
            return Err(user_error(&illegal.join("\n")));
        }
        append_output(StepOutput::str(LString::new(&msg)), ctx, st)
    })
}

/// `Lake.Check.checkProject`: the module roots checked against the kernels with no challenge,
/// their axioms first.
#[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.checkProject", io, boxed)]
pub fn check_project(ctx: &Obj, st: &Obj) -> Result<(), IoError> {
    if module_store_get(ctx, MK_CHECK).is_none() {
        safe_resolve_deps(ctx, st)?;
    }
    safe_check_export(ctx, st, |export_path| {
        let exported = parse_export(&export_path)?;
        check_used_axioms(lean_obj::Value::from_obj(exported), ctx, st)?;
        run_kernels(export_path, LOption::none(), ctx, st)
    })
}

/// `Lake.Check.runComparator configFile? challengeFromExport? solutionFromExport? paranoid
/// inadvisablyNoSandbox json lean lake projectDir`: `lake comparator`, reported by
/// `runReporting`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Check.runComparator", io, boxed)]
pub fn run_comparator(
    config_file: &LOption<FilePath>,
    challenge_from_export: LOption<FilePath>,
    solution_from_export: LOption<FilePath>,
    paranoid: bool,
    no_sandbox: bool,
    json: bool,
    lean: Obj,
    lake: &Obj,
    project_dir: FilePath,
) -> Result<u32, IoError> {
    use slean_rt::containers::TreeMapExt;
    let challenge = challenge_from_export.into_obj();
    let solution = solution_from_export.into_obj();
    let store = match module_store(
        "comparator",
        &[
            (
                "--challenge-from-export",
                MK_CHALLENGE,
                opt_obj(&challenge).as_ref(),
            ),
            (
                "--solution-from-export",
                MK_SOLUTION,
                opt_obj(&solution).as_ref(),
            ),
        ],
    )? {
        Err(rc) => return Ok(rc),
        Ok(store) => store,
    };
    let base = match context(
        "comparator",
        paranoid,
        no_sandbox,
        json,
        lean,
        lake,
        project_dir,
        store.clone(),
    )? {
        Err(rc) => return Ok(rc),
        Ok(ctx) => ctx,
    };
    let config_file = match config_file.get() {
        Some(f) => f.clone(),
        None => FilePath::mk(LString::new("comparator.json")),
    };
    let contents = match slean_init::system::init::system::io::read_file(&config_file) {
        Ok(c) => c,
        Err(e) => {
            return cannot_run_str(&format!(
                "could not read the configuration: {}",
                io_error_str(e)
            ));
        }
    };
    let cfg = crate::config::cache::json_parse(contents.as_str()).and_then(|j| {
        let r = config_from_json(j);
        let c = r.ctor().expect("an Except");
        if c.tag() == 0 {
            Err(str_of(c.field(0)).to_string())
        } else {
            Ok(c.field(0).clone())
        }
    });
    let cfg = match cfg {
        Err(e) => {
            return cannot_run_str(&format!(
                "malformed configuration in '{}': {e}",
                config_file.to_string().as_str()
            ));
        }
        Ok(cfg) => cfg,
    };
    let to_names = |a: &Obj| -> LArray<Name> {
        LArray::from_vec(
            LArray::<LString>::cast_ref(a)
                .iter()
                .map(string_to_name)
                .collect(),
        )
    };
    let theorem_names = to_names(field(&cfg, 2));
    let definition_names = match opt_obj(field(&cfg, 3)) {
        Some(a) => to_names(&a),
        None => LArray::new(),
    };
    if theorem_names.is_empty() && definition_names.is_empty() {
        return cannot_run_str(
            "nothing to check: the configuration names no theorems or definitions",
        );
    }
    let kernels = match external_kernels(&cfg)? {
        Err(rc) => return Ok(rc),
        Ok(ks) => ks,
    };
    // `ownKernels := base.bundledKernels.map (·.1) |>.push builtinKernelName`, the first an
    // external kernel is named as.
    {
        use lean_types::containers::ProdApi;
        let external = KernelMap::from_obj(kernels.clone());
        let bundled = LArray::<Prod<LString, LArray<LString>>>::cast_ref(field(
            &base,
            ctx_field::BUNDLED_KERNELS,
        ));
        let mut own: Vec<LString> = bundled.iter().map(|k| k.fst().clone()).collect();
        own.push(builtin_kernel_name());
        if let Some(name) = own.iter().find(|n| external.contains(str_cmp, n)) {
            return cannot_run_str(&format!(
                "the external kernel `{}` has the name of a kernel Lake runs itself",
                name.as_str()
            ));
        }
    }
    let needs_project =
        !(store_get(&store, MK_CHALLENGE).is_some() && store_get(&store, MK_SOLUTION).is_some());
    if needs_project {
        let rc = check_manifest(&LString::new("comparator"), project_dir_of(&base))?;
        if let Some(rc) = rc.get() {
            return Ok(rc.unbox().expect("an exit code") as u32);
        }
    }
    let ctx = ctx_with(
        base,
        ctx_field::CHALLENGE_MODULE,
        string_to_name(LString::cast_ref(field(&cfg, 0))).into_obj(),
    );
    let ctx = ctx_with(
        ctx,
        ctx_field::SOLUTION_MODULE,
        string_to_name(LString::cast_ref(field(&cfg, 1))).into_obj(),
    );
    let ctx = ctx_with(ctx, ctx_field::THEOREM_NAMES, theorem_names.into_obj());
    let ctx = ctx_with(
        ctx,
        ctx_field::DEFINITION_NAMES,
        definition_names.into_obj(),
    );
    let ctx = ctx_with(
        ctx,
        ctx_field::LEGAL_AXIOMS,
        to_names(field(&cfg, 4)).into_obj(),
    );
    let ctx = ctx_with(ctx, ctx_field::EXTERNAL_KERNELS, kernels);
    let config = Config::from_obj(cfg.clone());
    run_reporting(
        &ctx,
        |s| {
            let r = state_to_compare_report(s, ctx.clone(), config);
            lean_types::derive::ToJson::to_json::<slean_lean::data::derive_rt::Rt>(&r)
        },
        |ctx, st| {
            if needs_project {
                use lean_types::containers::ProdApi;
                let paths = safe_resolve_workspace(ctx, st)?;
                // `withReader (fun ctx => { ctx with leanPath, binPath }) compareIt`
                let ctx = ctx_with(
                    ctx.clone(),
                    ctx_field::LEAN_PATH,
                    paths.fst().clone().into_obj(),
                );
                let ctx = ctx_with(ctx, ctx_field::BIN_PATH, paths.snd().clone().into_obj());
                compare_it(&ctx, st)
            } else {
                compare_it(ctx, st)
            }
        },
    )
}

fn project_dir_of(ctx: &Obj) -> FilePath {
    project_dir(ctx)
}

/// `Lake.Check.runCheck fromExport? paranoid inadvisablyNoSandbox json lean lake projectDir`:
/// `lake check`, the default targets judged by the kernels, with the axioms `standardAxioms`
/// permits, reported by `runReporting`.
#[lean_obj::lean_export("Lake.Check.runCheck", io, boxed)]
pub fn run_check(
    from_export: LOption<FilePath>,
    paranoid: bool,
    no_sandbox: bool,
    json: bool,
    lean: Obj,
    lake: &Obj,
    project_dir: FilePath,
) -> Result<u32, IoError> {
    let from_export = from_export.into_obj();
    let store = match module_store(
        "check",
        &[("--from-export", MK_CHECK, opt_obj(&from_export).as_ref())],
    )? {
        Err(rc) => return Ok(rc),
        Ok(store) => store,
    };
    let base = match context(
        "check",
        paranoid,
        no_sandbox,
        json,
        lean,
        lake,
        project_dir,
        store.clone(),
    )? {
        Err(rc) => return Ok(rc),
        Ok(ctx) => ctx,
    };
    if store_get(&store, MK_CHECK).is_none() {
        let rc = check_manifest(&LString::new("check"), project_dir_of(&base))?;
        if let Some(rc) = rc.get() {
            return Ok(rc.unbox().expect("an exit code") as u32);
        }
    }
    // Checkers that police axioms themselves are held to the axioms `checkUsedAxioms` permits.
    let ctx = ctx_with(base, ctx_field::LEGAL_AXIOMS, standard_axioms().into_obj());
    run_reporting(
        &ctx,
        |s| {
            let r = state_to_check_report(s, ctx.clone());
            lean_types::derive::ToJson::to_json::<slean_lean::data::derive_rt::Rt>(&r)
        },
        check_project,
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.runReporting._redArg._boxed_const_1", module = "Lake.CLI.Check")] pub c_l_private_lake_cli_check_0_lake_check_runreporting_redarg_boxed_const_1 "_private.Lake.CLI.Check.0.Lake.Check.runReporting._redArg._boxed_const_1" = { let x_1 = 1u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.runReporting._redArg._boxed_const_2", module = "Lake.CLI.Check")] pub c_l_private_lake_cli_check_0_lake_check_runreporting_redarg_boxed_const_2 "_private.Lake.CLI.Check.0.Lake.Check.runReporting._redArg._boxed_const_2" = { let x_1 = 0u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lake.CLI.Check.0.Lake.Check.cannotRun._boxed_const_1", module = "Lake.CLI.Check")] pub c_l_private_lake_cli_check_0_lake_check_cannotrun_boxed_const_1 "_private.Lake.CLI.Check.0.Lake.Check.cannotRun._boxed_const_1" = { let x_1 = 2u32; boxed(x_1 as usize) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "check/derived.rs"]
pub mod derived;
