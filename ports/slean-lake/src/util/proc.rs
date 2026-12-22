//! Port of Lake's `Lake.Util.Proc` (`src/lake/Lake/Util/Proc.lean`): running external commands
//! from `LogIO` (`rawProc`, `proc`, `captureProc'`) and `BaseIO` (`captureProc?`, `testProc`),
//! and the command log line. The `@[inline]` wrappers specialized at their uses
//! (`logOutput`, `captureProc`) are the original's. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use crate::util::elog::{self, Failed, INFO, Log, TRACE, trim_ascii};
use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::Prod;
use lean_types::containers::{OptionApi, ProdApi};
use lean_types::init::system::file_path::FilePathApi;
use lean_types::init::system::io::{
    Output, OutputApi, SpawnArgs, SpawnArgsApi, Stdio, StdioConfig, StdioConfigApi,
};

pub(crate) fn cmd_log(args: &SpawnArgs) -> String {
    let mut env = String::new();
    for kv in args.env().iter() {
        let k = kv.fst().as_str();
        // spec 031 FR46: what slean tells its own `lean` runs is no part of Lake's log.
        if slean_base::env::INTERNAL_VARS.iter().any(|v| v.name == k) {
            continue;
        }
        if k == "PATH" {
            env.push_str("PATH ");
        } else {
            let v = kv.snd().get().map_or("", |v| v.as_str());
            env.push_str(&format!("{k}={v} "));
        }
    }
    let mut cmd = args.cmd().as_str().to_string();
    for a in args.args().iter() {
        cmd.push(' ');
        cmd.push_str(a.as_str());
    }
    let cwd = args
        .cwd()
        .get()
        .map_or(".".to_string(), |p| p.to_string().as_str().to_string());
    format!("{cwd}> {env}{cmd}")
}

/// `Lake.mkCmdLog args`: `{cwd}> {env}{cmd args}`, each variable as `K=V ` (`PATH ` alone, as it
/// is too big), the working directory `.` when unset.
#[lean_obj::lean_export("Lake.mkCmdLog")]
pub fn mk_cmd_log(args: SpawnArgs) -> LString {
    LString::new(&cmd_log(&args))
}

/// `logOutput out log`: the non-empty `stdout:` and `stderr:` blocks, trimmed, at `level`.
pub(crate) fn log_output(log: &mut Log, out: &Output, level: u8) {
    let (stdout, stderr) = (out.stdout().as_str(), out.stderr().as_str());
    if !stdout.is_empty() {
        log.push(level, &format!("stdout:\n{}", trim_ascii(stdout)));
    }
    if !stderr.is_empty() {
        log.push(level, &format!("stderr:\n{}", trim_ascii(stderr)));
    }
}

fn exited(args: &SpawnArgs, out: &Output) -> String {
    format!(
        "external command '{}' exited with code {}",
        args.cmd().as_str(),
        out.exit_code()
    )
}

/// `args`, a module's `lean`, told where to note the run's effects (spec 044 FR41): slean's own.
/// Another program's can't be known.
fn note_effects(args: &SpawnArgs) -> Option<(SpawnArgs, slean_rt::runs::Run)> {
    use crate::build::lake_workers::{is_own_binary, module_file};
    let argv = args.args().iter().map(|a| a.as_str().to_string());
    let run = slean_rt::runs::run(module_file(&argv.collect::<Vec<_>>()))?;
    if !is_own_binary(args.cmd().as_str()) {
        run.is_unknown();
        return Some((args.clone(), run));
    }
    let (name, value) = run.variable();
    let value = LOption::some(LString::new(&value));
    let env = args
        .env()
        .clone()
        .push(Prod::new(LString::new(name), value));
    let args = SpawnArgs::mk(
        args.to_stdio_config().clone(),
        args.cmd().clone(),
        args.args().clone(),
        args.cwd().clone(),
        env,
        args.inherit_env(),
        args.setsid(),
    );
    Some((args, run))
}

/// An `IO.Process.Child`'s process id: its scalar, after its three handles.
fn child_pid(child: &Obj) -> u32 {
    child.ctor().expect("a Child").u32(0)
}

/// `IO.Process.output args input`, in one of the build's process slots of its kind (spec 031
/// FR66).
fn io_output(
    args: SpawnArgs,
    input: &LOption<LString>,
) -> Result<Output, lean_types::init::system::io_error::Error> {
    use crate::build::lake_workers::{Kind, with_slot};
    use slean_init::system::init::system::io::{output_of, spawn_for_output};
    let kind = Kind::of(args.cmd().as_str());
    with_slot(kind, || match kind {
        Kind::Lean => output_of_module(&args, input),
        _ => output_of(spawn_for_output(args, input)?),
    })
}

/// [`io_output`] of a module's `lean`, in a slot. spec 044 FR52: it begins once there is memory for it, and starts
/// over when it was ended because there wasn't.
fn output_of_module(
    args: &SpawnArgs,
    input: &LOption<LString>,
) -> Result<Output, lean_types::init::system::io_error::Error> {
    use crate::build::lake_workers::{ModuleProcess, memory, module_file, wait_if_ending};
    use slean_init::system::init::system::io::{output_of, spawn_for_output};
    let argv: Vec<String> = args.args().iter().map(|a| a.as_str().to_string()).collect();
    // (where its package is built, which `-o`'s file or another it writes tells)
    let package = argv
        .iter()
        .find_map(|a| Some(a.rsplit_once("/.lake/build/")?.0));
    let mut times = 0;
    loop {
        times += 1;
        let place = memory::apart(module_file(&argv), package.unwrap_or_default());
        // spec 044 FR41: what a module's own process changes outside is noted too
        let (args, run) = note_effects(args).map_or((args.clone(), None), |(a, r)| (a, Some(r)));
        let child = spawn_for_output(args, input)?;
        let pid = child_pid(child.as_obj());
        // spec 031 FR125: a module's `lean` ends with the build a signal ends.
        let running = ModuleProcess::new(pid);
        place.is(pid, run);
        let out = output_of(child);
        drop(running);
        if !place.starts_over(times) {
            return out;
        }
        wait_if_ending();
    }
}

pub(crate) fn raw_proc_in(
    log: &mut Log,
    args: &SpawnArgs,
    quiet: bool,
    input: &LOption<LString>,
) -> Result<Output, Failed> {
    elog::with_log_error_pos(log, |log| {
        if !quiet {
            log.push(TRACE, &cmd_log(args));
        }
        match io_output(args.clone(), input) {
            Ok(out) => Ok(out),
            Err(e) => {
                let e = slean_init::system::init::system::io_error::to_string(e);
                let msg = format!(
                    "failed to execute '{}': {}",
                    args.cmd().as_str(),
                    e.as_str()
                );
                Err(log.error(&msg))
            }
        }
    })
}

/// `Lake.rawProc args quiet input?`: run the command (logging it unless `quiet`), its spawn
/// failure an error.
#[lean_obj::lean_export("Lake.rawProc", world, boxed)]
pub fn raw_proc(args: SpawnArgs, quiet: bool, input: &LOption<LString>, log: Obj) -> Obj {
    let mut log = Log::of(log);
    let r = raw_proc_in(&mut log, &args, quiet, input).map(Output::into_obj);
    log.finish(r)
}

/// `Lake.proc args quiet input?`: run the command; its output logged (verbosely when `quiet`
/// and it succeeds), a non-zero exit code an error.
#[lean_obj::lean_export("Lake.proc", world, boxed)]
pub fn proc(args: SpawnArgs, quiet: bool, input: &LOption<LString>, log: Obj) -> Obj {
    let mut log = Log::of(log);
    let r = proc_in(&mut log, &args, quiet, input).map(|()| Obj::boxed(0));
    log.finish(r)
}

/// `proc` within a running `LogIO` port.
pub(crate) fn proc_in(
    log: &mut Log,
    args: &SpawnArgs,
    quiet: bool,
    input: &LOption<LString>,
) -> Result<(), Failed> {
    elog::with_log_error_pos(log, |log| {
        let out = raw_proc_in(log, args, false, input)?;
        if out.exit_code() == 0 {
            log_output(log, &out, if quiet { TRACE } else { INFO });
            Ok(())
        } else {
            log_output(log, &out, INFO);
            Err(log.error(&exited(args, &out)))
        }
    })
}

/// `Lake.captureProc' args`: the command's output; on a non-zero exit code, its command line,
/// output and exit code are logged as an error.
#[lean_obj::lean_export("Lake.captureProc'", world, boxed)]
pub fn capture_proc_prime(args: SpawnArgs, log: Obj) -> Obj {
    let mut log = Log::of(log);
    let r = capture_proc_prime_in(&mut log, &args).map(Output::into_obj);
    log.finish(r)
}

/// `captureProc'` within a running `LogIO` port.
pub(crate) fn capture_proc_prime_in(log: &mut Log, args: &SpawnArgs) -> Result<Output, Failed> {
    let out = raw_proc_in(log, args, true, &LOption::none())?;
    if out.exit_code() == 0 {
        Ok(out)
    } else {
        elog::error_with_log(log, |log| {
            log.push(TRACE, &cmd_log(args));
            log_output(log, &out, INFO);
            log.push(elog::ERROR, &exited(args, &out));
        })
    }
}

/// `Lake.captureProc? args`: the trimmed standard output of a successful run, else nothing.
#[lean_obj::lean_export("Lake.captureProc?", world, boxed)]
pub fn capture_proc_q(args: SpawnArgs) -> LOption<LString> {
    match io_output(args, &LOption::none()) {
        Ok(out) if out.exit_code() == 0 => {
            LOption::some(LString::new(trim_ascii(out.stdout().as_str())))
        }
        _ => LOption::none(),
    }
}

/// `Lake.testProc args`: whether the command, run with null standard streams, exits with 0.
#[lean_obj::lean_export("Lake.testProc", world, boxed)]
pub fn test_proc(args: SpawnArgs) -> bool {
    let cfg = StdioConfig::mk(Stdio::Null, Stdio::Null, Stdio::Null);
    let kind = crate::build::lake_workers::Kind::of(args.cmd().as_str());
    let args = args.with_to_stdio_config(cfg.clone());
    crate::build::lake_workers::with_slot(kind, || {
        match lean_types::externs::init::system::io::spawn(args) {
            Ok(child) => matches!(
                lean_types::externs::init::system::io::child_wait(&cfg, &child),
                Ok(0)
            ),
            Err(_) => false,
        }
    })
}

/// `{cmd, args, cwd?, env}` with the other `SpawnArgs` fields at their defaults (inherited
/// standard streams and environment, no new session).
pub(crate) fn spawn_args(
    cmd: &str,
    args: &[String],
    cwd: Option<&lean_types::init::system::file_path::FilePath>,
    env: Vec<(&str, String)>,
) -> SpawnArgs {
    use lean_obj::LArray;
    use lean_types::Prod;
    let cfg = StdioConfig::mk(Stdio::Inherit, Stdio::Inherit, Stdio::Inherit);
    let args = LArray::from_vec(args.iter().map(|a| LString::new(a)).collect());
    let env = env
        .into_iter()
        .map(|(k, v)| Prod::new(LString::new(k), LOption::some(LString::new(&v))))
        .collect();
    let cwd = LOption::from_option(cwd.cloned());
    SpawnArgs::mk(
        cfg,
        LString::new(cmd),
        args,
        cwd,
        LArray::from_vec(env),
        true,
        false,
    )
}

/// `captureProc?` of spawn arguments: the trimmed output of a successful run.
pub(crate) fn capture_proc_opt(args: SpawnArgs) -> Option<String> {
    match io_output(args, &LOption::none()) {
        Ok(out) if out.exit_code() == 0 => Some(trim_ascii(out.stdout().as_str()).to_string()),
        _ => None,
    }
}

/// `Lake.captureProc args`: the command's trimmed standard output (`captureProc'`).
#[lean_obj::lean_export("Lake.captureProc", world, boxed)]
pub fn capture_proc(args: SpawnArgs, log: Obj) -> Obj {
    let mut log = Log::of(log);
    let r = capture_proc_prime_in(&mut log, &args)
        .map(|out| LString::new(trim_ascii(out.stdout().as_str())).into_obj());
    log.finish(r)
}

// ----- `logOutput` (monad-generic)

lean_obj::import! {
    pap fn log_output_lam_0_pap(stderr: Obj, log: Obj, pure: Obj) -> lean_obj::closure::Closure = "l_Lake_logOutput___redArg___lam__0" / 4;
    pap fn log_output_lam_1_pap(k: Obj) -> lean_obj::closure::Closure = "l_Lake_logOutput___redArg___lam__1" / 2;
}

fn lo_app(f: &Obj, args: Vec<Obj>) -> Obj {
    lean_obj::closure::Closure::cast_ref(f).apply(args)
}

fn lo_field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a structure").field(i).clone()
}

/// `Lake.logOutput out log` (the monad-generic declaration; `log_output` is its `LogIO` form for
/// the ports that inline it): the process's stdout and stderr logged (each trimmed, with a
/// `stdout:`/`stderr:` header) unless empty.
#[lean_obj::lean_export("Lake.logOutput", erased = [0], red_arg(x1, x2, x3))]
pub fn log_output_m(
    monad: lean_types::init::prelude::Monad<Obj>,
    out: lean_types::init::system::io::Output,
    log: Obj,
) -> Obj {
    let out = out.into_obj();
    let m = monad.into_obj();
    let pure = lo_field(&lo_field(&m, 0), 1);
    let bind = lo_field(&m, 1);
    let (stdout, stderr) = (lo_field(&out, 0), lo_field(&out, 1));
    let k = log_output_lam_0_pap(stderr, log.clone(), pure).into_obj();
    let s = LString::cast_ref(&stdout).as_str();
    if s.is_empty() {
        return lo_app(&k, vec![Obj::boxed(0)]);
    }
    let msg = LString::new(&format!("stdout:\n{}", trim_ascii(s))).into_obj();
    let logged = lo_app(&log, vec![msg]);
    lo_app(
        &bind,
        vec![
            Obj::boxed(0),
            Obj::boxed(0),
            logged,
            log_output_lam_1_pap(k).into_obj(),
        ],
    )
}

/// `Lake.logOutput._redArg._lam_0 stderr log pure _`: stderr logged unless empty.
#[lean_obj::lean_export("Lake.logOutput._redArg._lam_0")]
pub fn log_output_lam_0(stderr: Obj, log: Obj, pure: Obj, _u: Obj) -> Obj {
    let s = LString::cast_ref(&stderr).as_str();
    if s.is_empty() {
        return lo_app(&pure, vec![Obj::boxed(0), Obj::boxed(0)]);
    }
    lo_app(
        &log,
        vec![LString::new(&format!("stderr:\n{}", trim_ascii(s))).into_obj()],
    )
}

/// `Lake.logOutput._redArg._lam_1 k u`: `k u`.
#[lean_obj::lean_export("Lake.logOutput._redArg._lam_1")]
pub fn log_output_lam_1(k: Obj, u: Obj) -> Obj {
    lo_app(&k, vec![u])
}

#[cfg(test)]
mod tests {
    /// spec 031 FR46: a verbose build's command lines are stock Lake's: they leave out the variables
    /// slean gives its own `lean` runs.
    #[test]
    fn a_logged_command_names_no_internal_variable() {
        let args = crate::build::actions::spawn(
            "lean",
            vec!["A.lean".into()],
            vec![
                ("LEAN_PATH", "/lib".into()),
                ("SLEAN_INTERNAL_C_IN_SLEAN", "1".into()),
            ],
        );
        assert_eq!(super::cmd_log(&args), ".> LEAN_PATH=/lib lean A.lean");
    }
}
