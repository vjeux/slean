//! Port of Lake's `Lake.Util.Proc` (`src/lake/Lake/Util/Proc.lean`): running external commands
//! from `LogIO` (`rawProc`, `proc`, `captureProc'`) and `BaseIO` (`captureProc?`, `testProc`),
//! and the command log line. The `@[inline]` wrappers specialized at their uses
//! (`logOutput`, `captureProc`) are the original's. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use crate::util::elog::{self, Failed, INFO, Log, TRACE};
use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::Prod;
use lean_types::containers::{OptionApi, ProdApi};
use lean_types::init::system::file_path::FilePathApi;
use lean_types::init::system::io::{
    Output, OutputApi, SpawnArgs, SpawnArgsApi, Stdio, StdioConfig, StdioConfigApi,
};
use lean_types::init::system::io_error::Error as IoError;
use slean_base::chars::trim_ascii;
use slean_base::imported::GoesBy;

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
    use crate::build::lake_workers::module_file;
    use slean_base::toolchain::is_own_lean;
    let argv = args.args().iter().map(|a| a.as_str().to_string());
    let run = slean_rt::runs::run(module_file(&argv.collect::<Vec<_>>()), None)?;
    if !is_own_lean(std::path::Path::new(args.cmd().as_str())) {
        run.is_unknown();
        return Some((args.clone(), run));
    }
    let (name, value) = run.variable();
    Some((with_variable(args, name, &value), run))
}

/// spec 031 FR147: `args`, a module's `lean`, told where to say what its imports hold once they're there: slean's own, beside the module's file that it makes, or its C.
fn asks_what_imports_hold(args: &SpawnArgs) -> Option<(SpawnArgs, slean_base::imported::Asked)> {
    let argv: Vec<&str> = args.args().iter().map(|a| a.as_str()).collect();
    let named = |option: &str| {
        let at = argv.iter().rposition(|a| *a == option)?;
        argv.get(at + 1)
    };
    let made = named("-o").or_else(|| named("-c"))?;
    let made = std::path::absolute(made).ok()?;
    let is_own = slean_base::toolchain::is_own_lean(std::path::Path::new(args.cmd().as_str()));
    if !is_own || args.cwd().get().is_some() {
        return None;
    }
    crate::build::native_slean::clear_once(made.parent()?);
    let asked = slean_base::imported::Asked::of(&made)?;
    let (name, value) = asked.variable()?;
    let args = with_variable(args, name, value);
    Some((args, asked))
}

/// `args`, with the variable `name` set to `value`, too.
fn with_variable(args: &SpawnArgs, name: &str, value: &str) -> SpawnArgs {
    let value = LOption::some(LString::new(value));
    let env = args
        .env()
        .clone()
        .push(Prod::new(LString::new(name), value));
    SpawnArgs::mk(
        args.to_stdio_config().clone(),
        args.cmd().clone(),
        args.args().clone(),
        args.cwd().clone(),
        env,
        args.inherit_env(),
        args.setsid(),
    )
}

lean_obj::import! {
    /// `IO.Process.Child.pid`, the runtime's: what a `Child` holds its process by is another thing on Windows.
    fn child_pid(cfg: &Obj, child: &Obj) -> u32 = "lean_io_process_child_pid";
}

/// `IO.Process.output args input`, in one of the build's process slots of its kind (spec 031
/// FR66); and how far a module's `lean` came with what it was given (spec 043 FR39).
fn io_output(
    args: SpawnArgs,
    input: &LOption<LString>,
) -> Result<(Output, GoesBy), lean_types::init::system::io_error::Error> {
    use crate::build::lake_workers::{Kind, ModuleProcess, goes_apart, with_slot_again};
    use slean_init::system::init::system::io::{output_of, spawn_for_output};
    let kind = Kind::of(args.cmd().as_str());
    with_slot_again(kind, || {
        // spec 044 FR41: what a module's own process changes outside is noted too
        let noted = (kind == Kind::Lean).then(|| note_effects(&args)).flatten();
        let args = noted.as_ref().map_or(&args, |(args, _)| args).clone();
        let asked = (kind == Kind::Lean).then(|| asks_what_imports_hold(&args));
        let asked = asked.flatten();
        let args = asked.as_ref().map_or(&args, |(args, _)| args).clone();
        if kind == Kind::Lean {
            goes_apart();
        }
        let child = match spawn_for_output(args.clone(), input) {
            Ok(child) => child,
            // (spec 031 FR144: another one's end may help)
            Err(e) if is_refused(&e) => return Err(Err(e)),
            Err(e) => return Ok(Err(e)),
        };
        // spec 031 FR125: a module's `lean` ends with the build a signal ends.
        let _running = (kind == Kind::Lean).then(|| {
            let cfg = args.to_stdio_config().as_obj();
            let asked = asked.as_ref().map(|(_, asked)| asked.path());
            ModuleProcess::of_one(child_pid(cfg, child.as_obj()), asked)
        });
        let out = match output_of(child) {
            Ok(out) => out,
            Err(e) => return Ok(Err(e)),
        };
        let changed = may_have_changed(noted.as_ref().map(|(_, run)| run));
        if kind == Kind::Lean && !changed && was_refused(&out) {
            return Err(Ok((out, GoesBy::Nothing)));
        }
        if kind == Kind::Lean && out.exit_code() == 0 {
            let argv = args.args().iter().map(|a| a.as_str().to_string());
            slean_rt::runs::ended_well_alone(&argv.collect::<Vec<_>>());
        }
        // (one that nobody can ask counts for nothing, too)
        let goes_by = asked
            .as_ref()
            .map_or(Ok(GoesBy::Nothing), |(_, asked)| asked.goes_by());
        Ok(Ok((out, goes_by.unwrap_or(GoesBy::Them))))
    })
}

/// spec 044 FR41: whether a module's `lean` changed something outside, by the build's table, or may have, where that has no place for it.
fn may_have_changed(noted: Option<&slean_rt::runs::Run>) -> bool {
    noted.is_none_or(|run| run.had_effects())
}

/// spec 031 FR144: whether the system refused to start a program for want of processes or memory, which others that end give back. The error has the system's own number
/// for it: on Unix as one of what's used up, and Windows' in the words of any other.
fn is_refused(e: &IoError) -> bool {
    use lean_types::init::system::io_error::ErrorView;
    let (ErrorView::ResourceExhausted { os_code, .. } | ErrorView::OtherError { os_code, .. }) =
        e.view()
    else {
        return false;
    };
    // fits: the system's numbers are few
    let number = os_code as i32;
    let of_the_system = std::io::Error::from_raw_os_error(number);
    slean_base::thread::is_want_of_room(&of_the_system)
}

/// spec 031 FR144: whether a module's `lean` ended for want of a thread: it ended itself, in stock Lean's words.
fn was_refused(out: &Output) -> bool {
    // fits: a process's exit code is a 32-bit word
    out.exit_code() == slean_base::exit_code::ABORTED as u32
        && out.stderr().as_str().contains(slean_base::thread::REFUSED)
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
            Ok((out, _)) => Ok(out),
            Err(e) => Err(log.error(&not_executed(args, e))),
        }
    })
}

/// spec 043 FR39: what the module's `lean` answers that `args` starts, and how far it came with what it was given.
pub(crate) fn run_module(log: &mut Log, args: &SpawnArgs) -> Result<(Output, GoesBy), Failed> {
    elog::with_log_error_pos(log, |log| {
        let ran = io_output(args.clone(), &LOption::none());
        ran.map_err(|e| log.error(&not_executed(args, e)))
    })
}

/// What Lake says of the command `args` that can't be started.
fn not_executed(args: &SpawnArgs, e: IoError) -> String {
    let why = slean_init::system::init::system::io_error::to_string(e);
    let cmd = args.cmd().as_str();
    format!("failed to execute '{cmd}': {}", why.as_str())
}

/// Why slean has no answer to a question of its own (spec 031 FR141): what Lake says of a command that doesn't end well, and what that wrote.
pub(crate) struct NoAnswer {
    pub(crate) why: String,
    pub(crate) wrote: Option<Output>,
}

impl NoAnswer {
    /// Said in `log`, as [`proc_in`] says it of a command.
    pub(crate) fn say(&self, log: &mut Log) -> Failed {
        if let Some(out) = &self.wrote {
            log_output(log, out, INFO);
        }
        log.error(&self.why)
    }
}

/// What the program `cmd` answers to `args` on its standard output, a question of slean's own that takes no slot of the build's; an error
/// where it can't be started or a signal ends it (spec 031 FR141).
pub(crate) fn answer(cmd: &str, args: &[&str]) -> Result<String, NoAnswer> {
    let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
    let out = answer_to(cmd, &args, &LOption::none())?;
    Ok(out.stdout().as_str().to_string())
}

/// [`answer`] with all that it answers, to a question that it reads.
pub(crate) fn answer_to(
    cmd: &str,
    args: &[String],
    question: &LOption<LString>,
) -> Result<Output, NoAnswer> {
    // (it changes nothing: spec 044 FR51)
    let _again = slean_rt::runs::repeatable();
    use slean_init::system::init::system::io::{output_of, spawn_for_output};
    let args = spawn_args(cmd, args, None, vec![]);
    let child = spawn_for_output(args.clone(), question);
    let out = child.and_then(output_of).map_err(|e| NoAnswer {
        why: not_executed(&args, e),
        wrote: None,
    })?;
    // (`IO.Process.Child.wait` gives a signal as a shell does, and 255 where there's no such program)
    if out.exit_code() > 128 {
        return Err(NoAnswer {
            why: exited(&args, &out),
            wrote: Some(out),
        });
    }
    Ok(out)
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
        has_ended(log, args, &out, if quiet { TRACE } else { INFO })
    })
}

/// [`proc_in`] of a command for which another one is in the log.
pub(crate) fn proc_unnamed(log: &mut Log, args: &SpawnArgs) -> Result<(), Failed> {
    elog::with_log_error_pos(log, |log| {
        let out = raw_proc_in(log, args, true, &LOption::none())?;
        has_ended(log, args, &out, INFO)
    })
}

/// What the command `args` wrote (`out`) goes into the log, by `level` where it ended well; an error where it didn't.
pub(crate) fn has_ended(
    log: &mut Log,
    args: &SpawnArgs,
    out: &Output,
    level: u8,
) -> Result<(), Failed> {
    if out.exit_code() == 0 {
        log_output(log, out, level);
        return Ok(());
    }
    log_output(log, out, INFO);
    Err(log.error(&exited(args, out)))
}

/// [`proc_in`] of a command that another one stands in for where it doesn't end well: what it said then, which isn't in the log.
pub(crate) fn proc_if_it_ends_well(
    log: &mut Log,
    args: &SpawnArgs,
) -> Result<Option<Output>, Failed> {
    let out = raw_proc_in(log, args, true, &LOption::none())?;
    if out.exit_code() != 0 {
        return Ok(Some(out));
    }
    log.push(TRACE, &cmd_log(args));
    log_output(log, &out, INFO);
    Ok(None)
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
        Ok((out, _)) if out.exit_code() == 0 => {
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
        Ok((out, _)) if out.exit_code() == 0 => Some(trim_ascii(out.stdout().as_str()).to_string()),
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
    pap fn log_output_lam_0_pap(stderr: Obj, log: Obj, monad: Obj) -> lean_obj::closure::Closure = "l_Lake_logOutput___redArg___lam__0" / 4;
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
    let bind = lo_field(&m, 1);
    let (stdout, stderr) = (lo_field(&out, 0), lo_field(&out, 1));
    let k = log_output_lam_0_pap(stderr, log.clone(), m).into_obj();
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

/// `Lake.logOutput._redArg._lam_0 stderr log monad _`: stderr logged unless empty (v4.34.1's
/// closure captures the `Monad` instance and reads its `pure` when stderr is empty).
#[lean_obj::lean_export("Lake.logOutput._redArg._lam_0")]
pub fn log_output_lam_0(stderr: Obj, log: Obj, monad: Obj, _u: Obj) -> Obj {
    let s = LString::cast_ref(&stderr).as_str();
    if s.is_empty() {
        let pure = lo_field(&lo_field(&monad, 0), 1);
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

    /// spec 044 FR41: a run of which nobody says that it changed nothing may have changed something: another program's, and one for which the build's table has no place.
    #[test]
    fn a_run_of_which_nobody_says_so_may_have_changed_something() {
        assert!(super::may_have_changed(None));
        let run = slean_rt::runs::run("M.lean", None).unwrap();
        assert!(!super::may_have_changed(Some(&run)));
        run.is_unknown();
        assert!(super::may_have_changed(Some(&run)));
    }

    /// spec 031 FR144: that the system has no room for one more process is told from all else that can be wrong with a program, by the error that
    /// `IO.Process.spawn` gives on this system.
    #[test]
    fn a_refused_process_is_told_from_one_that_isn_t_there() {
        use super::{IoError, LOption, LString, OptionApi as _};
        use lean_types::init::system::io_error::ErrorApi as _;
        let (room, others): (&[u32], &[u32]) = match cfg!(windows) {
            // NOT_ENOUGH_MEMORY, COMMITMENT_LIMIT; FILE_NOT_FOUND, ACCESS_DENIED, BAD_EXE_FORMAT
            true => (&[8, 1455], &[2, 5, 193]),
            // EAGAIN, ENOMEM; ENOENT, E2BIG, EACCES
            false => (
                &[if cfg!(target_os = "macos") { 35 } else { 11 }, 12],
                &[2, 7, 13],
            ),
        };
        let error = |number: u32| match cfg!(windows) {
            true => IoError::other_error(number, LString::new("")),
            false => IoError::resource_exhausted(LOption::none(), number, LString::new("")),
        };
        assert!(room.iter().all(|number| super::is_refused(&error(*number))));
        assert!(
            !others
                .iter()
                .any(|number| super::is_refused(&error(*number)))
        );
    }
}
