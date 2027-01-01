//! spec 044 FR1 (spec 031 FR66's worker, its forks replaced): `lean --lake-worker`, the process
//! slean's `lake build` runs its modules in. Lean's runtime is set up once, as `lean` sets it up,
//! and the builtin initialization runs once; its reference cells become the global cells every
//! session copies on first use (spec 044 FR2, FR3). Then each request from standard input runs as
//! a session of this process: on a thread of its own, its standard streams captured, its
//! `initialize`d state, `[init]` values and registrations its own (spec 044 FR3 to FR5), up to
//! `<N>` sessions at a time. Nothing is forked: what a session's elaboration changes ends with the
//! session, as with a `lean` of its own.
//!
//! `lean --lake-worker <MiB> [<N>]`: past `<MiB>` of anonymous memory the worker says so in an
//! answer (`"retire": true`), declines the requests it reads after it and ends once its input
//! ends and its sessions have answered (spec 044 OQ2: what sessions leave behind stays); `<N>`
//! sessions at a time (default 1).
//!
//! The protocol, on the worker's standard input and output: once set up, the worker writes the line
//! `ready`; then a request is one JSON line
//! `{"id": N, "argv": [ARG, ...], "cwd": DIR, "env": [[NAME, VALUE], ...]}` (`argv` without the
//! program's name); its answer, written when its session ends, one JSON line
//! `{"id": N, "exit": CODE, "stdout": LEN, "stderr": LEN, "retire": BOOL, "inits": [], "peak": KIB}`
//! (`peak`: the most memory the worker held so far, its `VmHWM`) followed by the standard output's
//! `LEN` bytes and the standard error's, or `{"id": N, "declined": WHY}`, and the build runs `lean`
//! itself. Declined:
//! - a request whose `env` names a variable the worker's environment (the build's, from when the
//!   build started it) holds otherwise;
//! - a request whose `cwd` is not the worker's;
//! - a command line with an option that changes the process rather than the run
//!   ([`crate::worker_decline::PROCESS_WIDE`]), or whose setup file loads plugins or dynamic
//!   libraries ([`crate::worker_decline::declined`]): native code with globals of its own runs in
//!   a process of its own (spec 044 FR12);
//! - `--no-proof-cache`, which turns a process-wide cache off.
//!
//! A run that ends its process (`IO.Process.exit`) ends its session, whose exit code is the
//! answer's; a panic ends only its session (spec 044 FR10). The worker ends at the end of its
//! input.

use crate::sessions::{
    forget_session, idle_process, interpreter_knows_sessions, run_session, set_up,
    threads_change_sessions, write_down_what_runs_ask,
};
use serde_json::{Value as Json, json};
use std::fs::File;
use std::io::{BufRead, Read, Seek, Write};

/// `lean --lake-worker`.
pub const FLAG: &str = "--lake-worker";

/// `lean --lake-worker`; returns the exit code.
pub fn main() -> i32 {
    // spec 031 FR149: as `lake` does for the modules that run in its own process; it has started this one with the limit that it was given itself
    slean_os::allow_many_open_files();
    let global = match set_up() {
        Ok(n) => n,
        Err(e) => {
            eprintln!("lean {FLAG}: {e}");
            return 1;
        }
    };
    slean_base::logln!("lake-worker", "sessions: {global} global cells");
    let Ok([input, mut out]) = slean_os::descriptors::input_and_output() else {
        return 1;
    };
    if writeln!(out, "ready").is_err() {
        return 1;
    }
    // (this thread reads the requests and does none itself: spec 010 FR116)
    slean_base::desks::rests(|| serve_sessions(input, out, at_once()))
}

/// spec 044: the requests, each run as a session of this process (no fork), up to `at_once` of them
/// at a time, each answered on `out` as [`serve_requests`] answers (in the order the sessions end:
/// the answers carry their requests' ids). Past its memory budget the worker says so in an answer
/// (`"retire": true`), declines the requests it reads after it and ends once its input ends.
/// Returns the exit code.
fn serve_sessions(input: File, out: File, at_once: usize) -> i32 {
    use slean_base::sync::{Arc, Condvar, Mutex};
    use std::sync::atomic::{AtomicBool, Ordering};
    let out = Arc::new(Mutex::new(out));
    let running = Arc::new((Mutex::new(0usize), Condvar::new()));
    let retiring = Arc::new(AtomicBool::new(false));
    let answer = |out: &Mutex<File>, id: &Json, answer: Result<Ran, String>, retire: bool| {
        let mut out = out.lock().unwrap_or_else(|e| e.into_inner());
        let written = match answer {
            Ok(ran) => {
                // (a process's exit code: Windows' go beyond an `i32`)
                let exit = ran.exit.cast_unsigned();
                let a = json!({"id": id, "exit": exit, "stdout": ran.stdout.len(), "stderr": ran.stderr.len(), "retire": retire, "peak": ran.peak_kib, "inits": []});
                writeln!(out, "{a}")
                    .and_then(|()| out.write_all(&ran.stdout))
                    .and_then(|()| out.write_all(&ran.stderr))
            }
            Err(why) => writeln!(out, "{}", json!({"id": id, "declined": why})),
        };
        written.is_ok()
    };
    for line in std::io::BufReader::new(input).lines() {
        let Ok(line) = line else {
            break;
        };
        let req = match serde_json::from_str::<Json>(&line) {
            Ok(req) => req,
            Err(e) => {
                answer(&out, &Json::Null, Err(format!("not a request: {e}")), false);
                continue;
            }
        };
        let id = req.get("id").cloned().unwrap_or(Json::Null);
        if retiring.load(Ordering::Acquire) {
            answer(&out, &id, Err("the worker retires".into()), false);
            continue;
        }
        {
            let (n, cv) = &*running;
            let mut n = n.lock().unwrap_or_else(|e| e.into_inner());
            while *n >= at_once {
                n = cv.wait(n).unwrap_or_else(|e| e.into_inner());
            }
            *n += 1;
        }
        let (out, running, retiring) = (out.clone(), running.clone(), retiring.clone());
        let one = move || {
            let file = command_line(&req)
                .and_then(|(argv, _)| argv.into_iter().find(|a| a.ends_with(".lean")))
                .unwrap_or_default();
            // (its thread has a place among those at work: spec 010 FR116)
            let ran = slean_base::desks::occupies(|| serve_session(&req));
            match &ran {
                Ok(_) => {
                    let (made, freed, tasks) = slean_rt::session::census();
                    slean_base::logln!(
                        "lake-worker",
                        "session {file} (sessions made {made}, freed {freed}; tasks {tasks}; anon {} MiB)",
                        anon_rss_mib()
                    )
                }
                Err(why) => slean_base::logln!("lake-worker", "decline {file} {why}"),
            }
            // spec 044 OQ2: what a session leaves behind stays, as a worker's imports did
            let full = || anon_rss_mib() > rss_budget_mib() || slean_base::mem::few_mappings_left();
            let retire = ran.is_ok() && full() && !retiring.swap(true, Ordering::AcqRel);
            answer(&out, &id, ran, retire);
            let (n, cv) = &*running;
            *n.lock().unwrap_or_else(|e| e.into_inner()) -= 1;
            cv.notify_all();
        };
        drop(slean_base::desks::later(
            slean_base::desks::Kind::default(),
            one,
        ));
        // (spec 010 FR91: where the system gives no thread for it, this one does it, and the request is declined for want of a session's. It's asked once: in a worker of Lake's
        // only what the desks' threads do has places.)
        slean_base::desks::does_what_nobody_comes_for();
    }
    // the input ended: the sessions still running answer first
    let (n, cv) = &*running;
    let mut n = n.lock().unwrap_or_else(|e| e.into_inner());
    while *n > 0 {
        n = cv.wait(n).unwrap_or_else(|e| e.into_inner());
    }
    0
}

/// spec 044: runs the request `req` as a session of this process, on a thread of its own, its
/// standard streams captured; `Err` declines it.
fn serve_session(req: &Json) -> Result<Ran, String> {
    let strings = |v: Option<&Json>| -> Option<Vec<String>> {
        v?.as_array()?
            .iter()
            .map(|a| a.as_str().map(String::from))
            .collect()
    };
    let argv = strings(req.get("argv")).ok_or("no argv")?;
    let cwd = req.get("cwd").and_then(Json::as_str).ok_or("no cwd")?;
    let mut env = Vec::new();
    for pair in req.get("env").and_then(Json::as_array).ok_or("no env")? {
        let pair = strings(Some(pair)).ok_or("a malformed variable")?;
        let [name, value] = &pair[..] else {
            return Err("a malformed variable".into());
        };
        env.push((name.clone(), value.clone()));
    }
    if let Some(name) = slean_base::env::settled_otherwise(&env) {
        return Err(format!("{name} differs from the worker's"));
    }
    if let Some(why) = crate::worker_decline::declined(&argv, std::path::Path::new(cwd)) {
        return Err(why);
    }
    // spec 044 FR8 (prototype): every session runs in the worker's directory, which is the build's
    if std::env::current_dir().ok().as_deref() != Some(std::path::Path::new(cwd)) {
        return Err(format!("{cwd} is not the worker's directory"));
    }
    // the proof-term cache is the process's to turn off (spec 017 DEC-8)
    if argv.iter().any(|a| a == "--no-proof-cache") {
        return Err("--no-proof-cache".into());
    }
    let file = || slean_os::files::unnamed(None).map_err(|e| format!("a file for its output: {e}"));
    let (mut out, mut err) = (file()?, file()?);
    let session = slean_rt::session::Session::new();
    session.shares_process(true);
    // spec 044 FR41: what the run changes outside is noted where the build says
    if let Some(run) = req.get("run").and_then(Json::as_u64) {
        slean_rt::runs::note_served(&session, run as usize);
    }
    if !env.is_empty() {
        session.set_env(env);
    }
    has_the_streams(&session, &out, &err).map_err(|e| format!("the session's streams: {e}"))?;
    let run = run_session(&session, move || {
        slean_rt::runs::writes_outputs_of(&argv);
        if let Err(e) = slean_rt::startup::init_session_search_path() {
            eprintln!("error: {e}");
            return 1;
        }
        slean_rt::startup::run_shell(&argv)
    })?;
    drop(session);
    let exit = match run {
        Ok(code) => code,
        Err(slean_rt::session::Ended::Exit(code)) => code,
        // its message is written already
        Err(slean_rt::session::Ended::Stopped(how)) => how.code(),
        Err(slean_rt::session::Ended::Left) => return Err("it needs a process of its own".into()),
        Err(slean_rt::session::Ended::Panic(msg)) => {
            let _ = writeln!(err, "{msg}");
            1
        }
    };
    let read = |f: &mut File| -> Result<Vec<u8>, String> {
        let mut v = Vec::new();
        f.rewind()
            .and_then(|_| f.read_to_end(&mut v))
            .map_err(|e| format!("reading the run's output: {e}"))?;
        Ok(v)
    };
    Ok(Ran {
        exit,
        stdout: read(&mut out)?,
        stderr: read(&mut err)?,
        peak_kib: slean_base::mem::held().most >> 10,
    })
}

/// spec 044 FR7: what the session `session` prints goes to `out` and `err`, and there's nothing for it to read.
fn has_the_streams(
    session: &slean_rt::session::Session,
    out: &File,
    err: &File,
) -> std::io::Result<()> {
    session.capture(0, File::open(slean_os::files::NULL)?)?;
    session.capture(1, out.try_clone()?)?;
    session.capture(2, err.try_clone()?)
}

/// The command line and directory of the request `req`.
fn command_line(req: &Json) -> Option<(Vec<String>, std::path::PathBuf)> {
    let argv = req
        .get("argv")?
        .as_array()?
        .iter()
        .map(|a| a.as_str().map(String::from))
        .collect::<Option<Vec<String>>>()?;
    let cwd = req.get("cwd")?.as_str()?;
    Some((argv, std::path::PathBuf::from(cwd)))
}

/// The anonymous memory the worker holds, resident or swapped out, in MiB (spec 044 FR35).
fn anon_rss_mib() -> u64 {
    slean_base::mem::held().own >> 20
}

/// The anonymous memory (MiB) past which the worker retires: the build's share, from its command line.
fn rss_budget_mib() -> u64 {
    // `lean --lake-worker <MiB>`: the build's share for this worker.
    std::env::args()
        .nth(2)
        .and_then(|a| a.parse().ok())
        .unwrap_or(1024)
}

/// What a request's `lean` did.
struct Ran {
    exit: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    /// The most memory its child held (`VmHWM`, KiB).
    peak_kib: u64,
}

/// How many sessions the worker runs at a time: `lean --lake-worker <MiB> <N>`, else 1.
fn at_once() -> usize {
    std::env::args()
        .nth(3)
        .and_then(|a| a.parse().ok())
        .filter(|&n| n > 0)
        .unwrap_or(1)
}

/// spec 044 FR17: the bases Lake's in-process modules keep, each an import two of them made
/// (`session_base::offer_repeated_imports`).
const LAKE_BASES: usize = 8;

/// spec 044 DEC-8: prepares the multi-call `lake` process to run `lean` module
/// builds directly as in-process sessions (called before builtin initialization).
pub fn prepare_in_process_sessions() {
    slean_rt::session::enable();
    slean_rt::own_pid::set_idle(idle_process);
    // spec 044 FR40: a module's run that breaks the process ends the build, by name
    slean_rt::runs::set_up(slean_lake::build::lake_workers::abandon);
    // spec 044 FR17: the imports two of the build's modules made are shared, as bases
    slean_lean::env::session_base::offer_repeated_imports(LAKE_BASES);
    slean_rt::session::on_session_end(forget_session);
    interpreter_knows_sessions();
    slean_olean_abi::reader::share_regions();
    // spec 044 FR45: a module's run has what `lean` has of compiled code, none of Lake's
    let (exact, prefixes) = crate::symbols_of(crate::LEAN_HIDES);
    slean_ir::abi::hide_from_runs(exact, prefixes, slean_rt::session::shares_process);
    // spec 044 FR3: register session-switch hooks before Lake's CLI session starts so both
    // TaskManager workers and slean's own threads, which run Lake's modules, always drop thread-local caches
    // when moving between sessions.
    threads_change_sessions();
    slean_frontend::set_up();
    write_down_what_runs_ask();
    slean_lean::meta_match::shell::return_at_the_end();
}

/// spec 044 DEC-8: initializes Lean's runtime, full builtin packages, and `run_shell` state during
/// `lake`'s pristine phase.
pub fn init_in_process_lean() {
    if let Err(e) = slean_rt::startup::init_runtime() {
        eprintln!("lake: in-process init failed: {e}");
    }
}

/// spec 044 DEC-8: ends the pristine phase of an in-process `lake` build before
/// Lake's CLI session and module sessions begin.
pub fn freeze_in_process_sessions() {
    slean_lean::env::keyed_decls_attribute::flush_all_pending();
    slean_lean::env::environment::put_extensions_in_lean_s_order();
    slean_lean::env::parallel_import::keep_pristine();
    let global = slean_rt::session::freeze();
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    slean_base::logln!("lake-worker", "in-process sessions: {global} global cells");
}

/// spec 044 DEC-8: runs one module's `lean` directly in-process as an isolated
/// session inside `slean-lake` (zero worker subprocesses, zero JSON pipes). Returns `None` to fall
/// back to a worker/subprocess when declined, when `lean` is another binary, or past RSS budget.
pub fn run_in_process(
    (lean, args, setup): slean_lake::build::lake_workers::Command<'_>,
    env: &[(String, String)],
    noted: Option<&slean_rt::runs::Run>,
    begun: Option<slean_lake::build::lake_workers::Begun<'_>>,
) -> Option<slean_lake::build::lake_workers::Here> {
    use slean_lake::build::lake_workers::{Here, Ran};
    let own = || slean_base::toolchain::is_own_lean(std::path::Path::new(lean));
    if !slean_rt::session::enabled() || !own() {
        return None;
    }
    slean_lake::lake_main::ensure_in_process_frontend();
    // spec 044 FR35: the build's one budget, which the Lake process's sessions and its workers share
    use slean_lake::build::lake_workers::{build_anon_mib, build_budget_mib};
    if build_anon_mib() > build_budget_mib() {
        return None;
    }
    let cwd = std::env::current_dir().ok()?;
    let file = args
        .iter()
        .find(|a| a.ends_with(".lean"))
        .map(String::as_str)
        .unwrap_or("");
    if slean_base::mem::few_mappings_left() {
        slean_base::logln!(
            "lake-worker",
            "in-process decline {file}: few mappings are left to the process"
        );
        return None;
    }
    if let Some(name) = slean_base::env::settled_otherwise(env) {
        slean_base::logln!(
            "lake-worker",
            "in-process decline {file} {name} differs from process"
        );
        return None;
    }
    if setup.is_some_and(|setup| setup.in_memory().is_none()) {
        slean_base::logln!(
            "lake-worker",
            "in-process decline {file}: its setup's text reads otherwise"
        );
        return None;
    }
    let given = setup.and_then(|setup| Some((setup.name().to_owned(), setup.in_memory()?.clone())));
    let why = match &given {
        Some((_, setup)) => crate::worker_decline::changes_the_process(args).or_else(|| {
            use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
            use lean_types::lean::setup::{ModuleSetupApi as _, PluginApi as _};
            let path = |p: &FilePath| p.to_string().as_str().to_owned();
            let (plugins, dynlibs) = (setup.get().plugins(), setup.get().dynlibs());
            let plugins = plugins.iter().map(|p| path(p.path()));
            crate::worker_decline::loads(plugins, dynlibs.iter().map(path))
        }),
        None => crate::worker_decline::declined(args, &cwd),
    };
    if let Some(why) = why {
        slean_base::logln!("lake-worker", "in-process decline {file} {why}");
        return None;
    }
    if args.iter().any(|a| a == "--no-proof-cache") {
        slean_base::logln!("lake-worker", "in-process decline {file} --no-proof-cache");
        return None;
    }
    // spec 044 FR43: Lake's own code (a lakefile's) loaded a library, which a module here would see
    let Some(_place) = slean_rt::session::share_process() else {
        slean_base::logln!(
            "lake-worker",
            "in-process decline {file}: Lake has a library"
        );
        return None;
    };
    let empty = || slean_os::files::unnamed(None).ok();
    let (mut out, mut err) = (empty()?, empty()?);
    let session = slean_rt::session::Session::new();
    match begun {
        // spec 031 FR151: nobody sees anything of it
        Some(begun) => {
            session.only_imports_run();
            if !begun(&session) {
                return Some(Here::Left);
            }
        }
        None => session.shares_process(true),
    }
    if let Some(run) = noted {
        run.notes(&session);
    }
    session.run_as("lean");
    if !env.is_empty() {
        session.set_env(env.iter().cloned());
    }
    has_the_streams(&session, &out, &err).ok()?;
    let argv_owned = args.to_vec();
    // spec 044 FR10: on a thread of its own, which this one waits for: a module that overflows its
    // stack, say, stops there, and this thread, Lake's, reports it
    let ended = match run_session(&session, move || {
        slean_rt::runs::writes_outputs_of(&argv_owned);
        if let Some((name, setup)) = given {
            slean_lean::env::setup::is_given(name, setup);
        }
        if let Err(e) = slean_rt::startup::init_session_search_path() {
            eprintln!("error: {e}");
            return 1;
        }
        slean_rt::startup::run_shell(&argv_owned)
    }) {
        Ok(ended) => ended,
        Err(why) => {
            slean_base::logln!("lake-worker", "in-process decline {file} {why}");
            return None;
        }
    };
    let left_for = session.left_for();
    drop(session);
    let exit = match ended {
        Ok(code) => code,
        Err(slean_rt::session::Ended::Exit(code)) => code,
        Err(slean_rt::session::Ended::Stopped(how)) => how.code(),
        Err(slean_rt::session::Ended::Left) => {
            slean_base::logln!("own-process", "{file}: {left_for}");
            return Some(Here::Left);
        }
        Err(slean_rt::session::Ended::Panic(msg)) => {
            let _ = writeln!(err, "{msg}");
            1
        }
    };
    // (files of its own, which can be read: the module ran, and is not run again whatever happens here)
    let read = |f: &mut File| -> Vec<u8> {
        let mut v = Vec::new();
        let _ = f.rewind().and_then(|_| f.read_to_end(&mut v));
        v
    };
    let (stdout, stderr) = (read(&mut out), read(&mut err));
    let (made, freed, tasks) = slean_rt::session::census();
    slean_base::logln!(
        "lake-worker",
        "in-process session {file} (sessions made {made}, freed {freed}; tasks {tasks}; anon {} MiB)",
        anon_rss_mib()
    );
    Some(Here::Ran(Ran {
        exit: exit as u32,
        stdout,
        stderr,
    }))
}
