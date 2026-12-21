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
//! itself. A request with `"prepare": true` (spec 044 FR26: an empty module whose setup imports a
//! module's first modules) keeps its import as a pinned base, walked before it answers, for the
//! module the build sends here next; its answer has `"base": MODULES` once kept. Declined:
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

use serde_json::{Value as Json, json};
use std::io::{BufRead, Read, Seek, Write};
use std::os::fd::AsFd;

/// `lean --lake-worker`.
pub const FLAG: &str = "--lake-worker";

/// `lean --lake-worker`; returns the exit code.
pub fn main() -> i32 {
    let global = match set_up() {
        Ok(n) => n,
        Err(e) => {
            eprintln!("lean {FLAG}: {e}");
            return 1;
        }
    };
    slean_base::logln!("lake-worker", "sessions: {global} global cells");
    let (Ok(input), Ok(output)) = (
        std::io::stdin().as_fd().try_clone_to_owned(),
        std::io::stdout().as_fd().try_clone_to_owned(),
    ) else {
        return 1;
    };
    let mut out = std::fs::File::from(output);
    if writeln!(out, "ready").is_err() {
        return 1;
    }
    serve_sessions(&input, &mut out, at_once())
}

/// spec 044 FR1, FR23: sets up a process whose runs are sessions (a lake worker, the session
/// server): Lean's runtime as `lean` sets it up, the builtin initialization once, then its
/// reference cells frozen as the global cells every session copies on first use (FR2, FR3).
/// Returns how many cells are global.
pub(crate) fn set_up() -> Result<usize, String> {
    // spec 044 FR2: cells created from here to `freeze` are global ones
    slean_rt::session::enable();
    // spec 044 OQ2: the interpreter forgets a session's values and environment when it is freed
    slean_rt::session::on_session_end(forget_freed_session);
    // spec 044 FR5, FR27: before anything is interpreted or compiled, so that compiled code reads
    // each session's constants
    slean_ir::abi::set_session_hooks(slean_ir::abi::SessionHooks {
        id: slean_rt::session::bound_session_id,
        hold: slean_rt::session::hold,
    });
    // spec 011 FR32: the requests' imports share the regions of the files they read
    slean_olean_abi::reader::share_regions();
    // spec 044 FR28: the imports' maps are built on threads kept for the process, which never forks
    slean_olean_abi::import::keep_threads();
    // What `lean` sets up before its shell (the kernel's speculative checks among it).
    slean_frontend::set_up_shell();
    // spec 015 FR4, FR37: the packages' native code, as `lean` takes it (spec 044 OQ1: each
    // session runs a package module's `[init]` declarations itself and reads its package
    // constants through `slean_aot_session_const`, since a module's initializer and variables are
    // the process's; a library a session finds a module of rebuilt since is retired)
    crate::aot::set_up();
    // Each run returns its exit code here instead of ending the process (`lean` ends at the end of
    // its shell without collecting its garbage).
    slean_lean::meta_match::shell::return_at_the_end();
    slean_rt::startup::init_runtime()?;
    // spec 044 FR2: the builtin initialization done before its cells become global: the builtin
    // tables' parked entries (spec 017 FR24), which their first reader would otherwise insert into
    // one session's copy only
    slean_lean::env::keyed_decls_attribute::flush_all_pending();
    slean_lean::env::lazy_import::keep_pristine();
    // spec 044 FR3: a worker thread drops its caches when it moves to another session's tasks
    slean_rt::session::on_session_switch(vec![
        slean_lean::session::reset_thread,
        slean_rt::task::run_idle_hooks,
    ]);
    let global = slean_rt::session::freeze();
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    Ok(global)
}

/// spec 044: runs `f` as the session `session` on a thread of its own, then waits for the
/// session's tasks and flushes its streams, as the end of `lean` waits for its tasks
/// (`lean_finalize_task_manager`); the session's `[init]` values go with it once no task of it is
/// left (OQ2). A session whose Lean code exited (`IO.Process.exit`, `forceExit`:
/// `session::end_by_exit`) or panicked ends its tasks as the process would (FR9, FR10): they are
/// canceled and given a moment, not waited for (a language server's worker forces its exit on
/// `exit` with its tasks still waiting for edits). `Err` when its thread could not run.
pub(crate) fn run_session<R: Send + 'static>(
    session: &std::sync::Arc<slean_rt::session::Session>,
    f: impl FnOnce() -> R + Send + 'static,
) -> Result<Result<R, slean_rt::session::Ended>, String> {
    let s = session.clone();
    let ended = slean_rt::init::spawn_lean_thread(Some("session"), move || {
        // spec 044 FR10: a run whose Lean code exited ended with the code it exited with
        let ended = s.run(f).and_then(|r| match s.exit_code() {
            Some(code) => Err(slean_rt::session::Ended::Exit(code)),
            None => Ok(r),
        });
        let wait = if ended.is_err() {
            s.interrupt();
            std::time::Duration::from_secs(2)
        } else {
            std::time::Duration::from_secs(600)
        };
        if !s.wait_tasks(wait) {
            slean_base::logln!(
                "lake-worker",
                "a session's tasks outlived it by {} s",
                wait.as_secs()
            );
        }
        s.flush_streams();
        ended
    })
    .map_err(|e| format!("the session's thread: {e}"))?
    .join()
    .map_err(|_| "the session's thread died".to_string())?;
    Ok(ended)
}

/// spec 044: the requests, each run as a session of this process (no fork), up to `at_once` of them
/// at a time, each answered on `out` as [`serve_requests`] answers (in the order the sessions end:
/// the answers carry their requests' ids). Past its memory budget the worker says so in an answer
/// (`"retire": true`), declines the requests it reads after it and ends once its input ends.
/// Returns the exit code.
fn serve_sessions(input: &std::os::fd::OwnedFd, out: &mut std::fs::File, at_once: usize) -> i32 {
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Arc, Condvar, Mutex};
    let (Ok(input), Ok(out)) = (input.try_clone(), out.try_clone()) else {
        return 1;
    };
    let out = Arc::new(Mutex::new(out));
    let running = Arc::new((Mutex::new(0usize), Condvar::new()));
    let retiring = Arc::new(AtomicBool::new(false));
    let answer = |out: &Mutex<std::fs::File>,
                  id: &Json,
                  answer: Result<Ran, String>,
                  retire: bool| {
        let mut out = out.lock().unwrap_or_else(|e| e.into_inner());
        let written = match answer {
            Ok(ran) => {
                let mut a = json!({"id": id, "exit": ran.exit, "stdout": ran.stdout.len(), "stderr": ran.stderr.len(), "retire": retire, "peak": ran.peak_kib, "inits": []});
                if let Some(n) = ran.base {
                    a["base"] = json!(n);
                }
                writeln!(out, "{a}")
                    .and_then(|()| out.write_all(&ran.stdout))
                    .and_then(|()| out.write_all(&ran.stderr))
            }
            Err(why) => writeln!(out, "{}", json!({"id": id, "declined": why})),
        };
        written.is_ok()
    };
    for line in std::io::BufReader::new(std::fs::File::from(input)).lines() {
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
        std::thread::spawn(move || {
            let file = command_line(&req)
                .and_then(|(argv, _)| argv.into_iter().find(|a| a.ends_with(".lean")))
                .unwrap_or_default();
            let ran = serve_session(&req);
            match &ran {
                Ok(_) => {
                    let (made, freed, tasks) = slean_rt::session::census();
                    slean_base::logln!(
                        "lake-worker",
                        "session {file} (sessions made {made}, freed {freed}; tasks {tasks}; anon {} MiB)",
                        anon_rss_mib().unwrap_or(0)
                    )
                }
                Err(why) => slean_base::logln!("lake-worker", "decline {file} {why}"),
            }
            // spec 044 OQ2: what a session leaves behind stays, as a worker's imports did
            let retire = ran.is_ok()
                && anon_rss_mib().is_some_and(|m| m > rss_budget_mib())
                && !retiring.swap(true, Ordering::AcqRel);
            answer(&out, &id, ran, retire);
            let (n, cv) = &*running;
            *n.lock().unwrap_or_else(|e| e.into_inner()) -= 1;
            cv.notify_all();
        });
    }
    // the input ended: the sessions still running answer first
    let (n, cv) = &*running;
    let mut n = n.lock().unwrap_or_else(|e| e.into_inner());
    while *n > 0 {
        n = cv.wait(n).unwrap_or_else(|e| e.into_inner());
    }
    0
}

/// Environment variables that configure process-wide singletons (`OnceLock`s, runtime allocator,
/// thread pool, proof-cache root) and therefore cannot be overridden per session (spec 044 FR12).
/// `SLEAN_INTERNAL_OBSERVE` is isolated per session via `SessionLocal` (spec 044 FR8, spec 031
/// FR105), as is `SLEAN_INTERNAL_IMPORT_READS` (spec 043 FR13, read through the session's own
/// variables), and `SLEAN_INTERNAL_NATIVE_IMPORTS` is read from the session's own environment (spec
/// 015 FR21): all are intentionally excluded here so Lake builds stay in-process.
fn is_process_wide_env(name: &str) -> bool {
    (name.starts_with("SLEAN_")
        && name != slean_rt::observe::VAR
        && name != slean_lean::reuse::cross::VAR
        && name != "SLEAN_INTERNAL_NATIVE_IMPORTS")
        || matches!(
            name,
            "LEAN_NUM_THREADS"
                | "LEAN_STACK_SIZE_KB"
                | "LEAN_MAIN_USE_THREAD"
                | "LEAN_ABORT_ON_PANIC"
                | "LEAN_BACKTRACE"
                | "LEAN_BACKTRACE_RAW"
                | "LEAN_ABORT_ON_NONLINEAR"
                | "XDG_CACHE_HOME"
        )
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
        if is_process_wide_env(name)
            && std::env::var_os(name).as_deref() != Some(std::ffi::OsStr::new(value))
        {
            return Err(format!("{name} differs from the worker's"));
        }
        env.push((name.clone(), value.clone()));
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
    let capture = |name: &str| {
        nix::sys::memfd::memfd_create(name, nix::sys::memfd::MFdFlags::MFD_CLOEXEC)
            .map(std::fs::File::from)
            .map_err(|e| format!("memfd_create: {e}"))
    };
    let (mut out, mut err) = (capture("stdout")?, capture("stderr")?);
    let session = slean_rt::session::Session::new();
    let has_search_path_env = env
        .iter()
        .any(|(k, _)| k == "LEAN_PATH" || k == "LEAN_SYSROOT");
    if !env.is_empty() {
        session.set_env(env);
    }
    let null = std::fs::File::open("/dev/null").map_err(|e| format!("/dev/null: {e}"))?;
    let dup = |f: &std::fs::File| f.try_clone().map(std::os::fd::OwnedFd::from);
    for (i, f) in [(0, &null), (1, &out), (2, &err)] {
        dup(f)
            .and_then(|fd| session.capture(i, fd))
            .map_err(|e| format!("the session's streams: {e}"))?;
    }
    // spec 044 FR26: a `prepare` request's import is kept as a pinned base, for the module Lake
    // sends here next
    let prepare = req.get("prepare").and_then(Json::as_bool) == Some(true);
    // and the last of the module's imports, not built yet, taken as a stub: its own imports
    let stub: Option<(String, Vec<(String, bool, bool, bool)>)> =
        prepare.then(|| req.get("stub")).flatten().and_then(|s| {
            let module = s.get("module")?.as_str()?.to_string();
            let flag = |i: &Json, k: &str| i.get(k).and_then(Json::as_bool).unwrap_or(false);
            let imports = s
                .get("imports")?
                .as_array()?
                .iter()
                .map(|i| {
                    Some((
                        i.get("module")?.as_str()?.to_string(),
                        flag(i, "isExported"),
                        flag(i, "importAll"),
                        flag(i, "isMeta"),
                    ))
                })
                .collect::<Option<Vec<_>>>()?;
            Some((module, imports))
        });
    let run = run_session(&session, move || {
        if has_search_path_env && let Err(e) = slean_rt::startup::init_session_search_path() {
            eprintln!("error: {e}");
            return (1, None);
        }
        if prepare {
            slean_lean::env::session_base::pin_imports();
            if let Some((module, imports)) = stub {
                slean_lean::env::session_base::set_prepare_stub(module, imports);
            }
        }
        let code = slean_rt::startup::run_shell(&argv);
        (code, slean_lean::env::session_base::pinned_modules())
    })?;
    drop(session);
    let (exit, base) = match run {
        Ok((code, base)) => (code, base),
        Err(slean_rt::session::Ended::Exit(code)) => (code, None),
        Err(slean_rt::session::Ended::Panic(msg)) => {
            let _ = writeln!(err, "{msg}");
            (1, None)
        }
    };
    let read = |f: &mut std::fs::File| -> Result<Vec<u8>, String> {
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
        peak_kib: status_kib("VmHWM").unwrap_or(0),
        base,
    })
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
fn anon_rss_mib() -> Option<u64> {
    slean_base::mem::process_anon_mib(None)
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
    /// spec 044 FR26: for a `prepare` request, the modules of the pinned base its import made.
    base: Option<usize>,
}

/// How many sessions the worker runs at a time: `lean --lake-worker <MiB> <N>`, else 1.
fn at_once() -> usize {
    std::env::args()
        .nth(3)
        .and_then(|a| a.parse().ok())
        .filter(|&n| n > 0)
        .unwrap_or(1)
}

/// A memory field of `/proc/self/status` (`VmHWM`, `RssAnon`…), in KiB.
fn status_kib(field: &str) -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    status
        .lines()
        .find_map(|l| l.strip_prefix(field)?.strip_prefix(':'))?
        .trim()
        .trim_end_matches("kB")
        .trim()
        .parse()
        .ok()
}

/// spec 044 OQ2: forgets what the IR interpreter keeps for the freed session `id` (its values and
/// recorded environment, `slean_ir::interp::forget_session`) on a thread of its own: a session is
/// freed where its last task ends, inside the task manager's lock, which freeing a module's whole
/// environment there would hold up for every task of the process.
fn forget_freed_session(id: u64) {
    static FORGET: std::sync::OnceLock<std::sync::mpsc::Sender<u64>> = std::sync::OnceLock::new();
    let tx = FORGET.get_or_init(|| {
        let (tx, rx) = std::sync::mpsc::channel::<u64>();
        let _ = std::thread::Builder::new()
            .name("session-forget".into())
            .spawn(move || {
                for id in rx {
                    slean_ir::interp::forget_session(id);
                }
            });
        tx
    });
    let _ = tx.send(id);
}

/// spec 044 FR17: the bases Lake's in-process modules keep, each an import two of them made
/// (`session_base::offer_repeated_imports`).
const LAKE_BASES: usize = 8;

/// spec 044 DEC-8 / spec 017 DEC-13: prepares the multi-call `lake` process to run `lean` module
/// builds directly as in-process sessions (called before builtin initialization).
pub fn prepare_in_process_sessions() {
    slean_rt::session::enable();
    // spec 044 FR17: the imports two of the build's modules made are shared, as bases
    slean_lean::env::session_base::offer_repeated_imports(LAKE_BASES);
    // spec 044 OQ2: the interpreter forgets a session's values and environment when it is freed
    slean_rt::session::on_session_end(forget_freed_session);
    slean_ir::abi::set_session_hooks(slean_ir::abi::SessionHooks {
        id: slean_rt::session::bound_session_id,
        hold: slean_rt::session::hold,
    });
    slean_olean_abi::reader::share_regions();
    // spec 044 FR28: keep persistent import worker threads for the lifetime of the process (matching
    // `lean --lake-worker`) instead of spawning and sweeping ephemeral thread heaps on every import.
    slean_olean_abi::import::keep_threads();
    // spec 044 FR3: register session-switch hooks before Lake's CLI session starts so both
    // TaskManager workers and reused `lake-lean-*` pool threads always drop thread-local caches
    // when moving between sessions.
    slean_rt::session::on_session_switch(vec![
        slean_lean::session::reset_thread,
        slean_rt::task::run_idle_hooks,
    ]);
    slean_frontend::set_up_shell();
    slean_lean::meta_match::shell::return_at_the_end();
    // spec 015 FR4, FR37: the packages' native code (spec 044 OQ1, as in `set_up`); each module
    // build's search path is noted as its session starts ([`run_in_process`])
    crate::aot::set_up();
}

/// spec 044 DEC-8: initializes Lean's runtime, full builtin packages, and `run_shell` state during
/// `lake`'s pristine phase.
pub fn init_in_process_lean() {
    if let Err(e) = slean_rt::startup::init_runtime() {
        eprintln!("lake: in-process init failed: {e}");
    }
}

/// spec 044 DEC-8 / spec 017 DEC-13: ends the pristine phase of an in-process `lake` build before
/// Lake's CLI session and module sessions begin.
pub fn freeze_in_process_sessions() {
    slean_lean::env::keyed_decls_attribute::flush_all_pending();
    slean_lean::env::lazy_import::keep_pristine();
    let global = slean_rt::session::freeze();
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    slean_base::logln!("lake-worker", "in-process sessions: {global} global cells");
}

/// Returns `true` iff `lean` resolves to the exact same binary file as this running `slean`/`lake`
/// process (so `LEAN_OVERRIDE_LEAN` or another toolchain is never hijacked).
fn is_own_binary(lean: &str) -> bool {
    let Ok(exe) = std::env::current_exe() else {
        return false;
    };
    let lean_path = std::path::Path::new(lean);
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        if let (Ok(a), Ok(b)) = (std::fs::metadata(&exe), std::fs::metadata(lean_path)) {
            return a.dev() == b.dev() && a.ino() == b.ino();
        }
    }
    match (
        std::fs::canonicalize(&exe),
        std::fs::canonicalize(lean_path),
    ) {
        (Ok(a), Ok(b)) => a == b,
        _ => false,
    }
}

/// spec 044 DEC-8 / spec 017 DEC-13: runs one module's `lean` directly in-process as an isolated
/// session inside `slean-lake` (zero worker subprocesses, zero JSON pipes). Returns `None` to fall
/// back to a worker/subprocess when declined, when `lean` is another binary, or past RSS budget.
pub fn run_in_process(
    lean: &str,
    args: &[String],
    env: &[(String, String)],
) -> Option<slean_lake::build::lake_workers::Ran> {
    if !slean_rt::session::enabled() || !is_own_binary(lean) {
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
    for (name, value) in env {
        if is_process_wide_env(name)
            && std::env::var_os(name).as_deref() != Some(std::ffi::OsStr::new(value))
        {
            slean_base::logln!(
                "lake-worker",
                "in-process decline {file} {name} differs from process"
            );
            return None;
        }
    }
    if let Some(why) = crate::worker_decline::declined(args, &cwd) {
        slean_base::logln!("lake-worker", "in-process decline {file} {why}");
        return None;
    }
    if args.iter().any(|a| a == "--no-proof-cache") {
        slean_base::logln!("lake-worker", "in-process decline {file} --no-proof-cache");
        return None;
    }
    let capture = |name: &str| {
        nix::sys::memfd::memfd_create(name, nix::sys::memfd::MFdFlags::MFD_CLOEXEC)
            .map(std::fs::File::from)
            .ok()
    };
    let (mut out, mut err) = (capture("stdout")?, capture("stderr")?);
    let session = slean_rt::session::Session::new();
    let has_search_path_env = env
        .iter()
        .any(|(k, _)| k == "LEAN_PATH" || k == "LEAN_SYSROOT");
    if !env.is_empty() {
        session.set_env(env.iter().cloned());
    }
    // spec 015 FR4, FR37: the libraries beside the module build's search path, which the lake
    // process's own environment may lack
    if let Some((_, lp)) = env.iter().find(|(k, _)| k == "LEAN_PATH") {
        let dirs: Vec<std::path::PathBuf> = std::env::split_paths(lp).collect();
        slean_ir::jit::aot::note_search_path(&dirs);
    }
    let null = std::fs::File::open("/dev/null").ok()?;
    let dup = |f: &std::fs::File| f.try_clone().map(std::os::fd::OwnedFd::from);
    for (i, f) in [(0, &null), (1, &out), (2, &err)] {
        dup(f).and_then(|fd| session.capture(i, fd)).ok()?;
    }
    let argv_owned = args.to_vec();
    let ended = session
        .run(|| {
            if has_search_path_env && let Err(e) = slean_rt::startup::init_session_search_path() {
                eprintln!("error: {e}");
                return 1;
            }
            slean_rt::startup::run_shell(&argv_owned)
        })
        // spec 044 FR10: a run whose Lean code called `IO.Process.exit` ended with that code
        // (matching `run_session`), even when `run_cmd` turns the returned IO error into exit 1.
        .and_then(|r| match session.exit_code() {
            Some(code) => Err(slean_rt::session::Ended::Exit(code)),
            None => Ok(r),
        });
    let wait = if ended.is_err() {
        session.interrupt();
        std::time::Duration::from_secs(2)
    } else {
        std::time::Duration::from_secs(600)
    };
    if !session.wait_tasks(wait) {
        slean_base::logln!(
            "lake-worker",
            "a session's tasks outlived it by {} s",
            wait.as_secs()
        );
    }
    session.flush_streams();
    drop(session);
    // spec 044 FR3: immediately flush session-scoped thread-local caches on this reused
    // `lake-lean-*` runner thread before returning to `lake_session` or picking up the next module.
    slean_rt::session::run_switch_hooks();
    let exit = match ended {
        Ok(code) => code,
        Err(slean_rt::session::Ended::Exit(code)) => code,
        Err(slean_rt::session::Ended::Panic(msg)) => {
            let _ = writeln!(err, "{msg}");
            1
        }
    };
    let read = |f: &mut std::fs::File| -> Option<Vec<u8>> {
        let mut v = Vec::new();
        f.rewind().and_then(|_| f.read_to_end(&mut v)).ok()?;
        Some(v)
    };
    let (stdout, stderr) = (read(&mut out)?, read(&mut err)?);
    let (made, freed, tasks) = slean_rt::session::census();
    slean_base::logln!(
        "lake-worker",
        "in-process session {file} (sessions made {made}, freed {freed}; tasks {tasks}; anon {} MiB)",
        anon_rss_mib().unwrap_or(0)
    );
    Some(slean_lake::build::lake_workers::Ran {
        exit: exit as u32,
        stdout,
        stderr,
    })
}
