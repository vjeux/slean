//! spec 031 FR66: `lean --lake-worker`, the `lean` slean's `lake build` runs its modules in: Lean's
//! runtime set up once, as `lean` sets it up (slean-rt's fork server setup, spec 010 FR33), then one
//! request after another from standard input, each run in a child forked from the worker
//! (`fork_runtime`) as a new `lean` with its command line would run (`run_shell`), its standard
//! output and error captured for the answer. The worker itself only imports, as the language
//! server's zygote does (spec 042 FR2): a probe of the run (a child that ends at its first import)
//! tells the worker the run's import, which the worker makes (`preload_import`) before forking the
//! run, so that the run takes it frozen, a later module whose imports another module's run made
//! gets that environment, and one importing more modules extends it in memory (spec 011 FR31),
//! instead of every module importing alone; and what a run's elaboration changes (an `initialize`d
//! reference it writes, a parser it evaluates) ends with its child, as with a `lean` of its own. A
//! request whose imports lack a module whose initializers an earlier run's import ran here (and
//! whose effects stay, an `initialize` of Aesop's declaring a rule set) runs in a worker forked
//! anew, as a fresh `lean` runs it ([`foreign`], spec 011 FR32's covering rule): the process the
//! build started stays pristine (it imports nothing and runs no initializer) and forks the process
//! serving the requests ([`serve_requests`]), which hands such a request back to it; before forking
//! another for it, the pristine process builds the parts of its import closure that packs hold
//! (spec 017 DEC-9: pure data), which that process and every later one take instead of building
//! them.
//!
//! `lean --lake-worker <MiB>`: past that much anonymous memory (every run's imported environment
//! stays, `leakEnv`) the worker says so in its answer (`"retire": true`) and ends after it.
//!
//! The protocol, on the worker's standard input and output: once set up, the worker writes the line
//! `ready`; then a request is one JSON line
//! `{"id": N, "argv": [ARG, ...], "cwd": DIR, "env": [[NAME, VALUE], ...]}` (`argv` without the
//! program's name); its answer one JSON line
//! `{"id": N, "exit": CODE, "stdout": LEN, "stderr": LEN, "retire": BOOL, "inits": [MODULE, ...], "peak": KIB}`
//! (`inits`: the modules whose initializers ran in the worker, spec 011 FR32, with which the build
//! gives a module a worker whose modules its imports cover; `peak`: the most memory the run's child
//! held, its `VmHWM`, the worker's imports it used included) followed by the standard output's
//! `LEN` bytes and the standard error's, or
//! `{"id": N, "declined": WHY}`, and the build runs `lean` itself. Declined: a request whose `env`
//! names a variable the worker's environment (the build's, from when the build started it) holds
//! otherwise (the runtime read `LEAN_PATH` once, at its setup), and a command line with an option
//! that changes the process rather than the run ([`crate::worker_decline::PROCESS_WIDE`]: plugins and dynamic libraries
//! stay loaded, the thread stack is the process's) or whose setup file (`--setup FILE`, which Lake
//! passes the plugins and dynamic libraries in) loads some ([`crate::worker_decline::declined`]),
//! and a run whose child died of a signal (the build runs the module again in a `lean` of its own,
//! which reports it). A run that ends its process (`IO.Process.exit`) ends its child, whose exit
//! code is the answer's. The worker ends at the end of its input.

use serde_json::{Value as Json, json};
use std::io::{BufRead, Read, Seek, Write};
use std::os::fd::AsFd;

/// `lean --lake-worker`.
pub const FLAG: &str = "--lake-worker";

/// `lean --lake-worker`; returns the exit code.
pub fn main() -> i32 {
    // spec 044: modules as sessions of this process, its builtin initialization's cells global
    let sessions = slean_base::env::tune::<u32>("lake-worker-sessions").unwrap_or(0);
    if sessions > 0 {
        slean_rt::session::enable();
        slean_ir::interp::disable_jit();
        slean_ir::abi::set_session_hooks(slean_ir::abi::SessionHooks {
            id: slean_rt::session::bound_session_id,
            hold: slean_rt::session::hold,
        });
    }
    // spec 011 FR32: each request's import in this process
    slean_olean_abi::reader::share_regions();
    // Native code of the packages, as the frontend loads it (spec 015 FR4), and what `lean` sets up
    // before its shell (the kernel's speculative checks among it), before the setup: the children
    // inherit them.
    crate::aot::set_up();
    slean_frontend::set_up_shell();
    // Each run returns its exit code here instead of ending the process (`lean` ends at the end of
    // its shell without collecting its garbage).
    slean_lean::meta_match::shell::return_at_the_end();
    if let Err(e) = slean_rt::startup::init_fork_server() {
        eprintln!("lean {FLAG}: {e}");
        return 1;
    }
    // spec 042 FR2: the worker's imports validate their files on its own thread, as the zygote's:
    // threads would outlive them and refuse every later fork.
    slean_olean::prevalidate::disable();
    // The requests read and the answers written through descriptors of their own, not Rust's
    // standard streams, whose locks a child would inherit held.
    let (Ok(input), Ok(output)) = (
        std::io::stdin().as_fd().try_clone_to_owned(),
        std::io::stdout().as_fd().try_clone_to_owned(),
    ) else {
        return 1;
    };
    let mut out = std::fs::File::from(output);
    if sessions > 0 {
        // spec 044 FR2: the builtin initialization done before its cells become global: the
        // builtin tables' parked entries (spec 017 FR24), which their first reader would otherwise
        // insert into one session's copy only
        slean_lean::env::keyed_decls_attribute::flush_all_pending();
        slean_lean::env::lazy_import::keep_pristine();
        // spec 044 FR3: a worker thread drops its caches when it moves to another session's tasks
        slean_rt::session::on_session_switch(vec![
            slean_lean::session::reset_thread,
            slean_rt::task::run_idle_hooks,
        ]);
        let global = slean_rt::session::freeze();
        slean_base::logln!("lake-worker", "sessions: {global} global cells");
        if writeln!(out, "ready").is_err() {
            return 1;
        }
        return serve_sessions(&input, &mut out, sessions as usize);
    }
    if writeln!(out, "ready").is_err() {
        return 1;
    }
    // The pristine process: each process serving the requests is forked from here, the first
    // with no request, a later one for the request the previous one handed back.
    let mut pending: Option<String> = None;
    loop {
        if let Some(file) = pending.as_deref().and_then(request_file) {
            let _ = slean_lean::env::pack_read::preload_file(&file);
        }
        let Ok((back, handed)) = nix::unistd::pipe2(nix::fcntl::OFlag::O_CLOEXEC) else {
            return 1;
        };
        let pid = match slean_rt::task::fork_runtime() {
            Ok(pid) => pid,
            Err(e) => {
                eprintln!("lean {FLAG}: {e}");
                return 1;
            }
        };
        if pid == 0 {
            drop(back);
            std::process::exit(serve_requests(&input, &out, pending.take(), handed));
        }
        drop(handed);
        let mut line = String::new();
        let _ = std::fs::File::from(back).read_to_string(&mut line);
        let status = wait(pid);
        if line.is_empty() {
            // It ended (the end of the input, its memory budget, a broken stream): so does the
            // worker.
            return match status {
                Ok(nix::sys::wait::WaitStatus::Exited(_, code)) => code,
                _ => 1,
            };
        }
        pending = Some(line);
    }
}

/// In a process forked from the pristine one: the requests, from `pending` (one handed back by
/// the previous process) then the worker's input, each answered on `out`; one this process's
/// imports keep from running ([`foreign`]) is handed back on `handed` and the process ends.
/// Returns the exit code.
fn serve_requests(
    input: &std::os::fd::OwnedFd,
    out: &std::fs::File,
    pending: Option<String>,
    handed: std::os::fd::OwnedFd,
) -> i32 {
    // Ended with the pristine process.
    let _ = nix::sys::prctl::set_pdeathsig(nix::sys::signal::Signal::SIGKILL);
    let (Ok(input), Ok(mut out)) = (input.try_clone(), out.try_clone()) else {
        return 1;
    };
    let mut handed = Some(std::fs::File::from(handed));
    let input = std::io::BufReader::new(std::fs::File::from(input));
    // The request handed back to the pristine process, which this process is for: not handed back
    // again.
    let handed_back = pending.clone();
    let lines = pending.map(Ok).into_iter().chain(input.lines());
    for line in lines {
        let Ok(line) = line else {
            return 1;
        };
        let (id, answer) = match serde_json::from_str::<Json>(&line) {
            Ok(req) => {
                let id = req.get("id").cloned().unwrap_or(Json::Null);
                let at = command_line(&req);
                let closure = at
                    .as_ref()
                    .and_then(|(argv, cwd)| crate::worker_decline::import_closure(argv, cwd));
                let declined = at
                    .as_ref()
                    .and_then(|(argv, cwd)| crate::worker_decline::declined(argv, cwd));
                let file = at
                    .as_ref()
                    .and_then(|(argv, _)| argv.iter().find(|a| a.ends_with(".lean")).cloned())
                    .unwrap_or_default();
                match (&declined, foreign(closure.as_ref())) {
                    (None, Some(lacked)) => {
                        slean_base::logln!("lake-worker", "restart {file} {lacked}");
                        // The pristine process forks a process anew for it.
                        if let Some(mut h) = handed.take()
                            && h.write_all(line.as_bytes()).is_ok()
                        {
                            return 0;
                        }
                        (id, Err("the worker's pristine process is gone".to_string()))
                    }
                    _ => match serve(&req) {
                        // A run that could not be forked because this process's import started
                        // threads (a cold region cache filled from the toolchain's `.slean`
                        // files: slean-db's decoding threads, the filling workers, spec 017
                        // FR28) goes back to the pristine process, which forks a process anew
                        // for it, single-threaded, its import of the same modules a warm one:
                        // this process could fork no other run of the build (157 of a cold
                        // batteries build's 188 runs declined, each then a `lean` of its own).
                        Err(why)
                            if slean_rt::task::fork_refused_for_threads(&why)
                                && handed_back.as_deref() != Some(line.as_str()) =>
                        {
                            slean_base::logln!("lake-worker", "restart {file} {why}");
                            if let Some(mut h) = handed.take()
                                && h.write_all(line.as_bytes()).is_ok()
                            {
                                return 0;
                            }
                            (id, Err("the worker's pristine process is gone".to_string()))
                        }
                        answer => {
                            match &answer {
                                Ok(_) => slean_base::logln!("lake-worker", "run {file}"),
                                Err(why) => {
                                    slean_base::logln!("lake-worker", "decline {file} {why}")
                                }
                            }
                            (id, answer)
                        }
                    },
                }
            }
            Err(e) => (Json::Null, Err(format!("not a request: {e}"))),
        };
        // Every run's imported environment stays (`leakEnv`): past its memory budget the worker
        // says so in its answer and ends after it, and the build starts another.
        let retire = answer.is_ok() && anon_rss_mib().is_some_and(|m| m > rss_budget_mib());
        let written = match answer {
            // `inits`: the modules whose initializers ran in this worker (spec 011 FR32), with which
            // the build gives a module a worker whose modules its imports cover (spec 031 FR66).
            Ok(ran) => writeln!(
                out,
                "{}",
                json!({"id": id, "exit": ran.exit, "stdout": ran.stdout.len(), "stderr": ran.stderr.len(), "retire": retire, "peak": ran.peak_kib,
                    "inits": slean_lean::compiler_ir::compiler::init_attr::initialized_modules()})
            )
            .and_then(|()| out.write_all(&ran.stdout))
            .and_then(|()| out.write_all(&ran.stderr)),
            Err(why) => writeln!(out, "{}", json!({"id": id, "declined": why})),
        };
        if written.is_err() {
            return 1;
        }
        if retire {
            return 0;
        }
    }
    0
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
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    let out = Arc::new(Mutex::new(out));
    let running = Arc::new((Mutex::new(0usize), Condvar::new()));
    let retiring = Arc::new(AtomicBool::new(false));
    let answer = |out: &Mutex<std::fs::File>,
                  id: &Json,
                  answer: Result<Ran, String>,
                  retire: bool| {
        let mut out = out.lock().unwrap_or_else(|e| e.into_inner());
        let written = match answer {
            Ok(ran) => writeln!(
                out,
                "{}",
                json!({"id": id, "exit": ran.exit, "stdout": ran.stdout.len(), "stderr": ran.stderr.len(), "retire": retire, "peak": ran.peak_kib, "inits": []})
            )
            .and_then(|()| out.write_all(&ran.stdout))
            .and_then(|()| out.write_all(&ran.stderr)),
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
    for pair in req.get("env").and_then(Json::as_array).ok_or("no env")? {
        let pair = strings(Some(pair)).ok_or("a malformed variable")?;
        let [name, value] = &pair[..] else {
            return Err("a malformed variable".into());
        };
        if std::env::var_os(name).as_deref() != Some(std::ffi::OsStr::new(value)) {
            return Err(format!("{name} differs from the worker's"));
        }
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
    let null = std::fs::File::open("/dev/null").map_err(|e| format!("/dev/null: {e}"))?;
    let dup = |f: &std::fs::File| f.try_clone().map(std::os::fd::OwnedFd::from);
    for (i, f) in [(0, &null), (1, &out), (2, &err)] {
        dup(f)
            .and_then(|fd| session.capture(i, fd))
            .map_err(|e| format!("the session's streams: {e}"))?;
    }
    let s = session.clone();
    let run = slean_rt::init::spawn_lean_thread(Some("session"), move || {
        let ended = s.run(|| slean_rt::startup::run_shell(&argv));
        // as the end of `lean` waits for its tasks (`lean_finalize_task_manager`)
        if !s.wait_tasks(std::time::Duration::from_secs(600)) {
            slean_base::logln!("lake-worker", "a session's tasks outlived it by 600 s");
        }
        s.flush_streams();
        ended
    })
    .map_err(|e| format!("the session's thread: {e}"))?
    .join()
    .map_err(|_| "the session's thread died".to_string())?;
    // spec 044 OQ2: the session's `[init]` values go with it, once no task of it is left to read
    // them
    if session.wait_tasks(std::time::Duration::ZERO) {
        slean_ir::interp::forget_session(session.id());
    }
    drop(session);
    let exit = match run {
        Ok(code) => code,
        Err(slean_rt::session::Ended::Exit(code)) => code,
        Err(slean_rt::session::Ended::Panic(msg)) => {
            let _ = writeln!(err, "{msg}");
            1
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
    })
}

/// What keeps a run importing the package modules `closure` (its setup file's `importArts`) from
/// running in this worker: a module whose initializers an earlier run ran here that it does not
/// import (spec 011 FR32, slean-lean's `foreign_inits`), which would leave the process with more
/// than its own imports' initializers' effects, unlike a fresh `lean` running it (a module whose
/// imports lack Mathlib.Tactic.SetLike saw Aesop's `SetLike` rule set, which an earlier run's
/// import of that module declared, and failed on its simp extension). A run whose imports are
/// unknown (no setup file) runs only where no initializer ran (`?`).
fn foreign(closure: Option<&std::collections::BTreeSet<String>>) -> Option<String> {
    let foreign = slean_lean::compiler_ir::compiler::init_attr::foreign_inits;
    match closure {
        Some(closure) => foreign(&|m| closure.contains(m)),
        None => foreign(&|_| false).map(|_| "?".to_string()),
    }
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

/// The module file a request runs `lean` on (its command line's `.lean` file, in its directory).
fn request_file(line: &str) -> Option<std::path::PathBuf> {
    let req = serde_json::from_str::<Json>(line).ok()?;
    let (argv, cwd) = command_line(&req)?;
    let file = argv.iter().find(|a| a.ends_with(".lean"))?;
    Some(cwd.join(file))
}

/// The anonymous memory the worker holds, in MiB (`RssAnon` of /proc/self/status).
fn anon_rss_mib() -> Option<u64> {
    status_kib("RssAnon").map(|kib| kib / 1024)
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

/// Runs the request `req` here; `Err` declines it.
fn serve(req: &Json) -> Result<Ran, String> {
    let strings = |v: Option<&Json>| -> Option<Vec<String>> {
        v?.as_array()?
            .iter()
            .map(|a| a.as_str().map(String::from))
            .collect()
    };
    let argv = strings(req.get("argv")).ok_or("no argv")?;
    let cwd = req.get("cwd").and_then(Json::as_str).ok_or("no cwd")?;
    for pair in req.get("env").and_then(Json::as_array).ok_or("no env")? {
        let pair = strings(Some(pair)).ok_or("a malformed variable")?;
        let [name, value] = &pair[..] else {
            return Err("a malformed variable".into());
        };
        if std::env::var_os(name).as_deref() != Some(std::ffi::OsStr::new(value)) {
            return Err(format!("{name} differs from the worker's"));
        }
    }
    if let Some(why) = crate::worker_decline::declined(&argv, std::path::Path::new(cwd)) {
        return Err(why);
    }
    let capture = |name: &str| {
        nix::sys::memfd::memfd_create(name, nix::sys::memfd::MFdFlags::MFD_CLOEXEC)
            .map(std::fs::File::from)
            .map_err(|e| format!("memfd_create: {e}"))
    };
    let (mut out, mut err, mut peak) = (capture("stdout")?, capture("stderr")?, capture("peak")?);
    let null = std::fs::File::open("/dev/null").map_err(|e| format!("/dev/null: {e}"))?;
    // The run's own import (not one the worker froze), saved by its child for the worker.
    static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let import = std::env::temp_dir().join(format!(
        "slean-lake-worker-import-{}-{}.olean",
        std::process::id(),
        RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    let _ = std::fs::remove_file(&import);
    // The run's import, learned from a probe of the run (which ends at it) and made here, frozen
    // (the file removed): the run takes it, and so do the later runs importing it.
    let pid = slean_rt::task::fork_runtime()?;
    if pid == 0 {
        std::process::exit(probe_child(argv.clone(), cwd, &null, import.clone()));
    }
    let _ = wait(pid);
    if import.exists() {
        crate::worker_zygote::preload(&import);
    }
    let pid = slean_rt::task::fork_runtime()?;
    if pid == 0 {
        // The run's child: never returns to the worker's loop.
        std::process::exit(run_child(argv, cwd, &null, &out, &err, &peak, import));
    }
    let status = wait(pid);
    // An import the run made itself (the probe's ended otherwise), made here too.
    if import.exists() {
        crate::worker_zygote::preload(&import);
    }
    let exit = match status {
        Ok(nix::sys::wait::WaitStatus::Exited(_, code)) => code,
        Ok(nix::sys::wait::WaitStatus::Signaled(_, sig, _)) => {
            return Err(format!("the run died of {sig}"));
        }
        Ok(other) => return Err(format!("the run ended as {other:?}")),
        Err(e) => return Err(format!("waitpid: {e}")),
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
        peak_kib: String::from_utf8_lossy(&read(&mut peak)?)
            .trim()
            .parse()
            .unwrap_or(0),
    })
}

/// The status of the worker's child `pid`, once it ended.
fn wait(pid: i32) -> nix::Result<nix::sys::wait::WaitStatus> {
    let pid = nix::unistd::Pid::from_raw(pid);
    loop {
        match nix::sys::wait::waitpid(pid, None) {
            Err(nix::errno::Errno::EINTR) => continue,
            r => return r,
        }
    }
}

/// A child's start: ended with the worker (as the zygote's workers end with the zygote), no
/// standard input, its output into `out` and `err`, in `cwd`, and `argv` as `lean` takes it
/// (spec 017 DEC-8: `--no-proof-cache` before Lean's option parsing), with initializers running
/// when importing (the worker's own imports, through `withImporting`, turned them off at their
/// end); `None` when its streams or directory could not be set.
fn child_start(
    argv: Vec<String>,
    cwd: &str,
    null: &std::fs::File,
    out: &std::fs::File,
    err: &std::fs::File,
) -> Option<Vec<String>> {
    let _ = nix::sys::prctl::set_pdeathsig(nix::sys::signal::Signal::SIGKILL);
    if nix::unistd::dup2_stdin(null).is_err()
        || nix::unistd::dup2_stdout(out).is_err()
        || nix::unistd::dup2_stderr(err).is_err()
        || std::env::set_current_dir(cwd).is_err()
    {
        return None;
    }
    let argv = argv
        .into_iter()
        .filter(|a| {
            let off = a == "--no-proof-cache";
            if off {
                slean_lean::elab::proof_cache::disable();
            }
            !off
        })
        .collect();
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    Some(argv)
}

/// In a run's probe: `lean argv` in `cwd` up to its first import, whose arguments it saves to
/// `import` (none when the worker cannot make it) before ending, silent; returns the exit code of a
/// run that imports nothing.
fn probe_child(
    argv: Vec<String>,
    cwd: &str,
    null: &std::fs::File,
    import: std::path::PathBuf,
) -> i32 {
    let Some(argv) = child_start(argv, cwd, null, null, null) else {
        return 125;
    };
    slean_lean::elab::import::set_import_probe(Box::new(move |args| {
        if let Some(args) = args {
            crate::worker_zygote::save_import(&import, args);
        }
        std::process::exit(0);
    }));
    slean_rt::startup::run_shell(&argv)
}

/// In a run's child: `lean argv` in `cwd`, with no standard input and its output into `out` and
/// `err`, an import it makes itself (one the worker did not freeze) saved to `import` for the
/// worker, and the most memory it held written to `peak` at its end; returns its exit code.
fn run_child(
    argv: Vec<String>,
    cwd: &str,
    null: &std::fs::File,
    out: &std::fs::File,
    err: &std::fs::File,
    mut peak: &std::fs::File,
    import: std::path::PathBuf,
) -> i32 {
    let Some(argv) = child_start(argv, cwd, null, out, err) else {
        return 125;
    };
    slean_lean::elab::import::set_preload_hook(Box::new(move |args| {
        crate::worker_zygote::save_import(&import, args);
    }));
    let exit = slean_rt::startup::run_shell(&argv);
    // The background saves of the library-search index, as `lean` writes them after its main.
    slean_lean::meta::exact_index::finish_saves();
    // What the run wrote is in the C library's buffers of its streams: into the run's files.
    slean_rt::io::flush_std_streams();
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    if let Some(kib) = status_kib("VmHWM") {
        let _ = write!(peak, "{kib}");
    }
    exit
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
