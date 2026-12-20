//! spec 044 FR23: the session server, which runs `lean FILE.lean` runs and the language server's
//! file workers as sessions of one long-lived process (spec 044 FR1 to FR5), on Linux with slean's
//! runtime; elsewhere every `lean` runs by itself. Nothing is forked: what a run's elaboration
//! changes ends with its session, as with a `lean` of its own.
//!
//! The server, `lean --slean-session-server <socket> [--idle <seconds>]`, sets Lean's runtime up
//! once, as a lake worker does ([`crate::lake_worker::set_up`]), writes `ready` on its standard
//! output and serves its socket. A client listens on a socket of its own and sends one JSON line,
//! `{"args": [ARG, ...], "cwd": DIR, "sock": PATH}` (`args` without the program's name). The server
//! answers `{"pid": N}` once the run's session starts, connects to the client's socket twice (the
//! session's standard input and output on the first connection, tagged `o`, its standard error on
//! the second, tagged `e`), and answers `{"code": N, "user_us": N, "sys_us": N, "maxrss_kb": N}`
//! once the session ended; or `{"declined": WHY}` before anything, and the client runs by itself.
//! A client whose connection closes (the language server killed its worker) cancels its session
//! (FR9). `{"shutdown": true}` ends the server once its sessions did.
//!
//! A run of a file (one of its arguments a `.lean` file) asks the server of its environment
//! ([`client`]): its socket is named after the `lean` binary (path, size and modification time),
//! the directory and the environment (every variable but the shell's `PWD`, `OLDPWD`, `SHLVL` and
//! `_`; and `SLEAN_INTERNAL_NATIVE_IMPORTS`, spec 015 FR21: a session runs no package's native
//! code, as in a lake worker), so a run only ever runs in a server its own command would have
//! started. An environment's first run runs by itself while its server starts beside it (one start
//! at a time); at most [`MAX_SERVERS`] live in a user's runtime directory, and
//! a server ends after [`IDLE_S`] seconds without a run. The language server starts one for its
//! workers ([`ENV`]), which ends with it. Declined, and run by the client itself: an option that
//! changes the process, plugins or dynamic libraries (on the command line or through the setup
//! file: native code with globals of its own, FR12), `--no-proof-cache`, and any run once the
//! server holds more than its memory budget (it then ends when its sessions did).

use nix::poll::{PollFd, PollFlags, PollTimeout, poll};
use serde_json::{Value as Json, json};
use std::io::{BufRead, BufReader, Read, Write};
use std::os::fd::AsFd;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// `lean --slean-session-server <socket> [--idle <seconds>]`.
pub const FLAG: &str = "--slean-session-server";

/// `--idle <seconds>`: a server started by a run, kept while it is used; without it, the server
/// ends with the process that started it (the language server).
pub const IDLE_FLAG: &str = "--idle";

/// `--warm <file>`: a server started beside an environment's first run imports what that run's
/// file imports once set up ([`warm_up`]), so that the environment's next run finds its imports
/// built.
pub const WARM_FLAG: &str = "--warm";

/// spec 042 FR8: whether the process's arguments (its program name first) start the language
/// server's session server: [`FLAG`] and a socket, without [`IDLE_FLAG`] (a server started by a
/// run has it).
pub fn language_servers(args: &[std::ffi::OsString]) -> bool {
    matches!(args, [_, flag, _socket] if flag == FLAG)
}

/// The variable that makes `lean --worker` ask the session server of its socket for its run: the
/// language server gives it to its workers.
pub const ENV: &str = "SLEAN_INTERNAL_SESSION_SERVER";

/// The variable that makes a `lean` run by itself what it would ask the session server for.
pub const OFF: &str = "SLEAN_INTERNAL_NO_SESSION_SERVER";

/// spec 015 FR21: the variable naming a run's native imports, which no session links (no
/// package's native code runs in a process of sessions: its `[init]` values and module
/// initialization flags are process-wide), so it names no server.
const NATIVE_IMPORTS: &str = "SLEAN_INTERNAL_NATIVE_IMPORTS";

/// Seconds a server started by a run is kept without a run.
pub const IDLE_S: u64 = 1800;

/// The most servers a user's runtime directory keeps at once (each holds the packs' parts its runs
/// import, gigabytes for Mathlib's): a run of another environment ends the one used longest ago,
/// once it ran nothing for [`EVICT_IDLE`]; with none such, the run runs by itself.
pub const MAX_SERVERS: usize = 2;

/// How long a server was sent no run before another one's start may end it.
pub const EVICT_IDLE: Duration = Duration::from_secs(60);

/// How long a session whose client is gone has to end once interrupted (spec 044 FR9) before its
/// server stops taking runs and ends with the other sessions, stopping it: compiled code (an
/// `#eval` loop) checks no interrupt.
pub const ORPHAN_GRACE: Duration = Duration::from_secs(5);

/// spec 044 FR17: the import bases a server started by a run keeps (one environment's runs, most of
/// one or two headers), and the language server's (its files' headers).
const RUN_BASES: usize = 2;
const LANGUAGE_SERVER_BASES: usize = 8;

/// How recent an environment's last run must be for a run of it to start its server
/// ([`seen_recently`]).
pub const SEEN: Duration = Duration::from_secs(IDLE_S);

// ----- the server -----

/// `lean --slean-session-server <socket> [--idle <seconds>]`; returns the exit code.
pub fn main(args: &[String]) -> i32 {
    let (socket, idle, warm) = match args {
        [socket] => (socket, None, None),
        [socket, flag, secs, rest @ ..] if flag == IDLE_FLAG && secs.parse::<u64>().is_ok() => {
            let warm = match rest {
                [] => None,
                [w, file] if w == WARM_FLAG => Some(PathBuf::from(file)),
                _ => {
                    eprintln!(
                        "usage: lean {FLAG} <socket> [{IDLE_FLAG} <seconds> [{WARM_FLAG} <file>]]"
                    );
                    return 2;
                }
            };
            (socket, secs.parse().ok().map(Duration::from_secs), warm)
        }
        _ => {
            eprintln!("usage: lean {FLAG} <socket> [{IDLE_FLAG} <seconds> [{WARM_FLAG} <file>]]");
            return 2;
        }
    };
    match serve(Path::new(socket), idle, warm) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("slean session server: {e}");
            1
        }
    }
}

/// What the server's connections share.
struct Server {
    /// The sessions running.
    running: AtomicUsize,
    /// Those of them whose client is gone and which did not end when interrupted
    /// ([`ORPHAN_GRACE`]): the process's end stops them.
    orphans: AtomicUsize,
    /// When a session last started or ended.
    active: Mutex<Instant>,
    /// Past the memory budget, or asked to shut down: no session starts any more.
    closing: AtomicBool,
    /// Its socket.
    socket: PathBuf,
    /// Its socket file's identity ([`file_id`]): whether the name is still its own.
    socket_id: FileId,
}

impl Server {
    /// Takes no more runs: its socket goes at once, so that no client asks it again and a
    /// runtime directory's count of live servers ([`MAX_SERVERS`]) leaves it out while its last
    /// sessions end.
    fn close(&self) {
        self.closing.store(true, Ordering::Release);
        self.remove_socket();
    }

    /// Removes its socket file, unless the name is another server's since (that server's runs
    /// would find none, and start a third).
    fn remove_socket(&self) {
        if file_id(&self.socket) == Some(self.socket_id) {
            let _ = std::fs::remove_file(&self.socket);
        }
    }
}

/// A file's device, inode and change time: a socket file's identity, its name being reused.
type FileId = (u64, u64, i64, i64);

/// The identity of the file at `path`.
fn file_id(path: &Path) -> Option<FileId> {
    use std::os::unix::fs::MetadataExt;
    let m = std::fs::metadata(path).ok()?;
    Some((m.dev(), m.ino(), m.ctime(), m.ctime_nsec()))
}

/// Binds `socket` for a new server, unless a live server holds it (`None`: that one takes the
/// runs); a socket file nothing listens on is replaced. Under the socket's bind lock, so that of
/// two servers started at once one binds and the other finds it. A server took the name of a live
/// one, which then ran on unreachable: a checker's runs started about 95 servers of one environment
/// at once.
fn bind_own(socket: &Path) -> Result<Option<(UnixListener, FileId)>, String> {
    let at = |e: std::io::Error| format!("{}: {e}", socket.display());
    let lock = std::fs::File::create(socket.with_extension("bind")).map_err(at)?;
    let _held = nix::fcntl::Flock::lock(lock, nix::fcntl::FlockArg::LockExclusive)
        .map_err(|(_, e)| at(e.into()))?;
    let listener = match UnixListener::bind(socket) {
        Ok(l) => l,
        Err(e) if e.kind() == std::io::ErrorKind::AddrInUse => {
            if UnixStream::connect(socket).is_ok() {
                return Ok(None);
            }
            let _ = std::fs::remove_file(socket);
            UnixListener::bind(socket).map_err(at)?
        }
        Err(e) => return Err(at(e)),
    };
    let id = file_id(socket).ok_or_else(|| format!("{}: gone once bound", socket.display()))?;
    Ok(Some((listener, id)))
}

/// A connection the server accepted, counted among its running ones from its accept until it was
/// answered: the server does not end under a client whose request it has not read yet (an idle
/// or closing server's `exit` ended a run just accepted).
struct Counted(Arc<Server>);

impl Counted {
    fn new(server: Arc<Server>) -> Self {
        server.running.fetch_add(1, Ordering::AcqRel);
        Counted(server)
    }
}

impl Drop for Counted {
    fn drop(&mut self) {
        self.0.running.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Whether `server` ends now: no connection running but its orphans ([`Server::orphans`]), and
/// it is closing, or idle for `idle`, or (without one) the process `parent` that started it is
/// gone.
fn ends(server: &Server, idle: Option<Duration>, parent: nix::unistd::Pid) -> bool {
    if server.running.load(Ordering::Acquire) > server.orphans.load(Ordering::Acquire) {
        return false;
    }
    server.closing.load(Ordering::Acquire)
        || match idle {
            Some(idle) => lock(&server.active).elapsed() > idle,
            None => nix::unistd::getppid() != parent,
        }
}

/// Serves `socket` until the server is idle for `idle` (`None`: until the process that started it
/// is gone), or closing with no session left; once set up, imports what `warm`'s file imports
/// ([`warm_up`]) beside its runs.
fn serve(socket: &Path, idle: Option<Duration>, warm: Option<PathBuf>) -> Result<(), String> {
    let parent = nix::unistd::getppid();
    // The open files a run may hold are the server's limit, which outlives the shell that started
    // it (perf-db: a server started under `ulimit -n 256` kept it for every later run): the soft
    // limit raised to the hard one, at most 65,536.
    {
        use nix::sys::resource::{Resource, getrlimit, setrlimit};
        if let Ok((soft, hard)) = getrlimit(Resource::RLIMIT_NOFILE) {
            let want = hard.min(65_536);
            if soft < want {
                let _ = setrlimit(Resource::RLIMIT_NOFILE, want, hard);
            }
        }
    }
    // Bound before the set-up, which runs takes seconds on a loaded machine: from now on a run of
    // another environment counts this server among the directory's (`MAX_SERVERS`), and a run of
    // this one waits in the socket's backlog for the set-up to end.
    let Some((listener, socket_id)) = bind_own(socket)? else {
        // Another server of the environment listens: it takes the runs (the run that started this
        // one asks it).
        std::process::exit(0)
    };
    {
        let mut out = std::io::stdout().lock();
        let _ = writeln!(out, "bound");
        let _ = out.flush();
    }
    let global = crate::lake_worker::set_up()?;
    slean_base::logln!("session-server", "sessions: {global} global cells");
    // spec 044 FR17: a server's sessions import the same headers again (a user's reruns, a
    // benchmark's rounds, the language server's files): it keeps bases, which lake workers, each
    // session importing another module's header, do not
    slean_lean::env::session_base::keep_bases(if idle.is_some() {
        RUN_BASES
    } else {
        LANGUAGE_SERVER_BASES
    });
    let server = Arc::new(Server {
        running: AtomicUsize::new(0),
        orphans: AtomicUsize::new(0),
        active: Mutex::new(Instant::now()),
        closing: AtomicBool::new(false),
        socket: socket.to_path_buf(),
        socket_id,
    });
    {
        let mut out = std::io::stdout().lock();
        let _ = writeln!(out, "ready");
        let _ = out.flush();
    }
    if let Some(file) = warm {
        let counted = Counted::new(server.clone());
        let _ = std::thread::Builder::new()
            .name("session-warm".into())
            .spawn(move || warm_up(&file, counted));
    }
    loop {
        let mut fds = [PollFd::new(listener.as_fd(), PollFlags::POLLIN)];
        let accept = matches!(poll(&mut fds, PollTimeout::from(1000u16)), Ok(n) if n > 0);
        if accept && let Ok((conn, _)) = listener.accept() {
            // counted before its thread reads its request
            let counted = Counted::new(server.clone());
            let _ = std::thread::Builder::new()
                .name("session-client".into())
                .spawn(move || serve_client(conn, counted));
        }
        // the sessions whose client is gone and which went on once interrupted are no reason
        // to stay: they end with the process
        if ends(&server, idle, parent) {
            if server.orphans.load(Ordering::Acquire) > 0 {
                // their threads still run: no exit handler may race them
                slean_rt::io::force_exit(0);
            }
            break;
        }
    }
    // (a closing server removed its socket already, whose name a server started since may hold)
    server.remove_socket();
    // The sessions' threads and tasks are done; the process ends without collecting its heap.
    std::process::exit(0)
}

/// Imports what `file` imports, as a session of its own whose output goes nowhere: `file`'s header
/// (`parseImports'`'s, `header_len`) copied alone to a directory of its own and run, so that the
/// parts of the packs it imports are built and kept for the server's later runs (a package
/// pack's, the Lean core's: seconds a run, the server's first run of an environment otherwise
/// paid them). It begins once the run that started the server ended ([`starter_ended`]), which
/// imports the same modules meanwhile: both imports at once held twice the memory (the canary's
/// whole-tree measure of big-proof, +55%). Counted among the server's running connections
/// (`counted`) while it waits and runs. Nothing when the file cannot be read or its header does
/// not parse.
fn warm_up(file: &Path, counted: Counted) {
    starter_ended();
    let Some(name) = file.file_name() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-warm-{}", std::process::id()));
    if std::fs::create_dir_all(&dir).is_err() {
        return;
    }
    let copy = dir.join(name);
    let session = slean_rt::session::Session::new();
    let null = std::fs::File::options()
        .read(true)
        .write(true)
        .open("/dev/null");
    let captured = null.is_ok_and(|null| {
        (0..3).all(|i| {
            null.try_clone()
                .map(std::os::fd::OwnedFd::from)
                .and_then(|fd| session.capture(i, fd))
                .is_ok()
        })
    });
    if captured {
        let file = file.to_path_buf();
        let _ = crate::lake_worker::run_session(&session, move || {
            slean_lean::env::session_base::walk_at_offer();
            let text = std::fs::read_to_string(&file).ok()?;
            let n = slean_lean::elab::parse_imports_fast::header_len(&text)?;
            std::fs::write(&copy, &text[..n]).ok()?;
            Some(slean_rt::startup::run_shell(&[copy
                .to_string_lossy()
                .into_owned()]))
        });
    }
    drop(session);
    let _ = std::fs::remove_dir_all(&dir);
    drop(counted);
}

/// Waits until the run that started this server ended: it keeps the reading end of the server's
/// standard output, a pipe, open until it exits ([`start`]). At once when standard output is no
/// pipe.
fn starter_ended() {
    use std::os::unix::fs::FileTypeExt;
    let stdout = std::io::stdout();
    let piped = std::fs::metadata("/proc/self/fd/1").is_ok_and(|m| m.file_type().is_fifo());
    while piped {
        // a pipe's writing end reports an error once its reading end is closed
        let mut fds = [PollFd::new(stdout.as_fd(), PollFlags::empty())];
        match poll(&mut fds, PollTimeout::NONE) {
            Err(nix::errno::Errno::EINTR) => continue,
            Ok(_) if fds[0].revents().is_none_or(|r| r.is_empty()) => continue,
            _ => return,
        }
    }
}

/// Locks `m`, whatever a panic left in it.
fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Writes the JSON line `v` on `conn`.
fn answer(mut conn: &UnixStream, v: Json) {
    let _ = writeln!(conn, "{v}");
    let _ = conn.flush();
}

/// One client's connection: its request, run as a session, or declined.
fn serve_client(conn: UnixStream, counted: Counted) {
    let server = &counted.0;
    let mut line = String::new();
    let Ok(reader) = conn.try_clone() else {
        return;
    };
    if BufReader::new(reader).read_line(&mut line).is_err() {
        return;
    }
    let Ok(req) = serde_json::from_str::<Json>(&line) else {
        return;
    };
    if req.get("shutdown").and_then(Json::as_bool) == Some(true) {
        server.close();
        answer(&conn, json!({"ok": true}));
        return;
    }
    let strings = |v: Option<&Json>| -> Option<Vec<String>> {
        v?.as_array()?
            .iter()
            .map(|a| a.as_str().map(String::from))
            .collect()
    };
    let (Some(args), Some(cwd), Some(sock)) = (
        strings(req.get("args")),
        req.get("cwd").and_then(Json::as_str).map(PathBuf::from),
        req.get("sock").and_then(Json::as_str).map(PathBuf::from),
    ) else {
        answer(&conn, json!({"declined": "a malformed request"}));
        return;
    };
    // spec 044 FR8: the client's environment, for its session (a client that sends none runs
    // in the server's).
    let env: Option<Vec<(String, String)>> = req.get("env").and_then(Json::as_array).map(|vars| {
        vars.iter()
            .filter_map(|kv| {
                let kv = kv.as_array()?;
                Some((
                    kv.first()?.as_str()?.to_string(),
                    kv.get(1)?.as_str()?.to_string(),
                ))
            })
            .collect()
    });
    let declined = if server.closing.load(Ordering::Acquire) {
        Some("the server is closing".to_string())
    } else if !std::fs::metadata(&cwd).is_ok_and(|m| m.is_dir()) {
        Some(format!("{}: not a directory", cwd.display()))
    } else if args.iter().any(|a| a == "--no-proof-cache") {
        // the proof-term cache is the process's to turn off (spec 017 DEC-8)
        Some("--no-proof-cache".to_string())
    } else {
        crate::worker_decline::served(&args, &cwd).err()
    };
    if let Some(why) = declined {
        answer(&conn, json!({"declined": why}));
        return;
    }
    *lock(&server.active) = Instant::now();
    let orphaned = Arc::new(AtomicBool::new(false));
    let status = run(&conn, args, &cwd, env, &sock, server, &orphaned);
    answer(&conn, status);
    *lock(&server.active) = Instant::now();
    if anon_rss_mib().is_some_and(|mib| mib > budget_mib()) {
        server.close();
    }
    if orphaned.load(Ordering::Acquire) {
        server.orphans.fetch_sub(1, Ordering::AcqRel);
    }
}

/// spec 044 FR8: `env` (a client's environment) as `session`'s: its variables set, and the
/// server's others unset, but those that are no session's ([`NOT_A_SESSIONS`]).
fn apply_env(session: &slean_rt::session::Session, env: Vec<(String, String)>) {
    let theirs: std::collections::HashSet<String> = env.iter().map(|(k, _)| k.clone()).collect();
    for (k, _) in std::env::vars_os() {
        if let Ok(k) = k.into_string()
            && !theirs.contains(&k)
            && !NOT_A_SESSIONS.contains(&k.as_str())
        {
            session.unset_env(k);
        }
    }
    session.set_env(env);
}

/// Runs `args` in the directory `cwd` and the client's environment `env` (the server's without
/// one) as a session whose standard streams are the client's socket `sock`, answering its start
/// on `conn`; cancels it when `conn` closes, and when that does not end it within
/// [`ORPHAN_GRACE`], counts it among `server`'s orphans (`orphaned` set) and closes `server`. The
/// answer to send once it ended.
fn run(
    conn: &UnixStream,
    args: Vec<String>,
    cwd: &Path,
    env: Option<Vec<(String, String)>>,
    sock: &Path,
    server: &Arc<Server>,
    orphaned: &Arc<AtomicBool>,
) -> Json {
    let connect = |tag: &[u8]| -> std::io::Result<UnixStream> {
        let mut s = UnixStream::connect(sock)?;
        s.write_all(tag)?;
        Ok(s)
    };
    answer(conn, json!({"pid": std::process::id()}));
    let (Ok(io), Ok(err)) = (connect(b"o"), connect(b"e")) else {
        return json!({"code": 1});
    };
    let session = slean_rt::session::Session::new();
    // spec 044 FR8: the run's directory, its session's own (the threads running its work are in
    // it), whatever the server's
    if let Err(e) = session.set_cwd(cwd) {
        let _ = writeln!(&err, "{}: {e}", cwd.display());
        return json!({"code": 1});
    }
    if let Some(env) = env {
        apply_env(&session, env);
    }
    let dup = |s: &UnixStream| s.try_clone().map(std::os::fd::OwnedFd::from);
    for (i, s) in [(0, &io), (1, &io), (2, &err)] {
        if dup(s).and_then(|fd| session.capture(i, fd)).is_err() {
            return json!({"code": 1});
        }
    }
    // spec 044 FR9: the client gone (its connection closed, or anything sent on it), the session
    // is canceled and its streams shut, which ends a read of its standard input. A session that
    // goes on (compiled code checks no interrupt) is stopped with the process: its server takes no
    // more runs and ends once its other sessions did. A served run killed by a timeout went on
    // using a core while its server lived, and kept the server alive.
    let ended = Arc::new(AtomicBool::new(false));
    let watcher = {
        let (conn, session, ended) = (conn.try_clone(), session.clone(), ended.clone());
        let (io, err) = (io.try_clone(), err.try_clone());
        let (server, orphaned) = (server.clone(), orphaned.clone());
        std::thread::Builder::new()
            .name("session-watch".into())
            .spawn(move || {
                let Ok(conn) = conn else { return };
                while !ended.load(Ordering::Acquire) {
                    let mut fds = [PollFd::new(conn.as_fd(), PollFlags::POLLIN)];
                    match poll(&mut fds, PollTimeout::from(200u16)) {
                        Ok(0) => continue,
                        Err(nix::errno::Errno::EINTR) => continue,
                        _ => {}
                    }
                    if ended.load(Ordering::Acquire) {
                        return;
                    }
                    session.interrupt();
                    for s in [io.as_ref(), err.as_ref()].into_iter().flatten() {
                        let _ = s.shutdown(std::net::Shutdown::Both);
                    }
                    let interrupted = Instant::now();
                    while !ended.load(Ordering::Acquire) {
                        if interrupted.elapsed() >= ORPHAN_GRACE {
                            orphaned.store(true, Ordering::Release);
                            server.orphans.fetch_add(1, Ordering::AcqRel);
                            server.close();
                            return;
                        }
                        std::thread::sleep(Duration::from_millis(50));
                    }
                    return;
                }
            })
            .ok()
    };
    let before = usage();
    let took = Arc::new(AtomicBool::new(false));
    let noted = took.clone();
    let ran = crate::lake_worker::run_session(&session, move || {
        let code = slean_rt::startup::run_shell(&args);
        noted.store(
            slean_lean::env::session_base::took_base(),
            Ordering::Relaxed,
        );
        code
    });
    ended.store(true, Ordering::Release);
    let code = match ran {
        Ok(Ok(code)) | Ok(Err(slean_rt::session::Ended::Exit(code))) => code,
        Ok(Err(slean_rt::session::Ended::Panic(msg))) | Err(msg) => {
            let _ = writeln!(&err, "{msg}");
            1
        }
    };
    drop(session);
    // the client reads both streams to their end
    for s in [&io, &err] {
        let _ = s.shutdown(std::net::Shutdown::Write);
    }
    if let Some(w) = watcher {
        let _ = w.join();
    }
    let after = usage();
    json!({
        "code": code,
        "user_us": after.0.saturating_sub(before.0),
        "sys_us": after.1.saturating_sub(before.1),
        "maxrss_kb": after.2,
        "base": took.load(Ordering::Relaxed),
    })
}

/// The process's user and system time (µs) and its peak resident memory (KiB).
fn usage() -> (i64, i64, i64) {
    match nix::sys::resource::getrusage(nix::sys::resource::UsageWho::RUSAGE_SELF) {
        Ok(u) => {
            let us = |t: nix::sys::time::TimeVal| t.tv_sec() * 1_000_000 + t.tv_usec();
            (us(u.user_time()), us(u.system_time()), u.max_rss())
        }
        Err(_) => (0, 0, 0),
    }
}

/// The anonymous memory the server holds, in MiB (`RssAnon` of /proc/self/status).
fn anon_rss_mib() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let kib: u64 = status
        .lines()
        .find_map(|l| l.strip_prefix("RssAnon:"))?
        .trim()
        .trim_end_matches("kB")
        .trim()
        .parse()
        .ok()?;
    Some(kib / 1024)
}

/// The anonymous memory (MiB) past which the server takes no more runs: a quarter of the
/// machine's memory, at least 4 GiB.
fn budget_mib() -> u64 {
    let total = std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|m| {
            m.lines()
                .find_map(|l| l.strip_prefix("MemTotal:"))?
                .trim()
                .trim_end_matches("kB")
                .trim()
                .parse::<u64>()
                .ok()
        })
        .unwrap_or(16 << 20);
    (total / 1024 / 4).max(4096)
}

// ----- the clients -----

/// `Some(exit code)` once a run of `args` (without the program's name) ran in the session server
/// of its environment; `None` when this process runs it itself (not a file's run, [`OFF`] set, or
/// no server could take it: nothing was read from standard input yet).
pub fn client(args: &[String]) -> Option<i32> {
    if std::env::var_os(OFF).is_some() {
        return None;
    }
    // A file's run: Lake's module runs name the file before their output options.
    if !args.iter().any(|a| a.ends_with(".lean")) {
        return None;
    }
    let cwd = std::env::current_dir().ok()?;
    crate::worker_decline::served(args, &cwd).ok()?;
    let sock = socket_path(&cwd)?;
    if UnixStream::connect(&sock).is_err() {
        // An environment's first run in a while runs by itself, its server starting beside it
        // (the run waits for its socket, not its set-up), so that the next run is served: a
        // benchmark's second round, a build's second module. A later run whose server could not
        // start then (another starting, or no room) starts it and waits for it.
        if !seen_recently(&sock) {
            note_used(&sock);
            let file = args
                .iter()
                .find(|a| a.ends_with(".lean"))
                .map(|f| cwd.join(f));
            let _ = start(&sock, Wait::Bound(file.as_deref()));
            return None;
        }
        start(&sock, Wait::Ready)?;
    }
    note_used(&sock);
    run_in(&sock, args)
}

/// Notes a run of the environment of the server of `sock` (its `.used` file's time): when it was
/// last used, for the cap of [`MAX_SERVERS`], and that a later run may start it.
fn note_used(sock: &Path) {
    if let Ok(f) = std::fs::File::create(sock.with_extension("used")) {
        let _ = f.set_modified(std::time::SystemTime::now());
    }
}

/// Whether a run of the environment of the server of `sock` was noted within [`SEEN`].
fn seen_recently(sock: &Path) -> bool {
    last_used(sock).elapsed().is_ok_and(|e| e < SEEN)
}

/// `lean --worker <rest>` started with the server's socket in [`ENV`] (by the language server):
/// its run in the server, as [`client`]'s; `None` without a server, or when it declined.
pub fn shim(args: &[String]) -> Option<i32> {
    let server = std::env::var_os(ENV)?;
    run_in(Path::new(&server), args)
}

/// Asks the server of `server` to run `args`, relaying this process's standard streams to the
/// session until it ends: its exit code; `None` when the server cannot be reached or declined.
fn run_in(server: &Path, args: &[String]) -> Option<i32> {
    let cwd = std::env::current_dir().ok()?;
    let sock = own_socket_path(server);
    let _ = std::fs::remove_file(&sock);
    let listener = UnixListener::bind(&sock).ok()?;
    let _cleanup = RemoveOnDrop(sock.clone());
    let mut control = UnixStream::connect(server).ok()?;
    // spec 044 FR8: the session's environment is this process's (a variable that is not
    // Unicode is not sent: the session sees the server's).
    let env: Vec<(String, String)> = std::env::vars_os()
        .filter(|(k, _)| !NOT_A_SESSIONS.iter().any(|s| k == s))
        .filter_map(|(k, v)| Some((k.into_string().ok()?, v.into_string().ok()?)))
        .collect();
    let req = json!({
        "args": args,
        "cwd": cwd.to_string_lossy(),
        "env": env,
        "sock": sock.to_string_lossy(),
    });
    writeln!(control, "{req}").ok()?;
    let mut control = BufReader::new(control);
    let mut line = String::new();
    control.read_line(&mut line).ok()?;
    let first: Json = serde_json::from_str(&line).ok()?;
    first.get("pid")?.as_i64()?;
    Some(relay(listener, control))
}

/// The client's socket: next to the server's, named after this process.
fn own_socket_path(server: &Path) -> PathBuf {
    let dir = server.parent().unwrap_or(Path::new("/tmp"));
    dir.join(format!("slean-run-{}.sock", std::process::id()))
}

/// Removes a file when dropped.
struct RemoveOnDrop(PathBuf);

impl Drop for RemoveOnDrop {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// The client's relay: its stdin to the session's first connection, that connection to its
/// stdout, the second to its stderr, until the server tells how the session ended and both
/// connections are drained; the session's exit code.
fn relay(listener: UnixListener, control: BufReader<UnixStream>) -> i32 {
    relay_to(
        listener,
        control,
        &mut std::io::stdout(),
        &mut std::io::stderr(),
        Some(std::io::stdin()),
    )
}

/// [`relay`]'s loop: the session's output written to `out`, its errors to `errors`, its input read
/// from `stdin` (`None`: an empty input).
fn relay_to(
    listener: UnixListener,
    mut control: BufReader<UnixStream>,
    out: &mut dyn Write,
    errors: &mut dyn Write,
    stdin: Option<std::io::Stdin>,
) -> i32 {
    let mut io: Option<UnixStream> = None;
    let mut err: Option<UnixStream> = None;
    // A stream is done once it was accepted and drained, or its reader is gone: a status that
    // came while a stream still waited in the listener's backlog ended the relay without it (its
    // standard error dropped).
    let (mut io_done, mut err_done) = (false, false);
    let mut stdin_open = stdin.is_some();
    let mut status: Option<i32> = None;
    let mut buf = vec![0u8; 1 << 16];
    loop {
        // Done once the session's status is known and its streams are drained (or, below, never
        // came).
        if status.is_some() && io_done && err_done {
            break;
        }
        let mut fds = vec![
            PollFd::new(listener.as_fd(), PollFlags::POLLIN),
            PollFd::new(control.get_ref().as_fd(), PollFlags::POLLIN),
        ];
        let io_at = io.as_ref().map(|s| {
            fds.push(PollFd::new(s.as_fd(), PollFlags::POLLIN));
            fds.len() - 1
        });
        let err_at = err.as_ref().map(|s| {
            fds.push(PollFd::new(s.as_fd(), PollFlags::POLLIN));
            fds.len() - 1
        });
        let stdin_at = match &stdin {
            Some(input) if stdin_open && io.is_some() => {
                fds.push(PollFd::new(input.as_fd(), PollFlags::POLLIN));
                Some(fds.len() - 1)
            }
            _ => None,
        };
        // Once the status is known, the streams get a moment to drain, not forever.
        let timeout = if status.is_some() { 1000u16 } else { 60_000 };
        match poll(&mut fds, PollTimeout::from(timeout)) {
            Ok(0) if status.is_some() => break,
            Ok(_) => {}
            Err(nix::errno::Errno::EINTR) => continue,
            Err(_) => break,
        }
        let ready = |i: usize| fds[i].revents().is_some_and(|r| !r.is_empty());
        let (accept, control_ready) = (ready(0), ready(1));
        let (io_ready, err_ready, stdin_ready) = (
            io_at.is_some_and(ready),
            err_at.is_some_and(ready),
            stdin_at.is_some_and(ready),
        );
        drop(fds);
        if accept && let Ok((mut s, _)) = listener.accept() {
            let mut tag = [0u8; 1];
            if s.read_exact(&mut tag).is_ok() {
                match &tag {
                    b"o" => io = Some(s),
                    b"e" => err = Some(s),
                    _ => {}
                }
            }
        }
        if control_ready {
            let mut line = String::new();
            match control.read_line(&mut line) {
                Ok(0) | Err(_) => {
                    // The server is gone without a status: the session died with it.
                    status.get_or_insert(128 + nix::sys::signal::Signal::SIGKILL as i32);
                }
                Ok(_) => {
                    if let Ok(v) = serde_json::from_str::<Json>(&line) {
                        if let Some(u) = v.get("user_us").and_then(Json::as_i64) {
                            let n = |k: &str| v.get(k).and_then(Json::as_i64).unwrap_or(0);
                            slean_base::logln!(
                                "session-server",
                                "the server used {:.3} s user, {:.3} s system while the run ran, peak {} KB{}",
                                u as f64 / 1e6,
                                n("sys_us") as f64 / 1e6,
                                n("maxrss_kb"),
                                if v.get("base").and_then(Json::as_bool) == Some(true) {
                                    "; its import a kept base"
                                } else {
                                    ""
                                }
                            );
                        }
                        if let Some(c) = v.get("code").and_then(Json::as_i64) {
                            status = Some(c as i32);
                        }
                    }
                }
            }
        }
        if io_ready && let Some(s) = io.as_mut() {
            let drained = match s.read(&mut buf) {
                Ok(0) | Err(_) => true,
                Ok(n) => out.write_all(&buf[..n]).and_then(|_| out.flush()).is_err(),
            };
            if drained {
                io = None;
                io_done = true;
            }
        }
        if err_ready && let Some(s) = err.as_mut() {
            match s.read(&mut buf) {
                Ok(0) | Err(_) => {
                    err = None;
                    err_done = true;
                }
                Ok(n) => {
                    let _ = errors.write_all(&buf[..n]).and_then(|_| errors.flush());
                }
            }
        }
        if stdin_ready && let (Some(s), Some(input)) = (io.as_mut(), stdin.as_ref()) {
            match input.lock().read(&mut buf) {
                Ok(0) | Err(_) => {
                    // The client's stdin ended: so does the session's.
                    stdin_open = false;
                    let _ = s.shutdown(std::net::Shutdown::Write);
                }
                Ok(n) => {
                    if s.write_all(&buf[..n]).is_err() {
                        stdin_open = false;
                    }
                }
            }
        }
    }
    status.unwrap_or(1)
}

/// The server's socket for this process's `lean` binary, directory `cwd` and environment, in the
/// user's runtime directory (`$XDG_RUNTIME_DIR/slean`, else `/tmp/slean-<uid>`, made private).
fn socket_path(cwd: &Path) -> Option<PathBuf> {
    use std::hash::{Hash, Hasher};
    use std::os::unix::fs::DirBuilderExt;
    let private = |dir: &Path| {
        std::fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(dir)
            .ok()
    };
    let uid = nix::unistd::getuid().as_raw();
    let dir = match std::env::var_os("XDG_RUNTIME_DIR") {
        Some(d) => PathBuf::from(d).join("slean"),
        None => PathBuf::from(format!("/tmp/slean-{uid}")),
    };
    private(&dir)?;
    let exe = std::env::current_exe().ok()?.canonicalize().ok()?;
    let meta = std::fs::metadata(&exe).ok()?;
    let name = socket_name(
        &exe,
        meta.len(),
        meta.modified().ok()?,
        cwd,
        std::env::vars_os(),
    );
    // A socket's path holds at most 107 bytes, and a client's socket is named longer beside it: a
    // runtime directory too deep for them falls back to `/tmp`'s.
    if dir.join(&name).as_os_str().len() > 90 {
        let tmp = PathBuf::from(format!("/tmp/slean-{uid}"));
        private(&tmp)?;
        return Some(tmp.join(name));
    }
    Some(dir.join(name))
}

/// The variables a session's environment does not take from its client: the shell's and the one
/// the server sets for every session (spec 015 FR21).
const NOT_A_SESSIONS: [&str; 5] = ["PWD", "OLDPWD", "SHLVL", "_", NATIVE_IMPORTS];

/// The name of the server's socket for the `lean` binary `exe` (its size and modification time)
/// and the environment `env` of a run in `cwd`. spec 044 FR8: a session has its own directory and
/// environment (its client's, [`run_in`]), so one server serves every directory: the directory is
/// not in the name, and a path in it that a variable names ([`keyed_value`]) is named alike in
/// every directory, so that fresh copies of one workspace share a server.
fn socket_name(
    exe: &Path,
    len: u64,
    modified: std::time::SystemTime,
    cwd: &Path,
    env: impl Iterator<Item = (std::ffi::OsString, std::ffi::OsString)>,
) -> String {
    use std::hash::{Hash, Hasher};
    // `DefaultHasher::new` hashes with fixed keys: the same name in every process.
    let mut h = std::collections::hash_map::DefaultHasher::new();
    exe.hash(&mut h);
    len.hash(&mut h);
    modified.hash(&mut h);
    let mut env: Vec<(std::ffi::OsString, std::ffi::OsString)> = env
        .filter(|(k, _)| !NOT_A_SESSIONS.iter().any(|s| k == s))
        .map(|(k, v)| {
            let v = keyed_value(&v, cwd);
            (k, v)
        })
        .collect();
    env.sort();
    env.hash(&mut h);
    format!("session-{:016x}.sock", h.finish())
}

/// spec 044 FR8: the value `v` of a variable as a server's name holds it: each path of it (a
/// `:`-separated list's) that is `cwd` or below it, `cwd` replaced by a marker (a path holds no
/// NUL).
fn keyed_value(v: &std::ffi::OsStr, cwd: &Path) -> std::ffi::OsString {
    use std::os::unix::ffi::{OsStrExt as _, OsStringExt as _};
    let cwd = cwd.as_os_str().as_bytes();
    let mut out = Vec::with_capacity(v.len());
    for (i, part) in v.as_bytes().split(|&b| b == b':').enumerate() {
        if i > 0 {
            out.push(b':');
        }
        match part.strip_prefix(cwd) {
            Some(rest) if !cwd.is_empty() && (rest.is_empty() || rest[0] == b'/') => {
                out.extend_from_slice(b"\0cwd\0");
                out.extend_from_slice(rest);
            }
            _ => out.extend_from_slice(part),
        }
    }
    std::ffi::OsString::from_vec(out)
}

/// Asks the server of `sock` to end once its sessions did.
pub fn shut_down(sock: &Path) {
    if let Ok(mut c) = UnixStream::connect(sock) {
        let _ = writeln!(c, "{}", json!({ "shutdown": true }));
        let mut line = String::new();
        let _ = BufReader::new(c).read_line(&mut line);
    }
}

/// The live servers of `dir`, the stale sockets removed.
pub fn live_servers(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let Ok(rd) = std::fs::read_dir(dir) else {
        return out;
    };
    // an environment's notes and locks (`.used`, `.lock`, `.bind`), by its key
    let mut notes: Vec<(String, PathBuf)> = Vec::new();
    for e in rd.flatten() {
        let name = e.file_name();
        let name = name.to_string_lossy();
        // the files of the fork server the session server replaced (b5bcfaa88), thousands in a
        // user's directory that every listing read
        if name.starts_with("fork-") && (name.ends_with(".lock") || name.ends_with(".used")) {
            let _ = std::fs::remove_file(e.path());
            continue;
        }
        let Some((hex, ext)) = name
            .strip_prefix("session-")
            .and_then(|n| n.split_once('.'))
        else {
            continue;
        };
        if hex.len() != 16 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            continue;
        }
        if ext != "sock" {
            if ["used", "lock", "bind"].contains(&ext) {
                notes.push((hex.to_string(), e.path()));
            }
            continue;
        }
        let path = e.path();
        match UnixStream::connect(&path) {
            Ok(_) => out.push(path),
            // nothing listens on it: its server ended without removing it
            Err(e) if e.kind() == std::io::ErrorKind::ConnectionRefused => {
                let _ = std::fs::remove_file(&path);
            }
            Err(_) => {}
        }
    }
    // An environment with no live server whose files were last touched more than `SEEN` ago is
    // done with: its next run would run by itself all the same (each open of a lock file touches
    // it, so none is held). A day of a checker's runs left them by the hundred.
    let live = |hex: &str| out.iter().any(|s| s.to_string_lossy().contains(hex));
    for (hex, path) in notes {
        let old = std::fs::metadata(&path)
            .and_then(|m| m.modified())
            .is_ok_and(|t| t.elapsed().is_ok_and(|e| e > SEEN));
        if old && !live(&hex) {
            let _ = std::fs::remove_file(&path);
        }
    }
    out
}

/// The servers of `live` (the least recently used first) to end so that a new one fits: its first
/// `excess`, or `None`, and none ends, when one of them ran something within [`EVICT_IDLE`] (the
/// first was ended, then the run went on by itself, a server fewer for nothing).
fn to_end(live: &[PathBuf], excess: usize) -> Option<&[PathBuf]> {
    let oldest = &live[..excess.min(live.len())];
    oldest
        .iter()
        .all(|s| last_used(s).elapsed().unwrap_or_default() >= EVICT_IDLE)
        .then_some(oldest)
}

/// When the server of `sock` was last asked for a run (its `.used` file's time).
fn last_used(sock: &Path) -> std::time::SystemTime {
    std::fs::metadata(sock.with_extension("used"))
        .and_then(|m| m.modified())
        .unwrap_or(std::time::UNIX_EPOCH)
}

/// How long [`start`] waits for the server it starts.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Wait<'a> {
    /// Until its socket is bound (counted among the directory's servers, `MAX_SERVERS`): its
    /// set-up goes on by itself, then, once this process exited, it imports what the file given
    /// imports (`WARM_FLAG`); runs that ask it wait in its socket's backlog.
    Bound(Option<&'a Path>),
    /// Until it is set up and takes runs.
    Ready,
}

/// Starts the server of `sock` (unless another process just did), detached in a process group of
/// its own, and waits for it as `wait` says; `None` when it could not start.
fn start(sock: &Path, wait: Wait<'_>) -> Option<()> {
    use std::os::unix::process::CommandExt;
    use std::process::{Command, Stdio};
    let lock = std::fs::File::create(sock.with_extension("lock")).ok()?;
    let _held = nix::fcntl::Flock::lock(lock, nix::fcntl::FlockArg::LockExclusive).ok()?;
    if UnixStream::connect(sock).is_ok() {
        return Some(());
    }
    // At most `MAX_SERVERS` servers in the directory, its starts one at a time: the ones used
    // longest ago end (a server asked to end removes its socket at once) until there is room.
    let dir = sock.parent()?;
    let all = std::fs::File::create(dir.join("servers.lock")).ok()?;
    // Another environment's server starting: this run runs by itself rather than wait for it.
    let all = nix::fcntl::Flock::lock(all, nix::fcntl::FlockArg::LockExclusiveNonblock).ok()?;
    let mut live = live_servers(dir);
    live.sort_by_key(|s| last_used(s));
    let excess = (live.len() + 1).saturating_sub(MAX_SERVERS);
    for oldest in to_end(&live, excess)? {
        shut_down(oldest);
    }
    let mut server = Command::new(std::env::current_exe().ok()?);
    server
        .arg(FLAG)
        .arg(sock)
        .arg(IDLE_FLAG)
        .arg(IDLE_S.to_string());
    if let Wait::Bound(Some(file)) = wait {
        server.arg(WARM_FLAG).arg(file);
    }
    let mut server = server
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .process_group(0)
        .spawn()
        .ok()?;
    // Its socket bound (counted among the directory's from now on), its set-up is waited for
    // with only its environment's lock held (the runs of the same environment wait to share it),
    // not the directory's: a server's start, seconds on a loaded machine, held up every other
    // environment's run.
    let mut out = BufReader::new(server.stdout.take()?);
    let mut line = String::new();
    out.read_line(&mut line).ok()?;
    drop(all);
    if line.trim() != "bound" {
        // (it found the environment's server listening, which takes the run)
        return UnixStream::connect(sock).is_ok().then_some(());
    }
    if let Wait::Bound(_) = wait {
        // The pipe stays open until this process exits: the server's warm-up waits for that
        // (`starter_ended`). Its `ready` stays in the pipe.
        std::mem::forget(out.into_inner());
        return Some(());
    }
    line.clear();
    out.read_line(&mut line).ok()?;
    // The server outlives this process (its parent once this one exits is the system's).
    (line.trim() == "ready").then_some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 044 FR23: a connection the server accepted keeps it from ending until it was
    /// answered, its request not read yet included (an idle server's `exit` ended a run it had
    /// just accepted); the sessions whose client is gone and which went on once interrupted keep
    /// no closing server (spec 044 FR9).
    #[test]
    fn an_accepted_connection_keeps_its_server() {
        let ago = |s| Instant::now().checked_sub(Duration::from_secs(s));
        let server = Arc::new(Server {
            running: AtomicUsize::new(0),
            orphans: AtomicUsize::new(0),
            active: Mutex::new(ago(10).unwrap_or_else(Instant::now)),
            closing: AtomicBool::new(false),
            socket: std::env::temp_dir().join(format!("slean-ends-{}.sock", std::process::id())),
            socket_id: (0, 0, 0, 0),
        });
        let parent = nix::unistd::getppid();
        let idle = Some(Duration::from_secs(1));
        if ago(10).is_some() {
            assert!(ends(&server, idle, parent), "idle for longer than its time");
        }
        let accepted = Counted::new(server.clone());
        assert!(
            !ends(&server, idle, parent),
            "a connection accepted, unanswered"
        );
        drop(accepted);
        let orphan = Counted::new(server.clone());
        server.orphans.fetch_add(1, Ordering::AcqRel);
        server.close();
        assert!(
            ends(&server, idle, parent),
            "closing, with only an orphan left"
        );
        let live = Counted::new(server.clone());
        assert!(
            !ends(&server, idle, parent),
            "closing, a live client's session running"
        );
        drop((live, orphan));
    }

    /// spec 044 FR23: the listing of a runtime directory's live servers removes the notes and locks
    /// of environments with no live server last touched more than `SEEN` ago, and keeps the
    /// others (a day of a checker's runs left hundreds).
    #[test]
    fn an_environment_s_old_notes_are_removed() {
        let dir = std::env::temp_dir().join(format!("slean-notes-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let old = std::time::SystemTime::now() - SEEN - Duration::from_secs(1);
        let note = |name: &str, at: std::time::SystemTime| {
            let f = std::fs::File::create(dir.join(name)).unwrap();
            f.set_modified(at).unwrap();
        };
        for ext in ["used", "lock", "bind"] {
            note(&format!("session-0123456789abcdef.{ext}"), old);
        }
        note(
            "session-fedcba9876543210.used",
            std::time::SystemTime::now(),
        );
        note("session-notakey.used", old);
        assert!(live_servers(&dir).is_empty());
        let mut left: Vec<String> = std::fs::read_dir(&dir)
            .unwrap()
            .flatten()
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .collect();
        left.sort();
        assert_eq!(
            left,
            ["session-fedcba9876543210.used", "session-notakey.used"]
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 044 FR23: a server binds its socket only if no live server holds it, replacing one
    /// nothing listens on, and removes it at its end only while the name is still its own (a server
    /// took the name of a live one, which then ran on unreachable, and their ends removed each
    /// other's).
    #[test]
    fn a_socket_held_by_a_live_server_is_not_taken() {
        let dir = std::env::temp_dir().join(format!("slean-bind-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let sock = dir.join("session-0123456789abcdef.sock");
        let _ = std::fs::remove_file(&sock);
        let (first, first_id) = bind_own(&sock).unwrap().unwrap();
        assert!(
            bind_own(&sock).unwrap().is_none(),
            "the first server listens"
        );
        // the first server ended without removing its socket
        drop(first);
        let (second, second_id) = bind_own(&sock).unwrap().unwrap();
        assert_ne!(first_id, second_id);
        let server = |socket_id| Server {
            running: AtomicUsize::new(0),
            orphans: AtomicUsize::new(0),
            active: Mutex::new(Instant::now()),
            closing: AtomicBool::new(false),
            socket: sock.clone(),
            socket_id,
        };
        server(first_id).remove_socket();
        assert!(sock.exists(), "the name is the second server's");
        server(second_id).remove_socket();
        assert!(!sock.exists());
        drop(second);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 044 FR23: a server ends to make room only when every one that has to end ran nothing
    /// within `EVICT_IDLE` (the least recently used was ended, then a run within it left the new
    /// run by itself with a server fewer).
    #[test]
    fn no_server_ends_unless_every_one_to_end_is_idle() {
        let dir = std::env::temp_dir().join(format!("slean-evict-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (a, b) = (dir.join("session-a.sock"), dir.join("session-b.sock"));
        for (sock, ago) in [(&a, 120), (&b, 0)] {
            let f = std::fs::File::create(sock.with_extension("used")).unwrap();
            f.set_modified(std::time::SystemTime::now() - Duration::from_secs(ago))
                .unwrap();
        }
        let live = vec![a, b];
        assert_eq!(to_end(&live, 0), Some(&live[..0]));
        assert_eq!(
            to_end(&live, 1),
            Some(&live[..1]),
            "a ran nothing for 2 minutes"
        );
        assert_eq!(
            to_end(&live, 2),
            None,
            "b ran something just now: neither ends"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 044 FR23: the client relays a stream that reaches its listener after the session's
    /// status and its other stream's end (the relay ended with its status and its output's end,
    /// dropping its standard error).
    #[test]
    fn a_stream_accepted_after_the_status_is_relayed() {
        let dir = std::env::temp_dir().join(format!("slean-relay-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("run.sock");
        let _ = std::fs::remove_file(&path);
        let listener = UnixListener::bind(&path).unwrap();
        let (control, client_control) = UnixStream::pair().unwrap();
        let server = {
            let path = path.clone();
            std::thread::spawn(move || {
                let mut o = UnixStream::connect(&path).unwrap();
                o.write_all(b"oout\n").unwrap();
                drop(o);
                answer(&control, json!({"code": 3}));
                std::thread::sleep(Duration::from_millis(300));
                let mut e = UnixStream::connect(&path).unwrap();
                e.write_all(b"eerr\n").unwrap();
                drop(e);
                control
            })
        };
        let (mut out, mut errors) = (Vec::new(), Vec::new());
        let code = relay_to(
            listener,
            BufReader::new(client_control),
            &mut out,
            &mut errors,
            None,
        );
        drop(server.join());
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(code, 3);
        assert_eq!(out, b"out\n");
        assert_eq!(errors, b"err\n");
    }

    /// spec 042 FR8: the language server's session server is the one started with its socket
    /// alone; one a run started (`--idle`) and every other command line are not.
    #[test]
    fn the_language_servers_session_server_is_the_one_without_idle() {
        let args = |a: &[&str]| a.iter().map(std::ffi::OsString::from).collect::<Vec<_>>();
        assert!(super::language_servers(&args(&[
            "lean",
            super::FLAG,
            "/tmp/s.sock"
        ])));
        assert!(!super::language_servers(&args(&[
            "lean",
            super::FLAG,
            "/tmp/s.sock",
            super::IDLE_FLAG,
            "1800"
        ])));
        assert!(!super::language_servers(&args(&["lean", "--server"])));
        assert!(!super::language_servers(&args(&[
            "lean", "A.lean", "B.lean"
        ])));
    }

    /// spec 044 FR23: a worker started without the server's socket runs itself, and so does one
    /// whose socket nothing listens on (declined before touching its standard streams).
    #[test]
    fn a_run_without_a_server_runs_itself() {
        if std::env::var_os(super::ENV).is_none() {
            assert_eq!(
                super::shim(&["--worker".into(), "file:///x.lean".into()]),
                None
            );
        }
        let dir = std::env::temp_dir().join(format!("slean-session-test-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let missing = dir.join("no-server.sock");
        assert_eq!(super::run_in(&missing, &["--worker".into()]), None);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 044 FR23: an environment's run waits for its server only when a run of it was noted
    /// within [`super::SEEN`]: the first run of an environment runs by itself, its server
    /// starting beside it.
    #[test]
    fn an_environment_s_first_run_waits_for_no_server() {
        let dir = std::env::temp_dir().join(format!("slean-session-seen-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let sock = dir.join("session-0123456789abcdef.sock");
        assert!(!super::seen_recently(&sock), "never run");
        super::note_used(&sock);
        assert!(super::seen_recently(&sock), "run just now");
        let long_ago =
            std::time::SystemTime::now() - super::SEEN - std::time::Duration::from_secs(1);
        std::fs::File::options()
            .write(true)
            .open(sock.with_extension("used"))
            .unwrap()
            .set_modified(long_ago)
            .unwrap();
        assert!(!super::seen_recently(&sock), "run too long ago");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 044 FR8, FR23: a server's socket is named after the binary and the environment, not
    /// the directory: a path in the directory a variable names is named alike in every directory,
    /// so fresh copies of one workspace share a server; another value outside it is another
    /// server's.
    #[test]
    fn copies_of_a_workspace_share_a_server() {
        use std::ffi::OsString;
        let exe = std::path::Path::new("/tc/bin/lean");
        let t = std::time::SystemTime::UNIX_EPOCH;
        let env = |ws: &str, extra: &str| {
            vec![
                (
                    OsString::from("LEAN_PATH"),
                    OsString::from(format!(
                        "{ws}/.lake/packages/mathlib/.lake/build/lib/lean:{ws}/.lake/build/lib/lean:/tc/lib/lean"
                    )),
                ),
                (OsString::from("PWD"), OsString::from(ws)),
                (OsString::from("HOME"), OsString::from(extra)),
            ]
            .into_iter()
        };
        let name = |ws: &str, extra: &str| {
            super::socket_name(exe, 1, t, std::path::Path::new(ws), env(ws, extra))
        };
        assert_eq!(name("/w/one", "/home/u"), name("/w/two", "/home/u"));
        assert_ne!(name("/w/one", "/home/u"), name("/w/one", "/home/v"));
        // Not at a path boundary: a different path.
        assert_eq!(
            super::keyed_value(
                std::ffi::OsStr::new("/w/onex/a:/w/one"),
                std::path::Path::new("/w/one")
            ),
            OsString::from("/w/onex/a:\0cwd\0")
        );
        assert!(super::socket_path(std::path::Path::new("/a")).is_some());
    }
}
