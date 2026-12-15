//! The daemon side: `slean daemon` listens on its socket and serves requests one at a time with
//! an [`Engine`], the warm Lean frontend that slean-cli supplies (spec 030 FR11-FR17).
//!
//! While a check runs, the process's stdout and stderr (file descriptors 1 and 2, which Lean's
//! streams and Rust's write to) are pipes whose contents go to the client as frames; the engine
//! flushes Lean's buffered streams before they are restored. The server stamps every module file
//! a check read and, before each check, makes sure none changed; when one did, it hands the
//! request to a new daemon and exits (spec 030 FR15). The daemon also exits after
//! `SLEAN_TUNE=daemon-idle-secs` seconds without a request (default 900), when its socket is removed or
//! replaced, and on a `stop` request.

use super::args::{self, CheckArgs};
use super::cache::{Stamp, Stamps};
use super::protocol::{self, Exit, Request};
use serde_json::{Value, json};
#[cfg(unix)]
use std::io::{Read, Write};
#[cfg(windows)]
use std::net::{TcpListener as DaemonListener, TcpStream as DaemonStream};
#[cfg(unix)]
use std::os::unix::fs::MetadataExt;
#[cfg(unix)]
use std::os::unix::net::{UnixListener as DaemonListener, UnixStream as DaemonStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant, SystemTime};

/// One check, as the engine sees it: the process's working directory is the client's.
pub struct CheckRequest<'a> {
    pub cwd: &'a Path,
    /// `slean`'s command line parsed, when the engine takes it parsed ([`Engine::parses_args`]);
    /// empty otherwise.
    pub args: &'a CheckArgs,
    /// The command line as the client sent it.
    pub raw: &'a [String],
}

/// How a check ended.
pub enum CheckResult {
    /// The exit code a cold run would have, what the engine did, and the files besides the
    /// checked one that the result depends on (the module files of its imports).
    Exit {
        code: i32,
        stats: Value,
        read: Vec<PathBuf>,
    },
    /// The engine does not serve this request; it has printed nothing.
    Unsupported(String),
}

/// The warm frontend behind the daemon.
pub trait Engine {
    /// Whether the engine takes `slean`'s command lines, parsed into [`CheckArgs`] (a request whose
    /// command line does not parse is declined before it runs), or command lines of its own
    /// ([`CheckRequest::raw`]; `lake`'s, spec 030 FR19).
    fn parses_args(&self) -> bool {
        true
    }
    /// Runs one check, printing to stdout and stderr what a cold `slean` would print.
    fn check(&mut self, req: &CheckRequest) -> CheckResult;
    /// Flushes buffered output (Lean's streams) before the client's output is detached.
    fn flush_output(&mut self) {}
    /// Runs after the client has its exit status (freeing old snapshots, cache upkeep).
    fn after_reply(&mut self) {}
    /// Why the daemon should leave the next check to a new process, if it should (spec 030
    /// FR17: memory the engine cannot give back, such as imported environments).
    fn should_exit(&self) -> Option<String> {
        None
    }
    /// The engine's state for `slean daemon --status`.
    fn status(&self) -> Value {
        Value::Null
    }
}

/// How `slean daemon` runs.
pub struct ServeConfig {
    pub socket: PathBuf,
    /// Exit after this long without a request.
    pub idle: Duration,
    /// Start a new session (no controlling terminal, so no hangup from the client's terminal).
    pub detach: bool,
}

impl ServeConfig {
    /// The idle timeout from `SLEAN_TUNE=daemon-idle-secs` (seconds, default 900).
    pub fn idle_from_env() -> Duration {
        let secs = slean_config::tune::<u64>("daemon-idle-secs").unwrap_or(900);
        Duration::from_secs(secs.max(1))
    }
}

/// The lock that makes one daemon per socket: `<socket>.lock`.
pub fn lock_path(socket: &Path) -> PathBuf {
    let mut s = socket.as_os_str().to_os_string();
    s.push(".lock");
    PathBuf::from(s)
}

/// The log of the daemon at `socket` (its stdout and stderr between requests): `<socket>.log`.
pub fn log_path(socket: &Path) -> PathBuf {
    let mut s = socket.as_os_str().to_os_string();
    s.push(".log");
    PathBuf::from(s)
}

struct Watch {
    start: Instant,
    /// Milliseconds since `start` at the end of the last request.
    last: AtomicU64,
    busy: AtomicBool,
}

impl Watch {
    fn now_ms(&self) -> u64 {
        self.start.elapsed().as_millis() as u64
    }
}

/// The daemon's state across requests.
struct State<'a> {
    engine: &'a mut dyn Engine,
    watch: Arc<Watch>,
    socket: PathBuf,
    /// The socket ownership token (inode on Unix; bound loopback address on Windows).
    #[cfg(unix)]
    ino: u64,
    #[cfg(windows)]
    addr_tag: String,
    served: u64,
    /// Every module file a check of this process read.
    read: Stamps,
}

impl State<'_> {
    /// Removes the socket when it is still this daemon's, so that new clients start a new one.
    fn unlink_socket(&self) {
        #[cfg(unix)]
        let ours = std::fs::metadata(&self.socket).is_ok_and(|m| m.ino() == self.ino);
        #[cfg(windows)]
        let ours = std::fs::read_to_string(&self.socket).is_ok_and(|s| s.trim() == self.addr_tag);
        if ours {
            let _ = std::fs::remove_file(&self.socket);
        }
    }

    fn status(&self) -> Value {
        json!({
            "pid": std::process::id(),
            "uptime_s": self.watch.start.elapsed().as_secs(),
            "served": self.served,
            "read_files": self.read.len(),
            "engine": self.engine.status(),
        })
    }
}

/// Serves requests on `cfg.socket` until idle or stopped; returns the exit code. Returns 0 at
/// once when another daemon holds the socket's lock.
pub fn serve(cfg: &ServeConfig, engine: &mut dyn Engine) -> i32 {
    #[cfg(unix)]
    if cfg.detach {
        let _ = nix::unistd::setsid();
    }
    let lock = match std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(lock_path(&cfg.socket))
    {
        Ok(f) => f,
        Err(e) => {
            eprintln!("slean daemon: {}: {e}", lock_path(&cfg.socket).display());
            return 1;
        }
    };
    match lock.try_lock() {
        Ok(()) => {}
        Err(std::fs::TryLockError::WouldBlock) => return 0,
        Err(std::fs::TryLockError::Error(e)) => {
            eprintln!(
                "slean daemon: locking {}: {e}",
                lock_path(&cfg.socket).display()
            );
            return 1;
        }
    }
    let _ = std::fs::remove_file(&cfg.socket);
    #[cfg(unix)]
    let (listener, ino) = {
        let listener = match DaemonListener::bind(&cfg.socket) {
            Ok(l) => l,
            Err(e) => {
                eprintln!("slean daemon: binding {}: {e}", cfg.socket.display());
                return 1;
            }
        };
        let ino = std::fs::metadata(&cfg.socket).map(|m| m.ino()).unwrap_or(0);
        (listener, ino)
    };
    #[cfg(windows)]
    let (listener, addr_tag) = {
        let listener = match DaemonListener::bind("127.0.0.1:0") {
            Ok(l) => l,
            Err(e) => {
                eprintln!("slean daemon: binding loopback: {e}");
                return 1;
            }
        };
        let addr_tag = match listener.local_addr() {
            Ok(a) => a.to_string(),
            Err(e) => {
                eprintln!("slean daemon: local_addr: {e}");
                return 1;
            }
        };
        if let Err(e) = std::fs::write(&cfg.socket, format!("{addr_tag}\n")) {
            eprintln!("slean daemon: writing {}: {e}", cfg.socket.display());
            return 1;
        }
        (listener, addr_tag)
    };
    eprintln!(
        "slean daemon: pid {} serving {}",
        std::process::id(),
        cfg.socket.display()
    );
    let watch = Arc::new(Watch {
        start: Instant::now(),
        last: AtomicU64::new(0),
        busy: AtomicBool::new(false),
    });
    {
        let watch = watch.clone();
        let socket = cfg.socket.clone();
        let idle = cfg.idle;
        #[cfg(windows)]
        let addr_tag_watch = addr_tag.clone();
        // The binary this daemon runs: a rebuilt `slean` has a new key, so no client reaches this
        // daemon any more.
        let exe = std::env::current_exe().ok();
        let exe_stamp = exe.as_deref().and_then(Stamp::of);
        std::thread::spawn(move || {
            loop {
                std::thread::sleep(Duration::from_millis(500));
                let busy = watch.busy.load(Ordering::SeqCst);
                // Another daemon took the socket over, or someone removed it.
                #[cfg(unix)]
                let ours = std::fs::metadata(&socket).is_ok_and(|m| m.ino() == ino);
                #[cfg(windows)]
                let ours =
                    std::fs::read_to_string(&socket).is_ok_and(|s| s.trim() == addr_tag_watch);
                if !ours && !busy {
                    eprintln!("slean daemon: socket gone, exiting");
                    std::process::exit(0);
                }
                if !busy && exe.as_deref().and_then(Stamp::of) != exe_stamp {
                    if ours {
                        let _ = std::fs::remove_file(&socket);
                    }
                    eprintln!("slean daemon: its binary changed, exiting");
                    std::process::exit(0);
                }
                let idle_ms = watch.now_ms() - watch.last.load(Ordering::SeqCst);
                if !watch.busy.load(Ordering::SeqCst) && idle_ms > idle.as_millis() as u64 {
                    if ours {
                        let _ = std::fs::remove_file(&socket);
                    }
                    eprintln!("slean daemon: idle for {} s, exiting", idle_ms / 1000);
                    std::process::exit(0);
                }
            }
        });
    }
    let mut state = State {
        engine,
        watch: watch.clone(),
        socket: cfg.socket.clone(),
        #[cfg(unix)]
        ino,
        #[cfg(windows)]
        addr_tag,
        served: 0,
        read: Stamps::default(),
    };
    for stream in listener.incoming() {
        let Ok(stream) = stream else { continue };
        watch.busy.store(true, Ordering::SeqCst);
        let stop = handle(stream, &mut state);
        watch.last.store(watch.now_ms(), Ordering::SeqCst);
        // When this daemon was last used, for clients making room for a new one (spec 030 FR17).
        let _ = lock.set_modified(std::time::SystemTime::now());
        watch.busy.store(false, Ordering::SeqCst);
        if let Some(why) = stop {
            eprintln!("slean daemon: {why}, exiting");
            break;
        }
    }
    state.unlink_socket();
    drop(lock);
    0
}

/// Serves one connection; returns why the daemon should stop, if it should.
fn handle(stream: DaemonStream, state: &mut State) -> Option<String> {
    let mut stream = stream;
    let _ = stream.set_read_timeout(Some(Duration::from_secs(30)));
    let req = match protocol::read_frame(&mut stream) {
        Ok(Some((protocol::REQUEST, payload))) => serde_json::from_slice::<Value>(&payload)
            .map_err(|e| e.to_string())
            .and_then(|v| Request::from_json(&v)),
        _ => return None,
    };
    let _ = stream.set_read_timeout(None);
    match req {
        Err(e) => {
            let _ = protocol::write_frame(&mut stream, protocol::UNSUPPORTED, e.as_bytes());
            None
        }
        Ok(Request::Status) => {
            let s = state.status().to_string();
            let _ = protocol::write_frame(&mut stream, protocol::STATUS, s.as_bytes());
            None
        }
        Ok(Request::Stop) => {
            // New clients start a new daemon from now on; then the reply.
            state.unlink_socket();
            let s = state.status().to_string();
            let _ = protocol::write_frame(&mut stream, protocol::STATUS, s.as_bytes());
            Some("stopped".into())
        }
        Ok(Request::Check { cwd, args, merged }) => {
            // spec 030 FR15: nothing this process read may have changed.
            let t = Instant::now();
            let changed = state.read.changed();
            let stamp_check = t.elapsed();
            if let Some(p) = changed {
                state.unlink_socket();
                let why = format!("{} changed", p.display());
                let _ = protocol::write_frame(&mut stream, protocol::RESTART, why.as_bytes());
                return Some(why);
            }
            state.served += 1;
            let stop = check(stream, state, &cwd, &args, merged, stamp_check);
            state.engine.after_reply();
            if let Some(why) = state.engine.should_exit() {
                state.unlink_socket();
                return Some(why);
            }
            // spec 030 FR17: a daemon past its memory budget leaves the next check to a new one.
            if let (Some(rss), Some(max)) = (resident_bytes(), max_resident_bytes())
                && rss > max
            {
                state.unlink_socket();
                return Some(format!("{} MB resident, over {} MB", rss >> 20, max >> 20));
            }
            stop
        }
    }
}

/// Copies `pipe` into frames tagged `tag` until its writers are gone; keeps draining after the
/// client went away, so that Lean never blocks on a full pipe.
#[cfg(unix)]
fn relay(
    mut pipe: std::io::PipeReader,
    tag: u8,
    out: Arc<Mutex<DaemonStream>>,
    relayed: Arc<AtomicU64>,
) {
    let mut buf = vec![0u8; 64 << 10];
    let mut client_gone = false;
    loop {
        match pipe.read(&mut buf) {
            Ok(0) => return,
            Ok(n) => {
                relayed.fetch_add(n as u64, Ordering::SeqCst);
                if !client_gone {
                    let mut s = out.lock().unwrap_or_else(|e| e.into_inner());
                    client_gone = protocol::write_frame(&mut *s, tag, &buf[..n]).is_err();
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(_) => return,
        }
    }
}

/// The client's stdout and stderr as pipes on file descriptors 1 and 2 while a check runs: one
/// pipe on both when the client's are one file (`merged`, spec 030 FR11), so that what the check
/// writes to either keeps its order.
#[cfg(unix)]
struct Redirect {
    saved_out: std::os::fd::OwnedFd,
    saved_err: std::os::fd::OwnedFd,
    relays: Vec<std::thread::JoinHandle<()>>,
    done: std::sync::mpsc::Receiver<()>,
}

#[cfg(unix)]
impl Redirect {
    fn start(
        out: Arc<Mutex<DaemonStream>>,
        relayed: Arc<AtomicU64>,
        merged: bool,
    ) -> std::io::Result<Redirect> {
        let _ = std::io::stdout().flush();
        let saved_out = nix::unistd::dup(std::io::stdout())?;
        let saved_err = nix::unistd::dup(std::io::stderr())?;
        let mut pipes = Vec::new();
        if merged {
            let (r, w) = std::io::pipe()?;
            nix::unistd::dup2_stdout(&w)?;
            nix::unistd::dup2_stderr(&w)?;
            pipes.push((r, protocol::STDOUT));
        } else {
            let (r_out, w_out) = std::io::pipe()?;
            let (r_err, w_err) = std::io::pipe()?;
            nix::unistd::dup2_stdout(&w_out)?;
            nix::unistd::dup2_stderr(&w_err)?;
            pipes.push((r_out, protocol::STDOUT));
            pipes.push((r_err, protocol::STDERR));
        }
        // Descriptors 1 and 2 now hold the only write ends (the ones made here are dropped).
        let (tx, done) = std::sync::mpsc::channel();
        let mut relays = Vec::new();
        for (pipe, tag) in pipes {
            let (out, relayed, tx) = (out.clone(), relayed.clone(), tx.clone());
            relays.push(std::thread::spawn(move || {
                relay(pipe, tag, out, relayed);
                let _ = tx.send(());
            }));
        }
        Ok(Redirect {
            saved_out,
            saved_err,
            relays,
            done,
        })
    }

    /// Puts the daemon's own stdout and stderr back and waits for the relays to drain (a child
    /// process that kept the pipes open is not waited for beyond a moment).
    fn finish(self) {
        let _ = std::io::stdout().flush();
        let _ = nix::unistd::dup2_stdout(&self.saved_out);
        let _ = nix::unistd::dup2_stderr(&self.saved_err);
        let deadline = Instant::now() + Duration::from_secs(2);
        let mut finished = 0;
        while finished < self.relays.len() {
            let left = deadline.saturating_duration_since(Instant::now());
            match self.done.recv_timeout(left) {
                Ok(()) => finished += 1,
                Err(_) => break,
            }
        }
        if finished == self.relays.len() {
            for t in self.relays {
                let _ = t.join();
            }
        }
    }
}

#[cfg(windows)]
struct Redirect;

#[cfg(windows)]
impl Redirect {
    fn start(
        _out: Arc<Mutex<DaemonStream>>,
        _relayed: Arc<AtomicU64>,
        _merged: bool,
    ) -> std::io::Result<Redirect> {
        Err(std::io::Error::new(
            std::io::ErrorKind::Unsupported,
            "daemon stdout/stderr redirection is not yet supported on Windows",
        ))
    }

    fn finish(self) {}
}

/// Runs one check; returns why the daemon should stop after it, if it should.
fn check(
    stream: DaemonStream,
    state: &mut State,
    cwd: &str,
    args: &[String],
    merged: bool,
    stamp_check: Duration,
) -> Option<String> {
    let mut stream = stream;
    let unsupported = |stream: &mut DaemonStream, why: &str| {
        let _ = protocol::write_frame(stream, protocol::UNSUPPORTED, why.as_bytes());
    };
    let parsed = if state.engine.parses_args() {
        match args::parse(args) {
            Ok(p) => p,
            Err(why) => {
                unsupported(&mut stream, &why);
                return None;
            }
        }
    } else {
        CheckArgs::default()
    };
    if let Err(e) = std::env::set_current_dir(cwd) {
        unsupported(&mut stream, &format!("working directory {cwd}: {e}"));
        return None;
    }
    let Ok(writer) = stream.try_clone() else {
        unsupported(&mut stream, "socket");
        return None;
    };
    let out = Arc::new(Mutex::new(writer));
    let relayed = Arc::new(AtomicU64::new(0));
    let redirect = match Redirect::start(out.clone(), relayed.clone(), merged) {
        Ok(r) => r,
        Err(e) => {
            unsupported(&mut stream, &format!("redirecting output: {e}"));
            return None;
        }
    };
    let t = Instant::now();
    let started_at = SystemTime::now();
    let result = state.engine.check(&CheckRequest {
        cwd: Path::new(cwd),
        args: &parsed,
        raw: args,
    });
    let engine_time = t.elapsed();
    state.engine.flush_output();
    redirect.finish();
    let relay_time = t.elapsed() - engine_time;
    let mut stop = None;
    let mut s = out.lock().unwrap_or_else(|e| e.into_inner());
    match result {
        CheckResult::Unsupported(why) if relayed.load(Ordering::SeqCst) == 0 => {
            let _ = protocol::write_frame(&mut *s, protocol::UNSUPPORTED, why.as_bytes());
        }
        CheckResult::Unsupported(why) => {
            let msg = format!("slean: the daemon stopped this check after printing: {why}\n");
            let _ = protocol::write_frame(&mut *s, protocol::STDERR, msg.as_bytes());
            let exit = Exit {
                code: 1,
                stats: Value::Null,
            };
            let _ = protocol::write_frame(
                &mut *s,
                protocol::EXIT,
                exit.to_json().to_string().as_bytes(),
            );
        }
        CheckResult::Exit { code, stats, read } => {
            let t_merge = Instant::now();
            let racy = state.read.add_checked(read, started_at, SystemTime::now());
            let merge_time = t_merge.elapsed();
            if racy {
                // The next check runs in a new process, which reads them again.
                state.unlink_socket();
                stop = Some("a module file changed while it was read".to_string());
            }
            let mut stats = stats;
            if let Value::Object(m) = &mut stats {
                let ms = |d: Duration| d.as_secs_f64() * 1000.0;
                m.insert("daemon_ms".into(), json!(ms(t.elapsed())));
                m.insert("stamp_check_ms".into(), json!(ms(stamp_check)));
                m.insert("engine_ms".into(), json!(ms(engine_time)));
                m.insert("relay_ms".into(), json!(ms(relay_time)));
                m.insert("merge_ms".into(), json!(ms(merge_time)));
            }
            let exit = Exit { code, stats };
            let _ = protocol::write_frame(
                &mut *s,
                protocol::EXIT,
                exit.to_json().to_string().as_bytes(),
            );
        }
    }
    let _ = s.shutdown(std::net::Shutdown::Both);
    stop
}

/// The daemon's resident memory in bytes (`/proc/self/statm`), when known.
fn resident_bytes() -> Option<u64> {
    let statm = std::fs::read_to_string("/proc/self/statm").ok()?;
    let pages: u64 = statm.split_whitespace().nth(1)?.parse().ok()?;
    Some(pages * 4096)
}

/// The resident memory past which the daemon exits after a check (spec 030 FR17):
/// `SLEAN_TUNE=daemon-max-rss-mb` megabytes, else a sixth of the machine's memory (up to
/// `daemon-max` daemons, one per import set, may run at once).
fn max_resident_bytes() -> Option<u64> {
    if let Some(mb) = slean_config::tune::<u64>("daemon-max-rss-mb") {
        return Some(mb << 20);
    }
    let meminfo = std::fs::read_to_string("/proc/meminfo").ok()?;
    let kb: u64 = meminfo
        .lines()
        .find_map(|l| l.strip_prefix("MemTotal:"))?
        .trim()
        .trim_end_matches("kB")
        .trim()
        .parse()
        .ok()?;
    Some(kb * 1024 / 6)
}
