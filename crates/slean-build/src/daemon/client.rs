//! The client side: `slean File.lean` routed through the warm daemon when asked
//! (`SLEAN_DAEMON=1`, or `--daemon` as the first argument; spec 030 FR11), starting the daemon
//! when none serves this binary and environment (spec 030 FR14). The client prints exactly what
//! the daemon relays and exits with its code; a command line the daemon does not serve, or a
//! daemon that cannot be reached or stops before printing anything, runs cold with the original
//! arguments (spec 030 FR13).

use super::args;
use super::key;
use super::protocol::{self, Exit, Request};
use super::server::{lock_path, log_path};
use std::ffi::OsString;
use std::io::Write;
#[cfg(windows)]
use std::net::TcpStream as DaemonStream;
#[cfg(unix)]
use std::os::unix::net::UnixStream as DaemonStream;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

fn connect_socket(socket: &Path) -> std::io::Result<DaemonStream> {
    #[cfg(unix)]
    {
        DaemonStream::connect(socket)
    }
    #[cfg(windows)]
    {
        let addr = std::fs::read_to_string(socket)?;
        DaemonStream::connect(addr.trim())
    }
}

/// What `slean` does with its command line.
#[derive(Debug, PartialEq)]
pub enum Route {
    /// The daemon ran it: exit with this code.
    Done(i32),
    /// Run it cold, with these arguments (`--daemon` removed).
    Cold(Vec<OsString>),
}

/// The client's process context.
pub struct ClientContext {
    /// The binary the daemon runs (the client's own).
    pub exe: PathBuf,
    /// The client's environment.
    pub env: Vec<(OsString, OsString)>,
    pub cwd: PathBuf,
    /// Where sockets live ([`key::daemon_dir`]).
    pub dir: PathBuf,
    /// Whether `SLEAN_DAEMON` asks for routing.
    pub enabled_by_env: bool,
    /// The arguments that make `exe` a daemon, before `--socket` (`daemon` for `slean`;
    /// `--slean-daemon` for `lake`, spec 030 FR19).
    pub daemon_args: Vec<OsString>,
    /// Whether the client's stdout and stderr are one file (`2>&1`): the daemon then writes both
    /// through one channel, in the order the check wrote them (spec 030 FR11).
    pub merged: bool,
}

/// Whether file descriptors 1 and 2 are one file (the same device and inode: one pipe, one
/// terminal, one regular file).
fn stdout_is_stderr() -> bool {
    #[cfg(unix)]
    {
        match (
            nix::sys::stat::fstat(std::io::stdout()),
            nix::sys::stat::fstat(std::io::stderr()),
        ) {
            (Ok(a), Ok(b)) => a.st_dev == b.st_dev && a.st_ino == b.st_ino,
            _ => false,
        }
    }
    #[cfg(not(unix))]
    {
        false
    }
}

impl ClientContext {
    pub fn from_process() -> std::io::Result<ClientContext> {
        let enabled_by_env = std::env::var("SLEAN_DAEMON")
            .is_ok_and(|v| matches!(v.as_str(), "1" | "true" | "on" | "yes"));
        Ok(ClientContext {
            exe: std::env::current_exe()?,
            env: std::env::vars_os().collect(),
            cwd: std::env::current_dir()?,
            dir: key::daemon_dir()?,
            enabled_by_env,
            daemon_args: vec!["daemon".into()],
            merged: stdout_is_stderr(),
        })
    }

    /// The key of this binary and environment's daemons ([`key::daemon_key`]).
    pub fn key(&self) -> std::io::Result<String> {
        key::daemon_key(&self.exe, self.env.iter().cloned(), &self.cwd)
    }

    /// The socket of the daemon that serves files importing nothing but the prelude.
    pub fn socket(&self) -> std::io::Result<PathBuf> {
        self.socket_for("")
    }

    /// The socket of the daemon that serves the import set `part` (`HeaderKey::socket_part`).
    pub fn socket_for(&self, part: &str) -> std::io::Result<PathBuf> {
        Ok(key::socket_path_for(&self.dir, &self.key()?, part))
    }

    /// The sockets of every daemon of this binary and environment.
    pub fn sockets(&self) -> std::io::Result<Vec<PathBuf>> {
        Ok(key::sockets_of(&self.dir, &self.key()?))
    }

    fn var(&self, name: &str) -> Option<&OsString> {
        self.env.iter().find(|(k, _)| k == name).map(|(_, v)| v)
    }
}

/// Routes `slean`'s command line `args` (the program name first) with the process's context
/// and output.
pub fn route(args: &[OsString]) -> Route {
    let forced = args.get(1).is_some_and(|a| a == "--daemon");
    let enabled = forced
        || std::env::var("SLEAN_DAEMON")
            .is_ok_and(|v| matches!(v.as_str(), "1" | "true" | "on" | "yes"));
    if !enabled {
        return Route::Cold(args.to_vec());
    }
    let ctx = match ClientContext::from_process() {
        Ok(c) => c,
        Err(_) => return Route::Cold(strip_flag(args)),
    };
    route_with(
        args,
        &ctx,
        &mut std::io::stdout().lock(),
        &mut std::io::stderr().lock(),
    )
}

fn strip_flag(args: &[OsString]) -> Vec<OsString> {
    let mut v = args.to_vec();
    if v.get(1).is_some_and(|a| a == "--daemon") {
        v.remove(1);
    }
    v
}

/// [`route`] with an explicit context and output.
pub fn route_with(
    args: &[OsString],
    ctx: &ClientContext,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Route {
    let forced = args.get(1).is_some_and(|a| a == "--daemon");
    let cold = strip_flag(args);
    if !forced && !ctx.enabled_by_env {
        return Route::Cold(cold);
    }
    let Some(strings) = cold
        .iter()
        .skip(1)
        .map(|a| a.to_str().map(str::to_string))
        .collect::<Option<Vec<String>>>()
    else {
        return Route::Cold(cold);
    };
    let Ok(check) = args::parse(&strings) else {
        return Route::Cold(cold);
    };
    let start = Instant::now();
    let Ok(socket) = ctx.socket_for(&import_set(ctx, &check)) else {
        return Route::Cold(cold);
    };
    let req = Request::Check {
        cwd: ctx.cwd.to_string_lossy().into_owned(),
        args: strings,
        merged: ctx.merged,
    };
    match send(ctx, &socket, &req, start, out, err) {
        Some(code) => Route::Done(code),
        None => Route::Cold(cold),
    }
}

/// The part of the `lake` daemon's socket name (spec 030 FR19), beside `slean`'s import sets.
pub const LAKE_PART: &str = "lake";

/// `lake`'s command line `args` (without the program name) routed through a warm daemon when
/// `SLEAN_DAEMON` asks (spec 030 FR19), for a `lake build` the daemon may serve
/// ([`crate::lake::native::daemon_routable`]): the daemon's exit code, or `None` to run it cold.
/// The daemon is this binary started as `lake` with `--slean-daemon` (the `lake` beside this
/// executable: the multi-call binary's link, spec 004 FR26; else this executable), one per binary
/// and environment (its socket's part [`LAKE_PART`]). Without `SLEAN_DAEMON`, nothing but that
/// variable is read.
pub fn route_lake(args: &[String]) -> Option<i32> {
    let enabled = std::env::var("SLEAN_DAEMON")
        .is_ok_and(|v| matches!(v.as_str(), "1" | "true" | "on" | "yes"));
    if !enabled {
        return None;
    }
    crate::lake::native::daemon_routable(args).ok()?;
    let mut ctx = ClientContext::from_process().ok()?;
    ctx.exe = crate::lake::offer::as_lake(&ctx.exe);
    ctx.daemon_args = vec!["--slean-daemon".into()];
    route_lake_with(
        args,
        &ctx,
        &mut std::io::stdout().lock(),
        &mut std::io::stderr().lock(),
    )
}

/// [`route_lake`] once the command line qualifies, with an explicit context and output.
pub fn route_lake_with(
    args: &[String],
    ctx: &ClientContext,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Option<i32> {
    let start = Instant::now();
    let socket = ctx.socket_for(LAKE_PART).ok()?;
    let req = Request::Check {
        cwd: ctx.cwd.to_string_lossy().into_owned(),
        args: args.to_vec(),
        merged: ctx.merged,
    };
    send(ctx, &socket, &req, start, out, err)
}

/// Sends `req` to the daemon at `socket`: its exit code, or `None` when the request runs cold.
fn send(
    ctx: &ClientContext,
    socket: &Path,
    req: &Request,
    start: Instant,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Option<i32> {
    // A daemon whose module files changed hands the request to a new one (spec 030 FR15).
    for _ in 0..3 {
        match attempt(ctx, socket, req, out, err) {
            Attempt::Done(exit) => {
                log_request(ctx, req, &exit, start.elapsed());
                return Some(exit.code);
            }
            Attempt::Failed(code) => return Some(code),
            Attempt::Cold => return None,
            Attempt::Restart => {}
        }
    }
    None
}

enum Attempt {
    Done(Exit),
    /// The daemon stopped after printing: exit with this code.
    Failed(i32),
    Cold,
    Restart,
}

/// Sends `req` to the daemon at `socket` (started when needed) and relays its answer.
fn attempt(
    ctx: &ClientContext,
    socket: &Path,
    req: &Request,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Attempt {
    let Some(mut stream) = connect_or_start(ctx, socket) else {
        return Attempt::Cold;
    };
    if protocol::write_frame(
        &mut stream,
        protocol::REQUEST,
        req.to_json().to_string().as_bytes(),
    )
    .is_err()
    {
        return Attempt::Cold;
    }
    let mut wrote = false;
    loop {
        match protocol::read_frame(&mut stream) {
            Ok(Some((protocol::STDOUT, bytes))) => {
                wrote = true;
                let _ = out.write_all(&bytes);
            }
            Ok(Some((protocol::STDERR, bytes))) => {
                wrote = true;
                let _ = out.flush();
                let _ = err.write_all(&bytes);
            }
            Ok(Some((protocol::EXIT, payload))) => {
                let _ = out.flush();
                let _ = err.flush();
                let exit = serde_json::from_slice(&payload)
                    .ok()
                    .and_then(|v| Exit::from_json(&v));
                return match exit {
                    Some(exit) => Attempt::Done(exit),
                    None => {
                        let _ = writeln!(err, "slean: malformed exit status from the daemon");
                        Attempt::Failed(1)
                    }
                };
            }
            Ok(Some((protocol::RESTART, _))) if !wrote => return Attempt::Restart,
            Ok(Some((protocol::UNSUPPORTED, _))) if !wrote => return Attempt::Cold,
            Ok(_) | Err(_) if !wrote => return Attempt::Cold,
            _ => {
                let _ = out.flush();
                let _ = writeln!(
                    err,
                    "slean: the daemon stopped during this check (its log: {})",
                    log_path(socket).display()
                );
                return Attempt::Failed(1);
            }
        }
    }
}

/// Writes one JSON line per routed check to the `daemon` log (`SLEAN_LOG=daemon[=<file>]`), when on.
fn log_request(ctx: &ClientContext, req: &Request, exit: &Exit, took: Duration) {
    let Some(log) =
        slean_config::env::log_in(ctx.var("SLEAN_LOG").map(|v| v.as_os_str()), "daemon")
    else {
        return;
    };
    let line = serde_json::json!({
        "request": req.to_json(),
        "code": exit.code,
        "client_ms": took.as_secs_f64() * 1000.0,
        "stats": exit.stats,
    });
    log.write(&format!("{line}\n"));
}

/// Connects to the daemon at `socket`, starting one when none answers. A daemon that is exiting
/// still holds its lock for a moment, during which a new one gives way; the client starts
/// another once the lock is free.
fn connect_or_start(ctx: &ClientContext, socket: &Path) -> Option<DaemonStream> {
    if let Ok(s) = connect_socket(socket) {
        return Some(s);
    }
    make_room(ctx, socket);
    let timeout = slean_config::env::tune_in::<u64>(
        ctx.var("SLEAN_TUNE").map(|v| v.as_os_str()),
        "daemon-start-timeout-secs",
    )
    .unwrap_or(120);
    let deadline = Instant::now() + Duration::from_secs(timeout);
    let mut wait = Duration::from_millis(5);
    let mut child: Option<std::process::Child> = None;
    let mut starts = 0;
    while Instant::now() < deadline {
        if let Ok(s) = connect_socket(socket) {
            return Some(s);
        }
        let running = match child.as_mut().map(|c| c.try_wait()) {
            Some(Ok(None)) => true,
            // A daemon that failed to start.
            Some(Ok(Some(status))) if !status.success() => return None,
            _ => false,
        };
        if !running && !lock_held(socket) {
            if starts == 5 {
                return None;
            }
            starts += 1;
            child = Some(spawn_daemon(ctx, socket)?);
        }
        std::thread::sleep(wait);
        wait = (wait * 2).min(Duration::from_millis(50));
    }
    None
}

/// Starts `slean daemon` for `socket` with the client's environment, its output in the log.
fn spawn_daemon(ctx: &ClientContext, socket: &Path) -> Option<std::process::Child> {
    let log = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(log_path(socket))
        .ok()?;
    std::process::Command::new(&ctx.exe)
        .args(&ctx.daemon_args)
        .arg("--socket")
        .arg(socket)
        .arg("--detach")
        .env_clear()
        .envs(ctx.env.iter().map(|(k, v)| (k, v)))
        // A daemon reads import images but leaves writing them to cold runs (spec 011 FR8): it may
        // import an import set again, and that snapshot would walk the first import's objects too.
        .envs(
            ctx.var("SLEAN_IMAGES")
                .is_none()
                .then_some(("SLEAN_IMAGES", "load")),
        )
        .current_dir(&ctx.cwd)
        .stdin(std::process::Stdio::null())
        .stdout(log.try_clone().ok()?)
        .stderr(log)
        .spawn()
        .ok()
}

/// Whether some process holds the daemon lock of `socket`.
fn lock_held(socket: &Path) -> bool {
    let Ok(f) = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(lock_path(socket))
    else {
        return false;
    };
    matches!(f.try_lock(), Err(std::fs::TryLockError::WouldBlock))
}

/// Sends a `status` or `stop` request to the daemon at `socket`; its reply as JSON.
pub fn control(socket: &Path, req: Request) -> std::io::Result<serde_json::Value> {
    let mut s = connect_socket(socket)?;
    protocol::write_frame(
        &mut s,
        protocol::REQUEST,
        req.to_json().to_string().as_bytes(),
    )?;
    match protocol::read_frame(&mut s)? {
        Some((protocol::STATUS, payload)) => serde_json::from_slice(&payload)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e)),
        _ => Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "no status from the daemon",
        )),
    }
}

/// The import set of the checked file (spec 030 FR14): `HeaderKey::socket_part` of its header and
/// options; empty (the first daemon) when the file cannot be read or its header does not parse,
/// which the daemon then reports or runs cold.
fn import_set(ctx: &ClientContext, check: &args::CheckArgs) -> String {
    let Ok(text) = std::fs::read_to_string(ctx.cwd.join(&check.file)) else {
        return String::new();
    };
    // `shellMain`'s `#lang` line.
    let text = match text.strip_prefix("#lang") {
        Some(rest) => &rest[rest.find('\n').unwrap_or(rest.len())..],
        None => text.as_str(),
    };
    super::cache::HeaderKey::of(text, &check.options_key())
        .map(|h| h.socket_part())
        .unwrap_or_default()
}

/// Before a new daemon starts for `socket`: stops the least recently used daemons of this binary
/// and environment past `SLEAN_TUNE=daemon-max` (default 3; spec 030 FR17), by the time their lock files
/// were last touched (after each request).
fn make_room(ctx: &ClientContext, socket: &Path) {
    let max = slean_config::env::tune_in::<usize>(
        ctx.var("SLEAN_TUNE").map(|v| v.as_os_str()),
        "daemon-max",
    )
    .unwrap_or(3)
    .max(1);
    let Ok(sockets) = ctx.sockets() else { return };
    let mut live: Vec<(std::time::SystemTime, PathBuf)> = sockets
        .into_iter()
        .filter(|s| s != socket && lock_held(s))
        .map(|s| {
            let used = std::fs::metadata(lock_path(&s))
                .and_then(|m| m.modified())
                .unwrap_or(std::time::UNIX_EPOCH);
            (used, s)
        })
        .collect();
    if live.len() < max {
        return;
    }
    live.sort();
    for (_, s) in &live[..live.len() + 1 - max] {
        let _ = control(s, Request::Stop);
    }
}
