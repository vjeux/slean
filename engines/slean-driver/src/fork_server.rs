//! spec 042 FR4: the per-user fork server of `lean FILE.lean` runs (on Linux with slean's runtime;
//! elsewhere every `lean` runs by itself).
//!
//! A `lean` whose command line runs a file (one of its arguments a `.lean` file, no option that
//! changes the process but plugins and dynamic libraries: `worker_decline::served`) asks the fork
//! server of its environment for a process
//! forked from it, which runs `lean <args>` in its directory, its standard streams relayed to this
//! one's, and exits with its exit code: the language server's zygote (spec 042 FR1) and its shim's
//! protocol, the zygote started on its own and kept while it is used. Its socket is named after
//! everything a run reads from its process: the `lean` binary (its path, size and modification
//! time) and the environment (every variable but the shell's own `PWD`, `OLDPWD`, `SHLVL` and
//! `_`), so a run is only ever forked from a server its own command would have started. The
//! server holds what packs build (spec 042 FR3: pure data, no environment, no initializer) and the
//! imports it froze (FR2, which the covering rule of spec 011 FR32 keeps from changing a later
//! run), and ends after [`IDLE_S`] seconds without a run.
//!
//! The first run of an environment starts its server, under a lock (one server per socket),
//! and waits for it to be ready; a server that cannot start leaves the run to this process.

use std::io::{BufRead, BufReader};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};

/// Seconds a fork server is kept without a run.
pub const IDLE_S: u64 = 1800;

/// The most fork servers a user's runtime directory keeps at once (each holds the packs' parts
/// its runs import, gigabytes for Mathlib's): a run of another environment ends the one used
/// longest ago, once it ran nothing for [`EVICT_IDLE`]; with none such, the run runs by itself.
/// A test suite whose runs each have their environment (the oracle's) keeps at most these.
pub const MAX_SERVERS: usize = 2;

/// How long a fork server was sent no run before another one's start may end it.
pub const EVICT_IDLE: std::time::Duration = std::time::Duration::from_secs(60);

/// Asks the fork server (or import parent) of `sock` to end once its runs did.
pub fn shut_down(sock: &Path) {
    use std::io::Write;
    if let Ok(mut c) = UnixStream::connect(sock) {
        let _ = writeln!(c, "{}", serde_json::json!({ "shutdown": true }));
        let mut line = String::new();
        let _ = BufReader::new(c).read_line(&mut line);
    }
}

/// The live fork servers of `dir` (its pristine zygotes' sockets), the stale sockets removed.
pub fn live_servers(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let Ok(rd) = std::fs::read_dir(dir) else {
        return out;
    };
    for e in rd.flatten() {
        let name = e.file_name();
        let name = name.to_string_lossy();
        let Some(hex) = name
            .strip_prefix("fork-")
            .and_then(|n| n.strip_suffix(".sock"))
        else {
            continue;
        };
        if hex.len() != 16 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            continue;
        }
        let path = e.path();
        if UnixStream::connect(&path).is_ok() {
            out.push(path);
        } else {
            let _ = std::fs::remove_file(&path);
        }
    }
    out
}

/// When the fork server of `sock` was last asked for a run (its `.used` file's time).
fn last_used(sock: &Path) -> std::time::SystemTime {
    std::fs::metadata(sock.with_extension("used"))
        .and_then(|m| m.modified())
        .unwrap_or(std::time::UNIX_EPOCH)
}

/// The variable that makes a `lean` run by itself what it would ask the fork server for: set
/// for a run an import parent sent back fresh (spec 011 FR32), and to measure the path of a
/// platform without `fork`.
pub const OFF: &str = "SLEAN_INTERNAL_NO_FORK_SERVER";

/// `Some(exit code)` once a run of `args` (without the program's name) forked from the fork
/// server ended; `None` when this process runs it itself (not a file's run, [`OFF`] set, or no
/// server could take it: nothing was read from standard input yet).
pub fn client(args: &[String]) -> Option<i32> {
    if std::env::var_os(OFF).is_some() {
        return None;
    }
    // A file's run: Lake's module runs name the file before their output options.
    if !args.iter().any(|a| a.ends_with(".lean")) {
        return None;
    }
    let cwd = std::env::current_dir().ok()?;
    // A run loading plugins or dynamic libraries is forked from the pristine zygote (`fresh`).
    let fresh = crate::worker_decline::served(args, &cwd).ok()?;
    let sock = socket_path()?;
    if UnixStream::connect(&sock).is_err() {
        start(&sock)?;
    }
    // When it was last used, for the cap of `MAX_SERVERS`.
    if let Ok(f) = std::fs::File::create(sock.with_extension("used")) {
        let _ = f.set_modified(std::time::SystemTime::now());
    }
    crate::worker_zygote::shim_with(&sock, args, fresh)
}

/// The fork server's socket for this process's `lean` binary and environment, in the user's
/// runtime directory (`$XDG_RUNTIME_DIR/slean`, else `/tmp/slean-<uid>`, made private).
fn socket_path() -> Option<PathBuf> {
    use std::hash::{Hash, Hasher};
    use std::os::unix::fs::DirBuilderExt;
    let dir = match std::env::var_os("XDG_RUNTIME_DIR") {
        Some(d) => PathBuf::from(d).join("slean"),
        None => {
            // This process's user.
            let uid = nix::unistd::getuid().as_raw();
            PathBuf::from(format!("/tmp/slean-{uid}"))
        }
    };
    std::fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&dir)
        .ok()?;
    let exe = std::env::current_exe().ok()?.canonicalize().ok()?;
    let meta = std::fs::metadata(&exe).ok()?;
    // `DefaultHasher::new` hashes with fixed keys: the same name in every process.
    let mut h = std::collections::hash_map::DefaultHasher::new();
    exe.hash(&mut h);
    meta.len().hash(&mut h);
    meta.modified().ok()?.hash(&mut h);
    let mut env: Vec<(std::ffi::OsString, std::ffi::OsString)> = std::env::vars_os()
        // `SLEAN_INTERNAL_NATIVE_IMPORTS` goes with each run (spec 015 FR21: Lake names a file
        // for each module importing a precompiled library), not in the server's name.
        .filter(|(k, _)| {
            ![
                "PWD",
                "OLDPWD",
                "SHLVL",
                "_",
                crate::worker_zygote::NATIVE_IMPORTS,
            ]
            .iter()
            .any(|s| k == s)
        })
        .collect();
    env.sort();
    env.hash(&mut h);
    let name = format!("fork-{:016x}.sock", h.finish());
    // A socket's path holds at most 107 bytes, and an import parent's and a run's sockets are
    // named longer beside it: a runtime directory too deep for them falls back to `/tmp`'s.
    if dir.join(&name).as_os_str().len() > 90 {
        let uid = nix::unistd::getuid().as_raw();
        let tmp = PathBuf::from(format!("/tmp/slean-{uid}"));
        std::fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&tmp)
            .ok()?;
        return Some(tmp.join(name));
    }
    Some(dir.join(name))
}

/// Starts the fork server of `sock` (unless another process just did), detached in a process
/// group of its own, and waits until it is ready; `None` when it could not start.
fn start(sock: &Path) -> Option<()> {
    use std::os::unix::process::CommandExt;
    use std::process::{Command, Stdio};
    let lock = std::fs::File::create(sock.with_extension("lock")).ok()?;
    let _held = nix::fcntl::Flock::lock(lock, nix::fcntl::FlockArg::LockExclusive).ok()?;
    if UnixStream::connect(sock).is_ok() {
        return Some(());
    }
    // At most `MAX_SERVERS` servers in the directory, its starts one at a time.
    let dir = sock.parent()?;
    let all = std::fs::File::create(dir.join("servers.lock")).ok()?;
    let _all = nix::fcntl::Flock::lock(all, nix::fcntl::FlockArg::LockExclusive).ok()?;
    let live = live_servers(dir);
    if live.len() >= MAX_SERVERS {
        let oldest = live.iter().min_by_key(|s| last_used(s))?;
        let idle = last_used(oldest).elapsed().unwrap_or_default();
        if idle < EVICT_IDLE {
            return None;
        }
        shut_down(oldest);
    }
    let mut server = Command::new(std::env::current_exe().ok()?)
        .arg(crate::worker_zygote::FLAG)
        .arg(sock)
        .arg(crate::worker_zygote::IDLE_FLAG)
        .arg(IDLE_S.to_string())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .process_group(0)
        .spawn()
        .ok()?;
    let mut line = String::new();
    BufReader::new(server.stdout.take()?)
        .read_line(&mut line)
        .ok()?;
    // The server outlives this process (its parent once this one exits is the system's).
    (line.trim() == "ready").then_some(())
}
