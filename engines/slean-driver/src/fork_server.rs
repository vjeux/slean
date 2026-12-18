//! spec 042 FR4: the per-user fork server of `lean FILE.lean` runs (under
//! `SLEAN_TUNE=fork-server=on`, until the benchmark of every use case picks; then the key goes,
//! spec 006 FR11).
//!
//! A `lean` whose command line runs a file (one of its arguments a `.lean` file, no option that
//! changes the process: `worker_decline`'s) asks the fork server of its environment for a process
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

/// `Some(exit code)` once a run of `args` (without the program's name) forked from the fork
/// server ended; `None` when this process runs it itself (no server asked for, not a file's run,
/// or no server could take it: nothing was read from standard input yet).
pub fn client(args: &[String]) -> Option<i32> {
    if slean_base::env::tune::<String>("fork-server").as_deref() != Some("on") {
        return None;
    }
    // A file's run: Lake's module runs name the file before their output options.
    if !args.iter().any(|a| a.ends_with(".lean")) {
        return None;
    }
    let cwd = std::env::current_dir().ok()?;
    if crate::worker_decline::declined(args, &cwd).is_some() {
        return None;
    }
    let sock = socket_path()?;
    if UnixStream::connect(&sock).is_err() {
        start(&sock)?;
    }
    crate::worker_zygote::shim_with(&sock, args)
}

/// The fork server's socket for this process's `lean` binary and environment, in the user's
/// runtime directory (`$XDG_RUNTIME_DIR/slean`, else `/tmp/slean-<uid>`, made private).
fn socket_path() -> Option<PathBuf> {
    use std::hash::{Hash, Hasher};
    use std::os::unix::fs::DirBuilderExt;
    let dir = match std::env::var_os("XDG_RUNTIME_DIR") {
        Some(d) => PathBuf::from(d).join("slean"),
        None => {
            // This process's user: the owner of its `/proc` directory.
            let uid = std::os::unix::fs::MetadataExt::uid(&std::fs::metadata("/proc/self").ok()?);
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
        .filter(|(k, _)| !["PWD", "OLDPWD", "SHLVL", "_"].iter().any(|s| k == s))
        .collect();
    env.sort();
    env.hash(&mut h);
    let name = format!("fork-{:016x}.sock", h.finish());
    // A socket's path holds at most 107 bytes, and an import parent's and a run's sockets are
    // named longer beside it: a runtime directory too deep for them falls back to `/tmp`'s.
    if dir.join(&name).as_os_str().len() > 90 {
        let uid = std::os::unix::fs::MetadataExt::uid(&std::fs::metadata("/proc/self").ok()?);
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
