//! spec 030 FR29: `lean --slean-fork-server <socket> <preload>`, the fork-server a native `lake
//! build` runs its modules' `lean` in (Phase 2a v0 of the in-process `lake build`; the client is
//! slean-build's `lake::fork_server`).
//!
//! The server starts as `lean` does up to option processing (slean-rt's `init_fork_server`),
//! then walks the imports its preload file lists (a module setup: `imports` and their
//! `importArts`) with slean-env's part memo recording: every dependency module's parts read once,
//! kept frozen, nothing finalized and no initializer run. It then serves jobs on a Unix socket, one
//! connection each: a JSON line `{"args": [...], "stdout": FILE, "stderr": FILE, "walk": FILE}`,
//! the arguments Lake gives `lean` and a module setup of the job's own imports, which the server
//! walks first (the parts of modules the build made since are read and kept then). Each job runs
//! in a child forked from the warm server (`fork_runtime`), its
//! standard streams on those files (`redirect_stdio`), as `lean <args>` (`run_shell`): its import
//! takes the kept parts instead of opening, mapping and validating the files again, and is
//! otherwise a fresh process's. The server answers with the child's pid (`{"pid": N}`) once it
//! forked it, then with its status once it exited (`{"code": N}` or `{"signal": N}`), or with
//! `{"declined": REASON}` without running it. The server ends within a second of the process that
//! started it, and its children die with it (the parent-death signal).

use nix::poll::{PollFd, PollFlags, PollTimeout, poll};
use nix::sys::signal::{SigSet, Signal};
use nix::sys::signalfd::{SfdFlags, SignalFd};
use std::io::{BufRead, BufReader, Write};
use std::os::fd::{AsFd, AsRawFd, OwnedFd};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;

pub const FLAG: &str = "--slean-fork-server";

/// `lean --slean-fork-server <socket> <preload>`; returns the exit code.
pub fn main(args: &[String]) -> i32 {
    let [socket, preload] = args else {
        eprintln!("usage: lean {FLAG} <socket> <preload>");
        return 2;
    };
    match serve(Path::new(socket), Path::new(preload)) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("slean fork-server: {e}");
            1
        }
    }
}

/// A job's child: its pid and the connection its status goes to.
struct Child {
    pid: nix::unistd::Pid,
    conn: UnixStream,
}

/// What the server's loop holds that a child must not keep.
struct Server {
    listener: UnixListener,
    /// SIGCHLD, blocked and read here: a child's exit is not read from descriptors it holds, since
    /// processes it forks (an image saver) would hold them past its exit.
    exits: SignalFd,
    sigchld: SigSet,
    children: Vec<Child>,
}

/// Set in the image a server runs itself again in, after a cold walk.
const REEXEC: &str = "SLEAN_INTERNAL_FORK_SERVER_AGAIN";

/// This process's threads (`/proc/self/status`), `None` where it cannot be read.
fn threads() -> Option<usize> {
    std::fs::read_to_string("/proc/self/status")
        .ok()?
        .lines()
        .find_map(|l| l.strip_prefix("Threads:"))?
        .trim()
        .parse()
        .ok()
}

fn serve(socket: &Path, preload: &Path) -> Result<(), String> {
    // The build that started the server: the server ends once it is gone. Not the parent-death
    // signal, which follows the thread that spawned the server (a build's short-lived starter).
    let parent = nix::unistd::getppid();
    slean_rt::startup::init_fork_server()?;
    // Native code of packages would be chosen from the modules a child reads (spec 015 FR4), which
    // the kept parts skip: such builds run `lean` themselves.
    let lean_path = std::env::var_os("LEAN_PATH").unwrap_or_default();
    if std::env::split_paths(&lean_path)
        .any(|d| slean_ir::jit::aot::manifest_for_lib_dir(&d).is_some_and(|m| m.is_file()))
    {
        return Err("ahead-of-time libraries on the search path".into());
    }
    slean_env::part_memo::record();
    let modules = preload_walk(preload)?;
    // A cold walk validated its files on workers (spec 017 FR28) that would outlive it: a fork
    // needs them gone.
    slean_olean::prevalidate::quiesce();
    // A cold walk also leaves alive the pools that decoded its stores and filled the region cache
    // (slean-db's, rayon's global one), which nothing stops: this process could fork no job. A
    // fresh image of the server walks the same modules again, warm (their regions cached, their
    // files recorded as validated), and keeps no other thread.
    let fresh_image = std::env::var_os(REEXEC).is_none();
    if fresh_image && threads().is_some_and(|n| n > 1) {
        use std::os::unix::process::CommandExt as _;
        let mut argv = std::env::args_os();
        let arg0 = argv.next().unwrap_or_else(|| "lean".into());
        let err = std::process::Command::new("/proc/self/exe")
            .arg0(arg0)
            .args(argv)
            .env(REEXEC, "1")
            .exec();
        return Err(format!(
            "could not run itself again after a cold walk: {err}"
        ));
    }
    let _ = std::fs::remove_file(socket);
    let listener = UnixListener::bind(socket).map_err(|e| format!("{}: {e}", socket.display()))?;
    let mut sigchld = SigSet::empty();
    sigchld.add(Signal::SIGCHLD);
    sigchld
        .thread_block()
        .map_err(|e| format!("sigprocmask: {e}"))?;
    let exits = SignalFd::with_flags(&sigchld, SfdFlags::SFD_CLOEXEC | SfdFlags::SFD_NONBLOCK)
        .map_err(|e| format!("signalfd: {e}"))?;
    let mut server = Server {
        listener,
        exits,
        sigchld,
        children: Vec::new(),
    };
    {
        let mut out = std::io::stdout().lock();
        let _ = writeln!(
            out,
            "ready {modules} {} {}",
            slean_env::part_memo::kept(),
            if fresh_image { "warm" } else { "cold" }
        );
        let _ = out.flush();
    }
    loop {
        let (accept, exited) = {
            let mut fds = [
                PollFd::new(server.listener.as_fd(), PollFlags::POLLIN),
                PollFd::new(server.exits.as_fd(), PollFlags::POLLIN),
            ];
            match poll(&mut fds, PollTimeout::from(1000u16)) {
                Ok(_) => {}
                Err(nix::errno::Errno::EINTR) => continue,
                Err(e) => return Err(format!("poll: {e}")),
            }
            if nix::unistd::getppid() != parent {
                return Ok(());
            }
            let ready = |f: &PollFd| f.revents().is_some_and(|r| !r.is_empty());
            (ready(&fds[0]), ready(&fds[1]))
        };
        if exited {
            while let Ok(Some(_)) = server.exits.read_signal() {}
            server.reap();
        }
        if accept {
            match server.listener.accept() {
                Ok((conn, _)) => {
                    if let Some(c) = server.start_job(conn) {
                        server.children.push(c);
                    }
                }
                Err(e) => eprintln!("slean fork-server: accept: {e}"),
            }
        }
    }
}

/// The modules the preload file lists, walked once with the part memo recording: the number of
/// modules the walk reached.
fn preload_walk(preload: &Path) -> Result<usize, String> {
    use lean_types::OptionApi as _;
    use lean_types::init::system::file_path::FilePathApi as _;
    use lean_types::lean::environment::{ImportStateApi as _, OLeanLevel};
    use lean_types::lean::setup::ModuleSetupApi as _;
    let file = lean_types::init::system::file_path::FilePath::mk(lean_obj::LString::new(
        &preload.display().to_string(),
    ));
    let setup = slean_env::setup::module_setup_load(&file).map_err(io_error)?;
    let imports = setup.imports_q().get().cloned().unwrap_or_default();
    // A `module`'s imports at the exported level, as `processHeader` imports them; anything else
    // (the preload) at the private level, every part.
    let level = if setup.is_module() {
        OLeanLevel::Exported
    } else {
        OLeanLevel::Private
    };
    let st = lean_calls::init::system::st::prim_mk_ref::<lean_obj::Obj, _>(
        lean_types::lean::environment::ImportState::mk(
            lean_containers::HashMapExt::empty(),
            lean_obj::LArray::new(),
        ),
    );
    slean_env::module_data::import_modules_core(
        &imports,
        level,
        lean_obj::Value::into_obj(setup.import_arts().clone()),
        (level as u8) < (OLeanLevel::Private as u8),
        false,
        &st,
    )
    .map_err(io_error)?;
    Ok(lean_calls::init::system::st::r_ref_get_(&st)
        .module_names()
        .len())
}

fn io_error(e: lean_types::init::system::io_error::Error) -> String {
    slean_init::system::init::system::io_error::to_string(e)
        .as_str()
        .to_owned()
}

impl Server {
    /// Reads a job from `conn` and forks its child: `None` when the job was answered at once
    /// (declined, malformed) or the connection failed.
    fn start_job(&self, conn: UnixStream) -> Option<Child> {
        let mut line = String::new();
        if BufReader::new(&conn).read_line(&mut line).is_err() {
            return None;
        }
        let job: serde_json::Value = match serde_json::from_str(&line) {
            Ok(v) => v,
            Err(e) => {
                answer(
                    &conn,
                    serde_json::json!({ "declined": format!("malformed job: {e}") }),
                );
                return None;
            }
        };
        let strings = |k: &str| -> Option<Vec<String>> {
            job.get(k)?
                .as_array()?
                .iter()
                .map(|a| a.as_str().map(String::from))
                .collect()
        };
        let (Some(args), Some(stdout), Some(stderr)) = (
            strings("args"),
            job.get("stdout").and_then(|v| v.as_str()),
            job.get("stderr").and_then(|v| v.as_str()),
        ) else {
            answer(&conn, serde_json::json!({ "declined": "malformed job" }));
            return None;
        };
        // The job's own imports, read here first (kept for every later child too); a walk that
        // fails leaves the child to read, and report, for itself.
        if let Some(walk) = job.get("walk").and_then(|v| v.as_str()) {
            let _ = preload_walk(Path::new(walk));
            slean_olean::prevalidate::quiesce();
        }
        match slean_rt::task::fork_runtime() {
            Err(e) => {
                answer(&conn, serde_json::json!({ "declined": e }));
                None
            }
            Ok(0) => {
                // The child: none of the server's descriptors, and SIGCHLD as a fresh process has
                // it. It never returns to the loop, so closing them by number is final.
                let _ = nix::unistd::close(self.listener.as_raw_fd());
                let _ = nix::unistd::close(self.exits.as_raw_fd());
                for c in &self.children {
                    let _ = nix::unistd::close(c.conn.as_raw_fd());
                }
                let _ = nix::unistd::close(conn.as_raw_fd());
                let _ = self.sigchld.thread_unblock();
                let _ = nix::sys::prctl::set_pdeathsig(Signal::SIGKILL);
                std::process::exit(run_job(&args, Path::new(stdout), Path::new(stderr)))
            }
            Ok(pid) => {
                // The client registers the job's process with the build's children (spec 031
                // FR22).
                answer(&conn, serde_json::json!({ "pid": pid }));
                Some(Child {
                    pid: nix::unistd::Pid::from_raw(pid),
                    conn,
                })
            }
        }
    }

    /// Answers the jobs whose children exited with their status.
    fn reap(&mut self) {
        use nix::sys::wait::{WaitPidFlag, WaitStatus, waitpid};
        loop {
            let (pid, v) = match waitpid(None, Some(WaitPidFlag::WNOHANG)) {
                Ok(WaitStatus::Exited(pid, code)) => (pid, serde_json::json!({ "code": code })),
                Ok(WaitStatus::Signaled(pid, sig, _)) => {
                    (pid, serde_json::json!({ "signal": sig as i32 }))
                }
                Ok(WaitStatus::StillAlive) | Err(nix::errno::Errno::ECHILD) => return,
                Err(nix::errno::Errno::EINTR) | Ok(_) => continue,
                Err(e) => {
                    eprintln!("slean fork-server: waitpid: {e}");
                    return;
                }
            };
            if let Some(k) = self.children.iter().position(|c| c.pid == pid) {
                let c = self.children.swap_remove(k);
                answer(&c.conn, v);
            }
        }
    }
}

/// In a job's child: `lean <args>` with its standard streams on the job's files.
fn run_job(args: &[String], stdout: &Path, stderr: &Path) -> i32 {
    let open = |p: &Path| std::fs::File::create(p).map(OwnedFd::from);
    match (open(stdout), open(stderr)) {
        (Ok(out), Ok(err)) => {
            if slean_rt::process::redirect_stdio(out, err).is_err() {
                return 1;
            }
            slean_rt::startup::run_shell(args)
        }
        _ => 1,
    }
}

fn answer(mut conn: &UnixStream, v: serde_json::Value) {
    let _ = writeln!(conn, "{v}");
    let _ = conn.flush();
}
