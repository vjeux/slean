//! spec 031 FR66: `lean --lake-worker`, the `lean` slean's `lake build` runs its modules in when its
//! workers are on (`SLEAN_TUNE=lake-workers=N`): Lean's runtime set up once, as `lean` sets it up,
//! by slean-rt's fork server (spec 010 FR33: single-threaded, no task manager), then one request
//! after another from standard input, each run as a new `lean` with its command line would run, in
//! a child forked for it (`fork_runtime`, `run_shell`), whose standard output and error are taken
//! for the answer. A child starts with the runtime initialized: no process start, no dynamic
//! linking, no package initializers. (spec 011 FR32's environment loader will run requests in the
//! worker itself, its imports kept, behind the same protocol.)
//!
//! The protocol, on the worker's standard input and output: once set up, the worker writes the line
//! `ready`; then a request is one JSON line
//! `{"id": N, "argv": [ARG, ...], "cwd": DIR, "env": [[NAME, VALUE], ...]}` (`argv` without the
//! program's name); its answer one JSON line `{"id": N, "exit": CODE, "stdout": LEN, "stderr": LEN}`
//! followed by the standard output's `LEN` bytes and the standard error's, or
//! `{"id": N, "declined": WHY}`, and the build runs `lean` itself. A request whose `env` names a
//! variable the worker's environment (the build's, from when the build started it) holds otherwise
//! is declined: the runtime read `LEAN_PATH` once, at its setup. The worker ends at the end of its
//! input; its children die with it.

use nix::poll::{PollFd, PollFlags, PollTimeout, poll};
use nix::sys::wait::{WaitStatus, waitpid};
use serde_json::{Value as Json, json};
use std::io::{BufRead, Read, Write};
use std::os::fd::{AsFd, OwnedFd};

/// `lean --lake-worker`.
pub const FLAG: &str = "--lake-worker";

/// `lean --lake-worker`; returns the exit code.
pub fn main() -> i32 {
    // Native code of the packages, as the frontend loads it (spec 015 FR4), before the setup: the
    // children inherit it.
    slean_build::aot::load_from_env();
    slean_olean_abi::externs::set_olean_read_hook(slean_build::aot::note_import);
    if let Err(e) = slean_rt::startup::init_fork_server() {
        eprintln!("lean {FLAG}: {e}");
        return 1;
    }
    // No validation threads (they would refuse every later fork).
    slean_olean::prevalidate::disable();
    // The requests read and the answers written through descriptors of their own, not Rust's
    // standard streams, whose locks a child would inherit held.
    let (Ok(input), Ok(output)) = (
        nix::unistd::dup(std::io::stdin().as_fd()),
        nix::unistd::dup(std::io::stdout().as_fd()),
    ) else {
        return 1;
    };
    let input = std::io::BufReader::new(std::fs::File::from(input));
    let mut out = std::fs::File::from(output);
    if writeln!(out, "ready").is_err() {
        return 1;
    }
    for line in input.lines() {
        let Ok(line) = line else {
            return 1;
        };
        let (id, answer) = match serde_json::from_str::<Json>(&line) {
            Ok(req) => (req.get("id").cloned().unwrap_or(Json::Null), serve(&req)),
            Err(e) => (Json::Null, Err(format!("not a request: {e}"))),
        };
        let written = match answer {
            Ok(ran) => writeln!(
                out,
                "{}",
                json!({"id": id, "exit": ran.exit, "stdout": ran.stdout.len(), "stderr": ran.stderr.len()})
            )
            .and_then(|()| out.write_all(&ran.stdout))
            .and_then(|()| out.write_all(&ran.stderr)),
            Err(why) => writeln!(out, "{}", json!({"id": id, "declined": why})),
        };
        if written.is_err() {
            return 1;
        }
    }
    0
}

/// What a request's `lean` did.
struct Ran {
    exit: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

/// Runs the request `req` in a forked child; `Err` declines it.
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
    let (out_r, out_w) = nix::unistd::pipe().map_err(|e| format!("pipe: {e}"))?;
    let (err_r, err_w) = nix::unistd::pipe().map_err(|e| format!("pipe: {e}"))?;
    match slean_rt::task::fork_runtime()? {
        0 => {
            drop((out_r, err_r));
            std::process::exit(child(&argv, cwd, out_w, err_w))
        }
        pid => {
            drop((out_w, err_w));
            let (stdout, stderr) = drain(out_r, err_r);
            let pid = nix::unistd::Pid::from_raw(pid);
            let exit = loop {
                match waitpid(pid, None) {
                    Ok(WaitStatus::Exited(_, code)) => break code,
                    // As Lean's `Process.wait` reports a signal.
                    Ok(WaitStatus::Signaled(_, sig, _)) => break 128 + sig as i32,
                    Err(nix::errno::Errno::EINTR) | Ok(_) => continue,
                    Err(e) => return Err(format!("waitpid: {e}")),
                }
            };
            Ok(Ran {
                exit,
                stdout,
                stderr,
            })
        }
    }
}

/// In the child: no standard input (as the build's `lean` has none), its output and error on the
/// pipes, the request's directory, then `lean <argv>`.
fn child(argv: &[String], cwd: &str, out: OwnedFd, err: OwnedFd) -> i32 {
    let _ = nix::sys::prctl::set_pdeathsig(nix::sys::signal::Signal::SIGKILL);
    let Ok(null) = std::fs::File::open("/dev/null") else {
        return 1;
    };
    if nix::unistd::dup2_stdin(&null).is_err()
        || nix::unistd::dup2_stdout(&out).is_err()
        || nix::unistd::dup2_stderr(&err).is_err()
        || std::env::set_current_dir(cwd).is_err()
    {
        return 1;
    }
    drop((null, out, err));
    // spec 038 DEC-3: `--no-proof-cache`, as `lean` takes it before Lean's option parsing.
    let argv: Vec<String> = if argv.iter().any(|a| a == "--no-proof-cache") {
        slean_elab::proof_cache::disable();
        argv.iter()
            .filter(|a| *a != "--no-proof-cache")
            .cloned()
            .collect()
    } else {
        argv.to_vec()
    };
    slean_rt::startup::run_shell(&argv)
}

/// Both pipes read to their ends, on this thread (the worker forks again: it keeps no other).
fn drain(out: OwnedFd, err: OwnedFd) -> (Vec<u8>, Vec<u8>) {
    let (mut out, mut err) = (std::fs::File::from(out), std::fs::File::from(err));
    let (mut o, mut e) = (Vec::new(), Vec::new());
    let (mut out_open, mut err_open) = (true, true);
    let mut buf = vec![0u8; 1 << 16];
    while out_open || err_open {
        let mut fds = Vec::new();
        if out_open {
            fds.push(PollFd::new(out.as_fd(), PollFlags::POLLIN));
        }
        if err_open {
            fds.push(PollFd::new(err.as_fd(), PollFlags::POLLIN));
        }
        match poll(&mut fds, PollTimeout::NONE) {
            Ok(_) => {}
            Err(nix::errno::Errno::EINTR) => continue,
            Err(_) => break,
        }
        let ready: Vec<bool> = fds
            .iter()
            .map(|f| f.revents().is_some_and(|r| !r.is_empty()))
            .collect();
        drop(fds);
        let mut ready = ready.into_iter();
        if out_open && ready.next() == Some(true) {
            match out.read(&mut buf) {
                Ok(0) | Err(_) => out_open = false,
                Ok(n) => o.extend_from_slice(&buf[..n]),
            }
        }
        if err_open && ready.next() == Some(true) {
            match err.read(&mut buf) {
                Ok(0) | Err(_) => err_open = false,
                Ok(n) => e.extend_from_slice(&buf[..n]),
            }
        }
    }
    (o, e)
}
