//! `slean repl --serve`'s sessions in forked children (spec 034 FR13, DEC-7). The server process
//! runs no session itself: for each connection it reads the client's first lines (its directory
//! and first request), imports that request's header through the environment loader (spec 011 FR32)
//! (computing the imported states and freezing the environment, spec 010 FR26, so that no child's
//! reference counts write to its pages), then forks a child (spec 010 FR27) that serves the whole
//! session from that state and exits. The children share the imported environment copy-on-write,
//! a session that crashes or is killed ends alone (the server tells its client how), and the
//! server stays as it was: single-threaded between imports, which a fork needs.

use super::serve::{self, END_MARK};
use nix::sys::wait::{WaitPidFlag, WaitStatus, waitpid};
use nix::unistd::Pid;
use std::io::{Read as _, Write as _};
use std::os::fd::AsFd as _;
use std::os::unix::net::{UnixListener, UnixStream};
use std::time::{Duration, Instant};

/// How long the server waits for a new client's first request before forking without it.
const FIRST_REQUEST_WAIT: Duration = Duration::from_secs(2);

/// The most of a client's first lines the server reads before forking: a longer first request is
/// read by its session, its header not imported beforehand.
const FIRST_REQUEST_MAX: usize = 64 << 20;

/// How often (ms) the server looks at its sessions while no client connects.
const TICK_MS: u16 = 1000;

/// A session's process, and the server's end of its connection, on which the server tells the
/// client how the session ended when the child could not.
struct Session {
    pid: Pid,
    stream: UnixStream,
}

/// Serves `listener`'s connections, each in a child process, until the server is stopped; `lock`
/// is the socket's lock, which the children close.
pub(super) fn serve(listener: UnixListener, lock: std::fs::File) -> Result<(), String> {
    let mut sessions: Vec<Session> = Vec::new();
    loop {
        reap(&mut sessions);
        let mut fds = [nix::poll::PollFd::new(
            listener.as_fd(),
            nix::poll::PollFlags::POLLIN,
        )];
        match nix::poll::poll(&mut fds, TICK_MS) {
            Ok(0) => continue,
            Ok(_) => {}
            Err(nix::errno::Errno::EINTR) => continue,
            Err(e) => return Err(e.to_string()),
        }
        let stream = match listener.accept() {
            Ok((s, _)) => s,
            Err(e) => {
                eprintln!("slean repl --serve: {e}");
                continue;
            }
        };
        let read = read_first_request(&stream);
        if let Some(input) = first_input(&read) {
            if let Err(e) = super::command::preload_header(&input) {
                // The session imports it again, and reports the error as a reference session does.
                eprintln!(
                    "slean repl --serve: importing a session's header beforehand: {}",
                    super::io_uncaught(e).0
                );
            }
        }
        match slean_rt::task::fork_runtime() {
            Ok(0) => {
                // The child: no more connections, and no hold on the socket's lock.
                drop(listener);
                drop(lock);
                // Its last line tells the client how the session ended, an uncaught exception
                // included: 0 tells the server it did.
                serve::run_session(stream, read);
                let _ = std::io::stdout().flush();
                std::process::exit(0);
            }
            Ok(pid) => sessions.push(Session {
                pid: Pid::from_raw(pid),
                stream,
            }),
            Err(e) => {
                // A task or a thread still runs in this process (a session on a task, below):
                // this one runs on a task too.
                eprintln!("slean repl --serve: a session in the server's process: {e}");
                serve::spawn_session(stream, read);
            }
        }
    }
}

/// Waits for the sessions' processes that ended, telling the client of one that ended without
/// its last line how it ended: killed by a signal (a stack overflow, an abort), or an exit with
/// a code of its own (`IO.Process.exit` from `#eval`).
fn reap(sessions: &mut Vec<Session>) {
    sessions.retain_mut(|s| {
        let line = match waitpid(s.pid, Some(WaitPidFlag::WNOHANG)) {
            Ok(WaitStatus::StillAlive) => return true,
            Ok(WaitStatus::Exited(_, 0)) | Err(_) => None,
            Ok(WaitStatus::Exited(_, code)) => Some(format!("{END_MARK}exit {code}\n")),
            Ok(WaitStatus::Signaled(_, sig, _)) => {
                Some(format!("{END_MARK}signal {}\n", sig as i32))
            }
            Ok(_) => return true,
        };
        if let Some(line) = line {
            let _ = s.stream.write_all(line.as_bytes());
            let _ = s.stream.flush();
        }
        false
    });
}

/// The bytes of a new connection read before its session starts: its first line (the client's
/// directory) and its first request, up to the blank line that ends it, or what came within
/// [`FIRST_REQUEST_WAIT`].
fn read_first_request(stream: &UnixStream) -> Vec<u8> {
    let mut read = Vec::new();
    let start = Instant::now();
    let mut buf = [0u8; 1 << 16];
    let mut s = stream;
    while read.len() < FIRST_REQUEST_MAX && !has_first_request(&read) {
        let Some(left) = FIRST_REQUEST_WAIT.checked_sub(start.elapsed()) else {
            break;
        };
        if left.is_zero() || stream.set_read_timeout(Some(left)).is_err() {
            break;
        }
        match s.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => read.extend_from_slice(&buf[..n]),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(_) => break,
        }
    }
    let _ = stream.set_read_timeout(None);
    read
}

/// Whether `read` holds a whole first request: a line that is not the client's directory, then a
/// blank line.
fn has_first_request(read: &[u8]) -> bool {
    first_request_text(read).is_some()
}

/// The first request's text in the bytes read from a connection: the lines after the client's
/// directory line, up to the first blank line.
fn first_request_text(read: &[u8]) -> Option<&str> {
    let text = std::str::from_utf8(read).ok().or_else(|| {
        // A read can stop inside a character: the valid prefix.
        let e = std::str::from_utf8(read).err()?;
        std::str::from_utf8(&read[..e.valid_up_to()]).ok()
    })?;
    let body = match text.strip_prefix(END_MARK) {
        Some(rest) => &rest[rest.find('\n')? + 1..],
        None => text,
    };
    let body = body.trim_start_matches(['\n', '\r']);
    let end = body.find("\n\n").or_else(|| body.find("\n\r\n"))?;
    Some(&body[..end])
}

/// The input whose header a session's first request imports, when it is a reference request on
/// no environment: a command's text, or a file mode request's file (found against the client's
/// directory).
fn first_input(read: &[u8]) -> Option<String> {
    let text = first_request_text(read)?;
    let v: serde_json::Value = serde_json::from_str(text).ok()?;
    let o = v.as_object()?;
    if o.contains_key("env") || o.contains_key("slean") {
        return None;
    }
    if let Some(cmd) = o.get("cmd").and_then(|c| c.as_str()) {
        return Some(cmd.to_string());
    }
    let path = o.get("path")?.as_str()?;
    let path = std::path::Path::new(path);
    let path = match client_dir(read) {
        Some(dir) if path.is_relative() => dir.join(path),
        _ => path.to_path_buf(),
    };
    std::fs::read_to_string(path).ok()
}

/// The client's directory, from its first line.
fn client_dir(read: &[u8]) -> Option<std::path::PathBuf> {
    let text = std::str::from_utf8(read.get(..read.iter().position(|&b| b == b'\n')?)?).ok()?;
    let dir = text.strip_prefix(END_MARK)?.strip_prefix("cwd ")?;
    Some(std::path::PathBuf::from(dir))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 034 FR13: the server reads a client's directory line and its first request, up to
    /// the blank line, and imports the header of a command or a file mode request on no
    /// environment beforehand; nothing for other requests or a request not read whole.
    #[test]
    fn repl_fork_server_reads_the_first_request() {
        let read = b"\x01cwd /tmp/x\n{\"cmd\": \"import Lean\\ndef x := 1\"}\n\n{\"cmd\": \"#eval x\", \"env\": 0}\n\n";
        assert_eq!(
            first_request_text(read),
            Some("{\"cmd\": \"import Lean\\ndef x := 1\"}")
        );
        assert_eq!(
            first_input(read).as_deref(),
            Some("import Lean\ndef x := 1")
        );
        assert_eq!(client_dir(read), Some(std::path::PathBuf::from("/tmp/x")));
        // Not read whole yet: no blank line.
        assert!(!has_first_request(
            b"\x01cwd /tmp/x\n{\"cmd\": \"import Lean\"}\n"
        ));
        // No directory line (a client of its own); an environment; an extension request.
        assert_eq!(
            first_input(b"{\"cmd\": \"import Mathlib\"}\n\n").as_deref(),
            Some("import Mathlib")
        );
        assert_eq!(first_input(b"{\"cmd\": \"x\", \"env\": 0}\n\n"), None);
        assert_eq!(
            first_input(b"{\"cmd\": \"x\", \"slean\": {\"isolate\": true}}\n\n"),
            None
        );
        // A file mode request reads its file against the client's directory.
        let dir = std::env::temp_dir().join(format!("slean-fork-serve-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("a.lean"), "import Lean\n").unwrap();
        let read = format!("\u{1}cwd {}\n{{\"path\": \"a.lean\"}}\n\n", dir.display());
        assert_eq!(
            first_input(read.as_bytes()).as_deref(),
            Some("import Lean\n")
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
