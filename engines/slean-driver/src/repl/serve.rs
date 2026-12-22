//! `slean repl --serve SOCKET` (spec 034 FR6): one process serving the sessions of many clients
//! over a Unix socket, so that they share what they import (the environment loader's imports, spec 011 FR32) instead of each
//! process building its own copy of `import Mathlib`. Each connection is one REPL session, the
//! protocol unchanged; `slean repl` with `SLEAN_REPL_SERVER=SOCKET` is such a client, so that a
//! harness that starts its REPL processes as before gets them served by one process. The end of
//! a session is told to the client by a last line, `\u{1}exit CODE MESSAGE` (no response starts
//! with that byte), so that the client process can end as the reference's would; a client tells
//! its directory by a first line, `\u{1}cwd DIR`, against which the files its requests name are
//! found.
//!
//! Each session runs on a task of the server's process (spec 034 FR13), its header imported
//! through the process's environment loader (spec 011 FR32): the sessions share the imports.
//!
//! Sessions of different headers do not share a process (spec 011 FR32: a session sees what its
//! own imports' initializers did, as its own process would): a client first asks the server for
//! the server of its session's header (`\u{1}lineage KEY`, the header's key), which the server
//! starts as a child of its own at [`lineage_socket`] and answers with (`\u{1}at PATH`); the client
//! then holds its session there.

use super::pipeline::{self, Out};
use super::{State, Uncaught};
use lean_obj::{Nat, Obj, Value as _};
use slean_base::sync::{Arc, Mutex};
use std::io::BufReader;
#[cfg(windows)]
use std::net::{TcpListener as ReplListener, TcpStream as ReplStream};
#[cfg(unix)]
use std::os::unix::net::{UnixListener as ReplListener, UnixStream as ReplStream};
use std::path::Path;

/// The first byte of the line that ends a session.
pub const END_MARK: char = '\u{1}';

/// `Task.Priority.max`: each session has its own thread.
const PRIO_MAX: usize = 8;

/// Serves sessions on `path` until the process is stopped.
pub fn serve(path: &Path) -> Result<(), Uncaught> {
    let err =
        |e: &dyn std::fmt::Display| Uncaught(format!("slean repl --serve {}: {e}", path.display()));
    // One server a socket: the one holding SOCKET.lock, for its whole life. Clients that find no
    // server start one each; all but one of them leave here.
    let lock = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(path.with_extension("lock"))
        .map_err(|e| err(&e))?;
    match lock.try_lock() {
        Ok(()) => {}
        Err(std::fs::TryLockError::WouldBlock) => return Ok(()),
        Err(std::fs::TryLockError::Error(e)) => return Err(err(&e)),
    }
    // A socket file now is one a server that is gone left.
    let _ = std::fs::remove_file(path);
    #[cfg(unix)]
    let listener = ReplListener::bind(path).map_err(|e| err(&e))?;
    #[cfg(windows)]
    let listener = {
        let l = ReplListener::bind("127.0.0.1:0").map_err(|e| err(&e))?;
        let addr = l.local_addr().map_err(|e| err(&e))?;
        std::fs::write(path, format!("{addr}\n")).map_err(|e| err(&e))?;
        l
    };
    let base = path.to_path_buf();
    for conn in listener.incoming() {
        match conn {
            Ok(stream) => {
                let base = base.clone();
                // The connection's first line, on a thread of its own: a request for a header's
                // server is answered there; a session goes on on a task of this process.
                std::thread::spawn(move || route(stream, &base));
            }
            Err(e) => eprintln!("slean repl --serve: {e}"),
        }
    }
    drop(lock);
    Ok(())
}

/// The prefix of a client's request for the server of its session's header (its key).
pub const LINEAGE: &str = "lineage ";

/// The prefix of the server's answer to [`LINEAGE`]: the socket of that header's server.
pub const AT: &str = "at ";

/// A connection's first line: a request for the server of a header ([`LINEAGE`]), answered with
/// its socket, started as a child of this process when none answers there ([`AT`]); or a session's
/// first line, the session then run here ([`spawn_session`]).
fn route(mut stream: ReplStream, base: &Path) {
    use std::io::{Read as _, Write as _};
    let mut first = Vec::new();
    let mut byte = [0u8; 1];
    while first.last() != Some(&b'\n') {
        match stream.read(&mut byte) {
            Ok(1) => first.push(byte[0]),
            _ => break,
        }
    }
    let line = String::from_utf8_lossy(&first).into_owned();
    let Some(key) = line
        .strip_prefix(END_MARK)
        .and_then(|l| l.strip_prefix(LINEAGE))
        .map(|k| k.trim_end_matches('\n'))
    else {
        spawn_session(stream, first);
        return;
    };
    let answer = match lineage_server(base, key) {
        Ok(sock) => format!("{END_MARK}{AT}{}\n", sock.display()),
        Err(e) => format!("{END_MARK}exit 1 {}\n", serde_json::Value::String(e)),
    };
    let _ = stream.write_all(answer.as_bytes());
}

/// The socket of the server of the header `key`, next to this server's `base`: one per header
/// (FNV-1a of the key, stable across processes).
fn lineage_socket(base: &Path, key: &str) -> std::path::PathBuf {
    let h = key.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
    });
    let mut s = base.as_os_str().to_owned();
    s.push(format!(".{h:016x}.sock"));
    std::path::PathBuf::from(s)
}

/// The server of the header `key` ([`lineage_socket`]), started as a child of this process
/// (`slean repl --serve`, its messages in its socket's `.log`) unless one answers there; its socket
/// once it accepts connections.
fn lineage_server(base: &Path, key: &str) -> Result<std::path::PathBuf, String> {
    static STARTING: Mutex<()> = Mutex::new(());
    let sock = lineage_socket(base, key);
    let _one = STARTING.lock().unwrap_or_else(|e| e.into_inner());
    if super::supervise::connect_repl(&sock).is_ok() {
        return Ok(sock);
    }
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let log = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(sock.with_extension("log"))
        .map_err(|e| format!("{}.log: {e}", sock.display()))?;
    std::process::Command::new(exe)
        .args(["repl", "--serve"])
        .arg(&sock)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(log)
        .spawn()
        .map_err(|e| format!("starting the server of a header at {}: {e}", sock.display()))?;
    let started = std::time::Instant::now();
    loop {
        match super::supervise::connect_repl(&sock) {
            Ok(_) => return Ok(sock),
            Err(e) if started.elapsed() > std::time::Duration::from_secs(60) => {
                return Err(format!("the server of a header at {}: {e}", sock.display()));
            }
            Err(_) => std::thread::sleep(std::time::Duration::from_millis(20)),
        }
    }
}

/// One client's session on its own task of this process: [`run_session`] on its connection,
/// `read` the bytes of it the server has read already.
pub(super) fn spawn_session(stream: ReplStream, read: Vec<u8>) {
    let conn = Mutex::new(Some((stream, read)));
    let act = lean_obj::closure::Closure::from_fn(1, move |_world| {
        if let Some((stream, read)) = conn.lock().unwrap_or_else(|e| e.into_inner()).take() {
            run_session(stream, read);
        }
        lean_obj::closure::est_out(Ok::<Obj, Obj>(Obj::boxed(0)))
    });
    let t = slean_init::system::init::system::io::io_as_task(act.into_obj(), Nat::small(PRIO_MAX));
    drop(t);
}

/// One client's session: the loop on its connection (`read`, the bytes of it the server has read
/// already, then the rest), then the line that tells the client how the session ended.
pub(super) fn run_session(stream: ReplStream, read: Vec<u8>) {
    let Ok(input) = stream.try_clone() else {
        return;
    };
    let out: Out = Arc::new(Mutex::new(stream));
    let input = std::io::Read::chain(std::io::Cursor::new(read), input);
    // The client's directory, when its first line tells it (`slean repl` clients do).
    let mut reader = BufReader::new(input);
    let mut first = String::new();
    let _ = std::io::BufRead::read_line(&mut reader, &mut first);
    let rest: Box<dyn std::io::BufRead + Send> = if begin_client(&first) {
        Box::new(reader)
    } else {
        Box::new(BufReader::new(std::io::Read::chain(
            std::io::Cursor::new(first.into_bytes()),
            reader,
        )))
    };
    let mut state = State::default();
    let r = pipeline::session_loop(&mut state, rest, &out);
    let line = match r {
        Ok(()) => format!("{END_MARK}exit 0\n"),
        Err(Uncaught(m)) => format!("{END_MARK}exit 1 {}\n", serde_json::Value::String(m)),
    };
    let mut o = out.lock().unwrap_or_else(|e| e.into_inner());
    let _ = o.write_all(line.as_bytes());
    let _ = o.flush();
}

/// Starts a client's session on this thread from its first line: the client's directory when the
/// line tells it (`true`: the line is consumed), else none, so that a client never finds files in
/// the directory of an earlier client this thread served (spec 034 FR6).
fn begin_client(first: &str) -> bool {
    let dir = first
        .strip_prefix(END_MARK)
        .and_then(|l| l.strip_prefix("cwd "))
        .map(|d| std::path::PathBuf::from(d.trim_end_matches('\n')));
    let told = dir.is_some();
    super::set_client_dir(dir);
    told
}

/// How a session ended, as its client reads it from the last line.
#[derive(Debug, PartialEq, Eq)]
pub enum End {
    /// The exit code, and the uncaught exception's message.
    Exit(i32, Option<String>),
}

/// A session's end as a client reads it: the exit code and the uncaught exception's message.
pub fn parse_end(line: &str) -> Option<End> {
    let rest = line
        .strip_prefix(END_MARK)?
        .strip_prefix("exit ")?
        .trim_end();
    let (code, msg) = match rest.split_once(' ') {
        Some((c, m)) => (c, serde_json::from_str::<String>(m).ok()),
        None => (rest, None),
    };
    Some(End::Exit(code.parse().ok()?, msg))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 034 FR6: each client's session sets its thread's client directory, so a client
    /// without a `cwd` line finds files as it names them, not in the directory of an earlier
    /// client the same thread served.
    #[test]
    fn a_client_session_does_not_inherit_an_earlier_clients_directory() {
        assert!(begin_client(&format!("{END_MARK}cwd /tmp/a\n")));
        assert_eq!(super::super::client_path("x.lean"), "/tmp/a/x.lean");
        assert!(!begin_client("{\"cmd\": \"def x := 1\"}\n"));
        assert_eq!(super::super::client_path("x.lean"), "x.lean");
    }

    /// spec 034 FR13: a session's last line tells an exit code (with an uncaught exception's
    /// message); any other line is a response's.
    #[test]
    fn repl_serve_end_lines_tell_exit_codes() {
        assert_eq!(parse_end("\u{1}exit 0\n"), Some(End::Exit(0, None)));
        assert_eq!(
            parse_end("\u{1}exit 1 \"boom\"\n"),
            Some(End::Exit(1, Some("boom".into())))
        );
        assert_eq!(parse_end("{\"env\": 0}\n"), None);
        assert_eq!(parse_end("\u{1}exit x\n"), None);
    }
}
