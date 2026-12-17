//! `slean repl --serve SOCKET` (spec 034 FR6): one process serving the sessions of many clients
//! over a Unix socket, so that they share what they import (the environment loader's imports, spec 011 FR32) instead of each
//! process building its own copy of `import Mathlib`. Each connection is one REPL session, the
//! protocol unchanged; `slean repl` with `SLEAN_REPL_SERVER=SOCKET` is such a client, so that a
//! harness that starts its REPL processes as before gets them served by one process. The end of
//! a session is told to the client by a last line, `\u{1}exit CODE MESSAGE` (no response starts
//! with that byte), or `\u{1}signal N` for a session process a signal killed (spec 034 FR13), so
//! that the client process can end as the reference's would; a client tells its directory by a
//! first line, `\u{1}cwd DIR`, against which the files its requests name are found.
//!
//! Each session runs in a child process forked from the server once the session's header is
//! imported there (repl/fork_serve.rs, spec 034 FR13), so that the sessions share the imported
//! environment's pages and a session that crashes ends alone; with `SLEAN_OFF=repl-fork`, or when
//! the server cannot fork, a session runs on a task of the server's own process.

use super::pipeline::{self, Out};
use super::{State, Uncaught};
use lean_obj::{Nat, Obj, Value as _};
use std::io::BufReader;
#[cfg(windows)]
use std::net::{TcpListener as ReplListener, TcpStream as ReplStream};
#[cfg(unix)]
use std::os::unix::net::{UnixListener as ReplListener, UnixStream as ReplStream};
use std::path::Path;
use std::sync::{Arc, Mutex};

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
    // spec 034 FR13: each session in a child process forked from this one (Unix).
    #[cfg(unix)]
    if !slean_config::off("repl-fork") {
        return super::fork_serve::serve(listener, lock).map_err(|e| err(&e));
    }
    for conn in listener.incoming() {
        match conn {
            Ok(stream) => spawn_session(stream, Vec::new()),
            Err(e) => eprintln!("slean repl --serve: {e}"),
        }
    }
    drop(lock);
    Ok(())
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
    let rest: Box<dyn std::io::BufRead + Send> = match first
        .strip_prefix(END_MARK)
        .and_then(|l| l.strip_prefix("cwd "))
    {
        Some(dir) => {
            super::set_client_dir(Some(std::path::PathBuf::from(dir.trim_end_matches('\n'))));
            Box::new(reader)
        }
        None => Box::new(BufReader::new(std::io::Read::chain(
            std::io::Cursor::new(first.into_bytes()),
            reader,
        ))),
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

/// How a session ended, as its client reads it from the last line.
#[derive(Debug, PartialEq, Eq)]
pub enum End {
    /// The exit code, and the uncaught exception's message.
    Exit(i32, Option<String>),
    /// The signal that killed the session's process (spec 034 FR13).
    Signal(i32),
}

/// A session's end as a client reads it: the exit code and the uncaught exception's message, or
/// the signal that killed its process.
pub fn parse_end(line: &str) -> Option<End> {
    let rest = line.strip_prefix(END_MARK)?;
    if let Some(sig) = rest.strip_prefix("signal ") {
        return Some(End::Signal(sig.trim_end().parse().ok()?));
    }
    let rest = rest.strip_prefix("exit ")?.trim_end();
    let (code, msg) = match rest.split_once(' ') {
        Some((c, m)) => (c, serde_json::from_str::<String>(m).ok()),
        None => (rest, None),
    };
    Some(End::Exit(code.parse().ok()?, msg))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 034 FR13: a session's last line tells an exit code (with an uncaught exception's
    /// message) or the signal that killed its process; any other line is a response's.
    #[test]
    fn repl_serve_end_lines_tell_exit_codes_and_signals() {
        assert_eq!(parse_end("\u{1}exit 0\n"), Some(End::Exit(0, None)));
        assert_eq!(
            parse_end("\u{1}exit 1 \"boom\"\n"),
            Some(End::Exit(1, Some("boom".into())))
        );
        assert_eq!(parse_end("\u{1}signal 11\n"), Some(End::Signal(11)));
        assert_eq!(parse_end("{\"env\": 0}\n"), None);
        assert_eq!(parse_end("\u{1}signal x\n"), None);
    }
}
