//! `slean repl --serve SOCKET` (spec 034 FR6): one address for the sessions of many clients, over a
//! Unix socket. Each connection is one REPL session, the protocol unchanged; `slean repl` with
//! `SLEAN_REPL_SERVER=SOCKET` is such a client, so that a harness that starts its REPL processes as
//! before gets them served there. The end of a session is told to the client by a last line,
//! `\u{1}exit CODE MESSAGE` or `\u{1}signal N` (no response starts with that byte), so that the client
//! process can end as the reference's would; a client tells its directory by a first line,
//! `\u{1}cwd DIR`, which its session runs in.
//!
//! Each session runs in a worker process of its own (`slean repl --worker`, spec 034 FR13), as the
//! reference REPL's do: sessions that shared a process shared what Lean keeps in it, and one
//! client's commands changed another client's answers (Dec 22, 2026).

use super::Uncaught;
use slean_base::desks::outside;
use slean_base::json::P;
use std::io::{BufRead as _, BufReader, Read, Write};
#[cfg(windows)]
use std::net::{TcpListener as ReplListener, TcpStream as ReplStream};
#[cfg(unix)]
use std::os::unix::net::{UnixListener as ReplListener, UnixStream as ReplStream};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};

/// The first byte of the line that ends a session.
pub const END_MARK: char = '\u{1}';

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
        slean_base::replace::replace_file(path, format!("{addr}\n").as_bytes())
            .map_err(|e| err(&e))?;
        l
    };
    for conn in listener.incoming() {
        match conn {
            Ok(stream) => {
                let serves = move || {
                    let line = match session(&stream) {
                        Ok(end) => end.line(),
                        Err(e) => End::Exit(1, Some(e)).line(),
                    };
                    let _ = (&stream).write_all(line.as_bytes());
                    let _ = stream.shutdown(std::net::Shutdown::Both);
                };
                // (where the system has no thread for it, its connection ends, and the others go on)
                if let Err(e) = outside("repl-client", "a client's connection", serves) {
                    eprintln!("slean repl --serve: {e}");
                }
            }
            Err(e) => eprintln!("slean repl --serve: {e}"),
        }
    }
    drop(lock);
    Ok(())
}

/// One client's session: a worker process in the client's directory, the connection its input and
/// output. How it ended.
fn session(stream: &ReplStream) -> Result<End, String> {
    let said = |what: &str, e: std::io::Error| format!("slean repl --serve: {what}: {e}");
    let mut input = BufReader::new(stream.try_clone().map_err(|e| said("the connection", e))?);
    let mut first = String::new();
    input
        .read_line(&mut first)
        .map_err(|e| said("the connection", e))?;
    let dir = client_dir(&first);
    let exe = std::env::current_exe().map_err(|e| said("its executable", e))?;
    let mut worker = Command::new(exe);
    worker
        .args([crate::COMMAND, "repl", "--worker"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(dir) = &dir {
        worker.current_dir(dir);
    }
    let mut worker = slean_base::thread::with_room(|| worker.spawn())
        .map_err(|e| said("the session's worker", e))?;
    let (Some(mut to), Some(mut from), Some(errors)) = (
        worker.stdin.take(),
        worker.stdout.take(),
        worker.stderr.take(),
    ) else {
        return Err("slean repl --serve: a worker without its pipes".into());
    };
    // The client's requests, until it ends its input; the worker's input then ends too.
    let requests = move || {
        let unread = if dir.is_some() { "" } else { &first };
        if to.write_all(unread.as_bytes()).is_ok() {
            let _ = copy(&mut input, &mut to);
        }
    };
    let pipes = outside("repl-requests", "a client's requests", requests)
        .and_then(|_| outside("repl-errors", "a worker's errors", move || uncaught(errors)));
    let messages = match pipes {
        Ok(messages) => messages,
        Err(e) => {
            let _ = worker.kill();
            let _ = worker.wait();
            return Err(said("a thread for the session's worker", e));
        }
    };
    if copy(&mut from, &mut &*stream).is_err() {
        // The client is gone: nobody reads what its session still computes.
        let _ = worker.kill();
    }
    let status = worker.wait().map_err(|e| said("the session's worker", e))?;
    Ok(End::of(&status, messages.join().ok().flatten()))
}

/// Copies `from` to `to` as it comes.
fn copy(from: &mut impl Read, to: &mut impl Write) -> std::io::Result<()> {
    let mut buf = vec![0u8; 1 << 16];
    loop {
        match from.read(&mut buf) {
            Ok(0) => return Ok(()),
            Ok(n) => {
                to.write_all(&buf[..n])?;
                to.flush()?;
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
}

/// A worker's stderr, copied to the server's, and the uncaught exception that ended the worker, if
/// it reports one there.
fn uncaught(errors: impl Read) -> Option<String> {
    let mut last = None;
    for line in BufReader::new(errors).lines() {
        let Ok(line) = line else { break };
        match line.strip_prefix("uncaught exception: ") {
            Some(m) => last = Some(m.to_string()),
            None => match &mut last {
                // (its message goes on)
                Some(m) => {
                    m.push('\n');
                    m.push_str(&line);
                }
                None => eprintln!("{line}"),
            },
        }
    }
    last
}

/// The client's directory, when its first line tells it (`slean repl` clients do; the line is then
/// no part of its input).
fn client_dir(first: &str) -> Option<PathBuf> {
    first
        .strip_prefix(END_MARK)
        .and_then(|l| l.strip_prefix("cwd "))
        .map(|d| PathBuf::from(d.trim_end_matches('\n')))
}

/// How a session ended, as its client reads it from the last line.
#[derive(Debug, PartialEq, Eq)]
pub enum End {
    /// The exit code, and the uncaught exception's message.
    Exit(i32, Option<String>),
    /// The signal that killed its process.
    Signal(i32),
}

impl End {
    fn of(status: &ExitStatus, message: Option<String>) -> End {
        #[cfg(unix)]
        if let Some(n) = std::os::unix::process::ExitStatusExt::signal(status) {
            return End::Signal(n);
        }
        End::Exit(status.code().unwrap_or(1), message)
    }

    /// The line that tells it.
    fn line(&self) -> String {
        match self {
            End::Exit(code, None) => format!("{END_MARK}exit {code}\n"),
            End::Exit(code, Some(m)) => {
                format!("{END_MARK}exit {code} {}\n", slean_base::json::quoted(m))
            }
            End::Signal(n) => format!("{END_MARK}signal {n}\n"),
        }
    }
}

/// A session's end as a client reads it: the exit code and the uncaught exception's message, or the
/// signal.
pub fn parse_end(line: &str) -> Option<End> {
    let rest = line.strip_prefix(END_MARK)?.trim_end();
    if let Some(n) = rest.strip_prefix("signal ") {
        return Some(End::Signal(n.parse().ok()?));
    }
    let rest = rest.strip_prefix("exit ")?;
    let (code, msg) = match rest.split_once(' ') {
        Some((c, m)) => (c, P::of_text(m, 0).string().ok().map(Into::into)),
        None => (rest, None),
    };
    Some(End::Exit(code.parse().ok()?, msg))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 034 FR6: a client's first line tells its directory, or is its first request's.
    #[test]
    fn a_client_tells_its_directory_in_its_first_line() {
        assert_eq!(
            client_dir(&format!("{END_MARK}cwd /tmp/a\n")),
            Some(PathBuf::from("/tmp/a"))
        );
        assert_eq!(client_dir("{\"cmd\": \"def x := 1\"}\n"), None);
    }

    /// spec 034 FR13: a session's last line tells an exit code (with an uncaught exception's
    /// message) or a signal; any other line is a response's.
    #[test]
    fn repl_serve_end_lines_tell_exit_codes() {
        for end in [
            End::Exit(0, None),
            End::Exit(1, Some("boom \"x\"\nand more".into())),
            End::Signal(6),
        ] {
            assert_eq!(parse_end(&end.line()), Some(end));
        }
        assert_eq!(parse_end("{\"env\": 0}\n"), None);
        assert_eq!(parse_end("\u{1}exit x\n"), None);
    }

    /// spec 034 FR13: the uncaught exception that ends a worker is its last message, all its lines.
    #[test]
    fn a_workers_uncaught_exception_is_told() {
        let said = "a warning\nuncaught exception: one\ntwo\n";
        assert_eq!(uncaught(said.as_bytes()).as_deref(), Some("one\ntwo"));
        assert_eq!(uncaught("a warning\n".as_bytes()), None);
    }
}
