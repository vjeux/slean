//! A web server in Lean with somebody who asks it, for `cargo xtask parallel-places` (spec 010 FR105).

use std::io::{Read as _, Write as _};
use std::net::TcpStream;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::{Duration, Instant};

/// The server: its port, and how many bytes a request hashes.
pub const LEAN: &str = "import Std.Http
open Std Async
open Std Http Server

structure Answers where
  text : String

@[noinline] def piece (s : String) (i : Nat) : UInt64 := hash s + i.toUInt64

instance : Handler Answers where
  onRequest self _ := do
    if piece self.text 1 == 0 then Response.ok |>.text \"none\" else Response.ok |>.text \"Hello, World!\"

def main (args : List String) : IO Unit := Async.block do
  let [port, bytes] := args.map String.toNat! | throw (.userError \"port, bytes\")
  let addr : Net.SocketAddress := .v4 ⟨.ofParts 127 0 0 1, port.toUInt16⟩
  let server ← Server.serve addr (Answers.mk (\"\".pushn 'a' bytes))
  server.waitShutdown
";

const ASKS: &[u8] = b"GET / HTTP/1.1\r\nHost: localhost\r\n\r\n";

/// How many requests are made on a connection.
const EACH: usize = 90;

/// `PROGRAM CONNECTIONS REQUESTS BYTES`: starts the server, asks it so often, ends it, and prints how long half of the answers took at most, and
/// ninety-nine of a hundred.
pub fn here(args: &[String]) -> Result<(), String> {
    let number = |i: usize| (args.get(i).and_then(|a| a.parse().ok())).ok_or("a number is missing");
    let program = args.first().ok_or("no program")?;
    let (connections, requests): (usize, usize) = (number(1)?, number(2)?);
    let bytes: usize = number(3)?;
    // (a port that nobody has now: the system's next one)
    let port = std::net::TcpListener::bind("127.0.0.1:0").and_then(|l| l.local_addr());
    let port = port.map_err(|e| e.to_string())?.port();
    let mut server = Command::new(program)
        .args([port.to_string(), bytes.to_string()])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .spawn()
        .map_err(|e| format!("{program}: {e}"))?;
    let times = ask(port, connections, requests);
    let _ = server.kill();
    let _ = server.wait();
    let mut times = times?;
    times.sort();
    let at = |share: usize| times[(times.len() - 1) * share / 100].as_micros();
    super::watch::tell(&format!(
        "half within {} us, 99% within {} us",
        at(50),
        at(99)
    ));
    Ok(())
}

/// The time to each of the answers of `requests` requests, on so many connections at once, each with one request at a time.
fn ask(port: u16, connections: usize, requests: usize) -> Result<Vec<Duration>, String> {
    let began = Instant::now();
    let first = loop {
        match TcpStream::connect(("127.0.0.1", port)) {
            Ok(c) => break c,
            Err(e) if began.elapsed() > Duration::from_secs(20) => return Err(e.to_string()),
            Err(_) => std::thread::sleep(Duration::from_millis(5)),
        }
    };
    drop(first);
    let left = AtomicUsize::new(requests);
    let connect = || -> std::io::Result<TcpStream> {
        let c = TcpStream::connect(("127.0.0.1", port))?;
        c.set_nodelay(true)?;
        c.set_read_timeout(Some(Duration::from_secs(60)))?;
        Ok(c)
    };
    let one = || -> std::io::Result<Vec<Duration>> {
        let (mut c, mut on_it) = (connect()?, 0);
        let (mut times, mut got) = (vec![], [0u8; 4096]);
        while left
            .try_update(Relaxed, Relaxed, |n| n.checked_sub(1))
            .is_ok()
        {
            // (the server ends a connection after a hundred requests)
            if on_it == EACH {
                (c, on_it) = (connect()?, 0);
            }
            on_it += 1;
            let asked = Instant::now();
            c.write_all(ASKS)?;
            let mut n = 0;
            while !got[..n].ends_with(b"Hello, World!") {
                match c.read(&mut got[n..])? {
                    0 => return Err(std::io::ErrorKind::UnexpectedEof.into()),
                    more => n += more,
                }
            }
            times.push(asked.elapsed());
        }
        Ok(times)
    };
    let all: Vec<_> = std::thread::scope(|s| {
        let asking: Vec<_> = (0..connections).map(|_| s.spawn(one)).collect();
        asking.into_iter().map(|t| t.join()).collect()
    });
    let mut times = vec![];
    for t in all {
        let its = t.map_err(|_| "who asks panicked")?;
        times.extend(its.map_err(|e| format!("the server's answer: {e}"))?);
    }
    match times.len() == requests {
        true => Ok(times),
        false => Err(format!("{} answers to {requests} requests", times.len())),
    }
}
