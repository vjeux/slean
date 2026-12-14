//! The daemon's wire protocol over its Unix socket: frames of a one-byte tag, a little-endian
//! `u32` length and the payload.
//!
//! - client → daemon: one `Q` frame, the request as JSON ([`Request`]).
//! - daemon → client: `O` (stdout bytes) and `E` (stderr bytes) frames while the request runs,
//!   then `X` (the exit status as JSON, [`Exit`]); or one `U` frame before anything else (the
//!   daemon does not serve the request: the client runs it cold), or one `R` frame (a module file
//!   the daemon read changed: it exits and the client sends the request to a new one); or `S`
//!   (a status as JSON).

use serde_json::{Value, json};
use std::io::{self, Read, Write};

pub const REQUEST: u8 = b'Q';
pub const STDOUT: u8 = b'O';
pub const STDERR: u8 = b'E';
pub const EXIT: u8 = b'X';
pub const UNSUPPORTED: u8 = b'U';
pub const STATUS: u8 = b'S';
pub const RESTART: u8 = b'R';

/// The largest frame either side accepts (a request carries a command line, not a file).
const MAX_FRAME: usize = 64 << 20;

/// Writes one frame.
pub fn write_frame(w: &mut impl Write, tag: u8, payload: &[u8]) -> io::Result<()> {
    let len = u32::try_from(payload.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "frame too large"))?;
    let mut head = [0u8; 5];
    head[0] = tag;
    head[1..].copy_from_slice(&len.to_le_bytes());
    w.write_all(&head)?;
    w.write_all(payload)?;
    w.flush()
}

/// Reads one frame; `None` at a clean end of stream.
pub fn read_frame(r: &mut impl Read) -> io::Result<Option<(u8, Vec<u8>)>> {
    let mut head = [0u8; 5];
    let mut got = 0;
    while got < head.len() {
        match r.read(&mut head[got..]) {
            Ok(0) if got == 0 => return Ok(None),
            Ok(0) => return Err(io::ErrorKind::UnexpectedEof.into()),
            Ok(n) => got += n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
    let len = u32::from_le_bytes([head[1], head[2], head[3], head[4]]) as usize;
    if len > MAX_FRAME {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "frame too large",
        ));
    }
    let mut payload = vec![0u8; len];
    r.read_exact(&mut payload)?;
    Ok(Some((head[0], payload)))
}

/// What a client asks.
#[derive(Clone, Debug, PartialEq)]
pub enum Request {
    /// `slean <args>` in the client's working directory `cwd`; `merged` when the client's stdout and
    /// stderr are one file, whose output then all comes as [`STDOUT`] frames, in the order written.
    Check {
        cwd: String,
        args: Vec<String>,
        merged: bool,
    },
    /// The daemon's state ([`STATUS`] reply).
    Status,
    /// Stop after replying ([`STATUS`] reply).
    Stop,
}

impl Request {
    pub fn to_json(&self) -> Value {
        match self {
            Request::Check { cwd, args, merged } => {
                json!({"version": 1, "kind": "check", "cwd": cwd, "args": args, "merged": merged})
            }
            Request::Status => json!({"version": 1, "kind": "status"}),
            Request::Stop => json!({"version": 1, "kind": "stop"}),
        }
    }

    pub fn from_json(v: &Value) -> Result<Request, String> {
        if v.get("version").and_then(Value::as_u64) != Some(1) {
            return Err("unknown protocol version".into());
        }
        match v.get("kind").and_then(Value::as_str) {
            Some("check") => {
                let cwd = v
                    .get("cwd")
                    .and_then(Value::as_str)
                    .ok_or("check without cwd")?
                    .to_string();
                let args = v
                    .get("args")
                    .and_then(Value::as_array)
                    .ok_or("check without args")?
                    .iter()
                    .map(|a| a.as_str().map(str::to_string))
                    .collect::<Option<Vec<_>>>()
                    .ok_or("non-string argument")?;
                let merged = v.get("merged").and_then(Value::as_bool).unwrap_or(false);
                Ok(Request::Check { cwd, args, merged })
            }
            Some("status") => Ok(Request::Status),
            Some("stop") => Ok(Request::Stop),
            k => Err(format!("unknown request kind {k:?}")),
        }
    }
}

/// How a request ended.
#[derive(Clone, Debug, PartialEq)]
pub struct Exit {
    /// The process exit code the cold run would have.
    pub code: i32,
    /// What the daemon did (reuse, timings), for `SLEAN_LOG=daemon` and the benchmarks.
    pub stats: Value,
}

impl Exit {
    pub fn to_json(&self) -> Value {
        json!({"code": self.code, "stats": self.stats})
    }

    pub fn from_json(v: &Value) -> Option<Exit> {
        Some(Exit {
            code: i32::try_from(v.get("code")?.as_i64()?).ok()?,
            stats: v.get("stats").cloned().unwrap_or(Value::Null),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 030 FR11: frames and requests round-trip.
    #[test]
    fn frames_and_requests_round_trip() {
        let mut buf = Vec::new();
        let req = Request::Check {
            cwd: "/w".into(),
            args: vec!["-Dx=1".into(), "Foo.lean".into()],
            merged: true,
        };
        write_frame(&mut buf, REQUEST, req.to_json().to_string().as_bytes()).unwrap();
        write_frame(&mut buf, STDOUT, b"").unwrap();
        write_frame(&mut buf, EXIT, b"{\"code\":1,\"stats\":{}}").unwrap();
        let mut r = &buf[..];
        let (tag, payload) = read_frame(&mut r).unwrap().unwrap();
        assert_eq!(tag, REQUEST);
        let v: Value = serde_json::from_slice(&payload).unwrap();
        assert_eq!(Request::from_json(&v).unwrap(), req);
        assert_eq!(read_frame(&mut r).unwrap(), Some((STDOUT, vec![])));
        let (tag, payload) = read_frame(&mut r).unwrap().unwrap();
        assert_eq!(tag, EXIT);
        let exit = Exit::from_json(&serde_json::from_slice(&payload).unwrap()).unwrap();
        assert_eq!(exit.code, 1);
        assert_eq!(read_frame(&mut r).unwrap(), None);
        // A frame cut short is an error, not the end of the stream.
        let mut cut = &buf[..3];
        assert!(read_frame(&mut cut).is_err());
        assert!(Request::from_json(&json!({"version": 2, "kind": "status"})).is_err());
    }
}
