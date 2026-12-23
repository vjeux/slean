//! Errors. Olean bytes are untrusted input: every malformed file is an `Error`, never a panic.

use std::fmt;
use std::path::PathBuf;

#[derive(Debug)]
pub enum Error {
    Io(PathBuf, std::io::Error),
    /// The file does not start with an olean header.
    NotOlean(PathBuf),
    /// A header field this reader does not support (version, flags).
    Unsupported(PathBuf, String),
    /// Another Lean wrote the file (spec 017 FR2).
    AnotherLean(PathBuf),
    /// The object graph is malformed; the message says where.
    Corrupt(String),
    /// An error with the file it happened in.
    In(PathBuf, Box<Error>),
}

pub type Result<T, E = Error> = std::result::Result<T, E>;

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io(p, e) => write!(f, "{}: {e}", p.display()),
            Error::NotOlean(p) => write!(f, "{}: not an olean file", p.display()),
            Error::Unsupported(p, what) => write!(f, "{}: unsupported {what}", p.display()),
            // (stock Lean's words)
            Error::AnotherLean(p) => {
                write!(
                    f,
                    "failed to read file '{}', incompatible header",
                    p.display()
                )
            }
            Error::Corrupt(msg) => write!(f, "corrupt olean: {msg}"),
            Error::In(p, e) => write!(f, "{}: {e}", p.display()),
        }
    }
}

impl std::error::Error for Error {}

pub(crate) fn corrupt(msg: impl Into<String>) -> Error {
    Error::Corrupt(msg.into())
}

impl Error {
    /// Attach the file this error happened in, unless it already names one.
    pub fn in_file(self, path: &std::path::Path) -> Error {
        match self {
            Error::Corrupt(_) => Error::In(path.to_path_buf(), Box::new(self)),
            e => e,
        }
    }
}
