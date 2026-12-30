//! Errors. Olean bytes are untrusted input: every malformed file is an `Error`, never a panic.

use crate::header::Wrong;
use std::fmt;
use std::path::PathBuf;

#[derive(Debug)]
pub enum Error {
    Io(PathBuf, std::io::Error),
    /// It is no region file of this Lean's.
    Header(PathBuf, Wrong),
    /// The object graph is malformed; the message says where.
    Corrupt(String),
    /// A program's code, asked for a value that the file is to have, raised this error.
    Raised(String),
    /// No file can have such an object; the message says which.
    Unwritable(String),
    /// An error with the file it happened in.
    In(PathBuf, Box<Error>),
}

pub type Result<T, E = Error> = std::result::Result<T, E>;

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io(p, e) => write!(f, "{}: {e}", p.display()),
            Error::Header(p, wrong) => write!(f, "{}", wrong.at(p.display())),
            Error::Corrupt(msg) => write!(f, "corrupt olean: {msg}"),
            Error::Raised(msg) | Error::Unwritable(msg) => write!(f, "{msg}"),
            Error::In(p, e) => write!(f, "{}: {e}", p.display()),
        }
    }
}

impl std::error::Error for Error {}

pub(crate) fn corrupt(msg: impl Into<String>) -> Error {
    Error::Corrupt(msg.into())
}

/// A term too big for its word `data`: Lean makes none, so no file of Lean's holds one.
impl From<slean_base::term_data::TooBig> for Error {
    fn from(e: slean_base::term_data::TooBig) -> Error {
        corrupt(e.0)
    }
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
