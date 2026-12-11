//! Errors of the database.

use std::fmt;
use std::path::PathBuf;

#[derive(Debug)]
pub enum Error {
    Io(PathBuf, std::io::Error),
    Olean(slean_olean::Error),
    /// A malformed database file.
    Corrupt(String),
    /// Something the database cannot represent (a value out of range, ...).
    Unsupported(String),
}

pub type Result<T, E = Error> = std::result::Result<T, E>;

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io(p, e) => write!(f, "{}: {e}", p.display()),
            Error::Olean(e) => write!(f, "{e}"),
            Error::Corrupt(m) => write!(f, "corrupt database: {m}"),
            Error::Unsupported(m) => write!(f, "unsupported: {m}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<slean_olean::Error> for Error {
    fn from(e: slean_olean::Error) -> Self {
        Error::Olean(e)
    }
}
