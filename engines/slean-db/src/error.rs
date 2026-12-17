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
    /// A theorem's proof was asked of a database without a proof store: an interface-only
    /// database, or one whose companion proofs file is not attached (spec 017 FR37).
    NoProofs,
    /// A companion proofs file that belongs to another database (or another build of it).
    ProofsMismatch(PathBuf),
}

pub type Result<T, E = Error> = std::result::Result<T, E>;

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Io(p, e) => write!(f, "{}: {e}", p.display()),
            Error::Olean(e) => write!(f, "{e}"),
            Error::Corrupt(m) => write!(f, "corrupt database: {m}"),
            Error::Unsupported(m) => write!(f, "unsupported: {m}"),
            Error::NoProofs => write!(
                f,
                "no proof store: an interface-only database, or its companion proofs file is not attached"
            ),
            Error::ProofsMismatch(p) => write!(
                f,
                "{}: a proofs file of another database (or another build of it)",
                p.display()
            ),
        }
    }
}

impl std::error::Error for Error {}

impl From<slean_olean::Error> for Error {
    fn from(e: slean_olean::Error) -> Self {
        Error::Olean(e)
    }
}
