//! Lean v4.33 and v4.34 have no `LeanExport` (lean4 added `src/LeanExport.lean` and its
//! `leanexport` tool in v4.35): on those targets the functions this crate's callers use (Lake's
//! `lake check` export reader and environment dump, `leanchecker`'s reader, the `leanexport`
//! binary) answer that the tool is not part of the target Lean (spec 036 FR4).

use lean_obj::{LString, Obj};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::{Error as IoError, ErrorApi as _};
use lean_types::lean::environment::LeanEnvironment;

fn absent() -> IoError {
    IoError::user_error(LString::new(
        "leanexport is not part of Lean v4.33 and v4.34 (lean4 added LeanExport in v4.35)",
    ))
}

/// `LeanExport.parseStream`, absent before v4.35.
pub mod parse {
    /// Absent before v4.35.
    pub fn parse_stream(
        _stream: lean_types::init::system::io::Stream,
    ) -> Result<super::Obj, super::IoError> {
        Err(super::absent())
    }
}

/// `LeanExport.dumpEnv`, absent before v4.35.
pub mod env {
    /// Absent before v4.35.
    pub fn dump_env(
        _env: super::LeanEnvironment,
        _constants_q: lean_types::Option<lean_types::List<super::Name>>,
        _cli_options: lean_types::List<super::LString>,
    ) -> Result<super::Obj, super::IoError> {
        Err(super::absent())
    }
}

/// `leanexport`'s `main`, absent before v4.35.
pub mod driver {
    /// Absent before v4.35.
    pub fn main(
        _args: lean_types::List<super::LString>,
    ) -> Result<super::Obj, super::IoError> {
        Err(super::absent())
    }
}
