//! Lake compatibility: configuration, workspaces, module headers, traces and builds that are
//! bit-for-bit compatible with Lake v4.36.0 (`src/lake` in the Lean repository).

pub mod ansi;
pub mod bases;
pub mod build;
pub mod cdn;
pub mod cli_args;
pub mod config;
pub mod describe_cache;
pub mod exe;
pub mod fork_server;
pub mod hash;
pub mod header;
pub mod lean_json;
pub mod mangle;
pub mod native;
pub mod offer;
pub mod slean_files;
pub mod toml;
pub mod trace;
pub mod workspace;

/// spec 031 FR18: the file slean-lake writes into a build directory a downloaded build archive was
/// unpacked into (slean-lake's `build::archive::ARCHIVE_MARKER`, which a test keeps equal).
pub const ARCHIVE_MARKER: &str = ".slean-archive";
