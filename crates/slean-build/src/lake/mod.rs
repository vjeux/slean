//! Lake compatibility: configuration, workspaces, module headers, traces and builds that are
//! bit-for-bit compatible with Lake v4.36.0 (`src/lake` in the Lean repository).

pub mod build;
pub mod cdn;
pub mod cli_args;
pub mod config;
pub mod exe;
pub mod hash;
pub mod header;
pub mod lean_json;
pub mod native;
pub mod offer;
pub mod slean_files;
pub mod toml;
pub mod trace;
pub mod workspace;
