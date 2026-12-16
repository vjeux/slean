//! Lake compatibility: configuration, workspaces, module headers, traces and builds that are
//! bit-for-bit compatible with Lake v4.36.0 (`src/lake` in the Lean repository).

pub mod ansi;
pub mod archive;
pub mod build;
pub mod build_cache;
pub mod cache_cmd;
pub mod cache_service;
pub mod cdn;
pub mod config;
pub mod exe;
pub mod hash;
pub mod header;
pub mod lean_json;
pub mod lean_json_parse;
pub mod mangle;
pub mod slean_files;
pub mod std_ver;
pub mod toml;
pub mod trace;
pub mod ver_range;
pub mod workspace;

pub use archive::ARCHIVE_MARKER;
