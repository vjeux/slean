//! Rust primitives slean's Lake (slean-lake, spec 031 FR84) and tools reuse: Lake's hashes,
//! traces and module headers, `.slean` modules (spec 038), downloaded archives (FR18), the
//! CDN (spec 037) and the toolchain.

pub mod archive;
pub mod cdn;
pub mod hash;
pub mod lean_json;
pub mod slean_files;
pub mod toolchain;
pub mod trace;

pub use archive::ARCHIVE_MARKER;
