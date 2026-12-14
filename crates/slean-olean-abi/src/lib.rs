//! Lean's compacted-region externs in Rust: `lean_compacted_region_read`, `_save` and `_free`
//! (`Lean.CompactedRegion`, lean4 `src/library/module.cpp` and `src/runtime/compact.cpp`,
//! v4.36.0), the I/O of `.olean` files for Lean's frontend running on slean.
//!
//! - [`live::LiveGraph`] views live Lean objects as a [`slean_olean::writer::ObjGraph`], so
//!   saving uses slean-olean's compactor, which writes Lean's `.olean` files byte for byte.
//! - [`reader`] maps a region file at its base address, or reads and relocates it, as
//!   `region_reader` does.
//! - [`externs`] defines the three C symbols. They are not behind a feature: linking this crate
//!   is what replaces Lean's C++ definitions (see `cargo xtask slean`).
//!
//! The object model is `slean_rt::lean` in its API-only form: allocation and reference
//! counting go through whichever Lean runtime the binary links.

// `lean.h` names (LeanArray, ...) in patterns.
#![allow(non_upper_case_globals, clippy::missing_safety_doc)]

pub mod archive;
pub mod externs;
pub mod import;
pub mod lean;
pub mod libs;
pub mod live;
pub mod reader;
/// spec 017 FR22's record of validated region files: slean-olean's, so that whoever writes the
/// compactor's output (slean-db's region cache fills, an installer) records it.
pub use slean_olean::valid_cache;
pub mod validate;

/// The address range of a loaded region, for cross-region pointers (`region_view`): its bytes
/// are at `begin`, but its pointers were written relative to `base_addr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegionView {
    pub begin: usize,
    pub size: usize,
    pub base_addr: usize,
}

/// `mmap` alignment of regions (`ALIGN` in `lean_compacted_region_save`).
pub const ALIGN: usize = 1 << 16;

/// The `.olean` header flags of this build: persisted bignums use GMP's layout (as slean-rt and
/// Lean's release runtime do).
pub const FLAGS: u8 = 1;

/// Lean's short version string, written into headers (`get_short_version_string`).
pub const LEAN_SHORT_VERSION: &str = slean_version::LEAN_VERSION_STR;
