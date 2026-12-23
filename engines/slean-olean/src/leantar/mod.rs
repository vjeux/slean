//! `leantar`: Lean's (de)compression utility for Lake's module archives (`.ltar`), the tool stock
//! Lean's toolchain ships as `bin/leantar` (Lean v4.37.0's CMakeLists.txt downloads leangz
//! v0.1.22-pre2 from Kha/leangz, whose version is 0.1.21), ported to slean as one of its multi-call
//! binary's tools (spec 004 FR26). Port of leangz v0.1.22-pre2 (<https://github.com/Kha/leangz>,
//! with the history of <https://github.com/digama0/leangz>; Copyright Mario Carneiro, Apache 2.0):
//! `lgz` (the object-graph compression of `.olean` files), `ltar` (the archive format) and `cli`
//! (`src/tar.rs`, the `leantar` command line). The archives it writes and reads are leangz's, byte
//! for byte: `.ltar` files move between stock and slean toolchains.
//!
//! Differences from leangz, none observable: files are read whole instead of memory-mapped (this
//! crate forbids `unsafe`), the `byteorder`, `zerocopy` and `tempfile` crates are replaced by the
//! little code of theirs leangz uses ([`byteorder`], the headers' explicit layouts in [`lgz`]) and
//! slean's own way to write a file whole ([`slean_base::replace::New`]), and unpacking runs on a
//! thread pool of its own rather than on rayon's global one, which the multi-call binary does not own
//! ([`cli`]).

#![forbid(unsafe_code)]

pub mod byteorder;
pub mod cli;
pub mod lgz;
pub mod ltar;

/// The leangz version this port follows, which `leantar --version` prints: leangz v0.1.22-pre2's
/// `Cargo.toml` still says 0.1.21, as stock Lean v4.37.0's `bin/leantar --version` does.
pub const LEANTAR_VERSION: &str = "0.1.21";
