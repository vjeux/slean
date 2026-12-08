//! Reading and writing Lean's .olean files (and their .olean.private, .olean.server, .ir.sig
//! and .ir companions), so slean uses and produces the same artifacts as Lean v4.36.0.
//!
//! Layers:
//! - [`header`]: the fixed file header.
//! - [`image`]: a chain of files mapped as one address space, with bounds-checked views of
//!   Lean objects (constructors, arrays, strings, bignums, ...).
//! - [`module`]: `ModuleData`, the root of every module file.
//! - [`decode`]: typed decoding of names, levels, expressions and declarations into any
//!   [`decode::TermSink`].
//! - [`store`]: a simple hash-consed term store (until `slean-term` provides the shared one).
//!
//! Olean bytes are untrusted: malformed input yields [`Error`]s, never panics.

#![deny(unsafe_code)]

pub mod decode;
pub mod error;
pub mod header;
pub mod image;
pub mod module;
pub mod store;

pub use error::{Error, Result};
pub use header::Header;
pub use image::{Image, Int, Nat, Obj, Part, Ptr};
pub use module::{Import, ModuleData};
