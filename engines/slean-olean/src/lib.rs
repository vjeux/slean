//! Reading and writing Lean's .olean files (and their .olean.private, .olean.server, .ir.sig
//! and .ir companions), so slean uses and produces the same artifacts as Lean v4.38.0-rc2.
//!
//! Layers:
//! - [`header`]: the fixed file header.
//! - [`image`]: a chain of files mapped as one address space, with bounds-checked views of
//!   Lean objects (constructors, arrays, strings, bignums, ...).
//! - [`module`]: `ModuleData`, the root of every module file.
//! - [`decode`]: typed decoding of names, levels, expressions and declarations into any
//!   [`decode::TermSink`].
//! - [`term`]: decoding into `slean-term` (the shared interned store); [`print`] renders terms.
//! - [`writer`]: Lean's object compactor, writing byte-identical files; [`encode`] lays out
//!   slean-term values as Lean objects (computed fields included).
//!
//! Olean bytes are untrusted: malformed input yields [`Error`]s, never panics.

#![deny(unsafe_code)]

pub mod archive;
pub mod closure;
pub mod decls;
pub mod decode;
mod digits;
pub mod encode;
pub mod equiv;
pub mod error;
pub mod export;
pub mod ext;
pub mod header;
pub mod image;
pub mod layout;
pub mod leantar;
pub mod module;
pub mod ndjson;
pub mod plain;
pub mod prevalidate;
pub mod print;
pub mod summary;
pub mod term;
mod text;
pub mod valid_cache;
pub mod writer;

pub use error::{Error, Result};
pub use header::Header;
pub use image::{Image, Int, Nat, Obj, Part, Ptr};
pub use module::{Import, ModuleData};
