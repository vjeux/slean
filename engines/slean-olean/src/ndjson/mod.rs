//! The lean4export NDJSON format (format 3.x), the interface between Lean and the
//! independent kernels of the Lean Kernel Arena: its codec, its writer and the kernel's
//! reader, one crate for slean's readers and writers of the format (`leanchecker
//! --from-export`, slean-kcheck and the kernel's tests read it; slean-leanexport, the port of Lean's `LeanExport`, and
//! slean-olean write it).
//!
//! - [`slean_base::json`]: a pull parser for one line's JSON, with no tree and no allocation.
//! - [`parse`]: one line decoded into a [`Rec`] that still refers to export ids, its strings
//!   and level lists in a chunk's [`Arenas`].
//! - [`fast`]: the same records for the layouts lean4export writes most (canonical JSON,
//!   matched byte by byte), falling back to [`parse`] for anything else.
//! - [`write`]: records written byte for byte as lean4export writes them.
//! - the reader ([`read_file`], [`read_bytes`]): a file parsed on several threads and interned
//!   into a [`slean_term::Store`], frozen, with the declarations in file order.
//!
//! The codec (`parse`, `fast`, `write`) knows no term store or Lean objects: ids stay
//! numbers, strings stay spans. The reader's bulk expression-store writes go through
//! slean-term's bulk writers ([`slean_term::BulkWriter`], [`slean_term::Held`]): the crate forbids
//! unsafe code (spec 003 DEC-4).

#![forbid(unsafe_code)]

pub mod fast;
pub mod parse;
mod read;
pub mod write;

pub use parse::{Arenas, Comp, DRec, ERec, FastRec, LRec, MetaRec, NumSpan, Rec, Span};
pub use read::{
    Export, ExportDecl, ExportError, Meta, ReadOptions, read_bytes, read_file, read_file_with,
};
pub use slean_base::json::JsonError;
