//! The slean pack (spec 017 DEC-9): slean's one pointer-free storage format.
//!
//! A pack is a header, a directory and typed tables of fixed-size rows ([`format`]). Names,
//! levels and expressions live in slean-term's store (its node layout, hash-consed); everything
//! else Lean stores in a module file is a constant row, a module row, an id list or a generic
//! closure-free value row ([`tables`]). Every reference is a row index, checked against its
//! table's length where it is read; within a table a row references only earlier rows; nothing
//! on disk is an address, so a pack is read anywhere, by any number of processes, and a corrupt
//! one can only fail to read.

#![forbid(unsafe_code)]

pub mod adapter;
pub mod c_text;
pub mod cdn;
pub mod compact;
pub mod core_image;
pub mod format;
pub mod held;
pub mod ilean;
pub mod index;
pub mod install;
pub mod lake_traces;
pub mod local_pack;
pub mod mem_store;
pub mod merge;
pub mod raw;
pub mod records;
pub mod row;
pub mod tables;
pub mod terms;
pub mod write;

pub use row::{PackRow, RowTable};
