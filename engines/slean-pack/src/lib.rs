//! slean's file of Lean's modules (spec 017 DEC-15): one module's own, or a library's, in one form that has no addresses ([`form`]).
//!
//! It has typed tables of rows ([`format`]). Names, levels and expressions are as in slean-term's store (hash-consed); everything
//! else Lean stores in a module file is a constant row, a module row, an id list or a generic
//! closure-free value row. Every reference is a row's number, checked against its
//! table's length where it is read; within a table a row references only earlier rows; nothing
//! on disk is an address, so a file is read anywhere, by any number of processes, and a corrupt
//! one can only fail to read.
//!
//! A module's own file is written straight from the module's objects ([`form::own`]), a library's from its modules' own files ([`merge`]).

#![forbid(unsafe_code)]

pub mod adapter;
pub mod asked;
pub mod below;
pub mod c_text;
pub mod calls;
pub mod cdn;
pub mod changes;
pub mod entries;
pub mod form;
pub mod format;
pub mod grown;
pub mod held;
pub mod ilean;
pub mod index;
pub mod install;
pub mod lake_traces;
pub mod made_of;
pub mod merge;
mod own_names;
pub mod raw;
pub mod records;
pub mod tables;
pub mod terms;
pub mod together;
pub mod write;
