//! The parser on lean-obj's safe API (SAFETY.md tier 3; spec 024): each file ports one Lean file and
//! replaces the unsafe port of the same module when its batch is switched on (spec 004 FR3).

#![forbid(unsafe_code)]

pub mod basic;
pub mod entries;
pub mod imports;
pub mod types;
