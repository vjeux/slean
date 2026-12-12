//! Lean's runtime library over the safe API (SAFETY.md tier 3; specs/010-runtime/plan.md): the
//! parts of Lean's `src/runtime` that need no unsafe code, written over lean-obj's handles. Their
//! C entry points are tier-2 glue (`export!`'s `native fn`), so compiled Lean reaches them under
//! the runtime's own names; Rust ports call them directly.

#![forbid(unsafe_code)]

pub mod array;
pub mod float;
pub mod nat;
pub mod string;

#[cfg(feature = "abi")]
mod exports;
