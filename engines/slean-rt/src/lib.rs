//! Lean's runtime library over the safe API (SAFETY.md tier 3; spec 010): the
//! parts of Lean's `src/runtime` that need no unsafe code, written over lean-obj's handles. Their
//! C entry points are tier-2 glue (`export!`'s `native fn`), so compiled Lean reaches them under
//! the runtime's own names; Rust ports call them directly.

#![forbid(unsafe_code)]

// Macro output names the runtime core by its old key.
extern crate slean_rt_core as slean_rt;
pub mod array;
pub mod bits;
pub mod float;
pub mod nat;
pub mod string;
pub mod wanted;

pub mod containers;
#[cfg(feature = "abi")]
mod exports;

/// `Expr.data` (lean.h's `static inline lean_expr_data`, Lean's `src/include/lean/lean.h`): the
/// computed `UInt64` each `Expr` constructor stores first in its scalar area, after its object
/// fields.
pub fn expr_data(e: &lean_obj::Obj) -> u64 {
    e.ctor()
        .expect("lean_expr_data: not an Expr constructor")
        .u64(0)
}

// The re-exports of the former `slean-rt` crate.
pub use slean_rt_core::*;
