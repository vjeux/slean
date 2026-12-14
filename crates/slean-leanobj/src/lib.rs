//! Lean objects from Rust, for the code that replaces Lean v4.36.0's C++.
//!
//! - [`obj`]: reference-counted views of Lean objects ([`obj::ObjRef`]: `Clone` increments,
//!   `Drop` decrements, like the C++ `object_ref`), `Expr` and `Level` accessors over Lean's
//!   own layouts, and constructors through Lean's exported functions (`lean_expr_mk_*`,
//!   `lean_level_mk_*`), so cached data and hashes are Lean's.
//! - Ports of Lean's C++ expression utilities from `src/kernel` and `src/library`
//!   ([`instantiate`], [`abstract_`], [`replace`], [`for_each`], [`loose_bvars`], [`expr_eq`],
//!   [`expr_lt`], [`level`], [`expr`], [`print`], [`instantiate_mvars`]), faithful to the
//!   allocation and reference counting behavior of the C++: they allocate the same Lean objects in
//!   the same order, hold references where the C++ does (reference counts decide what is cached),
//!   and count the same heartbeats, so `maxHeartbeats` behaves identically. slean-frontend
//!   exports them under the C symbols of the C++ functions; the porting crates call the same
//!   functions directly (their entries: `instantiate1`, `instantiate_rev`, `abstract_`,
//!   `has_loose_bvar_at`, ...), not through lean-calls.
//!
//! Runtime: slean-rt's API-only mirror of `lean.h`, so this crate works with whichever Lean
//! runtime the binary links.
#![allow(clippy::missing_safety_doc)]

pub mod abi;
pub mod abstract_;
pub mod expr;
pub mod expr_eq;
pub mod expr_eq_budgeted;
pub mod expr_lt;
pub mod for_each;
pub mod fx;
pub mod instantiate;
pub mod instantiate_mvars;
pub mod level;
pub mod loose_bvars;
pub mod obj;
pub mod port;
pub mod print;
pub mod replace;
pub mod statics;

#[doc(hidden)]
pub use slean_rt::lean as __lean;
