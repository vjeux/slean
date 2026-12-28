//! Lean's types as safe Rust (SAFETY.md, tier 3): for every Lean structure and inductive with a
//! runtime layout, a handle `T = lean_obj::Lean<kinds::T>` whose `view()` destructures with a
//! shape check, and a trait `TApi` with its constructors, field getters and functional updates
//! (`use lean_types::prelude::*`). One module per Lean module (`Lean.Meta.Basic` is
//! `lean_types::lean::meta::basic`, in `src/lean/meta/basic.rs`): `#[lean_struct]` structs and
//! `#[lean_enum]` enums (spec 016), which `cargo xtask abi-gen --safe` checks against the
//! IR's layouts; Lean's own containers are hand-written in [`containers`].
//!
//! This crate has no `unsafe` code: everything goes through lean-obj's checked core.

#![forbid(unsafe_code)]
// Configuration structures such as `Grind.Config` carry a few hundred `#[lean]` items for their
// derives (spec 002 FR20), more than the default limit of 128 allows.
#![recursion_limit = "512"]

// spec 016: `#[lean_struct]`/`#[lean_enum]` expand to `::lean_types::..` paths, here too.
extern crate self as lean_types;

// spec 016: the macros the crates' generated derived functions expand from (exported).
pub mod computed;
pub mod containers;
pub mod derive;
pub mod derive_config;
/// `Lean.ToExpr` for the derived `ToExpr` instances (spec 002 FR17).
pub mod derive_expr;
pub mod derive_hand;
mod derive_macros;
pub mod derive_rpc;
/// The derived instances of parametric types: values of a type parameter through its instance
/// (spec 016, stage 3c).
pub mod derive_via;
pub mod exception;
pub mod expr_data;
pub mod externs;
pub mod globals;
pub mod hash_eq;
#[allow(clippy::all, non_camel_case_types, non_snake_case, unused_imports)]
pub mod init;
#[allow(clippy::all, non_camel_case_types, non_snake_case, unused_imports)]
#[cfg(feature = "lake")]
pub mod lake;
#[allow(clippy::all, non_camel_case_types, non_snake_case, unused_imports)]
pub mod lean;
#[allow(clippy::all, non_camel_case_types, non_snake_case, unused_imports)]
pub mod lean_export;
#[allow(clippy::all, non_camel_case_types, non_snake_case, unused_imports)]
pub mod lean_std;
// spec 016: the layout tests of the modules moved to `#[lean_struct]`/`#[lean_enum]`.
// (what no derive calls today, one may tomorrow)
#[allow(unused_imports)]
mod every_api;
#[cfg(test)]
mod macro_abi_tests;
pub mod monad;
pub mod names;
pub mod prelude;

pub use containers::{
    Boxed, BoxedApi, BoxedScalar, ByteArray, Empty, Float32Array, FloatArray, List, ListApi,
    Option, OptionApi, Prod, ProdApi, Task, Thunk,
};
pub use lean_obj::{LArray, LString, Lean, Nat, Obj, Value};
pub mod compat;
