//! Lean's core vocabulary in Rust (PORT-DESIGN.md 3, olean/db track): the containers Lean's data
//! holds, over Lean's exact object layout and algorithms, so Rust code reads and updates the
//! same objects compiled Lean code does. Std's declarations and compiled code stay Lean; these
//! are Rust twins of their computational parts, with differential tests against the compiled
//! ones.

#![allow(clippy::missing_safety_doc)]

pub mod abi;
pub mod check;
pub mod data;
pub mod env_extension;
pub mod environment;
pub mod legacy;
pub mod name;
pub mod selftest;
pub mod std_data;

pub use slean_rt::lean::lean_object;

/// A Lean object pointer.
pub type Obj = *mut lean_object;

// The monad runtime every port builds on (elaborator core; SAFETY.md, spec 021): see [`rt`].
pub mod rt;
