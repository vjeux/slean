//! The monad runtime every port builds on ([`rt`], spec 021), and the entry points of the
//! differential tests that run Rust twins (lean-containers', lean-calls' and export!'s) next to
//! Lean's compiled code ([`selftest`], [`abi_selftest`]).

#![forbid(unsafe_code)]

pub mod abi_selftest;
pub mod config_elab;
pub mod selftest;

// The monad runtime every port builds on (elaborator core; SAFETY.md, spec 021): see [`rt`].
pub mod rt;
