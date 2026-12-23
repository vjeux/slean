//! The monad runtime every port builds on ([`rt`], spec 023), Lean's small core modules
//! (`src/Lean/*.lean` outside Meta, Elab and the environment: `Lean.PrivateName`, `Lean.Runtime`,
//! `Lean.HeadIndex`, ...).
//!
//! The core modules are ported to safe Rust over lean-types (SAFETY.md tier 3;
//! owner: frontend): one Rust file per Lean file, one function per definition, same names and
//! order. Each ported declaration's C entry is its function's `#[lean_export]` attribute
//! (spec 016). (They were the slean-lean-core crate until
//! Dec 13, PLAN Phase 1 #5.)

#![forbid(unsafe_code)]

pub mod config_elab;

// The monad runtime every port builds on (elaborator core; SAFETY.md, spec 023): see [`rt`].
pub mod rt;

pub mod aux_recursor;
pub mod ext_calls;
pub mod head_index;
pub mod modifiers;
pub mod original_const_kind;
pub mod private_name;
pub mod proj_fns;
pub mod runtime;
pub mod startup;
pub mod to_level;
