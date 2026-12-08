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
pub mod scoped_env_extension;
pub mod selftest;
pub mod std_data;

pub use slean_rt::lean::lean_object;

/// A Lean object pointer.
pub type Obj = *mut lean_object;

// The monad runtime every port builds on (PORT-DESIGN.md, "Hand-written once"; elaborator
// core): `CoreM` (`src/Lean/CoreM.lean`), exceptions (`src/Lean/Exception.lean`), messages and
// the `m!` macro (`src/Lean/Message.lean`), traces (`src/Lean/Util/Trace.lean`) and calls
// between Rust and Lean closures. A monadic Lean function becomes a Rust function taking the
// monad's handle (`CoreM`, and `MetaM` in slean-meta), copyable and borrowing the context
// objects and state references compiled code passes, and returning `Result<T, Exception>`. A
// handle never keeps a state reference's contents across a call into Lean code, which may
// replace them.
pub mod closure;
pub mod core_m;
pub mod exception;
pub mod message;
pub mod rt;
pub mod trace;
pub mod views;

pub use core_m::{CoreM, CoreResult};
pub use exception::Exception;
pub use message::{MessageData, ToMessageData};
