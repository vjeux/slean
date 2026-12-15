//! The monad runtime on SAFETY.md's safe API (spec 021): lean-types' handles (`CoreM`, and
//! `MetaM`/`TermM` in slean-meta) passed `&mut`, state through guards, Lean's catch rules
//! (`lean_obj::except`), messages and the `m!` macro, traces. Ported code written on it has no
//! `unsafe`: calls into compiled Lean go through [`imports`], IR's generated `import!` glue.
//!
//! Lean sources: `src/Lean/CoreM.lean`, `src/Lean/Exception.lean`, `src/Lean/Message.lean`,
//! `src/Lean/Util/Trace.lean`, `src/Lean/Data/Options.lean`.

#![deny(unsafe_code)]

pub mod builtin;
pub mod compat;
pub mod core_m;
pub mod defaults;
pub mod fields;
pub mod imports;
pub mod log;
pub mod message;
pub mod monad_env;
pub mod names;
pub mod options;
pub mod theorem_body;
pub mod trace;
pub mod views;

pub use core_m::{CoreM, CoreOps, CoreResult};
pub use message::{MessageData, ToMessageData};
