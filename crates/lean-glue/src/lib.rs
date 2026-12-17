//! Tier-2 FFI glue under lean-types (SAFETY.md): the calls into compiled Lean and the globals
//! lean-types needs, typed with lean-obj's handles (`Obj`, scalars), hand-maintained. Every file is invocations of lean-obj's `import!` and `global!`
//! (checked by the glue lint); the unsafe frame is inside those macros.

#![allow(non_snake_case, non_upper_case_globals)]

pub mod globals;
pub mod instances;
pub mod overrides;
