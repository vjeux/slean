//! The runtime's C-ABI functions (Lean's `@[extern]` declarations slean's runtime implements:
//! `panicCore`, `IO.*`, `ST.Prim.*`, tasks and promises, `Name.beq`, ...), called from Rust
//! through typed imports at the module paths of the Lean declarations. What stays of lean-calls
//! once every call of a ported declaration is direct (spec 006 FR11, spec 016 FR55): these have no
//! Rust port to call, the runtime defining their symbols.

pub mod init;
pub mod lean;
pub mod lean_std;
