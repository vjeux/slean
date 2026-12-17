//! Lean module `Lean.Compiler.IR`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod checker;
pub mod compiler_m;
pub mod emit_llvm;
pub mod emit_util;
pub mod format;
pub mod llvm_bindings;
pub mod meta;
pub mod norm_ids;
pub mod sorry;
pub mod to_ir;
pub mod to_ir_type;
pub mod unbox_result;
