//! Lean module `Lean.Meta.Sym.Arith`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod classify;
pub mod denote_expr;
pub mod eval_num;
pub mod functions;
pub mod insts;
pub mod monad_canon;
pub mod monad_ring;
pub mod monad_semiring;
pub mod monad_var;
pub mod norm;
pub mod poly;
pub mod reify;
pub mod safe_poly;
pub mod to_expr;
pub mod types;
pub mod var_rename;
