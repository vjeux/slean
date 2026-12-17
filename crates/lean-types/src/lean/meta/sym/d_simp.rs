//! Lean module `Lean.Meta.Sym.DSimp`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod app;
pub mod d_simp_m;
pub mod d_simproc;
pub mod eval_ground;
pub mod forall;
pub mod lambda;
pub mod r#let;
pub mod main;
pub mod reduce;
pub mod result;
pub mod rewrite;
pub mod variant;
