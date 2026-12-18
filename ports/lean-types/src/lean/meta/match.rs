//! Lean module `Lean.Meta.Match`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod alt_telescopes;
pub mod basic;
pub mod case_array_sizes;
pub mod case_values;
pub mod dite_tree;
pub mod m_var_renaming;
pub mod r#match;
pub mod match_eqs;
pub mod match_eqs_ext;
pub mod match_pattern_attr;
pub mod matcher_app;
pub mod matcher_info;
pub mod named_patterns;
pub mod rewrite;
pub mod simp_h;
pub mod solve_overlap;
pub mod value;
