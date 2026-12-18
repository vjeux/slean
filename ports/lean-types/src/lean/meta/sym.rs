//! Lean module `Lean.Meta.Sym`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod abstract_s;
pub mod alpha_share_builder;
pub mod alpha_share_common;
pub mod apply;
pub mod arith;
pub mod canon;
pub mod d_simp;
pub mod eta;
pub mod expr_ptr;
pub mod grind;
pub mod infer_type;
pub mod instantiate_m_vars_s;
pub mod instantiate_s;
pub mod intro;
pub mod is_class;
pub mod let_to_have;
pub mod lift_let;
pub mod lit_values;
pub mod loose_b_vars_s;
pub mod max_f_var;
pub mod object_ptr;
pub mod offset;
pub mod pattern;
pub mod proof_inst_info;
pub mod reduce;
pub mod replace_s;
pub mod simp;
pub mod sym_m;
pub mod synth_instance;
pub mod util;
