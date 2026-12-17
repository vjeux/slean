//! Lean module `Init`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod binder_name_hint;
pub mod binder_predicates;
pub mod by_cases;
pub mod cbv_simproc;
pub mod classical;
pub mod coe;
pub mod control;
pub mod conv;
pub mod core;
pub mod data;
pub mod dynamic;
pub mod ext;
pub mod get_elem;
pub mod grind;
pub mod grind_instances;
pub mod guard;
pub mod hints;
pub mod internal;
pub mod lawful_b_eq_tactics;
pub mod let_fun;
pub mod macro_trace;
pub mod meta;
pub mod meta_types;
pub mod method_specs_simp;
pub mod notation;
pub mod notation_extra;
pub mod omega;
pub mod prelude;
pub mod prop_lemmas;
pub mod r_cases;
pub mod share_common;
pub mod simp_lemmas;
pub mod simproc;
pub mod size_of;
pub mod size_of_lemmas;
pub mod sym;
pub mod syntax;
pub mod system;
pub mod tactics;
pub mod tactics_extra;
pub mod task;
pub mod r#try;
pub mod util;
pub mod wf;
pub mod wf_computable;
pub mod wf_extrinsic_fix;
pub mod wf_tactics;
pub mod r#while;
