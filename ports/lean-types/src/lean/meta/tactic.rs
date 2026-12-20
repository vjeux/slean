//! Lean module `Lean.Meta.Tactic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod ac;
pub mod acyclic;
pub mod apply;
pub mod assert;
pub mod assumption;
pub mod aux_lemma;
pub mod backtrack;
pub mod bv_decide;
pub mod cases;
pub mod cases_on_stuck_lhs;
pub mod cbv;
pub mod cleanup;
pub mod clear;
pub mod congr;
pub mod constructor;
pub mod contradiction;
pub mod delta;
pub mod elim_info;
pub mod expose_names;
pub mod ext;
pub mod f_var_subst;
pub mod fun_ind;
pub mod fun_ind_collect;
pub mod fun_ind_info;
pub mod generalize;
pub mod grind;
pub mod independent_of;
pub mod induction;
pub mod injection;
pub mod intro;
pub mod lets;
pub mod library_search;
pub mod norm_cast;
pub mod one_field_structure;
pub mod refl;
pub mod rename;
pub mod repeat;
pub mod replace;
pub mod revert;
pub mod rewrite;
pub mod rewrites;
pub mod rfl;
pub mod simp;
pub mod solve_by_elim;
pub mod split;
pub mod split_if;
pub mod subst;
pub mod symm;
pub mod r#try;
pub mod try_this;
pub mod unfold;
pub mod unify_eq;
pub mod util;
