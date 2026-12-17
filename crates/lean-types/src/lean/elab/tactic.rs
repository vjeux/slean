//! Lean module `Lean.Elab.Tactic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod as_aux_lemma;
pub mod auto_try;
pub mod basic;
pub mod bool_to_prop_simps;
pub mod builtin_tactic;
pub mod bv_decide;
pub mod calc;
pub mod cbv;
pub mod cbv_simproc;
pub mod change;
pub mod classical;
pub mod config;
pub mod congr;
pub mod conv;
pub mod decide;
pub mod delta;
pub mod discr_tree_key;
pub mod r#do;
pub mod doc;
pub mod elab_term;
pub mod expose_names;
pub mod ext;
pub mod false_or_by_contra;
pub mod generalize;
pub mod grind;
pub mod guard;
pub mod impossible;
pub mod induction;
pub mod injection;
pub mod lets;
pub mod library_search;
pub mod location;
pub mod r#match;
pub mod meta;
pub mod monotonicity;
pub mod norm_cast;
pub mod omega;
pub mod r_cases;
pub mod rename_inaccessibles;
pub mod repeat;
pub mod rewrite;
pub mod rewrites;
pub mod rfl;
pub mod rwa;
pub mod show;
pub mod show_term;
pub mod simp;
pub mod simp_arith;
pub mod simp_trace;
pub mod simpa;
pub mod simproc;
pub mod solve_by_elim;
pub mod split;
pub mod symm;
pub mod tree_tac_attr;
pub mod r#try;
pub mod unfold;
pub mod vc_gen;
