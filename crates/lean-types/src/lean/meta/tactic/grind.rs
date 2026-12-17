//! Lean module `Lean.Meta.Tactic.Grind`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod ac;
pub mod action;
pub mod anchor;
pub mod arith;
pub mod attr;
pub mod beta;
pub mod bit_vec;
pub mod bv_decide;
pub mod cases;
pub mod cases_match;
pub mod cast_like;
pub mod check_result;
pub mod collect_params;
pub mod core;
pub mod ctor;
pub mod ctor_idx;
pub mod diseq;
pub mod e_match;
pub mod e_match_action;
pub mod e_match_diagnostics;
pub mod e_match_theorem;
pub mod e_match_theorem_param;
pub mod e_match_theorem_ptr;
pub mod eq_resolution;
pub mod ext;
pub mod ext_attr;
pub mod extension;
pub mod filter;
pub mod finish;
pub mod forall_and;
pub mod forall_prop;
pub mod homo;
pub mod homomorphism;
pub mod injection;
pub mod injective;
pub mod internalize;
pub mod intro;
pub mod inv;
pub mod lawful_eq_cmp;
pub mod lookahead;
pub mod main;
pub mod mark_accessible;
pub mod mark_nested_subsingletons;
pub mod match_cond;
pub mod match_discr_only;
pub mod mbtc;
pub mod norm_sym;
pub mod norm_sym_procs;
pub mod normalizer;
pub mod order;
pub mod parser;
pub mod pp;
pub mod proj;
pub mod proof;
pub mod proof_util;
pub mod propagate;
pub mod propagate_char;
pub mod propagate_inj;
pub mod propagator_attr;
pub mod prove_eq;
pub mod refl_cmp;
pub mod register_command;
pub mod simp;
pub mod simp_util;
pub mod solve;
pub mod split;
pub mod synth_instance;
pub mod theorems;
pub mod types;
pub mod util;
pub mod var_rename;
