//! Lean's grind tactic frontend (`src/Lean/Elab/Tactic/Grind`), merged from the former
//! slean-grind-elab crate (spec 016 FR58): one Rust file per Lean file, one function per
//! definition, same names and order. spec 036: every port is held on <= v4.35 and >= v4.37
//! (ports-compat.txt) and the compiled originals run there, so this module is built on v4.36 only.

pub mod anchor;
pub mod annotated;
pub mod basic;
pub mod builtin_tactic;
pub mod bv_decide;
pub mod cbv;
pub mod compat_entries;
pub mod config;
pub mod config_item;
pub mod d_simp;
pub mod d_simproc_dsl_builtin;
pub mod ext_startup;
pub mod filter;
pub mod grind_config_eval;
pub mod have;
pub mod let_to_have;
pub mod lift_let;
pub mod lint;
pub mod main_;
pub mod norm;
pub mod param;
pub mod quote;
pub mod register_sym_d_simp;
pub mod register_sym_simp;
pub mod rewrite;
pub mod runtime;
pub mod show_state;
pub mod simproc_dsl;
pub mod simproc_dsl_builtin;
pub mod sym;
pub mod trace;
pub mod with_grind_tactic_m;
