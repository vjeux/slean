//! Rust ports of Lean v4.36.0's `grind` tactic (`src/Lean/Meta/Tactic/Grind`, then
//! `src/Lean/Elab/Tactic/Grind`), one Rust module per Lean module (PORTING.md, kernel track).
//! Module paths mirror Lean's below `Lean.Meta.Tactic.Grind`: the port of
//! `Lean.Meta.Tactic.Grind.Arith.Types` is [`arith::types`]. Safe code on lean-types' handles; the
//! entries replacing compiled functions come from export! (`ports.txt`), the rest of each module
//! stays compiled. `SLEAN_RUST` switches a port off and `SLEAN_RUST_CHECK` cross-checks it
//! against the original.
#![forbid(unsafe_code)]
#![allow(non_upper_case_globals)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived.rs"]
pub mod derived;
pub mod init_globals;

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
pub mod congr;
pub mod core;
pub mod ctor;
pub mod ctor_idx;
pub mod diseq;
pub mod e_match;
pub mod e_match_add;
pub mod e_match_diagnostics;
pub mod e_match_inst;
pub mod e_match_theorem;
pub mod e_match_theorem_param;
pub mod ematch_action;
pub mod ematch_round;
pub mod ematch_theorem_ptr;
pub mod emt_collect;
pub mod emt_core;
pub mod emt_eq;
pub mod emt_misc;
pub mod emt_suggest;
pub mod eq_resolution;
pub mod ext;
pub mod ext_attr;
pub mod extension;
pub mod filter;
pub mod finish;
pub mod forall_and;
pub mod forall_prop;
pub mod goal_limits;
pub mod goal_types;
pub mod grind_m;
pub mod handles;
pub mod homomorphism;
pub mod inhabited;
pub mod injection;
pub mod injective;
pub mod internalize;
pub mod internalize_thms;
pub mod intro;
pub mod inv;

pub mod main_driver;
pub mod main_hyps;
pub mod main_result;
pub mod main_run;
pub mod mark_accessible;
pub mod mark_nested_subsingletons;
pub mod match_cond;
pub mod match_discr_only;
pub mod mbtc;
pub mod methods;
pub mod norm_sym;
pub mod norm_sym_procs;
pub mod normalize_pattern;
pub mod normalizer;
pub mod order;
pub mod parser;
pub mod pp;
pub mod proj;
pub mod proof;
pub mod propagate;
pub mod propagate_inj;
pub mod propagator_attr;
pub mod prove_eq;
pub mod refl_cmp;
pub mod simp;
pub mod simp_util;
pub mod solver_actions;
pub mod solver_ext;
pub mod split;
pub mod split_anchor;
pub mod split_core;
pub mod split_info;
pub mod split_script;
pub mod theorem_like;
pub mod theorems;
pub mod types_ematch;
pub mod types_misc;
pub mod types_misc2;
pub mod types_solvers;
pub mod types_startup;
pub mod util;
pub mod var_rename;

#[path = "gen/exports.rs"]
pub mod exports;
pub mod grind_trace_startup;
pub mod options_startup;

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    exports::entry_points()
}

/// The ports that still forward some entry points to the original: (module, real Rust entry
/// points, required ones), for `slean --slean-ported`.
pub fn port_status() -> Vec<(&'static str, usize, usize)> {
    Vec::new()
}

#[path = "gen/constants.rs"]
pub mod gen_constants;
