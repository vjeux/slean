//! Lean module `Lean.Compiler.LCNF`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod alpha_eqv;
pub mod aux_decl_cache;
pub mod base_types;
pub mod basic;
pub mod bind;
pub mod check;
pub mod closure;
pub mod coalesce_rc;
pub mod compatible_types;
pub mod compiler_m;
pub mod config_options;
pub mod cse;
pub mod decl_hash;
pub mod depends_on;
pub mod elim_dead;
pub mod elim_dead_branches;
pub mod emit_c;
pub mod emit_util;
pub mod expand_reset_reuse;
pub mod explicit_boxing;
pub mod explicit_rc;
pub mod extract_closed;
pub mod f_var_util;
pub mod fixed_params;
pub mod float_let_in;
pub mod infer_borrow;
pub mod infer_type;
pub mod internalize;
pub mod irrelevant;
pub mod join_points;
pub mod l_ctx;
pub mod lambda_lifting;
pub mod level;
pub mod live_vars;
pub mod main;
pub mod monad_scope;
pub mod mono_types;
pub mod other_decl;
pub mod pass_manager;
pub mod passes;
pub mod phase_ext;
pub mod pretty_printer;
pub mod probing;
pub mod propagate_borrow;
pub mod public_decls_ext;
pub mod pull_fun_decls;
pub mod pull_let_decls;
pub mod push_proj;
pub mod reduce_arity;
pub mod reduce_jp_arity;
pub mod renaming;
pub mod reset_reuse;
pub mod scope_m;
pub mod simp;
pub mod simp_case;
pub mod simple_ground_expr;
pub mod spec_info;
pub mod specialize;
pub mod split_scc;
pub mod struct_proj_cases;
pub mod to_decl;
pub mod to_expr;
pub mod to_impure;
pub mod to_impure_type;
pub mod to_lcnf;
pub mod to_mono;
pub mod toposort;
pub mod types;
pub mod util;
pub mod visibility;
pub mod with_ptr_eq;
