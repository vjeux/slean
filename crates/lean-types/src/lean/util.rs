//! Lean module `Lean.Util`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod collect_axioms;
pub mod collect_f_vars;
pub mod collect_level_m_vars;
pub mod collect_level_params;
pub mod collect_loose_b_vars;
pub mod collect_m_vars;
pub mod diff;
pub mod f_var_subset;
pub mod find_expr;
pub mod find_level_m_var;
pub mod find_m_var;
pub mod fold_consts;
pub mod for_each_expr;
pub mod for_each_expr_where;
pub mod has_const_cache;
pub mod heartbeats;
pub mod instantiate_level_params;
pub mod lake_path;
pub mod lean_options;
pub mod monad_backtrack;
pub mod monad_cache;
pub mod num_apps;
pub mod num_objs;
pub mod occurs_check;
pub mod param_minimizer;
pub mod path;
pub mod pp_ext;
pub mod profile;
pub mod profiler;
pub mod profiler_server;
pub mod ptr_set;
pub mod rec_depth;
pub mod recognizers;
pub mod replace_expr;
pub mod replace_level;
pub mod reprove;
pub mod safe_exponentiation;
pub mod scc;
pub mod share_common;
pub mod sorry;
pub mod sort_exprs;
pub mod test_extern;
pub mod trace;
pub mod unused_binders;
