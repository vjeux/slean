//! Lean's elaborator core (`Lean.Meta`) in Rust, behind Lean's own symbols and object layouts:
//! `whnf`, `isDefEq`, `inferType`, instantiation, type class resolution, discrimination trees,
//! `Match`, constructions and the simp engine (ELABORATOR.md, PORTING.md).
//!
//! Each port is exported under the C symbols Lean's compiled code calls (a whole module, or a
//! function hook added by `lean-patches/0050-meta-*.patch`), and works on Lean's own objects.
//!
//! Ports:
//! - [`level_params`]: `Expr.instantiateLevelParams` (export! `hook` entry, lean-patches/0050).
//! - [`discr_tree`]: `Lean.Meta.DiscrTree.Types`, `.Basic` and `.Main` (keys, their order, and the
//!   queries).
//! - [`basic`]: `MetaOps`, the runtime operations of lean-types' `MetaM` handle (contexts, state
//!   through guards, save/restore), and `Lean.Meta.Basic`'s telescopes, local instances and
//!   `isClass?`; [`term`]: `TermOps` on `TermM`; [`imports`]: the calls into compiled Lean.
//! - [`synth_instance`]: `Lean.Meta.SynthInstance` (the tabled resolution engine and the cached entry
//!   points); [`exports`]: the generated C entries of the ported declarations (`ports.txt`).
#![forbid(unsafe_code)]

pub mod abstract_mvars;
pub mod abstract_nested_proofs;
pub mod ac_lt;
pub mod app_builder;
pub mod args_packer;
pub mod basic;
pub mod basic_misc;
pub mod basic_state;
pub mod binder_name_hint;
pub mod binding;
// v4.36's synthNorm memo and synth cache slots, which v4.37 removed (spec 036 FR4).
slean_version::if_lt_4_37! {
    pub mod cache_keys;
}
pub mod canonicalizer;
pub mod cases_info;
pub mod check;
pub mod closed_terms;
pub mod closure;
pub mod coe;
pub mod coe_attr;
pub mod collect_fvars;
pub mod collect_mvars;
pub mod compat_entries;
pub mod completion_name;
pub mod congr_theorems;
pub mod ctor_idx_hinj;
pub mod dec_level;
pub mod declaration_range;
pub mod def_eq_attrib;
pub mod depends_on;
pub(crate) mod derived_ctx;
pub mod diagnostics;
pub mod discr_tree;
pub mod discr_tree_util;
pub mod eqns;
pub mod eqns_startup;
pub mod eval;
pub mod exact_index;
pub mod expr_def_eq;
pub mod expr_match;
pub mod fixed_params;
pub mod for_each_expr;
pub mod fun_info;
pub mod generalize_telescope;
pub mod generalize_vars;
pub mod generic;
pub mod get_unfoldable_const;
pub mod has_assignable_mvar;
pub mod have_telescope;
pub mod hint;
pub mod imports;
pub mod infer_type;
pub mod info_core;
pub mod injective;
pub mod inst_globals;
pub mod inst_testers;
pub mod instance_lambdas;
pub mod instances;
pub mod instantiate_mvar_decl;
pub mod iterator;
pub mod k_expr_map;
pub mod kabstract;
pub mod lazy_discr_tree;
pub mod let_to_have;
pub mod level_def_eq;
pub mod level_params;
pub mod lit_values;
pub mod match_util;
pub mod meta_basic;
pub mod meta_startup;
pub mod meta_tactic;
pub mod meta_telescope;
pub mod method_specs;
pub mod mk_iff;
pub mod native;
pub mod offset;
pub mod olean_db_startup;
pub mod order;
pub mod pp_binder;
pub mod pp_goal;
pub mod prod_n;
pub mod realize;
pub mod recursor_info;
pub mod reduce;
pub mod reduce_eval;
pub mod reserved_name_action;
pub mod scoped;
pub mod small_utils;
pub mod small_utils2;
pub mod sorry;
pub mod specializations;
pub mod split_sparse_cases_on;
pub mod startup;
pub mod startup_options;
pub mod string_lit_proof;
pub mod structural_find_rec_arg;
pub mod structure;
pub mod synth_instance;
pub mod synth_instance_startup;
pub mod tactic_util;
pub mod tactic_util_startup;
pub mod transform;
pub mod try_this;
pub mod unification_hint;
pub mod util_diff;
pub mod whnf;
pub mod whnf_memo;
pub mod whnf_shadow;

pub mod options_startup;
pub mod term;
pub mod wrap_instance;

/// Every C symbol slean-meta exports, for binaries to reference so the linker keeps them (Lean's
/// compiled code, which calls them, comes later on the link line).
pub fn entry_points() -> Vec<*const ()> {
    let mut v = level_params::hook_entries::entry_points();
    v.extend(crate::exports::entry_points());
    v
}

/// The monad handles and their runtime operations, for `use crate::meta::prelude::*`.
pub mod prelude {
    pub use crate::core::rt::core_m::{CoreM, CoreOps, CoreResult};
    pub use crate::core::rt::trace::TraceM;
    pub use crate::meta::basic::{MetaM, MetaOps};
    pub use crate::meta::imports::MetaResult;
    pub use crate::meta::term::{TermM, TermOps, TermResult};
}
