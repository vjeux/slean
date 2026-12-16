//! Lean's elaborator (`src/Lean/Elab`) and language processor (`src/Lean/Language`), ported to
//! safe Rust over lean-types (PORT-DESIGN.md, SAFETY.md tier 3; owner: frontend): term and
//! command elaborators, definitions and recursion, `do`, deriving, info trees, snapshots and the
//! command driver. One Rust file per Lean file, one function per definition, same names and
//! order. Ported declarations are listed in `ports.txt`; `cargo xtask abi-gen --exports`
//! generates their C entries in `gen/exports.rs`.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-elab.rs";);

pub mod app;
pub mod arg;
pub mod assert_exists;
pub mod auto_bound;
pub mod aux_def;
pub mod binders;
pub mod binders_util;
pub mod builtin_command;
pub mod builtin_eval_command;
pub mod builtin_notation;
pub mod builtin_term;
pub mod calc;
pub mod check_tactic;
pub mod command;
pub mod command_core;
pub mod command_instances;
pub mod command_linters;
pub mod command_startup;
pub mod compat_entries;
pub mod config;
pub mod config_eval;
pub mod decl_checks;
pub mod decl_modifiers;
pub mod decl_name_gen;
pub mod decl_util;
pub mod declaration;
pub mod declaration_range;
pub mod def_view;
// v4.37 moved it to `Lean.Elab.DeprecatedSyntax.Basic` and reworked it (replacements, `CoreM`
// checks); its initFns and checks are held there (compiled originals).
slean_version::if_lt_4_37! {
    pub mod deprecated_syntax;
}
slean_version::if_ge_4_37! {
    /// v4.37's `Lean.Elab.DeprecatedSyntax.Basic` (held there): what Rust callers read of it, from
    /// its compiled original.
    pub mod deprecated_syntax {
        use lean_types::init::prelude::Name;
        use lean_types::lean::environment::LeanEnvironment;
        lean_obj::import! {
            fn is_deprecated_syntax_v437(env0: LeanEnvironment, kind1: &Name) -> bool = "l_Lean_Elab_isDeprecatedSyntax";
        }
        /// `isDeprecatedSyntax env kind`.
        pub fn is_deprecated_syntax(env: LeanEnvironment, kind: &Name) -> bool {
            is_deprecated_syntax_v437(env, kind)
        }
    }
}
pub mod error_utils;
pub mod eval;
pub mod exception;
pub mod extra;
pub mod frontend;
pub mod frontend_startup;
pub mod guard_msgs;
// `Lean.Data.Html.Syntax` and `Lean.Data.Html.Elab`, moved up from slean-data, whose crate cannot reach the
// parser combinators and the elaborator they call (spec 016 FR58). Lean.Data.Html is new in v4.36
// (spec 036 FR4): slean-data gated them the same way.
slean_version::if_ge_4_36! {
    pub mod html_elab;
    pub mod html_syntax;
}
pub mod identifier_suggestion;
pub mod import;
pub mod info_trees;
pub mod inherit_doc;
pub mod linter;
pub mod open;
pub mod info_tree {
    pub mod basic;
    pub mod batch;
    pub mod inlay_hints;
    pub mod main;
    pub mod types;
    pub mod util;
}
pub mod isolated_streams;
pub mod let_rec;
pub mod level;
pub mod log;
pub mod log_at;
pub mod match_elab;
pub mod match_expr;
pub mod mutual_closure;
pub mod mutual_def;
pub mod mutual_def_startup;
pub(crate) mod options;
pub mod options_startup;
pub mod parallel;
/// spec 038 FR6: the opt-in proof-term cache (`SLEAN_PROOF_CACHE`).
pub mod proof_cache;
pub mod synthetic_m_vars;
pub mod task;
pub mod term_ops;
pub mod throw;
pub mod trace_startup;
pub mod language {
    pub mod basic;
    pub mod util;
    pub mod lean {
        pub mod main;
        pub mod types;
        pub mod util;
    }
}
pub mod parse_imports_fast;
pub(crate) mod port_util;
pub mod print;
pub mod scoped;
pub mod set_option;
pub mod set_option_startup;
pub mod pre_definition {
    pub mod basic;
    pub mod eq_unfold;
    pub mod eqns_utils;
    pub use slean_meta::fixed_params;
    pub mod main;
    pub mod mutual;
    pub mod termination_hint;
    pub mod wf {
        pub mod float_rec_app;
        pub mod main;
    }
    pub mod structural {
        pub mod basic;
        pub mod find_rec_arg;
        pub mod ind_group_info;
        pub mod ind_pred;
        pub mod preprocess;
    }
}
pub mod elab_rules;
pub mod error_explanation;
pub mod macro_arg_util;
pub mod macro_elab;
pub mod macro_m;
pub mod macro_rules;
pub mod mixfix;
pub mod notation;
pub mod quot;
pub mod struct_inst_hint;
pub mod quotation {
    pub mod elab;
    pub mod elab_quot;
    pub mod match_syntax;
    pub mod precheck;
    pub mod startup;
    pub mod util;
}
pub mod attributes;
pub mod binder_predicates;
pub mod deprecated_arg;
pub mod gen_injective;
pub mod rec_app_syntax;
pub mod recall;
pub mod recommended_spelling;
pub mod struct_inst;
pub mod syntax;
pub mod time;
pub mod util;
pub mod term {
    pub mod elab_term;
    pub mod gen_pp;
    pub mod term_elab_m;
}
pub mod where_finally;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-elab.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-elab.rs";);

/// Every port's exported symbols, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    // The configuration engine for the `declare_config_elab` ports below this crate, registered
    // here too: the binary calls this at start-up, before `Lean.Elab.ConfigEval.Types`'
    // initializer port (the other registration) runs.
    slean_core::config_elab::register(config_eval::engine::elab_config_plain);
    exports::entry_points()
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-elab.rs";);
