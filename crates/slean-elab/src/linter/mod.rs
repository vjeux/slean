//! Lean's linters (`src/Lean/Linter`), merged from the former slean-linter crate (spec 016 FR58): one
//! Rust file per Lean file, one function per definition, same names and order.

pub mod ambiguous_open;
pub mod basic;
pub mod builtin;
pub mod check_univs;
pub mod init_globals;
pub mod linter_startup;
slean_version::if_ge_4_35! {
    pub mod code_quality_frontend;
}
pub mod coe;
pub mod compiler_ir_startup;
pub mod constants;
pub mod constructor_as_variable;
pub mod def_prop;
pub mod deprecated;
pub mod deprecated_attr_lams;
pub mod deprecated_startup;
pub mod docs_on_alt;
pub mod dup_namespace;
pub mod entries;
pub mod env_linter_frontend;
pub mod extra_startup;
pub mod global_attribute_in;
pub mod info_summary;
pub mod info_util;
pub mod init;
pub mod init_startup;
pub mod internal_module;
pub mod linter_init;
pub mod list;
pub mod missing_docs;
pub mod omit;
pub mod options_startup;
pub mod persistent_lint_log;
pub mod rt_helpers;
pub mod sets;
pub mod tactic_type_check;
pub mod unnecessary_seq_focus;
pub mod unreachable_tactic;
pub mod unused_decidable_in_type;
pub mod unused_simp_args;
pub mod unused_variables;
pub mod unused_variables_startup;
pub mod util;
