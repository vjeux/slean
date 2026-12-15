//! Lean's environment extensions ported to Rust on lean-obj's safe API, lean-types' views and
//! lean-containers (PORT-DESIGN.md, SAFETY.md tier 3; owner: olean/db). One Rust file per Lean
//! file. Ported declarations are listed in `ports.txt`; `cargo xtask abi-gen --exports`
//! generates their C entries in `gen/exports.rs` as `lean_obj::export!` invocations.

#![forbid(unsafe_code)]

pub mod add_decl;
pub mod attributes;
pub mod attributes_startup;
pub mod auto_decl;
pub mod builtin_doc_attr;
pub mod class;
pub mod collect_axioms;
pub mod compacted_region;
pub mod compat_entries;
pub mod core_m;
pub mod core_m_ops;
pub mod core_m_startup;
pub mod declaration_range;
pub mod deprecated_module;
pub mod env_extension;
pub mod env_startup;
pub mod environment;
pub mod environment_startup;
pub mod error_explanation;
pub mod exception;
pub mod extra_mod_uses;
pub mod free_regions;
pub mod globals;
pub mod hygiene;
pub mod import_census;
pub mod internal_exception_id;
pub mod isolated_streams;
pub mod keyed_decls_attribute;
pub mod label_attribute;
pub mod label_attribute_startup;
pub mod lazy_import;
pub mod load_dynlib;
pub mod log;
pub mod module_data;
pub mod monad_env;
pub mod namespace;
pub mod native_slean;
pub mod olean_db_startup;
pub mod parallel_import;
pub mod part_memo;
pub mod pp_attributes;
pub mod pp_ext;
pub mod pp_ext_startup;
pub mod reducibility_attrs;
pub mod reducibility_attrs_startup;
pub mod replay;
pub mod resolve_name;
pub mod safe_exponentiation;
pub mod scoped_env_extension;
pub mod setup;
pub mod setup_hygiene_instances;
pub mod structure;
pub mod structure_startup;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-env.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-env.rs";);

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-env.rs";);
pub mod options_startup;
pub mod resolve_name_startup;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-env.rs";);
