//! Lean's environment extensions ported to Rust on lean-obj's safe API, lean-types' views and
//! lean-containers (SAFETY.md tier 3; owner: olean/db). One Rust file per Lean
//! file. Each ported declaration's C entry is its function's `#[lean_export]` attribute
//! (spec 016).

#![forbid(unsafe_code)]

pub mod add_decl;
pub(crate) mod asked;
pub mod attributes;
pub mod attributes_startup;
pub mod auto_decl;
pub mod builtin_doc_attr;
pub mod claims;
pub mod class;
pub mod collect_axioms;
pub mod compacted_region;
pub mod const_map;
pub mod const_trie;
pub mod core_m;
pub mod core_m_ops;
pub mod core_m_startup;
pub mod decl_keyed_map;
pub mod declaration_range;
pub mod deprecated_module;
pub mod digest_of;
pub mod env_extension;
pub mod env_startup;
pub mod environment;
pub mod environment_startup;
pub mod error_explanation;
pub mod exception;
pub mod extra_mod_uses;
pub mod free_regions;
pub mod fs_view;
pub mod globals;
pub mod hygiene;
pub mod import_census;
pub mod import_needs;
pub mod import_walk;
pub mod internal_exception_id;
pub mod isolated_streams;
pub mod journal;
pub mod keyed_decls_attribute;
pub mod label_attribute;
pub mod label_attribute_startup;
pub mod load_dynlib;
pub mod log;
pub mod made_of;
pub mod module_data;
pub mod monad_env;
pub mod namespace;
pub mod native_slean;
pub mod olean_db_startup;
pub mod pack_read;
pub mod parallel_import;
pub mod pp_attributes;
pub mod pp_ext;
pub mod pp_ext_startup;
pub mod raw_fields;
pub mod reducibility_attrs;
pub mod reducibility_attrs_startup;
pub mod replay;
pub mod resolve_name;
pub mod safe_exponentiation;
pub mod scoped_env_extension;
pub mod session_base;
pub mod setup;
pub mod setup_hygiene_instances;
pub mod structure;
pub mod structure_startup;

pub mod options_startup;
pub mod resolve_name_startup;
pub mod typed;
