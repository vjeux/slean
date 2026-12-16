//! Ports of Lake's `Lake.Config.*` (`src/lake/Lake/Config`), one Rust module per Lean module, on
//! the safe API (their entries are export!, `gen/exports.rs`). `Lake.Config.Defaults`, whose
//! definitions are path constants Lean's initializer computes, is Lean's compiled code.

pub mod artifact;
pub mod cache;
pub mod config_decl;
pub mod config_target;
pub mod context;
pub mod defaults;
pub mod dependency;
pub mod dynlib;
/// spec 016 FR50/FR51: the configurations' Lean fields, TOML tables and TOML decoders
/// (`#[derive(LakeConfig)]`).
#[cfg(not(slean_non_default_abi))]
pub mod encoding;
/// The version's own generated encoders and decoders (`compat/v4_35`).
#[cfg(slean_non_default_abi)]
pub mod encoding {
    pub use crate::gen_decoders::*;
    pub use crate::gen_encoders::*;
}
pub mod env;
pub mod facet_config;
pub mod glob;
pub mod input_file_config;
pub mod install_path;
pub mod kinds;
pub mod lake_config;
pub mod lang;
pub mod lean_config;
pub mod lean_exe;
pub mod lean_lib;
pub mod lean_lib_config;
pub mod meta;
pub mod meta_classes;
pub mod module;
pub mod monad;
pub mod out_format;
pub mod package;
pub mod package_config;
pub mod pattern;
pub mod script;
pub mod target_config;
pub mod workspace;
pub mod workspace_config;
