//! Ports of Lake's `Lake.Config.*` (`src/lake/Lake/Config`), one Rust module per Lean module, on
//! the safe API (their entries are their `#[lean_export]` attributes). `Lake.Config.Defaults`, whose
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
pub mod encoding;
pub mod env;
pub mod extern_lib_config;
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
pub mod opaque;
pub mod out_format;
pub mod package;
pub mod package_config;
pub mod pattern;
pub mod script;
pub mod target_config;
pub mod workspace;
pub mod workspace_config;
