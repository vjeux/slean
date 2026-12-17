//! Lean module `Lake.Config`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

// No types of its own: `kinds` is its child module `Lake.Config.Kinds`.

pub mod artifact;
pub mod cache;
pub mod config_decl;
pub mod config_target;
pub mod context;
pub mod defaults;
pub mod dependency;
pub mod dynlib;
pub mod env;
pub mod extern_lib;
pub mod extern_lib_config;
pub mod facet_config;
pub mod glob;
pub mod input_file;
pub mod input_file_config;
pub mod install_path;
pub mod kinds;
pub mod lake_config;
pub mod lakefile_config;
pub mod lang;
pub mod lean_config;
pub mod lean_exe;
pub mod lean_exe_config;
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
