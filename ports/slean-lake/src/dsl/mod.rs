//! Port of Lake's `Lake.DSL` (`src/lake/Lake/DSL/`): the syntax and elaborators of
//! `lakefile.lean` declarations.

pub mod attributes;
pub mod attributes_core;
pub mod cache_service;
pub mod config;
pub mod decl_util;
pub mod extensions;
pub mod key;
pub mod meta;
pub mod package;
pub mod quote;
pub mod require;
pub mod script;
pub mod syntax;
pub mod targets;
pub mod ver_lit;
