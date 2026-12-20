//! Ports of Lean v4.38.0-rc2's `Lean.Fmt` (`src/Lean/Fmt/`, Copyright Lean FRO, Apache 2.0):
//! the Lean 4 auto-formatter attributes, extensions, core engine, and FmtM monad.

#![forbid(unsafe_code)]

pub mod attribute;
pub mod comments;
pub mod consts;
pub mod core_basic;
pub mod core_formatter;
pub mod error;
pub mod line_info;
pub mod primitives;
pub mod range_tree;
pub mod util_module;
