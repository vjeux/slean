//! Port of `Lean.Compiler.NoncomputableAttr` (`src/Lean/Compiler/NoncomputableAttr.lean`). The
//! extension's registration stays Lean's.

use lean_calls::lean::compiler::noncomputable_attr::NONCOMPUTABLE_EXT;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::{AsyncMode, LeanEnvironment};

/// `Lean.addNoncomputable`: `noncomputableExt.tag env declName`.
pub fn add_noncomputable(env: LeanEnvironment, decl_name: Name) -> LeanEnvironment {
    slean_env::env_extension::tag(NONCOMPUTABLE_EXT.get().clone(), env, decl_name)
}

/// `Lean.isNoncomputable`: `noncomputableExt.isTagged (asyncMode := asyncMode) env declName`.
pub fn is_noncomputable(env: LeanEnvironment, decl_name: Name, async_mode: &AsyncMode) -> bool {
    slean_env::env_extension::is_tagged(NONCOMPUTABLE_EXT.get(), env, decl_name, async_mode)
}
