//! Port of `Lean.Compiler.NoncomputableAttr` (`src/Lean/Compiler/NoncomputableAttr.lean`). The
//! extension's registration (its `initFn`) is Rust too.

use lean_types::init::prelude::Name;
use lean_types::lean::environment::{AsyncMode, LeanEnvironment};

/// `Lean.addNoncomputable`: `noncomputableExt.tag env declName`.
pub fn add_noncomputable(env: LeanEnvironment, decl_name: Name) -> LeanEnvironment {
    slean_env::env_extension::tag(
        crate::lean_globals::lean::compiler::noncomputable_attr::NONCOMPUTABLE_EXT
            .get()
            .clone(),
        env,
        decl_name,
    )
}

/// `Lean.isNoncomputable`: `noncomputableExt.isTagged (asyncMode := asyncMode) env declName`.
pub fn is_noncomputable(env: LeanEnvironment, decl_name: Name, async_mode: &AsyncMode) -> bool {
    slean_env::env_extension::is_tagged(
        crate::lean_globals::lean::compiler::noncomputable_attr::NONCOMPUTABLE_EXT.get(),
        env,
        decl_name,
        async_mode,
    )
}

slean_core::static_name! {
    LEAN_NONCOMPUTABLE_EXT = "Lean.noncomputableExt";
}

/// `builtin_initialize noncomputableExt : TagDeclarationExtension ←
/// mkTagDeclarationExtension (asyncMode := .sync)`: its `initFn`, the defaults spelled out
/// (`name := decl_name%`, `logWrites := false`).
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::AsyncModeApi as _;
    slean_env::env_extension::mk_tag_declaration_extension(
        LEAN_NONCOMPUTABLE_EXT.get().clone(),
        AsyncMode::sync(),
        false,
    )
    .map(lean_obj::Value::into_obj)
}
