//! Port of `Lean.Compiler.NoncomputableAttr` (`src/Lean/Compiler/NoncomputableAttr.lean`). The
//! extension's registration (its `initFn`) is Rust too.

use lean_types::init::prelude::Name;
use lean_types::lean::environment::{AsyncMode, LeanEnvironment};

/// `Lean.addNoncomputable`: `noncomputableExt.tag env declName`.
#[lean_obj::lean_export("Lean.addNoncomputable")]
pub fn add_noncomputable(env: LeanEnvironment, decl_name: Name) -> LeanEnvironment {
    crate::env::env_extension::tag(
        crate::lean_globals::lean::compiler::noncomputable_attr::NONCOMPUTABLE_EXT
            .get()
            .clone(),
        env,
        decl_name,
    )
}

/// `Lean.isNoncomputable`: `noncomputableExt.isTagged (asyncMode := asyncMode) env declName`.
#[lean_obj::lean_export("Lean.isNoncomputable", boxed)]
pub fn is_noncomputable(env: LeanEnvironment, decl_name: Name, async_mode: &AsyncMode) -> bool {
    crate::env::env_extension::is_tagged(
        crate::lean_globals::lean::compiler::noncomputable_attr::NONCOMPUTABLE_EXT.get(),
        env,
        decl_name,
        async_mode,
    )
}

/// `isNoncomputable env declName` at its default `asyncMode`,
/// `noncomputableExt.toEnvExtension.asyncMode`.
pub fn is_noncomputable_by_default(env: LeanEnvironment, decl_name: Name) -> bool {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let ext = crate::lean_globals::lean::compiler::noncomputable_attr::NONCOMPUTABLE_EXT
        .get()
        .downcast::<lean_types::lean::environment::kinds::PersistentEnvExtension<
            lean_obj::Obj,
            lean_obj::Obj,
            lean_obj::Obj,
        >>()
        .expect("noncomputableExt is a PersistentEnvExtension");
    let async_mode = ext.to_env_extension().async_mode().clone();
    is_noncomputable(env, decl_name, &async_mode)
}

crate::static_name! {
    LEAN_NONCOMPUTABLE_EXT = "Lean.noncomputableExt";
}

/// `builtin_initialize noncomputableExt : TagDeclarationExtension ←
/// mkTagDeclarationExtension (asyncMode := .sync)`: its `initFn`, the defaults spelled out
/// (`name := decl_name%`, `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.NoncomputableAttr.0.Lean.initFn._@.Lean.Compiler.NoncomputableAttr.174063325._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::AsyncModeApi as _;
    crate::env::env_extension::mk_tag_declaration_extension(
        LEAN_NONCOMPUTABLE_EXT.get().clone(),
        AsyncMode::sync(),
        false,
    )
    .map(lean_obj::Value::into_obj)
}
