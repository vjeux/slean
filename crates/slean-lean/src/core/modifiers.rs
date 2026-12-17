//! Port of Lean v4.36.0's `src/Lean/Modifiers.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): `protected` declarations (a tag extension) and private names of the current module.

use crate::core::private_name::{mk_private_name_core, private_to_user_name};
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::environment::{LeanEnvironment, PersistentEnvExtension};
use lean_types::prelude::*;

/// `protectedExt : TagDeclarationExtension` (a `SimplePersistentEnvExtension`, represented by
/// its `PersistentEnvExtension`).
fn protected_ext() -> &'static Obj {
    crate::lean_globals::lean::modifiers::PROTECTED_EXT.get()
}

/// `addProtected env n := protectedExt.tag env n`
#[lean_obj::lean_export("Lean.addProtected")]
pub fn add_protected(env: LeanEnvironment, n: Name) -> LeanEnvironment {
    crate::env::env_extension::tag(protected_ext().clone(), env, n)
}

/// `isProtected env n := protectedExt.isTagged env n`, with `isTagged`'s default `asyncMode :=
/// ext.toEnvExtension.asyncMode`.
#[lean_obj::lean_export("Lean.isProtected", boxed)]
pub fn is_protected(env: LeanEnvironment, n: Name) -> bool {
    let ext = protected_ext();
    let p = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    crate::env::env_extension::is_tagged(ext, env, n, p.to_env_extension().async_mode())
}

/// `mkPrivateName env n := mkPrivateNameCore env.mainModule (privateToUserName n)`: a private
/// name of this module, removing a previous private prefix first.
#[lean_obj::lean_export("Lean.mkPrivateName", boxed)]
pub fn mk_private_name(env: &LeanEnvironment, n: Name) -> Name {
    mk_private_name_core(
        crate::env::environment::main_module(env),
        private_to_user_name(n),
    )
}
