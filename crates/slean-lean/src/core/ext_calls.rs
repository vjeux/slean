//! `MapDeclarationExtension.find?` and `MapDeclarationExtension.contains` (Lean/EnvExtension.lean)
//! for any value type: the ports, whose `Inhabited` instance is unused.

use lean_obj::Value;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::environment::{AsyncMode, LeanEnvironment};

/// `ext.find? (asyncMode := mode) (level := level) env n`.
pub fn find_q<T: Value>(
    inst: Inhabited<T>,
    ext: &MapDeclarationExtension<T>,
    env: LeanEnvironment,
    n: Name,
    mode: &AsyncMode,
    level: u8,
) -> lean_types::Option<T> {
    crate::env::env_extension::map_find(
        inst,
        ext,
        env,
        n,
        mode,
        lean_types::lean::environment::OLeanLevel::from_repr(level),
    )
}

/// `ext.contains (asyncMode := mode) env n`.
pub fn contains<T: Value>(
    inst: Inhabited<T>,
    ext: &MapDeclarationExtension<T>,
    env: LeanEnvironment,
    n: Name,
    mode: &AsyncMode,
) -> bool {
    drop(inst);
    crate::env::env_extension::map_contains_ref(::lean_obj::retype_ref(ext), &env, &n, mode)
}
