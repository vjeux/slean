//! lean-calls' `MapDeclarationExtension.find?` and `MapDeclarationExtension.contains`
//! (Lean/EnvExtension.lean), called the version's way: from v4.37 the compiled functions borrow
//! their `Inhabited` instance; up to v4.36 they take it owned (spec 036 FR4). Up to v4.35
//! `contains` has no `asyncMode`, and its callers call lean-calls themselves.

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
    use lean_calls::lean::env_extension::find_q;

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
    use lean_calls::lean::env_extension::contains;

    contains(inst, ext, env, n, mode)
}
