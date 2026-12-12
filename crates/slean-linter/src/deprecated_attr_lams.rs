//! The `deprecated` attribute's lambdas (src/Lean/Linter/Deprecated.lean, `builtin_initialize
//! deprecatedAttr : ParametricAttribute DeprecationEntry ← …`'s `initFn._lam_N`), which
//! deprecated_startup.rs's registration takes as closures. Ported by compiler-ir (kernel-perf's
//! link-check slice).

use lean_obj::{LString, Obj};

/// `initFn._lam_0`: the `+typeChanged` hint's `toCodeActionTitle?`, `fun _ => "Try this:
/// +typeChanged"`.
pub fn init_fn_lam_0(_x: &Obj) -> LString {
    LString::new("Try this: +typeChanged")
}

/// `initFn._lam_1`: the attribute's `afterSet`, `ParametricAttributeImpl`'s default `fun _ _ =>
/// pure ()`.
pub fn init_fn_lam_1(
    _m: &mut lean_types::monad::CoreM<'_>,
    _decl: &Obj,
    _entry: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    Ok(Obj::boxed(0))
}

/// `initFn._lam_2 b env declName _`: the extension's `filterExport`, `env.contains declName`
/// (`skipRealize := b`).
pub fn init_fn_lam_2(b: u8, env: Obj, decl_name: Obj, _entry: &Obj) -> u8 {
    u8::from(lean_calls::lean::environment::contains(
        lean_types::lean::environment::LeanEnvironment::from_obj(env),
        lean_types::init::prelude::Name::from_obj(decl_name),
        b != 0,
    ))
}
