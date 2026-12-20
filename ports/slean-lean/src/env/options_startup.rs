//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/AddDecl.lean
crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.AddDecl.0.Lean.initFn._@.Lean.AddDecl.1069955831._hygCtx._hyg.4", io, boxed)] init_fn_warn_sorry = "warn.sorry": Bool = true,
        "warn about uses of `sorry` in declarations added to the environment";
    #[lean_obj::lean_export("_private.Lean.AddDecl.0.Lean.initFn._@.Lean.AddDecl.2905870216._hygCtx._hyg.4", io, boxed)] init_fn_trust_eval_as_axioms = "trustEvalAsAxioms": Bool = false,
        "allow proofs (e.g. by `native_decide`) that evaluate code like `#eval` does, following `@[implemented_by]` and `@[extern]` implementations, and assert the result as a new axiom; this axiom shows up in `#print axioms`, and makes `lake comparator` and `lake check` fail";
}

pub static NATIVE_COMPUTATION_REF_EXT: lean_obj::LeanStatic<
    lean_types::lean::environment::EnvExtension<lean_obj::Obj>,
> = lean_obj::LeanStatic::new();

/// `builtin_initialize nativeComputationRefExt : EnvExtension (NameMap Syntax) ←
/// registerEnvExtension (pure {}) (asyncMode := .local) (logWrites := true)`.
#[lean_obj::lean_export(
    "_private.Lean.AddDecl.0.Lean.initFn._@.Lean.AddDecl.1501391122._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_native_computation_ref_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::{Obj, Value};
    use lean_types::Option as LOption;
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let mk_initial = lean_obj::closure::Closure::from_fn(1, |_args| {
        lean_obj::closure::est_out(Ok(Obj::boxed(1)))
    });
    let name = crate::core::rt::names::name(&["Lean", "nativeComputationRefExt"]);
    let ext = crate::env::environment::register_env_extension(
        mk_initial.into_obj(),
        LOption::none(),
        AsyncMode::local(),
        name,
        false,
        true,
    )?;
    NATIVE_COMPUTATION_REF_EXT.set(ext.clone());
    Ok(ext.into_obj())
}

// src/Lean/DeprecatedModule.lean
crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.DeprecatedModule.0.Lean.initFn._@.Lean.DeprecatedModule.2653774227._hygCtx._hyg.4", io, boxed)] init_fn_linter_deprecated_module = "linter.deprecated.module": Bool = true,
        "if true, generate warnings when importing deprecated modules";
}

// src/Lean/Hygiene.lean
crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.Hygiene.0.Lean.initFn._@.Lean.Hygiene.3990390237._hygCtx._hyg.4", io, boxed)] init_fn_pp_sanitize_names = "pp.sanitizeNames": Bool = true,
        "add suffix to shadowed/inaccessible variables when pretty printing";
}

// src/Lean/ReducibilityAttrs.lean
crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.ReducibilityAttrs.0.Lean.initFn._@.Lean.ReducibilityAttrs.3530019704._hygCtx._hyg.4", io, boxed)] init_fn_allow_unsafe_reducibility = "allowUnsafeReducibility": Bool = false,
        "enables users to modify the reducibility settings for declarations even when such changes are deemed potentially hazardous. For example, `simp` and type class resolution maintain term indices where reducible declarations are expanded.";
}
