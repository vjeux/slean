//! `Lean.Environment`'s `builtin_initialize` blocks (src/Lean/Environment.lean, Copyright
//! Microsoft Corporation, Apache 2.0): the environment-extension registries, the
//! `defHeightOverrideExt` extension and the `debug.skipKernelTC` option, as their `initFn`s.

use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::system::io_error::Error as IoError;

// register_builtin_option debug.skipKernelTC
crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.Environment.0.Lean.initFn._@.Lean.Environment.811641457._hygCtx._hyg.4", io, boxed)] init_fn_skip_kernel_tc = "debug.skipKernelTC": Bool = false,
        "skip kernel type checker. WARNING: setting this option to true may compromise soundness because your proofs will not be checked by the Lean kernel";
}

/// `v` in a new reference (`IO.mkRef v`).
fn mk_ref(v: Obj) -> Result<Obj, IoError> {
    Ok(LeanRef::<Obj>::alloc(v).as_obj().clone())
}

/// `private builtin_initialize envExtensionsRef : IO.Ref (Array (EnvExtension
/// EnvExtensionState)) ← IO.mkRef #[]`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.EnvExtension.initFn._@.Lean.Environment.2748517946._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_env_extensions_ref() -> Result<Obj, IoError> {
    mk_ref(LArray::<Obj>::new().into_obj())
}

/// `private builtin_initialize numTrackedExtsRef : IO.Ref Nat ← IO.mkRef 0`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.EnvExtension.initFn._@.Lean.Environment.2640339748._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_num_tracked_exts_ref() -> Result<Obj, IoError> {
    mk_ref(lean_obj::Nat::small(0).into_obj())
}

/// `builtin_initialize persistentEnvExtensionsRef : IO.Ref (Array (PersistentEnvExtension …))
/// ← IO.mkRef #[]`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.initFn._@.Lean.Environment.948872833._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_persistent_env_extensions_ref() -> Result<Obj, IoError> {
    mk_ref(LArray::<Obj>::new().into_obj())
}

lean_obj::import! {
    /// `defHeightOverrideExt`'s `mkInitial` (`_lam_0`, given `{}`).
    pap fn dho_mk_initial_pap(init: Obj) -> Closure =
        "l___private_Lean_Environment_0__Lean_initFn___lam__0_00___x40_Lean_Environment_2925065011____hygCtx___hyg_2____boxed" / 2;
}

/// `builtin_initialize defHeightOverrideExt : EnvExtension (NameMap UInt32) ←
/// registerEnvExtension (pure {}) (asyncMode := .local) (logWrites := true)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.initFn._@.Lean.Environment.2925065011._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_def_height_override_ext() -> Result<Obj, IoError> {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use slean_rt::containers::TreeMapExt as _;
    let empty = lean_types::lean_std::data::tree_map::basic::TreeMap::<
        lean_types::init::prelude::Name,
        Obj,
    >::empty()
    .into_obj();
    crate::env::environment::register_env_extension(
        lean_obj::Shared::new(dho_mk_initial_pap(empty))
            .into_inner()
            .into_obj(),
        lean_types::Option::none(),
        AsyncMode::local(),
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "defHeightOverrideExt",
        ]))
        .into_inner(),
        false,
        true,
    )
    .map(|e| e.into_obj())
}

/// `defHeightOverrideExt`'s `mkInitial := pure {}` (`_lam_0`, given `{}`).
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.initFn._lam_0._@.Lean.Environment.2925065011._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn dho_mk_initial_l(init: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(init))
}

/// `Lean.Kernel.Environment._private_1`: the kernel environment's `header` default, `{}`: an
/// `EnvironmentHeader` of no modules (`moduleNames` and `importAllModules` computed from them,
/// empty; `moduleName2Idx` the empty map `{}`, 16 buckets).
#[lean_obj::lean_export("Lean.Kernel.Environment._private_1", module = "Lean.Environment")]
pub fn kernel_environment_header_default() -> lean_types::lean::environment::EnvironmentHeader {
    use lean_types::init::prelude::NameApi as _;
    use lean_types::lean::environment::{EnvironmentHeader, EnvironmentHeaderApi as _};
    lean_types::compat::env_header_mk(
        0,
        lean_types::init::prelude::Name::anonymous(),
        false,
        LArray::new(),
        LArray::new(),
        LArray::new(),
        LArray::new(),
        Value::from_obj(slean_rt::containers::hash_map::raw::empty(8)),
        LArray::new(),
        LArray::new(),
    )
}
