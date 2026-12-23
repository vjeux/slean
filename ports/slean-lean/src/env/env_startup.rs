//! Startup code of this crate's modules (spec 002 FR24): the `builtin_initialize` blocks of
//! src/Lean/AddDecl.lean (`registerTraceClass `addDecl`), src/Lean/DeprecatedModule.lean
//! (`deprecatedModuleExt`) and src/Lean/Exception.lean (`interruptExceptionId`), as their
//! `initFn`s.

use crate::core::rt::names::hygienic_private_name;
use lean_obj::{Obj, Value};
use lean_types::init::system::io_error::Error as IoError;

/// src/Lean/AddDecl.lean's `builtin_initialize registerTraceClass `addDecl`: its `initFn`
/// (`ref := decl_name%`, the initFn's own name).
#[lean_obj::lean_export(
    "_private.Lean.AddDecl.0.Lean.initFn._@.Lean.AddDecl.337188874._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_trace_add_decl() -> Result<(), IoError> {
    crate::core::rt::trace::register_trace_classes(
        &[(name!("addDecl"), false)],
        hygienic_private_name(&["Lean", "AddDecl"], &["Lean", "initFn"], 337188874, 2),
    )
    .map(drop)
}

lean_obj::import! {
    pap fn deprecated_module_ext_mk_initial_pap(none: Obj) -> lean_obj::closure::Closure =
        "l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2____boxed" / 2;
}

/// `pure none`, `deprecatedModuleExt`'s initial state (`_lam_0`, given `none`): an `IO` action.
#[lean_obj::lean_export(
    "_private.Lean.DeprecatedModule.0.Lean.initFn._lam_0._@.Lean.DeprecatedModule.3390955509._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn deprecated_module_ext_mk_initial_l(s: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(s))
}

/// src/Lean/DeprecatedModule.lean's `builtin_initialize deprecatedModuleExt : ModuleEnvExtension
/// <| Option DeprecatedModuleEntry ← registerModuleEnvExtension <| pure none`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.DeprecatedModule.0.Lean.initFn._@.Lean.DeprecatedModule.3390955509._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_deprecated_module_ext() -> Result<Obj, IoError> {
    let none = Obj::boxed(0);
    let inh = lean_types::init::prelude::Inhabited::<Obj>::from_obj(none.clone());
    crate::compiler_ir::compiler::mod_pkg_ext::register_module_env_extension(
        &inh,
        lean_obj::Shared::new(deprecated_module_ext_mk_initial_pap(none).into_obj()).into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "deprecatedModuleExt",
        ]))
        .into_inner(),
    )
}

/// src/Lean/Exception.lean's `builtin_initialize interruptExceptionId : InternalExceptionId ←
/// registerInternalExceptionId `interrupt`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Exception.0.Lean.initFn._@.Lean.Exception.2633972168._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_interrupt_exception_id()
-> Result<lean_types::lean::internal_exception_id::InternalExceptionId, IoError> {
    let n = lean_obj::Shared::new(crate::core::rt::names::name(&["interrupt"])).into_inner();
    crate::env::internal_exception_id::register_internal_exception_id(n)
}
