//! Startup code of `Lean.Compiler.Main` (`src/Lean/Compiler/Main.lean`, spec 002 FR24): its
//! `builtin_initialize registerTraceClass` block.

/// `builtin_initialize registerTraceClass `Compiler; registerTraceClass `Compiler.stat`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.Main.0.Lean.Compiler.initFn._@.Lean.Compiler.Main.509999922._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::core::rt::trace::register_trace_classes(
        &[(name!("Compiler"), false), (name!("Compiler.stat"), false)],
        crate::compiler_ir::hygienic_private_name(
            &["Lean", "Compiler", "Main"],
            &["Lean", "Compiler", "initFn"],
            509999922,
            2,
        ),
    )
}
