//! Startup code of `Lean.Compiler.Main` (`src/Lean/Compiler/Main.lean`, spec 002 FR24): its
//! `builtin_initialize registerTraceClass` block.

/// `builtin_initialize registerTraceClass `Compiler; registerTraceClass `Compiler.stat`: its
/// `initFn`.
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::core::rt::trace::register_trace_classes(
        &[("Compiler", false), ("Compiler.stat", false)],
        crate::compiler_ir::hygienic_private_name(
            &["Lean", "Compiler", "Main"],
            &["Lean", "Compiler", "initFn"],
            509999922,
            2,
        ),
    )
}
