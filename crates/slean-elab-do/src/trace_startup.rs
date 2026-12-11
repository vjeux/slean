//! Startup code of this crate's modules (spec 002 FR24): their `registerTraceClass` `initFn`s
//! (`ref := decl_name%`, the initFn's own name). Ported by compiler-ir (the coordinator's startup
//! assignment of Dec 11).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use slean_core::rt::names::hygienic_private_name;
use slean_core::rt::trace::register_trace_classes;

/// `src/Lean/Elab/Do/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_basic_1048975768() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.do.match", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Do", "Basic"],
            &["Lean", "Elab", "Do", "initFn"],
            1048975768,
            2,
        ),
    )
}

/// `src/Lean/Elab/Do/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_basic_14640500() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.do", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Do", "Basic"],
            &["Lean", "Elab", "Do", "initFn"],
            14640500,
            2,
        ),
    )
}

/// `src/Lean/Elab/Do/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_basic_2778424898() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.do.step", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Do", "Basic"],
            &["Lean", "Elab", "Do", "initFn"],
            2778424898,
            2,
        ),
    )
}
