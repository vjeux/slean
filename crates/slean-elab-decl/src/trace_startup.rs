//! Startup code of this crate's modules (spec 002 FR24): their `registerTraceClass` `initFn`s
//! (`ref := decl_name%`, the initFn's own name). Ported by compiler-ir (the coordinator's startup
//! assignment of Dec 11).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use slean_core::rt::names::hygienic_private_name;
use slean_core::rt::trace::register_trace_classes;

/// `src/Lean/Elab/Coinductive.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_coinductive_793488904() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.coinductive", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Coinductive"],
            &["Lean", "Elab", "Command", "initFn"],
            793488904,
            2,
        ),
    )
}

/// `src/Lean/Elab/MutualInductive.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_mutual_inductive_3220189436() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.inductive", false)],
        hygienic_private_name(
            &["Lean", "Elab", "MutualInductive"],
            &["Lean", "Elab", "Command", "initFn"],
            3220189436,
            2,
        ),
    )
}

/// `src/Lean/Elab/Structure.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_structure_771155504() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            ("Elab.structure", false),
            ("Elab.structure.resolutionOrder", false),
        ],
        hygienic_private_name(
            &["Lean", "Elab", "Structure"],
            &["Lean", "Elab", "Command", "initFn"],
            771155504,
            2,
        ),
    )
}
