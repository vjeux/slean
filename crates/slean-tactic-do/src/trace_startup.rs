//! Startup code of this crate's modules (spec 002 FR24): their `registerTraceClass` `initFn`s
//! (`ref := decl_name%`, the initFn's own name). Ported by compiler-ir (the coordinator's startup
//! assignment of Dec 11).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use slean_core::rt::names::hygienic_private_name;
use slean_core::rt::trace::register_trace_classes;

/// `src/Lean/Elab/Tactic/Do/ProofMode/Cases.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_cases_723085142() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Meta.Tactic.Do.cases", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Do", "ProofMode", "Cases"],
            &["Lean", "Elab", "Tactic", "Do", "ProofMode", "initFn"],
            723085142,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Do/ProofMode/Specialize.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_specialize_1458348229() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Meta.Tactic.Do.specialize", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Do", "ProofMode", "Specialize"],
            &["Lean", "Elab", "Tactic", "Do", "ProofMode", "initFn"],
            1458348229,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Do/Spec.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_spec_1517127360() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.Tactic.Do.spec", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Do", "Spec"],
            &["Lean", "Elab", "Tactic", "Do", "initFn"],
            1517127360,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Do/VCGen/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_basic_4153898153() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.Tactic.Do.vcgen.split", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Do", "VCGen", "Basic"],
            &["Lean", "Elab", "Tactic", "Do", "initFn"],
            4153898153,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Do/VCGen/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_basic_540456248() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.Tactic.Do.vcgen", false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Do", "VCGen", "Basic"],
            &["Lean", "Elab", "Tactic", "Do", "initFn"],
            540456248,
            2,
        ),
    )
}
