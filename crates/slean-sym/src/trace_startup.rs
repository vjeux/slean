//! Startup code of this crate's modules (spec 002 FR24): their `registerTraceClass` `initFn`s
//! (`ref := decl_name%`, the initFn's own name). Ported by compiler-ir (the coordinator's startup
//! assignment of Dec 11).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use slean_core::rt::names::hygienic_private_name;
use slean_core::rt::trace::register_trace_classes;

/// `src/Lean/Elab/PreDefinition/PartialFixpoint/Induction.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_induction_486719255() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.definition.partialFixpoint.induction", false)],
        hygienic_private_name(
            &[
                "Lean",
                "Elab",
                "PreDefinition",
                "PartialFixpoint",
                "Induction",
            ],
            &["initFn"],
            486719255,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/PartialFixpoint/Main.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_main_1869300320() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.definition.partialFixpoint", false)],
        hygienic_private_name(
            &["Lean", "Elab", "PreDefinition", "PartialFixpoint", "Main"],
            &["initFn"],
            1869300320,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/WF/Unfold.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
pub fn init_fn_trace_unfold_417821031() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.definition.wf.eqns", false)],
        hygienic_private_name(
            &["Lean", "Elab", "PreDefinition", "WF", "Unfold"],
            &["Lean", "Elab", "WF", "initFn"],
            417821031,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/WF/Preprocess.lean`'s `builtin_initialize
/// wfPreprocessSimpExtension : SimpExtension ← registerSimpAttr `wf_preprocess "…"`: its `initFn`.
pub fn init_fn_wf_preprocess_simp_extension() -> Result<Obj, IoError> {
    let s = |v: &str| lean_obj::Shared::new(slean_data::data::options::name(v)).into_inner();
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        s("wf_preprocess"),
        lean_obj::Shared::new(lean_obj::LString::new(
            "simp lemma used in the preprocessing of well-founded recursive function definitions, in particular to add additional hypotheses to the context. Also see `wfParam`.",
        ))
        .into_inner(),
        s("Lean.Elab.WF.wfPreprocessSimpExtension"),
    )
    .map(lean_obj::Value::into_obj)
}
