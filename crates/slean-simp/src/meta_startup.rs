//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.Simp.Attr Lean.Meta.Tactic.Simp.Main Lean.Meta.Tactic.Simp.SimpAll

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Simp", "SimpAll"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_simp_all = 816399212: "Meta.Tactic.simp.all", false;
}

/// `builtin_initialize … ← registerSimpAttr `seval` (Lean.Meta.Tactic.Simp.Attr): its `initFn`.
pub fn init_fn_seval_simp_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        lean_obj::Shared::new(slean_core::rt::names::name(&["seval"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("symbolic evaluator theorem")).into_inner(),
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean",
            "Meta",
            "sevalSimpExtension",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize … ← registerSimpAttr `simp` (Lean.Meta.Tactic.Simp.Attr): its `initFn`.
pub fn init_fn_simp_simp_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        lean_obj::Shared::new(slean_core::rt::names::name(&["simp"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("simplification theorem")).into_inner(),
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean",
            "Meta",
            "simpExtension",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize … ← registerInternalExceptionId `congrHypothesisFailed` (Lean.Meta.Tactic.Simp.Main): its `initFn`.
pub fn init_fn_congr_hypothesis_failed_exception_id() -> Result<
    lean_types::lean::internal_exception_id::InternalExceptionId,
    lean_types::init::system::io_error::Error,
> {
    lean_calls::lean::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(slean_core::rt::names::name(&["congrHypothesisFailed"])).into_inner(),
    )
}
