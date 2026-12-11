//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.BVDecide.Attr

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "BVDecide", "Attr"];
    namespace ["Lean", "Meta", "Tactic", "BVDecide"];
    init_fn_meta_tactic_bv_uf = 1024257597: "Meta.Tactic.bv.uf", false;
    init_fn_meta_tactic_bv = 3575118154: "Meta.Tactic.bv", false;
    init_fn_meta_tactic_sat = 921759773: "Meta.Tactic.sat", false;
}

/// `builtin_initialize … ← registerSimpAttr `int_toBitVec_meta` (Lean.Meta.Tactic.BVDecide.Attr): its `initFn`.
pub fn init_fn_int_to_bit_vec_meta_simp_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        lean_obj::Shared::new(slean_core::rt::names::name(&["int_toBitVec_meta"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(
            "meta simp theorems used to convert UIntX/IntX statements into BitVec ones",
        ))
        .into_inner(),
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean",
            "Meta",
            "Tactic",
            "BVDecide",
            "metaIntToBitVecExt",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}
