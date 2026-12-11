//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.AC.Main Lean.Meta.Tactic.Acyclic Lean.Meta.Tactic.Cases
//! Lean.Meta.Tactic.Contradiction Lean.Meta.Tactic.Induction Lean.Meta.Tactic.Injection
//! Lean.Meta.Tactic.LibrarySearch Lean.Meta.Tactic.NormCast Lean.Meta.Tactic.Rewrites
//! Lean.Meta.Tactic.SolveByElim Lean.Meta.Tactic.SplitIf Lean.Meta.Tactic.Subst

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "AC", "Main"];
    namespace ["Lean", "Meta", "AC"];
    init_fn_meta_a_c = 4236260923: "Meta.AC", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Acyclic"];
    namespace ["Lean", "MVarId"];
    init_fn_meta_tactic_acyclic = 1360063758: "Meta.Tactic.acyclic", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Cases"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_cases = 4241171151: "Meta.Tactic.cases", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Contradiction"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_contradiction = 911661800: "Meta.Tactic.contradiction", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Induction"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_induction = 2221195325: "Meta.Tactic.induction", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Injection"];
    namespace [];
    init_fn_meta_tactic_injection = 1583609249: "Meta.Tactic.injection", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "LibrarySearch"];
    namespace ["Lean", "Meta", "LibrarySearch"];
    init_fn_tactic_library_search = 4259869437: "Tactic.librarySearch", false;
    init_fn_tactic_library_search_lemmas = 472600257: "Tactic.librarySearch.lemmas", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Rewrites"];
    namespace ["Lean", "Meta", "Rewrites"];
    init_fn_tactic_rewrites = 2316440083: "Tactic.rewrites", false;
    init_fn_tactic_rewrites_lemmas = 414759425: "Tactic.rewrites.lemmas", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "SolveByElim"];
    namespace ["Lean", "Meta", "SolveByElim"];
    init_fn_meta_tactic_solve_by_elim = 1979843508: "Meta.Tactic.solveByElim", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "SplitIf"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_split_if = 3526097586: "Meta.Tactic.splitIf", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Subst"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_subst = 1630641459: "Meta.Tactic.subst", false;
}

/// `builtin_initialize … : IO.Ref (Option …) ← IO.mkRef none` (Lean.Meta.Tactic.LibrarySearch): its `initFn`.
pub fn init_fn_library_search_ref_2955776588()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(0))
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize … : IO.Ref (Option …) ← IO.mkRef none` (Lean.Meta.Tactic.LibrarySearch): its `initFn`.
pub fn init_fn_library_search_ref_858108106()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(0))
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize … ← registerInternalExceptionId `Lean.Meta.LibrarySearch.abortSpeculation` (Lean.Meta.Tactic.LibrarySearch): its `initFn`.
pub fn init_fn_lean_meta_library_search_abort_speculation_exception_id() -> Result<
    lean_types::lean::internal_exception_id::InternalExceptionId,
    lean_types::init::system::io_error::Error,
> {
    lean_calls::lean::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean",
            "Meta",
            "LibrarySearch",
            "abortSpeculation",
        ]))
        .into_inner(),
    )
}

/// `builtin_initialize … ← registerSimpAttr `push_cast` (Lean.Meta.Tactic.NormCast): its `initFn`.
pub fn init_fn_push_cast_simp_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        lean_obj::Shared::new(slean_core::rt::names::name(&["push_cast"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("The `push_cast` simp attribute uses `norm_cast` lemmas to move casts toward the leaf nodes of the expression.")).into_inner(),
        lean_obj::Shared::new(slean_core::rt::names::name(&["Lean", "Meta", "NormCast", "pushCastExt"])).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize … : IO.Ref (Option …) ← IO.mkRef none` (Lean.Meta.Tactic.Rewrites): its `initFn`.
pub fn init_fn_rewrites_ref_1824551397()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(0))
            .as_obj()
            .clone(),
    )
}
