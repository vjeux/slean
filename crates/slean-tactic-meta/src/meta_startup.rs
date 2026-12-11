//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.FunInd

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "FunInd"];
    namespace [];
    init_fn_meta_fun_ind = 922168289: "Meta.FunInd", false;
}
