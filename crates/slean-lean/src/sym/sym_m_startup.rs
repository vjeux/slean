//! Startup code of `Lean.Meta.Sym.SymM` (`src/Lean/Meta/Sym/SymM.lean`): its `registerTraceClass
//! `sym.issues` block and the `symExtensionsRef` reference, ported from source for the all-Rust
//! link (kernel perf, the all-Rust finish line's init steps).

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Sym", "SymM"];
    namespace ["Lean", "Meta", "Sym"];
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.initFn._@.Lean.Meta.Sym.SymM.2410647589._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_sym_issues = 2410647589: "sym.issues", false;
}

/// `private builtin_initialize symExtensionsRef : IO.Ref (Array (SymExtension
/// SymExtensionState)) ← IO.mkRef #[]`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.initFn._@.Lean.Meta.Sym.SymM.1317853661._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sym_extensions_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let empty = lean_obj::LArray::<lean_obj::Obj>::new().into_obj();
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty)
        .as_obj()
        .clone())
}
