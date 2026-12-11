//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Elab/DocString/Builtin/Postponed.lean
slean_data::builtin_options! {
    namespace "Lean";
    init_fn_linter_doc_deferred = "linter.doc.deferred": Bool = true,
        "if true, run the deferred checks recorded while elaborating Verso docstrings";
}

// src/Lean/Elab/DocString.lean
slean_data::builtin_options! {
    namespace "Lean.Doc";
    private "Lean.Elab.DocString";
    init_fn_doc_verso_suggestions = "doc.verso.suggestions": Bool = true,
        "whether to provide suggestions for code elements";
}

/// `src/Lean/Elab/DocString/Builtin/Postponed.lean`'s `builtin_initialize builtinHandlers : IO.Ref
/// (NameMap DeferredCheckHandler) ← IO.mkRef {}`: its `initFn` (`{}` is `Std.TreeMap`'s leaf).
pub fn init_fn_builtin_handlers_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let empty = lean_containers::tree_map::raw::empty();
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty)
        .as_obj()
        .clone())
}
