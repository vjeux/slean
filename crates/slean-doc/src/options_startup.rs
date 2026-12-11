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
