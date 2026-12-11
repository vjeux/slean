//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/PrettyPrinter.lean
slean_data::builtin_options! {
    namespace "Lean.PrettyPrinter";
    init_fn_pp_expr_sizes = "pp.exprSizes": Bool = false,
        "(pretty printer) prefix each embedded expression with its sizes in the format (size disregarding sharing/size with sharing/size with max sharing)";
}

// src/Lean/PrettyPrinter/Formatter.lean
slean_data::builtin_options! {
    namespace "Lean.PrettyPrinter";
    init_fn_pp_oneline = "pp.oneline": Bool = false,
        "(pretty printer) elide all but first line of pretty printer output";
}
