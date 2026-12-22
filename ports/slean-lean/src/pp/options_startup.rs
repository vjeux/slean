//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/PrettyPrinter.lean
crate::builtin_options! {
    namespace "Lean.PrettyPrinter";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.1740541145._hygCtx._hyg.4", io, boxed)] init_fn_pp_expr_sizes = "pp.exprSizes": Bool = false,
        "(pretty printer) prefix each embedded expression with its sizes in the format (size disregarding sharing/size with sharing/size with max sharing)";
}

// src/Lean/PrettyPrinter/Formatter.lean
crate::builtin_options! {
    namespace "Lean.PrettyPrinter";
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Formatter.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Formatter.3543717407._hygCtx._hyg.4", io, boxed)] init_fn_pp_oneline = "pp.oneline": Bool = false,
        "(pretty printer) elide all but first line of pretty printer output";
}

/// `builtin_initialize registerTraceClass `PrettyPrinter` (src/Lean/PrettyPrinter.lean:120): its
/// `initFn` (`inherited := false`, `ref := decl_name%`, the `initFn`'s own name).
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.675687902._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_class_pretty_printer()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::data::util::trace::register_trace_class(
        crate::core::rt::names::name(&["PrettyPrinter"]),
        false,
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "PrettyPrinter"],
            &["Lean", "PrettyPrinter", "initFn"],
            675687902,
            2,
        ),
    )
}
