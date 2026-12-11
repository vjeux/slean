//! Startup code of `Lean.Compiler.LCNF.ConfigOptions` (`src/Lean/Compiler/LCNF/ConfigOptions.lean`):
//! its `register_builtin_option`s' `initFn`s. Ported by compiler-ir for meta-match (the
//! coordinator's startup work).

slean_data::builtin_options! {
    namespace "Lean.Compiler.LCNF";
    init_fn_compiler_small = "compiler.small": Nat = 1,
        "(compiler) function declarations with size `≤ small` is inlined even if there are multiple occurrences.";
    init_fn_compiler_max_rec_inline = "compiler.maxRecInline": Nat = 1,
        "(compiler) maximum number of times a recursive definition tagged with `[inline]` can be recursively inlined before generating an error during compilation.";
    init_fn_compiler_max_rec_inline_if_reduce = "compiler.maxRecInlineIfReduce": Nat = 16,
        "(compiler) maximum number of times a recursive definition tagged with `[inline_if_reduce]` can be recursively inlined before generating an error during compilation.";
    init_fn_compiler_check_types = "compiler.checkTypes": Bool = false,
        "(compiler) perform type compatibility checking after each compiler pass. Note this is not a complete check, and it is used only for debugging purposes. It fails in code that makes heavy use of dependent types.";
    init_fn_compiler_extract_closed = "compiler.extract_closed": Bool = true,
        "(compiler) enable/disable closed term caching";
    init_fn_compiler_max_rec_specialize = "compiler.maxRecSpecialize": Nat = 64,
        "(compiler) maximum number of times a definition tagged with `@[specialize]` can be recursively specialized before generating an error during compilation.";
    init_fn_compiler_reuse = "compiler.reuse": Bool = true,
        "heuristically insert reset/reuse instruction pairs";
}
