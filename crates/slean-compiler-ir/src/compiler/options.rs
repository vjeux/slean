//! Port of `Lean.Compiler.Options` (`src/Lean/Compiler/Options.lean`): the compiler's
//! `register_builtin_option`s, whose `initFn`s register each option and return it (`ref :=
//! decl_name%`, the option's `Lean.Compiler.…` constant).

slean_data::builtin_options! {
    namespace "Lean.Compiler";
    init_fn_compiler_check = "compiler.check": Bool = false,
        "type check code after each compiler step (this is useful for debugging purses)";
    init_fn_compiler_trace_unnormalized = "compiler.traceUnnormalized": Bool = false,
        "don't normalize declarations before tracing them at each pipeline step (this is useful for debugging purposes)";
    init_fn_compiler_check_meta = "compiler.checkMeta": Bool = true,
        "Check that `meta` declarations only refer to other `meta` declarations and ditto for non-`meta` declarations. Disabling this option may lead to delayed compiler errors and is\n    intended only for debugging purposes.";
    init_fn_compiler_relaxed_meta_check = "compiler.relaxedMetaCheck": Bool = false,
        "Allow mixed `meta`/non-`meta` references in the same module. References to imports are unaffected.";
    init_fn_compiler_ignore_borrow_annotation = "compiler.ignoreBorrowAnnotation": Bool = false,
        "Ignore user defined borrow inference annotations. This is useful for export/extern forward declarations";
    init_fn_compiler_postpone_compile = "compiler.postponeCompile": Bool = false,
        "Internal. Toggle experimental `leanir` separate compilation.";
    init_fn_compiler_in_lean_ir = "compiler.inLeanIR": Bool = false,
        "Internal. Indicates whether the compiler is currently running in `leanir`.";
}
