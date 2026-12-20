//! Port of `Lean.Compiler.Options` (`src/Lean/Compiler/Options.lean`): the compiler's
//! `register_builtin_option`s, whose `initFn`s register each option and return it (`ref :=
//! decl_name%`, the option's `Lean.Compiler.…` constant).

crate::builtin_options! {
    namespace "Lean.Compiler";
    #[lean_obj::lean_export("_private.Lean.Compiler.Options.0.Lean.Compiler.initFn._@.Lean.Compiler.Options.1849413889._hygCtx._hyg.4", io, boxed)] init_fn_compiler_check = "compiler.check": Bool = false,
        "type check code after each compiler step (this is useful for debugging purses)";
    #[lean_obj::lean_export("_private.Lean.Compiler.Options.0.Lean.Compiler.initFn._@.Lean.Compiler.Options.3304370316._hygCtx._hyg.4", io, boxed)] init_fn_compiler_trace_unnormalized = "compiler.traceUnnormalized": Bool = false,
        "don't normalize declarations before tracing them at each pipeline step (this is useful for debugging purposes)";
    #[lean_obj::lean_export("_private.Lean.Compiler.Options.0.Lean.Compiler.initFn._@.Lean.Compiler.Options.3249429079._hygCtx._hyg.4", io, boxed)] init_fn_compiler_check_meta = "compiler.checkMeta": Bool = true,
        "Check that `meta` declarations only refer to other `meta` declarations and ditto for non-`meta` declarations. Disabling this option may lead to delayed compiler errors and is\n    intended only for debugging purposes.";
    #[lean_obj::lean_export("_private.Lean.Compiler.Options.0.Lean.Compiler.initFn._@.Lean.Compiler.Options.4218354360._hygCtx._hyg.4", io, boxed)] init_fn_compiler_relaxed_meta_check = "compiler.relaxedMetaCheck": Bool = false,
        "Allow mixed `meta`/non-`meta` references in the same module. References to imports are unaffected.";
    #[lean_obj::lean_export("_private.Lean.Compiler.Options.0.Lean.Compiler.initFn._@.Lean.Compiler.Options.17255182._hygCtx._hyg.4", io, boxed)] init_fn_compiler_ignore_borrow_annotation = "compiler.ignoreBorrowAnnotation": Bool = false,
        "Ignore user defined borrow inference annotations. This is useful for export/extern forward declarations";
    #[lean_obj::lean_export("_private.Lean.Compiler.Options.0.Lean.Compiler.initFn._@.Lean.Compiler.Options.998907458._hygCtx._hyg.4", io, boxed)] init_fn_compiler_export_borrow_annotation = "compiler.exportBorrowAnnotation": Bool = false,
        "Make borrow annotations on the parameters of `@[export]` declarations part of their exported ABI instead of rejecting them. Foreign code calling such a declaration must pass these arguments borrowed.";
    #[lean_obj::lean_export("_private.Lean.Compiler.Options.0.Lean.Compiler.initFn._@.Lean.Compiler.Options.222989792._hygCtx._hyg.4", io, boxed)] init_fn_compiler_postpone_compile = "compiler.postponeCompile": Bool = false,
        "Internal. Toggle experimental `leanir` separate compilation.";
    #[lean_obj::lean_export("_private.Lean.Compiler.Options.0.Lean.Compiler.initFn._@.Lean.Compiler.Options.3877235242._hygCtx._hyg.4", io, boxed)] init_fn_compiler_in_lean_ir = "compiler.inLeanIR": Bool = false,
        "Internal. Indicates whether the compiler is currently running in `leanir`.";
}
