//! Startup code of `Lean.Data.Format` (`src/Lean/Data/Format.lean`): its
//! `register_builtin_option`s' `initFn`s (defaults `Std.Format.defWidth`, `defUnicode` and
//! `defIndent`). Ported by compiler-ir for elaborator core (the coordinator's startup work).

crate::builtin_options! {
    namespace "Lean.Std.Format";
    #[lean_obj::lean_export("_private.Lean.Data.Format.0.Lean.Std.Format.initFn._@.Lean.Data.Format.3484694372._hygCtx._hyg.4", io, boxed)] init_fn_format_width = "format.width": Nat = 120, "indentation";
    #[lean_obj::lean_export("_private.Lean.Data.Format.0.Lean.Std.Format.initFn._@.Lean.Data.Format.2495473732._hygCtx._hyg.4", io, boxed)] init_fn_format_unicode = "format.unicode": Bool = true, "unicode characters";
    #[lean_obj::lean_export("_private.Lean.Data.Format.0.Lean.Std.Format.initFn._@.Lean.Data.Format.1056614795._hygCtx._hyg.4", io, boxed)] init_fn_format_indent = "format.indent": Nat = 2, "indentation";
}
