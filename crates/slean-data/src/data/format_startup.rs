//! Startup code of `Lean.Data.Format` (`src/Lean/Data/Format.lean`): its
//! `register_builtin_option`s' `initFn`s (defaults `Std.Format.defWidth`, `defUnicode` and
//! `defIndent`). Ported by compiler-ir for elaborator core (the coordinator's startup work).

crate::builtin_options! {
    namespace "Lean.Std.Format";
    init_fn_format_width = "format.width": Nat = 120, "indentation";
    init_fn_format_unicode = "format.unicode": Bool = true, "unicode characters";
    init_fn_format_indent = "format.indent": Nat = 2, "indentation";
}
