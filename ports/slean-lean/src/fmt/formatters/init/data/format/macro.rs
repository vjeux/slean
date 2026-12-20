//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Data/Format/Macro.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_FORMAT_INTERPOLATION = "Std.termF!_";
    K_INTERPOLATED_STR = "interpolatedStrKind";
}

#[lean_obj::builtin_fmt(
    "Std.termF!_",
    decl = "Lean.Fmt.fmtFormatInterpolation",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Format/Macro.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtFormatInterpolation", boxed)]
pub fn fmt_format_interpolation(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FORMAT_INTERPOLATION.get()))?;
        let s = arg_of(&stx, 1, K_INTERPOLATED_STR.get())?;
        let f_tk = fmt(m, arg(&stx, 0))?;
        let s = fmt(m, s)?;
        Ok(l::str_lit(f_tk, s))
    })
}
