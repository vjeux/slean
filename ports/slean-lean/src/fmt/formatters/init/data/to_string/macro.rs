//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Data/ToString/Macro.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_STRING_INTERPOLATION = "termS!_";
    K_INTERPOLATED_STR = "interpolatedStrKind";
}

#[lean_obj::builtin_fmt(
    "termS!_",
    decl = "Lean.Fmt.fmtStringInterpolation",
    lean_src = "Lean/Fmt/Formatters/Init/Data/ToString/Macro.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStringInterpolation", boxed)]
pub fn fmt_string_interpolation(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STRING_INTERPOLATION.get()))?;
        let s = arg_of(&stx, 1, K_INTERPOLATED_STR.get())?;
        let s_tk = fmt(m, arg(&stx, 0))?;
        let s = fmt(m, s)?;
        Ok(l::str_lit(s_tk, s))
    })
}
