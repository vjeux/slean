//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Exception.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_app_like;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_THROW_ERROR = "Lean.termThrowError__";
    K_THROW_ERROR_AT = "Lean.termThrowErrorAt____";
}

#[lean_obj::builtin_fmt(
    "Lean.termThrowError__",
    decl = "Lean.Fmt.fmtThrowError",
    lean_src = "Lean/Fmt/Formatters/Lean/Exception.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtThrowError", boxed)]
pub fn fmt_throw_error(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_THROW_ERROR.get()))?;
        fmt_app_like(m, &[arg(&stx, 0), arg(&stx, 1)])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.termThrowErrorAt____",
    decl = "Lean.Fmt.fmtThrowErrorAt",
    lean_src = "Lean/Fmt/Formatters/Lean/Exception.lean:23"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtThrowErrorAt", boxed)]
pub fn fmt_throw_error_at(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_THROW_ERROR_AT.get()))?;
        fmt_app_like(m, &[arg(&stx, 0), arg(&stx, 1), arg(&stx, 2)])
    })
}
