//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/System/IO.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_app_like;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_PRINTLN = "termPrintln!__";
}

#[lean_obj::builtin_fmt(
    "termPrintln!__",
    decl = "Lean.Fmt.fmtPrintln",
    lean_src = "Lean/Fmt/Formatters/Init/System/IO.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPrintln", boxed)]
pub fn fmt_println(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PRINTLN.get()))?;
        fmt_app_like(m, &[arg(&stx, 0), arg(&stx, 1)])
    })
}
