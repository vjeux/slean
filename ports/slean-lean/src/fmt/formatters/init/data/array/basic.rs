//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Data/Array/Basic.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_array_lit;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_ARRAY_LITERAL = "term#[_,]";
}

#[lean_obj::builtin_fmt(
    "term#[_,]",
    decl = "Lean.Fmt.fmtArrayLiteral",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Array/Basic.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtArrayLiteral", boxed)]
pub fn fmt_array_literal(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ARRAY_LITERAL.get()))?;
        fmt_array_lit(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2))
    })
}
