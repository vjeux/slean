//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Data/Vector/Basic.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_array_lit;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_VECTOR_LIT = "Vector.term#v[_,]";
}

#[lean_obj::builtin_fmt(
    "Vector.term#v[_,]",
    decl = "Lean.Fmt.fmtVectorLit",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Vector/Basic.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtVectorLit", boxed)]
pub fn fmt_vector_lit(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_VECTOR_LIT.get()))?;
        fmt_array_lit(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2))
    })
}
