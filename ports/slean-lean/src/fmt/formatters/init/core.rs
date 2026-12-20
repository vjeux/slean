//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Core.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_EMPTY_BRACES = "term{}";
}

#[lean_obj::builtin_fmt(
    "term{}",
    decl = "Lean.Fmt.fmtEmptyBraces",
    lean_src = "Lean/Fmt/Formatters/Init/Core.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEmptyBraces", boxed)]
pub fn fmt_empty_braces(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EMPTY_BRACES.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let rb_tk = fmt(m, arg(&stx, 1))?;
        Ok(l::atomic(&[lb_tk, rb_tk]))
    })
}
