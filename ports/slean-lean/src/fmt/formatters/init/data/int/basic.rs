//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Data/Int/Basic.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_INT_NEG_SUCC = "Int.term-[_+1]";
}

#[lean_obj::builtin_fmt(
    "Int.term-[_+1]",
    decl = "Lean.Fmt.fmtIntNegSucc",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Int/Basic.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtIntNegSucc", boxed)]
pub fn fmt_int_neg_succ(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INT_NEG_SUCC.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let n = fmt(m, arg(&stx, 1))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::atomic_infix_operator(&[lb_tk, n, rb_tk]))
    })
}
