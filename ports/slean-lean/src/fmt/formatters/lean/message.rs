//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Message.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_M = "Lean.termM!_";
    K_INTERPOLATED_STR = "interpolatedStrKind";
}

#[lean_obj::builtin_fmt(
    "Lean.termM!_",
    decl = "Lean.Fmt.fmtMessageDataInterpolation",
    lean_src = "Lean/Fmt/Formatters/Lean/Message.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMessageDataInterpolation", boxed)]
pub fn fmt_message_data_interpolation(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_M.get()))?;
        let s = arg_of(&stx, 1, K_INTERPOLATED_STR.get())?;
        let m_tk = fmt(m, arg(&stx, 0))?;
        let s = fmt(m, s)?;
        Ok(l::str_lit(m_tk, s))
    })
}
