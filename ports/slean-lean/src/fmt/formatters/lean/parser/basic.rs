//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Parser/Basic.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

#[lean_obj::builtin_fmt(
    "fieldIdx",
    decl = "Lean.Fmt.fmtFieldIdx",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Basic.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtFieldIdx", boxed)]
pub fn fmt_field_idx(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}
