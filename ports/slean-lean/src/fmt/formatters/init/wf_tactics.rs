//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/WFTactics.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_DECREASING_WITH = "tacticDecreasing_with_";
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
}

#[lean_obj::builtin_fmt(
    "tacticDecreasing_with_",
    decl = "Lean.Fmt.fmtDecreasingWith",
    lean_src = "Lean/Fmt/Formatters/Init/WFTactics.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDecreasingWith", boxed)]
pub fn fmt_decreasing_with(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECREASING_WITH.get()))?;
        let ts = arg_of(&stx, 1, K_TACTIC_SEQ.get())?;
        let decreasing_with_tk = fmt(m, arg(&stx, 0))?;
        let ts = fmt(m, ts)?;
        Ok(l::keyword_prefixed_seq(
            decreasing_with_tk,
            ts,
            l::KeywordPrefixedSeqFormat::NonSticky,
        ))
    })
}
