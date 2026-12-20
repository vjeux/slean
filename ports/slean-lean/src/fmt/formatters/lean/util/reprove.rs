//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Util/Reprove.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_REPROVE = "Lean.Elab.Command.reprove";
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.Command.reprove",
    decl = "Lean.Fmt.fmtReprove",
    lean_src = "Lean/Fmt/Formatters/Lean/Util/Reprove.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtReprove", boxed)]
pub fn fmt_reprove(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REPROVE.get()))?;
        let seq = arg_of(&stx, 3, K_TACTIC_SEQ.get())?;
        let reprove_tk = fmt(m, arg(&stx, 0))?;
        let ids = fmt_array(m, &args(&arg(&stx, 1)))?;
        let by_tk = fmt(m, arg(&stx, 2))?;
        let seq = fmt(m, seq)?;
        let ids = l::fill(&ids);
        let signature =
            l::pseudo_application(&[reprove_tk, ids], l::PseudoApplicationFormat::default());
        Ok(l::keyword_separated(
            signature,
            by_tk,
            seq,
            l::KeywordSeparatedFormat::default(),
        ))
    })
}
