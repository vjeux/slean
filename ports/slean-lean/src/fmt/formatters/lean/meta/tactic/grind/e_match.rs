//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/EMatch.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::lean::util::trace::fmt_trace_term;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_REPORT_EMATCH_ISSUE = "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__";
}

#[lean_obj::builtin_fmt(
    "Lean.Meta.Grind.EMatch.doElemReportEMatchIssue!__",
    decl = "Lean.Fmt.fmtDoElemReportEMatchIssue",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/EMatch.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoElemReportEMatchIssue", boxed)]
pub fn fmt_do_elem_report_e_match_issue(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REPORT_EMATCH_ISSUE.get()))?;
        let report_tk = fmt(m, arg(&stx, 0))?;
        fmt_trace_term(m, report_tk, arg(&stx, 1))
    })
}
