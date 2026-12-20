//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Meta/Sym/SymM.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::lean::util::trace::fmt_trace_term;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_REPORT_ISSUE = "Lean.Meta.Sym.doElemReportIssue!__";
    K_REPORT_DBG_ISSUE = "Lean.Meta.Sym.doElemReportDbgIssue!__";
}

/// `report%$reportTk $msg`: the message attached to the keyword.
fn report(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let report_tk = fmt(m, arg(stx, 0))?;
    fmt_trace_term(m, report_tk, arg(stx, 1))
}

#[lean_obj::builtin_fmt(
    "Lean.Meta.Sym.doElemReportIssue!__",
    decl = "Lean.Fmt.fmtDoElemReportIssue",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Sym/SymM.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoElemReportIssue", boxed)]
pub fn fmt_do_elem_report_issue(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REPORT_ISSUE.get()))?;
        report(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Meta.Sym.doElemReportDbgIssue!__",
    decl = "Lean.Fmt.fmtDoElemReportDbgIssue",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Sym/SymM.lean:25"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoElemReportDbgIssue", boxed)]
pub fn fmt_do_elem_report_dbg_issue(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REPORT_DBG_ISSUE.get()))?;
        report(m, &stx)
    })
}
