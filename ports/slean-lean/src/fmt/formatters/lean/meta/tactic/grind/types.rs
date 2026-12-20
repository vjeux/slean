//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Types.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::lean::util::trace::fmt_trace_term;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_TRACE_GOAL = "Lean.Meta.Grind.doElemTrace_goal[_]__";
    K_IDENT = "ident";
}

#[lean_obj::builtin_fmt(
    "Lean.Meta.Grind.doElemTrace_goal[_]__",
    decl = "Lean.Fmt.fmtDoElemTraceGoal",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Types.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoElemTraceGoal", boxed)]
pub fn fmt_do_elem_trace_goal(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TRACE_GOAL.get()))?;
        let trace_cls = arg_of(&stx, 1, K_IDENT.get())?;
        let trace_goal_tk = fmt(m, arg(&stx, 0))?;
        let trace_cls = fmt(m, trace_cls)?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        let trace_class = l::bracketed(trace_goal_tk, trace_cls, rb_tk, l::BracketFormat::dense());
        fmt_trace_term(m, trace_class, arg(&stx, 3))
    })
}
