//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Util/Trace.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_DO_ELEM_TRACE = "Lean.doElemTrace[_]__";
    K_IDENT = "ident";
}

/// `fmtTraceTerm`: attaches the message of a `trace[...]`-like instruction to the instruction's
/// keyword.
pub fn fmt_trace_term(m: &mut FmtM<'_>, keyword: TaggedDoc, msg: Syntax) -> R<TaggedDoc> {
    let msg = fmt(m, msg)?;
    Ok(l::pseudo_application(
        &[keyword, msg],
        l::PseudoApplicationFormat::default(),
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.doElemTrace[_]__",
    decl = "Lean.Fmt.fmtDoElemTrace",
    lean_src = "Lean/Fmt/Formatters/Lean/Util/Trace.lean:22"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDoElemTrace", boxed)]
pub fn fmt_do_elem_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DO_ELEM_TRACE.get()))?;
        let trace_cls = arg_of(&stx, 1, K_IDENT.get())?;
        let trace_tk = fmt(m, arg(&stx, 0))?;
        let trace_cls = fmt(m, trace_cls)?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        let trace_class = l::bracketed(trace_tk, trace_cls, rb_tk, l::BracketFormat::dense());
        fmt_trace_term(m, trace_class, arg(&stx, 3))
    })
}
