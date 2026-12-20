//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Do/SPred/Notation/Basic.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of the `spred(…)` and `term(…)` notations of `Std.Do`.

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_SPRED = "Std.Do.termSpred(_)";
    K_TERM = "Std.Do.termTerm(_)";
}

/// `lb t rb`: the term `t` as the only argument of a meta application.
fn meta_application_of_term(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let lb_tk = fmt(m, arg(stx, 0))?;
    let t = fmt(m, arg(stx, 1))?;
    let rb_tk = fmt(m, arg(stx, 2))?;
    Ok(l::meta_application(
        lb_tk,
        &[l::MetaApplicationTerm::Elems(vec![t])],
        rb_tk,
    ))
}

#[lean_obj::builtin_fmt(
    "Std.Do.termSpred(_)",
    decl = "Lean.Fmt.fmtSPred",
    lean_src = "Lean/Fmt/Formatters/Std/Do/SPred/Notation/Basic.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSPred", boxed)]
pub fn fmt_s_pred(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SPRED.get()))?;
        meta_application_of_term(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Std.Do.termTerm(_)",
    decl = "Lean.Fmt.fmtSPredTermEscape",
    lean_src = "Lean/Fmt/Formatters/Std/Do/SPred/Notation/Basic.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSPredTermEscape", boxed)]
pub fn fmt_s_pred_term_escape(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TERM.get()))?;
        meta_application_of_term(m, &stx)
    })
}
