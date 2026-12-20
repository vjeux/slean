//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Do/PostCond.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of the postcondition notations of `Std.Do`.

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_POST = "Std.Do.termPost⟨_,,⟩";
    K_NO_THROW = "Std.Do.term_⇓_=>_";
    K_MAY_THROW = "Std.Do.term_⇓?_=>_";
    K_GROUP = "group";
}

/// `tk $xs:term* =>%$arrowTk $p:term`: the binders of a postcondition, prefixed by `tk`, assigned
/// the predicate `p`. The syntax starts with the (empty) `group` node of `ppAllowUngrouped`.
fn post_cond_assignment(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    check(is_of_kind(&arg(stx, 0), K_GROUP.get()))?;
    let tk = fmt(m, arg(stx, 1))?;
    let xs = fmt_array(m, &args(&arg(stx, 2)))?;
    let arrow_tk = fmt(m, arg(stx, 3))?;
    let p = fmt(m, arg(stx, 4))?;
    let signature = l::prefix_operator(tk, l::fill(&xs), l::PrefixOperatorFormat::WithSpacing);
    Ok(l::assignment_declaration(signature, arrow_tk, p, true))
}

#[lean_obj::builtin_fmt(
    "Std.Do.termPost⟨_,,⟩",
    decl = "Lean.Fmt.fmtPostCond",
    lean_src = "Lean/Fmt/Formatters/Std/Do/PostCond.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPostCond", boxed)]
pub fn fmt_post_cond(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_POST.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let handlers = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        let handlers = l::MetaApplicationTerm::of_sep_array(&handlers);
        Ok(l::meta_application(lb_tk, &handlers, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Std.Do.term_⇓_=>_",
    decl = "Lean.Fmt.fmtNoThrowPostCond",
    lean_src = "Lean/Fmt/Formatters/Std/Do/PostCond.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNoThrowPostCond", boxed)]
pub fn fmt_no_throw_post_cond(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NO_THROW.get()))?;
        post_cond_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Std.Do.term_⇓?_=>_",
    decl = "Lean.Fmt.fmtMayThrowPostCond",
    lean_src = "Lean/Fmt/Formatters/Std/Do/PostCond.lean:40"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMayThrowPostCond", boxed)]
pub fn fmt_may_throw_post_cond(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MAY_THROW.get()))?;
        post_cond_assignment(m, &stx)
    })
}
