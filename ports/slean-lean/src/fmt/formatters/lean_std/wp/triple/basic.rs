//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/WP/Triple/Basic.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of the Hoare triple notations of `Std.WP`.

use crate::fmt::common_formatters::fmt_named_argument_term_q;
use crate::fmt::formatters::lean_std::r#do::triple::basic::hoare_triple;
use crate::fmt::formatters::prelude::*;
use crate::fmt::primitives::SepArray;

crate::static_name! {
    K_TRIPLE_NOTATION = "Std.WP.tripleNotation";
    K_TRIPLE_EXCEPT_POST = "Std.WP.tripleExceptPost";
    K_IDENT = "ident";
}

/// `⦃ pre ⦄ $[(m := mVal)]? prog ⦃`, followed by the postcondition: the checks of the optional
/// monad argument at argument 3, then the precondition, the monad argument and the program
/// (`preLbTk`, `pre`, `preRbTk`, the named argument, `prog`, in this order).
fn triple_head(m: &mut FmtM<'_>, stx: &Syntax) -> R<[TaggedDoc; 5]> {
    let (m_lb_tk, m_id, m_colon_eq_tk, m_val, m_rb_tk) = match opt_group(stx, 3, 5)? {
        Some(g) => (
            Some(arg(&g, 0)),
            Some(arg_of(&g, 1, K_IDENT.get())?),
            Some(arg(&g, 2)),
            Some(arg(&g, 3)),
            Some(arg(&g, 4)),
        ),
        None => (None, None, None, None, None),
    };
    let pre_lb_tk = fmt(m, arg(stx, 0))?;
    let pre = fmt(m, arg(stx, 1))?;
    let pre_rb_tk = fmt(m, arg(stx, 2))?;
    let named_arg = fmt_named_argument_term_q(m, m_lb_tk, m_id, m_colon_eq_tk, m_val, m_rb_tk)?;
    let prog = fmt(m, arg(stx, 4))?;
    Ok([pre_lb_tk, pre, pre_rb_tk, named_arg, prog])
}

#[lean_obj::builtin_fmt(
    "Std.WP.tripleNotation",
    decl = "Lean.Fmt.fmtTripleNotation",
    lean_src = "Lean/Fmt/Formatters/Std/WP/Triple/Basic.lean:20"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTripleNotation", boxed)]
pub fn fmt_triple_notation(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TRIPLE_NOTATION.get()))?;
        let [pre_lb_tk, pre, pre_rb_tk, named_arg, prog] = triple_head(m, &stx)?;
        let post_lb_tk = fmt(m, arg(&stx, 5))?;
        let post = fmt(m, arg(&stx, 6))?;
        let post_rb_tk = fmt(m, arg(&stx, 7))?;
        Ok(hoare_triple(
            pre_lb_tk,
            pre,
            pre_rb_tk,
            named_arg,
            prog,
            post_lb_tk,
            SepArray::new(vec![post]),
            post_rb_tk,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Std.WP.tripleExceptPost",
    decl = "Lean.Fmt.fmtTripleExceptPost",
    lean_src = "Lean/Fmt/Formatters/Std/WP/Triple/Basic.lean:36"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTripleExceptPost", boxed)]
pub fn fmt_triple_except_post(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TRIPLE_EXCEPT_POST.get()))?;
        let [pre_lb_tk, pre, pre_rb_tk, named_arg, prog] = triple_head(m, &stx)?;
        let post_lb_tk = fmt(m, arg(&stx, 5))?;
        let post = fmt(m, arg(&stx, 6))?;
        let semicolon_tk = fmt(m, arg(&stx, 7))?;
        let epost = fmt(m, arg(&stx, 8))?;
        let post_rb_tk = fmt(m, arg(&stx, 9))?;
        Ok(hoare_triple(
            pre_lb_tk,
            pre,
            pre_rb_tk,
            named_arg,
            prog,
            post_lb_tk,
            SepArray::new(vec![post, semicolon_tk, epost]),
            post_rb_tk,
        ))
    })
}
