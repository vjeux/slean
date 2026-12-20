//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Do/Triple/Basic.lean` (Copyright Lean FRO, Apache 2.0):
//! the layout of Hoare triples and the formatter of the `Std.Do` triple notation.

use crate::fmt::formatters::prelude::*;
use crate::fmt::primitives::SepArray;

crate::static_name! {
    K_TRIPLE = "Std.Do.triple";
}

/// `hoareTriple`: the layout of a Hoare triple `⦃ pre ⦄ namedArg prog ⦃ post ⦄`, where `namedArg`
/// is an optional argument such as a monad ascription and `post` may consist of several
/// components, e.g. a binder for the return value, the postcondition and an exception
/// postcondition.
///
/// Since the separator string of `post` is merely a fallback for elements without a separator
/// document, `post` may use a mix of separators such as `,` and `;`.
#[allow(clippy::too_many_arguments)]
pub fn hoare_triple(
    pre_lb_tk: TaggedDoc,
    pre: TaggedDoc,
    pre_rb_tk: TaggedDoc,
    named_arg: TaggedDoc,
    prog: TaggedDoc,
    post_lb_tk: TaggedDoc,
    post: SepArray,
    post_rb_tk: TaggedDoc,
) -> TaggedDoc {
    let pre = l::tuple(pre_lb_tk, ";", SepArray::new(vec![pre]), pre_rb_tk);
    let post = l::tuple(post_lb_tk, ";", post, post_rb_tk);
    let head = l::pseudo_application(&[pre, named_arg], l::PseudoApplicationFormat::default());
    l::horizontal_or_vertical(&[head, prog, post], true)
}

#[lean_obj::builtin_fmt(
    "Std.Do.triple",
    decl = "Lean.Fmt.fmtTriple",
    lean_src = "Lean/Fmt/Formatters/Std/Do/Triple/Basic.lean:34"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTriple", boxed)]
pub fn fmt_triple(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TRIPLE.get()))?;
        let pre_lb_tk = fmt(m, arg(&stx, 0))?;
        let pre = fmt(m, arg(&stx, 1))?;
        let pre_rb_tk = fmt(m, arg(&stx, 2))?;
        let prog = fmt(m, arg(&stx, 3))?;
        let post_lb_tk = fmt(m, arg(&stx, 4))?;
        let post = fmt(m, arg(&stx, 5))?;
        let post_rb_tk = fmt(m, arg(&stx, 6))?;
        Ok(hoare_triple(
            pre_lb_tk,
            pre,
            pre_rb_tk,
            p::empty(),
            prog,
            post_lb_tk,
            SepArray::new(vec![post]),
            post_rb_tk,
        ))
    })
}
