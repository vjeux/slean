//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/GetElem.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_GET_ELEM = "term__[_]";
    K_GET_ELEM_QUESTION = "term__[_]_?";
    K_GET_ELEM_EXCLAMATION = "term__[_]_!";
    K_GET_ELEM_PROOF = "term__[_]'_";
    K_GROUP = "group";
}

/// `t[i]` followed by `?` or `!`: the `group` nodes at arguments 1 and 5 (the `noWs` checks), the
/// closing bracket at argument 4 and the suffix at argument 6.
fn get_elem_with_suffix(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    check(is_of_kind(&arg(stx, 1), K_GROUP.get()))?;
    check(is_of_kind(&arg(stx, 5), K_GROUP.get()))?;
    let rb_tk = p::get_stx_arg_bang(stx, 4)?;
    let suffix_tk = p::get_stx_arg_bang(stx, 6)?;
    let t = fmt(m, arg(stx, 0))?;
    let lb_tk = fmt(m, arg(stx, 2))?;
    let i = fmt(m, arg(stx, 3))?;
    let rb_tk = fmt(m, rb_tk)?;
    let suffix_tk = fmt(m, suffix_tk)?;
    let idx = l::bracketed(lb_tk, i, rb_tk, l::BracketFormat::dense());
    Ok(p::mk_self_delimited(l::atomic(&[t, idx, suffix_tk]), false))
}

#[lean_obj::builtin_fmt(
    "term__[_]",
    decl = "Lean.Fmt.fmtGetElem",
    lean_src = "Lean/Fmt/Formatters/Init/GetElem.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGetElem", boxed)]
pub fn fmt_get_elem(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GET_ELEM.get()))?;
        let t = fmt(m, arg(&stx, 0))?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let i = fmt(m, arg(&stx, 2))?;
        let rb_tk = fmt(m, arg(&stx, 3))?;
        let idx = l::bracketed(lb_tk, i, rb_tk, l::BracketFormat::dense());
        Ok(p::mk_self_delimited(l::atomic(&[t, idx]), false))
    })
}

#[lean_obj::builtin_fmt(
    "term__[_]_?",
    decl = "Lean.Fmt.fmtGetElemQuestion",
    lean_src = "Lean/Fmt/Formatters/Init/GetElem.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGetElemQuestion", boxed)]
pub fn fmt_get_elem_question(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        get_elem_with_suffix(m, &stx, K_GET_ELEM_QUESTION.get())
    })
}

#[lean_obj::builtin_fmt(
    "term__[_]_!",
    decl = "Lean.Fmt.fmtGetElemExclamation",
    lean_src = "Lean/Fmt/Formatters/Init/GetElem.lean:43"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGetElemExclamation", boxed)]
pub fn fmt_get_elem_exclamation(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        get_elem_with_suffix(m, &stx, K_GET_ELEM_EXCLAMATION.get())
    })
}

#[lean_obj::builtin_fmt(
    "term__[_]'_",
    decl = "Lean.Fmt.fmtGetElemProof",
    lean_src = "Lean/Fmt/Formatters/Init/GetElem.lean:58"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGetElemProof", boxed)]
pub fn fmt_get_elem_proof(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GET_ELEM_PROOF.get()))?;
        let t = fmt(m, arg(&stx, 0))?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let i = fmt(m, arg(&stx, 2))?;
        let rb_tk = fmt(m, arg(&stx, 3))?;
        let h = fmt(m, arg(&stx, 4))?;
        let idx = l::bracketed(lb_tk, i, rb_tk, l::BracketFormat::dense());
        let lhs = l::atomic(&[t, idx]);
        Ok(p::nested(l::atomic(&[lhs, h])))
    })
}
