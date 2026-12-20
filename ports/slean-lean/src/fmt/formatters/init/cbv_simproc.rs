//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/CbvSimproc.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::init::simproc::{
    fmt_simproc_attr_like, fmt_simproc_like, fmt_simproc_pattern_like,
};
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_CBV_SIMPROC = "Lean.Parser.command__Cbv_simproc____(_):=_";
    K_CBV_SIMPROC_DECL = "Lean.Parser.command_Cbv_simproc_decl_(_):=_";
    K_BUILTIN_CBV_SIMPROC = "Lean.Parser.command__Builtin_cbv_simproc____(_):=_";
    K_BUILTIN_CBV_SIMPROC_DECL = "Lean.Parser.command_Builtin_cbv_simproc_decl_(_):=_";
    K_CBV_SIMPROC_PATTERN = "Lean.Parser.cbvSimprocPattern";
    K_CBV_SIMPROC_PATTERN_BUILTIN = "Lean.Parser.cbvSimprocPatternBuiltin";
    K_CBV_SIMPROC_ATTR = "Lean.Parser.Attr.cbvSimprocAttr";
    K_CBV_SIMPROC_BUILTIN_ATTR = "Lean.Parser.Attr.cbvSimprocBuiltinAttr";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_ATTR_KIND = "Lean.Parser.Term.attrKind";
    K_IDENT = "ident";
}

/// `$[$docComment?:docComment]? $attrKind:attrKind tk $[$phase?]? $declId:ident
/// (%$lparenTk $trigger:term )%$rparenTk :=%$colonEqTk $body:term`, the command of kind `k`.
fn cbv_simproc_command(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    let doc_comment = opt_of(stx, 0, Some(K_DOC_COMMENT.get()))?;
    let attr_kind = arg_of(stx, 1, K_ATTR_KIND.get())?;
    let phase = opt_of(stx, 3, None)?;
    let decl_id = arg_of(stx, 4, K_IDENT.get())?;
    fmt_simproc_like(
        m,
        doc_comment,
        &[Some(attr_kind)],
        arg(stx, 2),
        phase,
        None,
        None,
        None,
        decl_id,
        arg(stx, 5),
        arg(stx, 6),
        arg(stx, 7),
        arg(stx, 8),
        arg(stx, 9),
    )
}

/// `$[$docComment?:docComment]? tk $declId:ident (%$lparenTk $trigger:term )%$rparenTk
/// :=%$colonEqTk $body:term`, the command of kind `k`.
fn cbv_simproc_decl(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    let doc_comment = opt_of(stx, 0, Some(K_DOC_COMMENT.get()))?;
    let decl_id = arg_of(stx, 2, K_IDENT.get())?;
    fmt_simproc_like(
        m,
        doc_comment,
        &[],
        arg(stx, 1),
        None,
        None,
        None,
        None,
        decl_id,
        arg(stx, 3),
        arg(stx, 4),
        arg(stx, 5),
        arg(stx, 6),
        arg(stx, 7),
    )
}

/// `tk $pattern:term =>%$arrowTk $declId:ident`, the node of kind `k`.
fn cbv_simproc_pattern(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    let decl_id = arg_of(stx, 3, K_IDENT.get())?;
    fmt_simproc_pattern_like(m, arg(stx, 0), arg(stx, 1), arg(stx, 2), decl_id)
}

/// `tk $[$phase?]?`, the attribute of kind `k`.
fn cbv_simproc_attr(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    let phase = opt_of(stx, 1, None)?;
    fmt_simproc_attr_like(m, arg(stx, 0), phase)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command__Cbv_simproc____(_):=_",
    decl = "Lean.Fmt.fmtCbvSimproc",
    lean_src = "Lean/Fmt/Formatters/Init/CbvSimproc.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCbvSimproc", boxed)]
pub fn fmt_cbv_simproc(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        cbv_simproc_command(m, &stx, K_CBV_SIMPROC.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command_Cbv_simproc_decl_(_):=_",
    decl = "Lean.Fmt.fmtCbvSimprocDecl",
    lean_src = "Lean/Fmt/Formatters/Init/CbvSimproc.lean:29"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCbvSimprocDecl", boxed)]
pub fn fmt_cbv_simproc_decl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        cbv_simproc_decl(m, &stx, K_CBV_SIMPROC_DECL.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command__Builtin_cbv_simproc____(_):=_",
    decl = "Lean.Fmt.fmtBuiltinCbvSimproc",
    lean_src = "Lean/Fmt/Formatters/Init/CbvSimproc.lean:39"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinCbvSimproc", boxed)]
pub fn fmt_builtin_cbv_simproc(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        cbv_simproc_command(m, &stx, K_BUILTIN_CBV_SIMPROC.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command_Builtin_cbv_simproc_decl_(_):=_",
    decl = "Lean.Fmt.fmtBuiltinCbvSimprocDecl",
    lean_src = "Lean/Fmt/Formatters/Init/CbvSimproc.lean:49"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinCbvSimprocDecl", boxed)]
pub fn fmt_builtin_cbv_simproc_decl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        cbv_simproc_decl(m, &stx, K_BUILTIN_CBV_SIMPROC_DECL.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.cbvSimprocPattern",
    decl = "Lean.Fmt.fmtCbvSimprocPattern",
    lean_src = "Lean/Fmt/Formatters/Init/CbvSimproc.lean:59"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCbvSimprocPattern", boxed)]
pub fn fmt_cbv_simproc_pattern(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        cbv_simproc_pattern(m, &stx, K_CBV_SIMPROC_PATTERN.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.cbvSimprocPatternBuiltin",
    decl = "Lean.Fmt.fmtBuiltinCbvSimprocPattern",
    lean_src = "Lean/Fmt/Formatters/Init/CbvSimproc.lean:66"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinCbvSimprocPattern", boxed)]
pub fn fmt_builtin_cbv_simproc_pattern(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        cbv_simproc_pattern(m, &stx, K_CBV_SIMPROC_PATTERN_BUILTIN.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.cbvSimprocAttr",
    decl = "Lean.Fmt.fmtCbvSimprocAttr",
    lean_src = "Lean/Fmt/Formatters/Init/CbvSimproc.lean:73"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCbvSimprocAttr", boxed)]
pub fn fmt_cbv_simproc_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        cbv_simproc_attr(m, &stx, K_CBV_SIMPROC_ATTR.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.cbvSimprocBuiltinAttr",
    decl = "Lean.Fmt.fmtBuiltinCbvSimprocAttr",
    lean_src = "Lean/Fmt/Formatters/Init/CbvSimproc.lean:79"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinCbvSimprocAttr", boxed)]
pub fn fmt_builtin_cbv_simproc_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        cbv_simproc_attr(m, &stx, K_CBV_SIMPROC_BUILTIN_ATTR.get())
    })
}
