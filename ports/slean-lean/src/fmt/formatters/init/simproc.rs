//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Simproc.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_decl_with_modifiers;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_SIMPROC = "Lean.Parser.command__Simproc__[_]_(_):=_";
    K_DSIMPROC = "Lean.Parser.command__Dsimproc__[_]_(_):=_";
    K_SIMPROC_DECL = "Lean.Parser.command_Simproc_decl_(_):=_";
    K_DSIMPROC_DECL = "Lean.Parser.command_Dsimproc_decl_(_):=_";
    K_BUILTIN_SIMPROC = "Lean.Parser.command__Builtin_simproc__[_]_(_):=_";
    K_BUILTIN_DSIMPROC = "Lean.Parser.command__Builtin_dsimproc__[_]_(_):=_";
    K_BUILTIN_SIMPROC_DECL = "Lean.Parser.command_Builtin_simproc_decl_(_):=_";
    K_BUILTIN_DSIMPROC_DECL = "Lean.Parser.command_Builtin_dsimproc_decl_(_):=_";
    K_SIMPROC_PATTERN = "Lean.Parser.simprocPattern";
    K_SIMPROC_PATTERN_BUILTIN = "Lean.Parser.simprocPatternBuiltin";
    K_SIMPROC_ATTR = "Lean.Parser.Attr.simprocAttr";
    K_SEVALPROC_ATTR = "Lean.Parser.Attr.sevalprocAttr";
    K_SIMPROC_BUILTIN_ATTR = "Lean.Parser.Attr.simprocBuiltinAttr";
    K_SEVALPROC_BUILTIN_ATTR = "Lean.Parser.Attr.sevalprocBuiltinAttr";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_ATTR_KIND = "Lean.Parser.Term.attrKind";
    K_IDENT = "ident";
}

/// `fmtSimprocLike`: `ids` are the identifiers and their `,` separators.
#[allow(clippy::too_many_arguments)]
pub fn fmt_simproc_like(
    m: &mut FmtM<'_>,
    doc_comment: Option<Syntax>,
    mods: &[Option<Syntax>],
    simproc_tk: Syntax,
    phase: Option<Syntax>,
    lb_tk: Option<Syntax>,
    ids: Option<Vec<Syntax>>,
    rb_tk: Option<Syntax>,
    decl_id: Syntax,
    lparen_tk: Syntax,
    trigger: Syntax,
    rparen_tk: Syntax,
    colon_eq_tk: Syntax,
    body: Syntax,
) -> R<TaggedDoc> {
    let simproc_tk = fmt(m, simproc_tk)?;
    let phase = fmt_opt(m, phase)?;
    let lb_tk = fmt_opt(m, lb_tk)?;
    let ids = fmt_tsep_array(m, &ids.unwrap_or_default())?;
    let rb_tk = fmt_opt(m, rb_tk)?;
    let decl_id = fmt(m, decl_id)?;
    let lparen_tk = fmt(m, lparen_tk)?;
    let trigger = fmt(m, trigger)?;
    let rparen_tk = fmt(m, rparen_tk)?;
    let colon_eq_tk = fmt(m, colon_eq_tk)?;
    let body = fmt(m, body)?;
    let keyword = l::spaced_atomic(&[simproc_tk, phase]);
    let ids = l::collection(lb_tk, ",", ids, rb_tk, l::ArrayLitFormat::default());
    let trigger = l::parens(lparen_tk, trigger, rparen_tk);
    let declaration =
        l::pseudo_application(&[decl_id, trigger], l::PseudoApplicationFormat::default());
    let signature = l::blocks(
        &[keyword.into(), ids.into(), declaration.into()],
        l::BlocksFormat::default(),
    );
    let decl = l::assignment_declaration(signature, colon_eq_tk, body, false);
    fmt_decl_with_modifiers(m, doc_comment, None, mods, decl)
}

/// `fmtSimprocPatternLike`
pub fn fmt_simproc_pattern_like(
    m: &mut FmtM<'_>,
    simproc_pattern_tk: Syntax,
    pattern: Syntax,
    arrow_tk: Syntax,
    decl_id: Syntax,
) -> R<TaggedDoc> {
    let simproc_pattern_tk = fmt(m, simproc_pattern_tk)?;
    let pattern = fmt(m, pattern)?;
    let arrow_tk = fmt(m, arrow_tk)?;
    let decl_id = fmt(m, decl_id)?;
    let assignment = l::assignment_declaration(pattern, arrow_tk, decl_id, false);
    Ok(l::pseudo_application(
        &[simproc_pattern_tk, assignment],
        l::PseudoApplicationFormat::default(),
    ))
}

/// `fmtSimprocAttrLike`
pub fn fmt_simproc_attr_like(
    m: &mut FmtM<'_>,
    simproc_tk: Syntax,
    phase: Option<Syntax>,
) -> R<TaggedDoc> {
    let simproc_tk = fmt(m, simproc_tk)?;
    let phase = fmt_opt(m, phase)?;
    Ok(l::spaced_atomic(&[simproc_tk, phase]))
}

/// `$[$docComment?:docComment]? $attrKind:attrKind tk $[$phase?]? $[ [%$lbTk? $ids?:ident,* ]%$rbTk? ]?
/// $declId:ident (%$lparenTk $trigger:term )%$rparenTk :=%$colonEqTk $body:term`, the command of
/// kind `k`.
fn simproc_command(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    let doc_comment = opt_of(stx, 0, Some(K_DOC_COMMENT.get()))?;
    let attr_kind = arg_of(stx, 1, K_ATTR_KIND.get())?;
    let phase = opt_of(stx, 3, None)?;
    let (lb_tk, ids, rb_tk) = match opt_group(stx, 4, 3)? {
        Some(g) => (Some(arg(&g, 0)), Some(args(&arg(&g, 1))), Some(arg(&g, 2))),
        None => (None, None, None),
    };
    let decl_id = arg_of(stx, 5, K_IDENT.get())?;
    fmt_simproc_like(
        m,
        doc_comment,
        &[Some(attr_kind)],
        arg(stx, 2),
        phase,
        lb_tk,
        ids,
        rb_tk,
        decl_id,
        arg(stx, 6),
        arg(stx, 7),
        arg(stx, 8),
        arg(stx, 9),
        arg(stx, 10),
    )
}

/// `$[$docComment?:docComment]? tk $declId:ident (%$lparenTk $trigger:term )%$rparenTk
/// :=%$colonEqTk $body:term`, the command of kind `k`.
fn simproc_decl(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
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
fn simproc_pattern(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    let decl_id = arg_of(stx, 3, K_IDENT.get())?;
    fmt_simproc_pattern_like(m, arg(stx, 0), arg(stx, 1), arg(stx, 2), decl_id)
}

/// `tk $[$phase?]?`, the attribute of kind `k`.
fn simproc_attr(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    let phase = opt_of(stx, 1, None)?;
    fmt_simproc_attr_like(m, arg(stx, 0), phase)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command__Simproc__[_]_(_):=_",
    decl = "Lean.Fmt.fmtSimproc",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:61"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimproc", boxed)]
pub fn fmt_simproc(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| simproc_command(m, &stx, K_SIMPROC.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command__Dsimproc__[_]_(_):=_",
    decl = "Lean.Fmt.fmtDSimproc",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:71"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDSimproc", boxed)]
pub fn fmt_d_simproc(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| simproc_command(m, &stx, K_DSIMPROC.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command_Simproc_decl_(_):=_",
    decl = "Lean.Fmt.fmtSimprocDecl",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:81"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimprocDecl", boxed)]
pub fn fmt_simproc_decl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| simproc_decl(m, &stx, K_SIMPROC_DECL.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command_Dsimproc_decl_(_):=_",
    decl = "Lean.Fmt.fmtDSimprocDecl",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:91"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDSimprocDecl", boxed)]
pub fn fmt_d_simproc_decl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| simproc_decl(m, &stx, K_DSIMPROC_DECL.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command__Builtin_simproc__[_]_(_):=_",
    decl = "Lean.Fmt.fmtBuiltinSimproc",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:101"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinSimproc", boxed)]
pub fn fmt_builtin_simproc(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        simproc_command(m, &stx, K_BUILTIN_SIMPROC.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command__Builtin_dsimproc__[_]_(_):=_",
    decl = "Lean.Fmt.fmtBuiltinDSimproc",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:112"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinDSimproc", boxed)]
pub fn fmt_builtin_d_simproc(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        simproc_command(m, &stx, K_BUILTIN_DSIMPROC.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command_Builtin_simproc_decl_(_):=_",
    decl = "Lean.Fmt.fmtBuiltinSimprocDecl",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:123"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinSimprocDecl", boxed)]
pub fn fmt_builtin_simproc_decl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        simproc_decl(m, &stx, K_BUILTIN_SIMPROC_DECL.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command_Builtin_dsimproc_decl_(_):=_",
    decl = "Lean.Fmt.fmtBuiltinDSimprocDecl",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:133"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinDSimprocDecl", boxed)]
pub fn fmt_builtin_d_simproc_decl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        simproc_decl(m, &stx, K_BUILTIN_DSIMPROC_DECL.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.simprocPattern",
    decl = "Lean.Fmt.fmtSimprocPattern",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:143"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimprocPattern", boxed)]
pub fn fmt_simproc_pattern(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        simproc_pattern(m, &stx, K_SIMPROC_PATTERN.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.simprocPatternBuiltin",
    decl = "Lean.Fmt.fmtBuiltinSimprocPattern",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:150"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinSimprocPattern", boxed)]
pub fn fmt_builtin_simproc_pattern(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        simproc_pattern(m, &stx, K_SIMPROC_PATTERN_BUILTIN.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.simprocAttr",
    decl = "Lean.Fmt.fmtSimprocAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:157"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimprocAttr", boxed)]
pub fn fmt_simproc_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| simproc_attr(m, &stx, K_SIMPROC_ATTR.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.sevalprocAttr",
    decl = "Lean.Fmt.fmtSevalprocAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:163"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSevalprocAttr", boxed)]
pub fn fmt_sevalproc_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| simproc_attr(m, &stx, K_SEVALPROC_ATTR.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.simprocBuiltinAttr",
    decl = "Lean.Fmt.fmtBuiltinSimprocAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:169"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinSimprocAttr", boxed)]
pub fn fmt_builtin_simproc_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        simproc_attr(m, &stx, K_SIMPROC_BUILTIN_ATTR.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.sevalprocBuiltinAttr",
    decl = "Lean.Fmt.fmtBuiltinSevalprocAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Simproc.lean:175"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinSevalprocAttr", boxed)]
pub fn fmt_builtin_sevalproc_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        simproc_attr(m, &stx, K_SEVALPROC_BUILTIN_ATTR.get())
    })
}
