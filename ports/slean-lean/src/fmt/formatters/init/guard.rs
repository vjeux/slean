//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Guard.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_COLON = "Lean.Parser.colon";
    K_COLON_EQ = "Lean.Parser.colonEq";
    K_EQUAL = "Lean.Parser.equal";
    K_GUARD_EXPR = "Lean.Parser.Tactic.guardExpr";
    K_GUARD_EXPR_CONV = "Lean.Parser.Tactic.guardExprConv";
    K_GUARD_EXPR_CMD = "Lean.Parser.Command.guardExprCmd";
    K_GUARD_TARGET = "Lean.Parser.Tactic.guardTarget";
    K_GUARD_TARGET_CONV = "Lean.Parser.Tactic.guardTargetConv";
    K_GUARD_HYP = "Lean.Parser.Tactic.guardHyp";
    K_GUARD_HYP_CONV = "Lean.Parser.Tactic.guardHypConv";
    K_GUARD_CMD = "Lean.Parser.Command.guardCmd";
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.colon",
    decl = "Lean.Fmt.fmtGuardColon",
    lean_src = "Lean/Fmt/Formatters/Init/Guard.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardColon", boxed)]
pub fn fmt_guard_colon(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let tk = p::get_stx_arg_bang(&stx, 0)?;
        fmt(m, tk)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.colonEq",
    decl = "Lean.Fmt.fmtGuardColonEq",
    lean_src = "Lean/Fmt/Formatters/Init/Guard.lean:21"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardColonEq", boxed)]
pub fn fmt_guard_colon_eq(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let tk = p::get_stx_arg_bang(&stx, 0)?;
        fmt(m, tk)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.equal",
    decl = "Lean.Fmt.fmtGuardEqual",
    lean_src = "Lean/Fmt/Formatters/Init/Guard.lean:24"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardEqual", boxed)]
pub fn fmt_guard_equal(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let tk = p::get_stx_arg_bang(&stx, 0)?;
        fmt(m, tk)
    })
}

/// `fmtGuardExprLike`
pub fn fmt_guard_expr_like(
    m: &mut FmtM<'_>,
    guard_expr_tk: Syntax,
    lhs: Syntax,
    equal: Syntax,
    rhs: Syntax,
) -> R<TaggedDoc> {
    let guard_expr_tk = fmt(m, guard_expr_tk)?;
    let lhs = fmt(m, lhs)?;
    let equal = fmt(m, equal)?;
    let rhs = fmt(m, rhs)?;
    let equation = l::infix_operator(&[lhs, equal, rhs], l::InfixOperatorFormat::sparse());
    Ok(l::pseudo_application(
        &[guard_expr_tk, equation],
        l::PseudoApplicationFormat::default(),
    ))
}

/// `tk $lhs:term $equal:equal $rhs:term`, the node of kind `k`.
fn guard_expr(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    let equal = arg_of(stx, 2, K_EQUAL.get())?;
    fmt_guard_expr_like(m, arg(stx, 0), arg(stx, 1), equal, arg(stx, 3))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.guardExpr",
    decl = "Lean.Fmt.fmtGuardExpr",
    lean_src = "Lean/Fmt/Formatters/Init/Guard.lean:35"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardExpr", boxed)]
pub fn fmt_guard_expr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| guard_expr(m, &stx, K_GUARD_EXPR.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.guardExprConv",
    decl = "Lean.Fmt.fmtGuardExprConv",
    lean_src = "Lean/Fmt/Formatters/Init/Guard.lean:41"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardExprConv", boxed)]
pub fn fmt_guard_expr_conv(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| guard_expr(m, &stx, K_GUARD_EXPR_CONV.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.guardExprCmd",
    decl = "Lean.Fmt.fmtGuardExprCmd",
    lean_src = "Lean/Fmt/Formatters/Init/Guard.lean:47"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardExprCmd", boxed)]
pub fn fmt_guard_expr_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| guard_expr(m, &stx, K_GUARD_EXPR_CMD.get()))
}

/// `fmtGuardTargetLike`
pub fn fmt_guard_target_like(
    m: &mut FmtM<'_>,
    guard_target_tk: Syntax,
    equal: Syntax,
    rhs: Syntax,
) -> R<TaggedDoc> {
    let guard_target_tk = fmt(m, guard_target_tk)?;
    let equal = fmt(m, equal)?;
    let rhs = fmt(m, rhs)?;
    let equation = l::prefix_operator(equal, rhs, l::PrefixOperatorFormat::WithSpacing);
    Ok(l::pseudo_application(
        &[guard_target_tk, equation],
        l::PseudoApplicationFormat::default(),
    ))
}

/// `tk $equal:equal $rhs:term`, the node of kind `k`.
fn guard_target(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    let equal = arg_of(stx, 1, K_EQUAL.get())?;
    fmt_guard_target_like(m, arg(stx, 0), equal, arg(stx, 2))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.guardTarget",
    decl = "Lean.Fmt.fmtGuardTarget",
    lean_src = "Lean/Fmt/Formatters/Init/Guard.lean:60"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardTarget", boxed)]
pub fn fmt_guard_target(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| guard_target(m, &stx, K_GUARD_TARGET.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.guardTargetConv",
    decl = "Lean.Fmt.fmtGuardTargetConv",
    lean_src = "Lean/Fmt/Formatters/Init/Guard.lean:66"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardTargetConv", boxed)]
pub fn fmt_guard_target_conv(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        guard_target(m, &stx, K_GUARD_TARGET_CONV.get())
    })
}

/// `fmtGuardHypLike`
pub fn fmt_guard_hyp_like(
    m: &mut FmtM<'_>,
    guard_hyp_tk: Syntax,
    hyp: Syntax,
    colon: Option<Syntax>,
    type_: Option<Syntax>,
    colon_eq: Option<Syntax>,
    value: Option<Syntax>,
) -> R<TaggedDoc> {
    let guard_hyp_tk = fmt(m, guard_hyp_tk)?;
    let hyp = fmt(m, hyp)?;
    let colon = fmt_opt(m, colon)?;
    let type_ = fmt_opt(m, type_)?;
    let colon_eq = fmt_opt(m, colon_eq)?;
    let value = fmt_opt(m, value)?;
    let typed_hyp = l::type_ascription(hyp, colon, type_, l::InfixOperatorFormat::dense());
    let assigned_hyp = l::infix_operator(
        &[typed_hyp, colon_eq, value],
        l::InfixOperatorFormat::sparse(),
    );
    Ok(l::pseudo_application(
        &[guard_hyp_tk, assigned_hyp],
        l::PseudoApplicationFormat::default(),
    ))
}

/// `tk $hyp:term $[$colon?:colon $type?:term]? $[$colonEq?:colonEq $value?:term]?`, the node of
/// kind `k`.
fn guard_hyp(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    let (colon, type_) = match opt_group(stx, 2, 2)? {
        Some(g) => (Some(arg_of(&g, 0, K_COLON.get())?), Some(arg(&g, 1))),
        None => (None, None),
    };
    let (colon_eq, value) = match opt_group(stx, 3, 2)? {
        Some(g) => (Some(arg_of(&g, 0, K_COLON_EQ.get())?), Some(arg(&g, 1))),
        None => (None, None),
    };
    fmt_guard_hyp_like(m, arg(stx, 0), arg(stx, 1), colon, type_, colon_eq, value)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.guardHyp",
    decl = "Lean.Fmt.fmtGuardHyp",
    lean_src = "Lean/Fmt/Formatters/Init/Guard.lean:84"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardHyp", boxed)]
pub fn fmt_guard_hyp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| guard_hyp(m, &stx, K_GUARD_HYP.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.guardHypConv",
    decl = "Lean.Fmt.fmtGuardHypConv",
    lean_src = "Lean/Fmt/Formatters/Init/Guard.lean:91"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardHypConv", boxed)]
pub fn fmt_guard_hyp_conv(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| guard_hyp(m, &stx, K_GUARD_HYP_CONV.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.guardCmd",
    decl = "Lean.Fmt.fmtGuardCmd",
    lean_src = "Lean/Fmt/Formatters/Init/Guard.lean:98"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGuardCmd", boxed)]
pub fn fmt_guard_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GUARD_CMD.get()))?;
        let guard_tk = fmt(m, arg(&stx, 0))?;
        let t = fmt(m, arg(&stx, 1))?;
        Ok(l::pseudo_application(
            &[guard_tk, t],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
