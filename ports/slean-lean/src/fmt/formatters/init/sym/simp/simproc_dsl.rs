//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_REWRITE_SET = "Lean.Parser.Sym.Simp.rewriteSet";
    K_REWRITE_INLINE = "Lean.Parser.Sym.Simp.rewriteInline";
    K_ARITH = "Lean.Parser.Sym.Simp.arith";
    K_SIMPROC_PAREN = "Lean.Parser.Sym.Simp.simprocParen";
    K_DISCH_PAREN = "Lean.Parser.Sym.Simp.dischParen";
    K_FIELD_PRE = "Lean.Parser.Command.symSimpFieldPre";
    K_FIELD_POST = "Lean.Parser.Command.symSimpFieldPost";
    K_FIELD_DISCHARGER = "Lean.Parser.Command.symSimpFieldDischarger";
    K_FIELD_MAX_STEPS = "Lean.Parser.Command.symSimpFieldMaxSteps";
    K_FIELD_MAX_DISCHARGE_DEPTH = "Lean.Parser.Command.symSimpFieldMaxDischargeDepth";
    K_REGISTER_SYM_SIMP = "Lean.Parser.Command.registerSymSimp";
    K_IDENT = "ident";
    K_NUM = "num";
}

/// `$[with%$withTk? $discharger?:sym_discharger]?` at argument `i`: its parts.
fn with_discharger(stx: &Syntax, i: usize) -> R<(Option<Syntax>, Option<Syntax>)> {
    Ok(match opt_group(stx, i, 2)? {
        Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
        None => (None, None),
    })
}

/// `with discharger`, formatted: the keyword-prefixed discharger.
fn fmt_with_discharger(
    m: &mut FmtM<'_>,
    with_tk: Option<Syntax>,
    discharger: Option<Syntax>,
) -> R<TaggedDoc> {
    let with_tk = fmt_opt(m, with_tk)?;
    let discharger = fmt_opt(m, discharger)?;
    Ok(l::keyword_prefixed_term(
        with_tk,
        discharger,
        l::KeywordPrefixedTermFormat::Sticky,
    ))
}

/// `(%$lbTk x )%$rbTk`: the parenthesized syntax at argument 1.
fn parenthesized(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let lb_tk = fmt(m, arg(stx, 0))?;
    let x = fmt(m, arg(stx, 1))?;
    let rb_tk = fmt(m, arg(stx, 2))?;
    Ok(l::parens(lb_tk, x, rb_tk))
}

/// `tk :=%$colonEqTk rhs`: a field assignment.
fn field_assignment(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let colon_eq_tk = fmt(m, arg(stx, 1))?;
    let rhs = fmt(m, arg(stx, 2))?;
    Ok(l::assignment_declaration(tk, colon_eq_tk, rhs, false))
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Sym.Simp.andThen",
    decl = "Lean.Fmt.fmtSymSimprocAndThen",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:18"
)]
#[lean_obj::lean_export(
    "Lean.Fmt.fmtSymSimprocAndThen",
    module = "Lean.Fmt.Formatters.Init.Sym.Simp.SimprocDSL"
)]
pub fn fmt_sym_simproc_and_then() -> InfixOperation {
    infix_operation(false, Some((60, 61, 60)))
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Sym.Simp.orElse",
    decl = "Lean.Fmt.fmtSymSimprocOrElse",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:24"
)]
#[lean_obj::lean_export(
    "Lean.Fmt.fmtSymSimprocOrElse",
    module = "Lean.Fmt.Formatters.Init.Sym.Simp.SimprocDSL"
)]
pub fn fmt_sym_simproc_or_else() -> InfixOperation {
    infix_operation(false, Some((20, 21, 20)))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Sym.Simp.rewriteSet",
    decl = "Lean.Fmt.fmtSymSimpRewriteSet",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:30"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymSimpRewriteSet", boxed)]
pub fn fmt_sym_simp_rewrite_set(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REWRITE_SET.get()))?;
        let set_id = arg_of(&stx, 1, K_IDENT.get())?;
        let (with_tk, discharger) = with_discharger(&stx, 2)?;
        let rewrite_tk = fmt(m, arg(&stx, 0))?;
        let set_id = fmt(m, set_id)?;
        let with_ = fmt_with_discharger(m, with_tk, discharger)?;
        let lhs =
            l::pseudo_application(&[rewrite_tk, set_id], l::PseudoApplicationFormat::default());
        Ok(l::blocks(
            &[lhs.into(), with_.into()],
            l::BlocksFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Sym.Simp.rewriteInline",
    decl = "Lean.Fmt.fmtSymSimpRewriteInline",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:43"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymSimpRewriteInline", boxed)]
pub fn fmt_sym_simp_rewrite_inline(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REWRITE_INLINE.get()))?;
        let (with_tk, discharger) = with_discharger(&stx, 4)?;
        let rewrite_tk = fmt(m, arg(&stx, 0))?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let thms = fmt_tsep_array(m, &args(&arg(&stx, 2)))?;
        let rb_tk = fmt(m, arg(&stx, 3))?;
        let with_ = fmt_with_discharger(m, with_tk, discharger)?;
        let thms = l::collection(lb_tk, ",", thms, rb_tk, l::ArrayLitFormat::default());
        Ok(l::blocks(
            &[rewrite_tk.into(), thms.into(), with_.into()],
            l::BlocksFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Sym.Simp.arith",
    decl = "Lean.Fmt.fmtSymSimpArith",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:59"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymSimpArith", boxed)]
pub fn fmt_sym_simp_arith(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ARITH.get()))?;
        let (with_tk, discharger) = with_discharger(&stx, 1)?;
        let arith_tk = fmt(m, arg(&stx, 0))?;
        let with_ = fmt_with_discharger(m, with_tk, discharger)?;
        Ok(l::blocks(
            &[arith_tk.into(), with_.into()],
            l::BlocksFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Sym.Simp.simprocParen",
    decl = "Lean.Fmt.fmtSymSimprocParen",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:69"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymSimprocParen", boxed)]
pub fn fmt_sym_simproc_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMPROC_PAREN.get()))?;
        parenthesized(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Sym.Simp.dischParen",
    decl = "Lean.Fmt.fmtSymDischargerParen",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:78"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymDischargerParen", boxed)]
pub fn fmt_sym_discharger_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DISCH_PAREN.get()))?;
        parenthesized(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.symSimpFieldPre",
    decl = "Lean.Fmt.fmtSymSimpFieldPre",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:87"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymSimpFieldPre", boxed)]
pub fn fmt_sym_simp_field_pre(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FIELD_PRE.get()))?;
        field_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.symSimpFieldPost",
    decl = "Lean.Fmt.fmtSymSimpFieldPost",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:96"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymSimpFieldPost", boxed)]
pub fn fmt_sym_simp_field_post(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FIELD_POST.get()))?;
        field_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.symSimpFieldDischarger",
    decl = "Lean.Fmt.fmtSymSimpFieldDischarger",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:105"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymSimpFieldDischarger", boxed)]
pub fn fmt_sym_simp_field_discharger(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FIELD_DISCHARGER.get()))?;
        field_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.symSimpFieldMaxSteps",
    decl = "Lean.Fmt.fmtSymSimpFieldMaxSteps",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:115"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymSimpFieldMaxSteps", boxed)]
pub fn fmt_sym_simp_field_max_steps(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FIELD_MAX_STEPS.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_NUM.get()))?;
        field_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.symSimpFieldMaxDischargeDepth",
    decl = "Lean.Fmt.fmtSymSimpFieldMaxDischargeDepth",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:124"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymSimpFieldMaxDischargeDepth", boxed)]
pub fn fmt_sym_simp_field_max_discharge_depth(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FIELD_MAX_DISCHARGE_DEPTH.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_NUM.get()))?;
        field_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.registerSymSimp",
    decl = "Lean.Fmt.fmtRegisterSymSimp",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/Simp/SimprocDSL.lean:134"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRegisterSymSimp", boxed)]
pub fn fmt_register_sym_simp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REGISTER_SYM_SIMP.get()))?;
        let decl_id = arg_of(&stx, 1, K_IDENT.get())?;
        let register_sym_simp_tk = fmt(m, arg(&stx, 0))?;
        let decl_id = fmt(m, decl_id)?;
        let where_tk = fmt(m, arg(&stx, 2))?;
        let fields = fmt_array(m, &args(&arg(&stx, 3)))?;
        let signature = l::pseudo_application(
            &[register_sym_simp_tk, decl_id],
            l::PseudoApplicationFormat::default(),
        );
        let fields = l::lines(&fields);
        let format = l::KeywordSeparatedFormat {
            allow_flattening: false,
            ..Default::default()
        };
        Ok(l::keyword_separated(signature, where_tk, fields, format))
    })
}
