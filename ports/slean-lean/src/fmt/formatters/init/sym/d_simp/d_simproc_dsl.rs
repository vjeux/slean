//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Sym/DSimp/DSimprocDSL.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_REWRITE_INLINE = "Lean.Parser.Sym.DSimp.rewriteInline";
    K_DSIMPROC_PAREN = "Lean.Parser.Sym.DSimp.dsimprocParen";
    K_FIELD_PRE = "Lean.Parser.Command.symDSimpFieldPre";
    K_FIELD_POST = "Lean.Parser.Command.symDSimpFieldPost";
    K_FIELD_MAX_STEPS = "Lean.Parser.Command.symDSimpFieldMaxSteps";
    K_REGISTER_SYM_DSIMP = "Lean.Parser.Command.registerSymDSimp";
    K_IDENT = "ident";
    K_NUM = "num";
}

/// `tk :=%$colonEqTk rhs`: a field assignment.
fn field_assignment(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let colon_eq_tk = fmt(m, arg(stx, 1))?;
    let rhs = fmt(m, arg(stx, 2))?;
    Ok(l::assignment_declaration(tk, colon_eq_tk, rhs, false))
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Sym.DSimp.andThen",
    decl = "Lean.Fmt.fmtSymDSimprocAndThen",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/DSimp/DSimprocDSL.lean:18"
)]
#[lean_obj::lean_export(
    "Lean.Fmt.fmtSymDSimprocAndThen",
    module = "Lean.Fmt.Formatters.Init.Sym.DSimp.DSimprocDSL"
)]
pub fn fmt_sym_d_simproc_and_then() -> InfixOperation {
    infix_operation(false, Some((60, 61, 60)))
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Sym.DSimp.orElse",
    decl = "Lean.Fmt.fmtSymDSimprocOrElse",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/DSimp/DSimprocDSL.lean:24"
)]
#[lean_obj::lean_export(
    "Lean.Fmt.fmtSymDSimprocOrElse",
    module = "Lean.Fmt.Formatters.Init.Sym.DSimp.DSimprocDSL"
)]
pub fn fmt_sym_d_simproc_or_else() -> InfixOperation {
    infix_operation(false, Some((20, 21, 20)))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Sym.DSimp.rewriteInline",
    decl = "Lean.Fmt.fmtSymDSimpRewriteInline",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/DSimp/DSimprocDSL.lean:30"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymDSimpRewriteInline", boxed)]
pub fn fmt_sym_d_simp_rewrite_inline(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REWRITE_INLINE.get()))?;
        let rewrite_tk = fmt(m, arg(&stx, 0))?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let thms = fmt_tsep_array(m, &args(&arg(&stx, 2)))?;
        let rb_tk = fmt(m, arg(&stx, 3))?;
        let thms = l::collection(lb_tk, ",", thms, rb_tk, l::ArrayLitFormat::default());
        Ok(l::blocks(
            &[rewrite_tk.into(), thms.into()],
            l::BlocksFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Sym.DSimp.dsimprocParen",
    decl = "Lean.Fmt.fmtSymDSimprocParen",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/DSimp/DSimprocDSL.lean:41"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymDSimprocParen", boxed)]
pub fn fmt_sym_d_simproc_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DSIMPROC_PAREN.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let dsimproc = fmt(m, arg(&stx, 1))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::parens(lb_tk, dsimproc, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.symDSimpFieldPre",
    decl = "Lean.Fmt.fmtSymDSimpFieldPre",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/DSimp/DSimprocDSL.lean:50"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymDSimpFieldPre", boxed)]
pub fn fmt_sym_d_simp_field_pre(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FIELD_PRE.get()))?;
        field_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.symDSimpFieldPost",
    decl = "Lean.Fmt.fmtSymDSimpFieldPost",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/DSimp/DSimprocDSL.lean:59"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymDSimpFieldPost", boxed)]
pub fn fmt_sym_d_simp_field_post(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FIELD_POST.get()))?;
        field_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.symDSimpFieldMaxSteps",
    decl = "Lean.Fmt.fmtSymDSimpFieldMaxSteps",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/DSimp/DSimprocDSL.lean:68"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymDSimpFieldMaxSteps", boxed)]
pub fn fmt_sym_d_simp_field_max_steps(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FIELD_MAX_STEPS.get()))?;
        check(is_of_kind(&arg(&stx, 2), K_NUM.get()))?;
        field_assignment(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.registerSymDSimp",
    decl = "Lean.Fmt.fmtRegisterSymDSimp",
    lean_src = "Lean/Fmt/Formatters/Init/Sym/DSimp/DSimprocDSL.lean:77"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRegisterSymDSimp", boxed)]
pub fn fmt_register_sym_d_simp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REGISTER_SYM_DSIMP.get()))?;
        let decl_id = arg_of(&stx, 1, K_IDENT.get())?;
        let register_sym_d_simp_tk = fmt(m, arg(&stx, 0))?;
        let decl_id = fmt(m, decl_id)?;
        let where_tk = fmt(m, arg(&stx, 2))?;
        let fields = fmt_array(m, &args(&arg(&stx, 3)))?;
        let signature = l::pseudo_application(
            &[register_sym_d_simp_tk, decl_id],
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
