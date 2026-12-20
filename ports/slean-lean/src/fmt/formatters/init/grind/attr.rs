//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Grind/Attr.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_GRIND_EQ = "Lean.Parser.Attr.grindEq";
    K_GRIND_EQ_RHS = "Lean.Parser.Attr.grindEqRhs";
    K_GRIND_EQ_BOTH = "Lean.Parser.Attr.grindEqBoth";
    K_GRIND_CASES_EAGER = "Lean.Parser.Attr.grindCasesEager";
    K_GRIND_HOM_FALLBACK = "Lean.Parser.Attr.grindHomFallback";
    K_GRIND_SYM = "Lean.Parser.Attr.grindSym";
    K_GRIND_MOD = "Lean.Parser.Attr.grindMod";
    K_GRIND = "Lean.Parser.Attr.grind";
    K_GRIND_BANG = "Lean.Parser.Attr.grind!";
    K_GRIND_QUESTION = "Lean.Parser.Attr.grind?";
    K_GRIND_BANG_QUESTION = "Lean.Parser.Attr.grind!?";
    K_LIA = "Lean.Parser.Attr.lia";
    K_LIA_BANG = "Lean.Parser.Attr.lia!";
    K_LIA_QUESTION = "Lean.Parser.Attr.lia?";
    K_LIA_BANG_QUESTION = "Lean.Parser.Attr.lia!?";
    K_GRIND_GEN = "Lean.Parser.Attr.grindGen";
}

/// `$[$gen?:grindGen]?` at argument `i`, after the atoms before it.
fn grind_gen(stx: &Syntax, i: usize) -> R<Option<Syntax>> {
    opt_of(stx, i, Some(K_GRIND_GEN.get()))
}

/// `tk $[$mod?:grindMod]?`: the keyword applied to the optional modifier.
fn keyword_with_mod(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let mod_ = opt_of(stx, 1, Some(K_GRIND_MOD.get()))?;
    let tk = fmt(m, arg(stx, 0))?;
    let mod_ = fmt_opt(m, mod_)?;
    Ok(l::pseudo_application(
        &[tk, mod_],
        l::PseudoApplicationFormat::default(),
    ))
}

/// `tk₁ tk₂`: two keywords separated by a space.
fn two_keywords(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk1 = fmt(m, arg(stx, 0))?;
    let tk2 = fmt(m, arg(stx, 1))?;
    Ok(l::spaced_atomic(&[tk1, tk2]))
}

/// The first argument of the null node `stx`, if any (`stx.getArgs[0]?`).
fn first_arg(stx: &Syntax) -> Option<Syntax> {
    args(stx).into_iter().next()
}

/// `fmtGrindBwd` and `fmtGrindDef`: an atomic operator applied to its optional `grindGen`.
fn operator_with_gen(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let op = fmt_atomic(m, p::get_stx_arg_bang(stx, 0)?)?;
    let gen_ = fmt_opt(m, first_arg(&p::get_stx_arg_bang(stx, 1)?))?;
    Ok(l::prefix_operator(
        op,
        gen_,
        l::PrefixOperatorFormat::WithSpacing,
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grindEq",
    decl = "Lean.Fmt.fmtGrindEq",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindEq", boxed)]
pub fn fmt_grind_eq(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_EQ.get()))?;
        let gen_ = grind_gen(&stx, 1)?;
        let eq_tk = fmt(m, arg(&stx, 0))?;
        let gen_ = fmt_opt(m, gen_)?;
        Ok(l::prefix_operator(
            eq_tk,
            gen_,
            l::PrefixOperatorFormat::WithSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grindEqRhs",
    decl = "Lean.Fmt.fmtGrindEqRhs",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:26"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindEqRhs", boxed)]
pub fn fmt_grind_eq_rhs(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_EQ_RHS.get()))?;
        let gen_ = grind_gen(&stx, 2)?;
        let eq_tk = fmt(m, arg(&stx, 0))?;
        let under_tk = fmt(m, arg(&stx, 1))?;
        let gen_ = fmt_opt(m, gen_)?;
        let op = l::atomic(&[eq_tk, under_tk]);
        Ok(l::prefix_operator(
            op,
            gen_,
            l::PrefixOperatorFormat::WithSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grindEqBoth",
    decl = "Lean.Fmt.fmtGrindEqBoth",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:36"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindEqBoth", boxed)]
pub fn fmt_grind_eq_both(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_EQ_BOTH.get()))?;
        let gen_ = grind_gen(&stx, 3)?;
        let u1 = fmt(m, arg(&stx, 0))?;
        let eq_tk = fmt(m, arg(&stx, 1))?;
        let u2 = fmt(m, arg(&stx, 2))?;
        let gen_ = fmt_opt(m, gen_)?;
        let op = l::atomic(&[u1, eq_tk, u2]);
        Ok(l::prefix_operator(
            op,
            gen_,
            l::PrefixOperatorFormat::WithSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grindEqBwd",
    decl = "Lean.Fmt.fmtGrindEqBwd",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:47"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindEqBwd", boxed)]
pub fn fmt_grind_eq_bwd(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let grp = p::get_stx_arg_bang(&p::get_stx_arg_bang(stx, 0)?, 0)?;
        let arrow_tk = fmt(m, p::get_stx_arg_bang(&grp, 0)?)?;
        let eq_tk = fmt(m, p::get_stx_arg_bang(&grp, 1)?)?;
        Ok(l::atomic(&[arrow_tk, eq_tk]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grindBwd",
    decl = "Lean.Fmt.fmtGrindBwd",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:54"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindBwd", boxed)]
pub fn fmt_grind_bwd(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| operator_with_gen(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grindDef",
    decl = "Lean.Fmt.fmtGrindDef",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:60"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindDef", boxed)]
pub fn fmt_grind_def(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| operator_with_gen(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grindCasesEager",
    decl = "Lean.Fmt.fmtGrindCasesEager",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:66"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindCasesEager", boxed)]
pub fn fmt_grind_cases_eager(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_CASES_EAGER.get()))?;
        two_keywords(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grindHomFallback",
    decl = "Lean.Fmt.fmtGrindHomFallback",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:74"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindHomFallback", boxed)]
pub fn fmt_grind_hom_fallback(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_HOM_FALLBACK.get()))?;
        two_keywords(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grindNorm",
    decl = "Lean.Fmt.fmtGrindNorm",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:82"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindNorm", boxed)]
pub fn fmt_grind_norm(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let norm_tk = fmt(m, p::get_stx_arg_bang(stx, 0)?)?;
        let pre_post = fmt_opt(m, first_arg(&p::get_stx_arg_bang(stx, 1)?))?;
        let arrow = match first_arg(&p::get_stx_arg_bang(stx, 2)?) {
            Some(arrow) => fmt_atomic(m, arrow)?,
            None => p::empty(),
        };
        Ok(l::spaced_atomic(&[norm_tk, pre_post, arrow]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grindSym",
    decl = "Lean.Fmt.fmtGrindSym",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:92"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindSym", boxed)]
pub fn fmt_grind_sym(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_SYM.get()))?;
        let symbol_tk = fmt(m, arg(&stx, 0))?;
        let p = fmt(m, arg(&stx, 1))?;
        Ok(l::pseudo_application(
            &[symbol_tk, p],
            l::PseudoApplicationFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grindMod",
    decl = "Lean.Fmt.fmtGrindMod",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:100"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindMod", boxed)]
pub fn fmt_grind_mod(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_MOD.get()))?;
        fmt(m, arg(&stx, 0))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grind",
    decl = "Lean.Fmt.fmtGrindAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:105"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindAttr", boxed)]
pub fn fmt_grind_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND.get()))?;
        keyword_with_mod(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grind!",
    decl = "Lean.Fmt.fmtGrindBangAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:113"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindBangAttr", boxed)]
pub fn fmt_grind_bang_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_BANG.get()))?;
        keyword_with_mod(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grind?",
    decl = "Lean.Fmt.fmtGrindQuestionAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:121"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindQuestionAttr", boxed)]
pub fn fmt_grind_question_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_QUESTION.get()))?;
        keyword_with_mod(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.grind!?",
    decl = "Lean.Fmt.fmtGrindBangQuestionAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:129"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindBangQuestionAttr", boxed)]
pub fn fmt_grind_bang_question_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_BANG_QUESTION.get()))?;
        keyword_with_mod(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.lia",
    decl = "Lean.Fmt.fmtLiaAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:137"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLiaAttr", boxed)]
pub fn fmt_lia_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LIA.get()))?;
        keyword_with_mod(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.lia!",
    decl = "Lean.Fmt.fmtLiaBangAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:145"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLiaBangAttr", boxed)]
pub fn fmt_lia_bang_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LIA_BANG.get()))?;
        keyword_with_mod(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.lia?",
    decl = "Lean.Fmt.fmtLiaQuestionAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:153"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLiaQuestionAttr", boxed)]
pub fn fmt_lia_question_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LIA_QUESTION.get()))?;
        keyword_with_mod(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.lia!?",
    decl = "Lean.Fmt.fmtLiaBangQuestionAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Attr.lean:161"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLiaBangQuestionAttr", boxed)]
pub fn fmt_lia_bang_question_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LIA_BANG_QUESTION.get()))?;
        keyword_with_mod(m, &stx)
    })
}
