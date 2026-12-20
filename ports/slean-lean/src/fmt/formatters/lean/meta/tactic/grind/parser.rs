//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_IS_VALUE = "Lean.Parser.Command.GrindCnstr.isValue";
    K_IS_STRICT_VALUE = "Lean.Parser.Command.GrindCnstr.isStrictValue";
    K_NOT_VALUE = "Lean.Parser.Command.GrindCnstr.notValue";
    K_NOT_STRICT_VALUE = "Lean.Parser.Command.GrindCnstr.notStrictValue";
    K_IS_GROUND = "Lean.Parser.Command.GrindCnstr.isGround";
    K_SIZE_LT = "Lean.Parser.Command.GrindCnstr.sizeLt";
    K_DEPTH_LT = "Lean.Parser.Command.GrindCnstr.depthLt";
    K_GEN_LT = "Lean.Parser.Command.GrindCnstr.genLt";
    K_MAX_INSTS = "Lean.Parser.Command.GrindCnstr.maxInsts";
    K_GUARD = "Lean.Parser.Command.GrindCnstr.guard";
    K_CHECK = "Lean.Parser.Command.GrindCnstr.check";
    K_NOT_DEF_EQ = "Lean.Parser.Command.GrindCnstr.notDefEq";
    K_DEF_EQ = "Lean.Parser.Command.GrindCnstr.defEq";
    K_GRIND_PATTERN = "Lean.Parser.Command.grindPattern";
    K_GRIND_PATTERN_CNSTRS = "Lean.Parser.Command.grindPatternCnstrs";
    K_INIT_GRIND_NORM = "Lean.Parser.Command.initGrindNorm";
    K_ATTR_KIND = "Lean.Parser.Term.attrKind";
    K_IDENT = "ident";
    K_NUM = "num";
}

/// The plain pseudo-application layout.
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

/// `fmtGrindIdentCnstr`
pub fn fmt_grind_ident_cnstr(
    m: &mut FmtM<'_>,
    tk: Syntax,
    id: Syntax,
    _semi_tk: Option<Syntax>,
) -> R<TaggedDoc> {
    let tk = fmt(m, tk)?;
    let id = fmt(m, id)?;
    Ok(pseudo_app(&[tk, id]))
}

/// `fmtGrindIdentLtCnstr`
pub fn fmt_grind_ident_lt_cnstr(
    m: &mut FmtM<'_>,
    tk: Syntax,
    id: Syntax,
    lt_tk: Syntax,
    n: Syntax,
    _semi_tk: Option<Syntax>,
) -> R<TaggedDoc> {
    let tk = fmt(m, tk)?;
    let id = fmt(m, id)?;
    let lhs = pseudo_app(&[tk, id]);
    let lt_tk = fmt(m, lt_tk)?;
    let n = fmt(m, n)?;
    Ok(l::infix_operator(
        &[lhs, lt_tk, n],
        l::InfixOperatorFormat::sparse(),
    ))
}

/// `fmtGrindLtCnstr`
pub fn fmt_grind_lt_cnstr(
    m: &mut FmtM<'_>,
    tk: Syntax,
    lt_tk: Syntax,
    n: Syntax,
    _semi_tk: Option<Syntax>,
) -> R<TaggedDoc> {
    let tk = fmt(m, tk)?;
    let lt_tk = fmt(m, lt_tk)?;
    let n = fmt(m, n)?;
    Ok(l::infix_operator(
        &[tk, lt_tk, n],
        l::InfixOperatorFormat::sparse(),
    ))
}

/// `fmtGrindTermCnstr`
pub fn fmt_grind_term_cnstr(
    m: &mut FmtM<'_>,
    tk: Syntax,
    t: Syntax,
    _semi_tk: Option<Syntax>,
) -> R<TaggedDoc> {
    let tk = fmt(m, tk)?;
    let t = fmt(m, t)?;
    Ok(pseudo_app(&[tk, t]))
}

/// `fmtGrindEqCnstr`
pub fn fmt_grind_eq_cnstr(
    m: &mut FmtM<'_>,
    id: Syntax,
    eq_tk: Syntax,
    rhs: Syntax,
    _semi_tk: Option<Syntax>,
) -> R<TaggedDoc> {
    let id = fmt(m, id)?;
    let eq_tk = fmt(m, eq_tk)?;
    let rhs = fmt(m, rhs)?;
    Ok(l::infix_operator(
        &[id, eq_tk, rhs],
        l::InfixOperatorFormat::sparse(),
    ))
}

/// `tk $id:ident $[;%$semiTk?]?`, after its kind check.
fn ident_cnstr(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let id = arg_of(stx, 1, K_IDENT.get())?;
    let semi_tk = opt_of(stx, 2, None)?;
    fmt_grind_ident_cnstr(m, arg(stx, 0), id, semi_tk)
}

/// `tk $id:ident <%$ltTk $n:num $[;%$semiTk?]?`, after its kind check.
fn ident_lt_cnstr(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let id = arg_of(stx, 1, K_IDENT.get())?;
    let n = arg_of(stx, 3, K_NUM.get())?;
    let semi_tk = opt_of(stx, 4, None)?;
    fmt_grind_ident_lt_cnstr(m, arg(stx, 0), id, arg(stx, 2), n, semi_tk)
}

/// `tk <%$ltTk $n:num $[;%$semiTk?]?`, after its kind check.
fn lt_cnstr(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let n = arg_of(stx, 2, K_NUM.get())?;
    let semi_tk = opt_of(stx, 3, None)?;
    fmt_grind_lt_cnstr(m, arg(stx, 0), arg(stx, 1), n, semi_tk)
}

/// `tk $t:term $[;%$semiTk?]?`, after its kind check.
fn term_cnstr(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let semi_tk = opt_of(stx, 2, None)?;
    fmt_grind_term_cnstr(m, arg(stx, 0), arg(stx, 1), semi_tk)
}

/// `$id:ident eq%$eqTk $t:term $[;%$semiTk?]?`, after its kind check.
fn eq_cnstr(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let id = arg_of(stx, 0, K_IDENT.get())?;
    let semi_tk = opt_of(stx, 3, None)?;
    fmt_grind_eq_cnstr(m, id, arg(stx, 1), arg(stx, 2), semi_tk)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.isValue",
    decl = "Lean.Fmt.fmtGrindIsValue",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:58"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindIsValue", boxed)]
pub fn fmt_grind_is_value(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_IS_VALUE.get()))?;
        ident_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.isStrictValue",
    decl = "Lean.Fmt.fmtGrindIsStrictValue",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:64"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindIsStrictValue", boxed)]
pub fn fmt_grind_is_strict_value(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_IS_STRICT_VALUE.get()))?;
        ident_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.notValue",
    decl = "Lean.Fmt.fmtGrindNotValue",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:70"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindNotValue", boxed)]
pub fn fmt_grind_not_value(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NOT_VALUE.get()))?;
        ident_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.notStrictValue",
    decl = "Lean.Fmt.fmtGrindNotStrictValue",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:76"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindNotStrictValue", boxed)]
pub fn fmt_grind_not_strict_value(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NOT_STRICT_VALUE.get()))?;
        ident_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.isGround",
    decl = "Lean.Fmt.fmtGrindIsGround",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:82"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindIsGround", boxed)]
pub fn fmt_grind_is_ground(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_IS_GROUND.get()))?;
        ident_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.sizeLt",
    decl = "Lean.Fmt.fmtGrindSizeLt",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:88"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindSizeLt", boxed)]
pub fn fmt_grind_size_lt(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIZE_LT.get()))?;
        ident_lt_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.depthLt",
    decl = "Lean.Fmt.fmtGrindDepthLt",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:94"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindDepthLt", boxed)]
pub fn fmt_grind_depth_lt(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DEPTH_LT.get()))?;
        ident_lt_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.genLt",
    decl = "Lean.Fmt.fmtGrindGenLt",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:100"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindGenLt", boxed)]
pub fn fmt_grind_gen_lt(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GEN_LT.get()))?;
        lt_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.maxInsts",
    decl = "Lean.Fmt.fmtGrindMaxInsts",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:106"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindMaxInsts", boxed)]
pub fn fmt_grind_max_insts(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MAX_INSTS.get()))?;
        lt_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.guard",
    decl = "Lean.Fmt.fmtGrindGuard",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:112"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindGuard", boxed)]
pub fn fmt_grind_guard(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GUARD.get()))?;
        term_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.check",
    decl = "Lean.Fmt.fmtGrindCheck",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:118"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindCheck", boxed)]
pub fn fmt_grind_check(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CHECK.get()))?;
        term_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.notDefEq",
    decl = "Lean.Fmt.fmtGrindNotDefEq",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:124"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindNotDefEq", boxed)]
pub fn fmt_grind_not_def_eq(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NOT_DEF_EQ.get()))?;
        eq_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.GrindCnstr.defEq",
    decl = "Lean.Fmt.fmtGrindDefEq",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:130"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindDefEq", boxed)]
pub fn fmt_grind_def_eq(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DEF_EQ.get()))?;
        eq_cnstr(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.grindPattern",
    decl = "Lean.Fmt.fmtGrindPattern",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:136"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindPattern", boxed)]
pub fn fmt_grind_pattern(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_PATTERN.get()))?;
        let attr_kind = arg_of(&stx, 0, K_ATTR_KIND.get())?;
        let (lb_tk, pat_name, rb_tk) = match opt_group(&stx, 2, 3)? {
            Some(g) => (
                Some(arg(&g, 0)),
                Some(arg_of(&g, 1, K_IDENT.get())?),
                Some(arg(&g, 2)),
            ),
            None => (None, None, None),
        };
        let decl_name = arg_of(&stx, 3, K_IDENT.get())?;
        // `$[where%$whereTk? $cnstrs?*]?` is an optional `grindPatternCnstrs` node.
        let (where_tk, cnstrs) = match opt_group(&stx, 6, 1)? {
            Some(g) => {
                let c = arg_of(&g, 0, K_GRIND_PATTERN_CNSTRS.get())?;
                (Some(arg(&c, 0)), Some(args(&arg(&c, 1))))
            }
            None => (None, None),
        };
        let attr_kind = fmt(m, attr_kind)?;
        let grind_pattern_tk = fmt(m, arg(&stx, 1))?;
        let lb_tk = fmt_opt(m, lb_tk)?;
        let pat_name = fmt_opt(m, pat_name)?;
        let rb_tk = fmt_opt(m, rb_tk)?;
        let arrow_tk = fmt(m, arg(&stx, 4))?;
        let patterns = fmt_tsep_array(m, &args(&arg(&stx, 5)))?;
        let where_tk = fmt_opt(m, where_tk)?;
        let cnstrs = fmt_array(m, &cnstrs.unwrap_or_default())?;
        let tks = l::spaced_atomic(&[attr_kind, grind_pattern_tk]);
        let pat_name_group = l::bracketed(lb_tk, pat_name, rb_tk, l::BracketFormat::dense());
        let decl_name = fmt(m, decl_name)?;
        let header = l::blocks(
            &[tks.into(), pat_name_group.into(), decl_name.into()],
            l::BlocksFormat::default(),
        );
        let patterns = l::sep_fill(",", patterns);
        let main_decl = l::assignment_declaration(header, arrow_tk, patterns, false);
        let cnstrs = l::lines(&cnstrs);
        Ok(l::where_declaration(main_decl, where_tk, cnstrs))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.initGrindNorm",
    decl = "Lean.Fmt.fmtInitGrindNorm",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Grind/Parser.lean:161"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInitGrindNorm", boxed)]
pub fn fmt_init_grind_norm(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INIT_GRIND_NORM.get()))?;
        let init_grind_norm_tk = fmt(m, arg(&stx, 0))?;
        let pre_theorems = fmt_array(m, &args(&arg(&stx, 1)))?;
        let pipe_tk = fmt(m, arg(&stx, 2))?;
        let post_theorems = fmt_array(m, &args(&arg(&stx, 3)))?;
        let mut terms = vec![init_grind_norm_tk];
        terms.extend(pre_theorems);
        terms.push(pipe_tk);
        terms.extend(post_theorems);
        Ok(p::nested(l::horizontal_or_vertical(&terms, true)))
    })
}
