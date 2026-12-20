//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Grind/Interactive.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::basic::fmt_tsep_array_with;
use crate::fmt::common_formatters::{
    fmt_named_argument_term_q, fmt_rw_like, fmt_seq, fmt_simp_like_with_generic_config,
    tactic_opt_config_items,
};
use crate::fmt::formatters::init::tactics::{fmt_case_declaration, fmt_next_like};
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_ANCHOR = "Lean.Parser.Tactic.anchor";
    K_GRIND_LEMMA = "Lean.Parser.Tactic.grindLemma";
    K_GRIND_LEMMA_MIN = "Lean.Parser.Tactic.grindLemmaMin";
    K_GRIND_ERASE = "Lean.Parser.Tactic.grindErase";
    K_THM_NS = "Lean.Parser.Tactic.Grind.thmNs";
    K_FILTER_IDENT = "Lean.Parser.Tactic.Grind.grind_filter_";
    K_FILTER_GEN_LT = "Lean.Parser.Tactic.Grind.grind_filterGen<_";
    K_FILTER_GEN_EQ = "Lean.Parser.Tactic.Grind.grind_filterGen=_";
    K_FILTER_GEN_NE = "Lean.Parser.Tactic.Grind.grind_filterGen!=_";
    K_FILTER_GEN_LE = "Lean.Parser.Tactic.Grind.grind_filterGen≤_";
    K_FILTER_GEN_LE_ASCII = "Lean.Parser.Tactic.Grind.grind_filterGen<=_";
    K_FILTER_GEN_GT = "Lean.Parser.Tactic.Grind.grind_filterGen>_";
    K_FILTER_GEN_GE = "Lean.Parser.Tactic.Grind.grind_filterGen≥_";
    K_FILTER_GEN_GE_ASCII = "Lean.Parser.Tactic.Grind.grind_filterGen>=_";
    K_FILTER_PAREN = "Lean.Parser.Tactic.Grind.grind_filter(_)";
    K_FILTER_AND = "Lean.Parser.Tactic.Grind.grind_filter_&&_";
    K_FILTER_OR = "Lean.Parser.Tactic.Grind.grind_filter_||_";
    K_FILTER_NOT = "Lean.Parser.Tactic.Grind.grind_filter!_";
    K_GRIND_FILTER = "Lean.Parser.Tactic.Grind.grindFilter";
    K_REF_ANCHOR = "Lean.Parser.Tactic.Grind.grind_ref_";
    K_REF_ANCHOR_ORD = "Lean.Parser.Tactic.Grind.grind_ref__/__";
    K_REF_TERM = "Lean.Parser.Tactic.Grind.grind_ref__1";
    K_GRIND_STEP = "Lean.Parser.Tactic.Grind.grindStep";
    K_GRIND_SEQ1_INDENTED = "Lean.Parser.Tactic.Grind.grindSeq1Indented";
    K_GRIND_SEQ_BRACKETED = "Lean.Parser.Tactic.Grind.grindSeqBracketed";
    K_GRIND_SEQ = "Lean.Parser.Tactic.Grind.grindSeq";
    K_SHOW_ASSERTED = "Lean.Parser.Tactic.Grind.showAsserted";
    K_SHOW_TRUE = "Lean.Parser.Tactic.Grind.showTrue";
    K_SHOW_FALSE = "Lean.Parser.Tactic.Grind.showFalse";
    K_SHOW_EQCS = "Lean.Parser.Tactic.Grind.showEqcs";
    K_SHOW_CASES = "Lean.Parser.Tactic.Grind.showCases";
    K_SHOW_STATE = "Lean.Parser.Tactic.Grind.showState";
    K_CASES_TRACE = "Lean.Parser.Tactic.Grind.casesTrace";
    K_SHOW_TERM = "Lean.Parser.Tactic.Grind.showTerm";
    K_CASES = "Lean.Parser.Tactic.Grind.cases";
    K_FAIL = "Lean.Parser.Tactic.Grind.fail";
    K_RENAME_I = "Lean.Parser.Tactic.Grind.renameI";
    K_SYM_APPLY = "Lean.Parser.Tactic.Grind.symApply";
    K_SYM_INTERNALIZE = "Lean.Parser.Tactic.Grind.symInternalize";
    K_EXACT = "Lean.Parser.Tactic.Grind.grindExact_";
    K_INSTANTIATE = "Lean.Parser.Tactic.Grind.instantiate";
    K_USE = "Lean.Parser.Tactic.Grind.use";
    K_FINISH = "Lean.Parser.Tactic.Grind.finish";
    K_FINISH_TRACE = "Lean.Parser.Tactic.Grind.finishTrace";
    K_HAVE = "Lean.Parser.Tactic.Grind.have";
    K_HAVE_SILENT = "Lean.Parser.Tactic.Grind.haveSilent";
    K_NESTED_TACTIC_CORE = "Lean.Parser.Tactic.Grind.nestedTacticCore";
    K_ALL_GOALS = "Lean.Parser.Tactic.Grind.allGoals";
    K_CASE = "Lean.Parser.Tactic.Grind.case";
    K_ANY_GOALS = "Lean.Parser.Tactic.Grind.anyGoals";
    K_FOCUS = "Lean.Parser.Tactic.Grind.focus";
    K_FAIL_IF_SUCCESS = "Lean.Parser.Tactic.Grind.failIfSuccess";
    K_TRY = "Lean.Parser.Tactic.Grind.grindTry_";
    K_REPEAT = "Lean.Parser.Tactic.Grind.grindRepeat_";
    K_NEXT = "Lean.Parser.Tactic.Grind.next";
    K_DOT = "Lean.Parser.Tactic.Grind.grind·_";
    K_FIRST = "Lean.Parser.Tactic.Grind.first";
    K_PAREN = "Lean.Parser.Tactic.Grind.paren";
    K_SET_OPTION = "Lean.Parser.Tactic.Grind.setOption";
    K_SET_CONFIG = "Lean.Parser.Tactic.Grind.setConfig";
    K_SYM_INTRO = "Lean.Parser.Tactic.Grind.symIntro";
    K_SYM_INTRO_LIGHT = "Lean.Parser.Tactic.Grind.symIntroLight";
    K_SYM_INTROS = "Lean.Parser.Tactic.Grind.symIntros";
    K_SYM_INTROS_LIGHT = "Lean.Parser.Tactic.Grind.symIntrosLight";
    K_SYM_SIMP = "Lean.Parser.Tactic.Grind.symSimp";
    K_SYM_DSIMP = "Lean.Parser.Tactic.Grind.symDSimp";
    K_SYM_RW = "Lean.Parser.Tactic.Grind.symRw";
    K_BV_NORMALIZE = "Lean.Parser.Tactic.Grind.bvNormalize";
    K_BV_DECIDE = "Lean.Parser.Tactic.Grind.bvDecide";
    K_BV_TRACE = "Lean.Parser.Tactic.Grind.bvTrace";
    K_BV_CHECK = "Lean.Parser.Tactic.Grind.bvCheck";
    K_BV_DECIDE_PUSH = "Lean.Parser.Tactic.Grind.bvDecidePush";
    K_GRIND_MOD = "Lean.Parser.Attr.grindMod";
    K_LET_DECL = "Lean.Parser.Term.letDecl";
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig";
    K_RW_RULE_SEQ = "Lean.Parser.Tactic.rwRuleSeq";
    K_BV_TYPES = "Lean.Parser.Tactic.bvTypes";
    K_HEXNUM = "hexnum";
    K_IDENT = "ident";
    K_NUM = "num";
    K_STR = "str";
    K_GROUP = "group";
    N_FMT_STAR_OR_IDENT = "fmtStarOrIdent";
}

/// The plain pseudo-application layout.
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

/// `#[head] ++ tail`.
fn prepend(head: TaggedDoc, tail: Vec<TaggedDoc>) -> Vec<TaggedDoc> {
    let mut terms = vec![head];
    terms.extend(tail);
    terms
}

/// `tk t`: the keyword applied to the syntax at argument 1.
fn keyword_applied(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let t = fmt(m, arg(stx, 1))?;
    Ok(pseudo_app(&[tk, t]))
}

/// `tk $[$x?:k]?`: the keyword applied to the optional syntax at argument 1, of kind `k`.
fn keyword_applied_to_opt(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    let x = opt_of(stx, 1, Some(k))?;
    let tk = fmt(m, arg(stx, 0))?;
    let x = fmt_opt(m, x)?;
    Ok(pseudo_app(&[tk, x]))
}

/// `tk $seq:grindSeq`: a keyword-prefixed grind sequence.
fn keyword_prefixed_seq(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let seq = arg_of(stx, 1, K_GRIND_SEQ.get())?;
    let tk = fmt(m, arg(stx, 0))?;
    let seq = fmt(m, seq)?;
    Ok(l::keyword_prefixed_seq(
        tk,
        seq,
        l::KeywordPrefixedSeqFormat::NonSticky,
    ))
}

/// `tk $f:grindFilter`: `fmtGrindKeywordFilter` of the pattern's parts.
fn keyword_filter(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let f = arg_of(stx, 1, K_GRIND_FILTER.get())?;
    fmt_grind_keyword_filter(m, arg(stx, 0), f)
}

/// `gen%$genTk op%$opTk $n:num`: `fmtGrindFilterGenCmp` of the pattern's parts.
fn filter_gen_cmp(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let n = arg_of(stx, 2, K_NUM.get())?;
    fmt_grind_filter_gen_cmp(m, arg(stx, 0), arg(stx, 1), n)
}

/// `a op%$opTk b`: a dense infix operation of two filters.
fn filter_binop(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let a = fmt(m, arg(stx, 0))?;
    let op_tk = fmt(m, arg(stx, 1))?;
    let b = fmt(m, arg(stx, 2))?;
    Ok(l::infix_operator(
        &[a, op_tk, b],
        l::InfixOperatorFormat::dense(),
    ))
}

/// `tk $[[%$lbTk? $thms?,* ]%$rbTk?]?` at argument `i`: its parts.
fn bracketed_thms(
    stx: &Syntax,
    i: usize,
) -> R<(Option<Syntax>, Option<Vec<Syntax>>, Option<Syntax>)> {
    Ok(match opt_group(stx, i, 3)? {
        Some(g) => (Some(arg(&g, 0)), Some(args(&arg(&g, 1))), Some(arg(&g, 2))),
        None => (None, None, None),
    })
}

/// `tk $cfgItems:configItem* $[only%$only?]? $[[%$lbTk? $args?:grindParam,* ]%$rbTk?]?`:
/// `fmtSimpLikeWithGenericConfig` of the pattern's parts.
fn finish_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let only = opt_of(stx, 2, None)?;
    let (lb_tk, args_, rb_tk) = bracketed_thms(stx, 3)?;
    fmt_simp_like_with_generic_config(
        m,
        &[arg(stx, 0)],
        &args(&arg(stx, 1)),
        None,
        only,
        lb_tk,
        args_,
        rb_tk,
        None,
    )
}

/// `tk $cfg:optConfig ...`: the keyword applied to the configuration items.
fn keyword_with_config(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let cfg = fmt_array(m, &tactic_opt_config_items(&arg(stx, 1))?)?;
    Ok(pseudo_app(&prepend(tk, cfg)))
}

/// The checks of `tk $cfg:optConfig $[$types?:bvTypes]?` after its kind: the optional types.
fn bv_checks(stx: &Syntax) -> R<Option<Syntax>> {
    check(is_of_kind(&arg(stx, 1), K_OPT_CONFIG.get()))?;
    opt_of(stx, 2, Some(K_BV_TYPES.get()))
}

/// `tk $cfg:optConfig $[$types?:bvTypes]?`, after its checks: the keyword applied to the
/// configuration items, then the optional types, as blocks.
fn bv_like(m: &mut FmtM<'_>, stx: &Syntax, types: Option<Syntax>) -> R<TaggedDoc> {
    let lhs = keyword_with_config(m, stx)?;
    let types = fmt_opt(m, types)?;
    Ok(l::blocks(
        &[lhs.into(), types.into()],
        l::BlocksFormat::default(),
    ))
}

/// The parts of `$[(%$lbTk? internalize%$intTk? :=%$ceqTk? $bVal? )%$rbTk?]?`.
type InternalizeArg = (
    Option<Syntax>,
    Option<Syntax>,
    Option<Syntax>,
    Option<Syntax>,
    Option<Syntax>,
);

/// The optional `(internalize := b)` argument at argument 1.
fn internalize_arg(stx: &Syntax) -> R<InternalizeArg> {
    Ok(match opt_group(stx, 1, 5)? {
        Some(g) => (
            Some(arg(&g, 0)),
            Some(arg(&g, 1)),
            Some(arg(&g, 2)),
            Some(arg(&g, 3)),
            Some(arg(&g, 4)),
        ),
        None => (None, None, None, None, None),
    })
}

/// `fmtNamedArgumentTerm?` of an `internalize` argument.
fn fmt_internalize_arg(m: &mut FmtM<'_>, a: InternalizeArg) -> R<TaggedDoc> {
    let (lb_tk, int_tk, ceq_tk, b_val, rb_tk) = a;
    // The `true`/`false` value is a `token.true`/`token.false` node; descend to its atom so we
    // don't recurse into a node without a formatter.
    let b_val = b_val.map(|b| arg(&b, 0));
    fmt_named_argument_term_q(m, lb_tk, int_tk, ceq_tk, b_val, rb_tk)
}

/// The `set_option`/`set_config` layout: `head in seq`, indented or dedented.
fn set_in_seq(head: TaggedDoc, in_tk: TaggedDoc, seq: TaggedDoc) -> TaggedDoc {
    let indented_variant = l::keyword_separated(
        head.clone(),
        in_tk.clone(),
        seq.clone(),
        l::KeywordSeparatedFormat {
            allow_flattening: false,
            nested_rhs: true,
        },
    );
    let dedented_variant = l::keyword_separated(
        head,
        in_tk,
        seq,
        l::KeywordSeparatedFormat {
            allow_flattening: false,
            nested_rhs: false,
        },
    );
    p::pseudo_dedented(indented_variant, dedented_variant)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.anchor",
    decl = "Lean.Fmt.fmtGrindAnchor",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:20"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindAnchor", boxed)]
pub fn fmt_grind_anchor(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ANCHOR.get()))?;
        let n = arg_of(&stx, 1, K_HEXNUM.get())?;
        let hash_tk = fmt(m, arg(&stx, 0))?;
        // `hexnum` is formatted by `fmtHexnum` (`Formatters/Lean/Parser/Extra.lean`).
        let n = fmt(m, n)?;
        Ok(l::atomic(&[hash_tk, n]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.grindLemma",
    decl = "Lean.Fmt.fmtGrindLemma",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:31"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindLemma", boxed)]
pub fn fmt_grind_lemma(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_LEMMA.get()))?;
        let mod_ = opt_of(&stx, 0, Some(K_GRIND_MOD.get()))?;
        let mod_ = fmt_opt(m, mod_)?;
        let t = fmt(m, arg(&stx, 1))?;
        Ok(pseudo_app(&[mod_, t]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.grindLemmaMin",
    decl = "Lean.Fmt.fmtGrindLemmaMin",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:39"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindLemmaMin", boxed)]
pub fn fmt_grind_lemma_min(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_LEMMA_MIN.get()))?;
        let mod_ = opt_of(&stx, 1, Some(K_GRIND_MOD.get()))?;
        let bang_tk = fmt(m, arg(&stx, 0))?;
        let mod_ = fmt_opt(m, mod_)?;
        let t = fmt(m, arg(&stx, 2))?;
        let term_with_mod = pseudo_app(&[mod_, t]);
        Ok(l::prefix_operator(
            bang_tk,
            term_with_mod,
            l::PrefixOperatorFormat::WithoutSpacingIfAtomic,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.grindErase",
    decl = "Lean.Fmt.fmtGrindErase",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:49"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindErase", boxed)]
pub fn fmt_grind_erase(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_ERASE.get()))?;
        let id = arg_of(&stx, 1, K_IDENT.get())?;
        let minus_tk = fmt(m, arg(&stx, 0))?;
        let id = fmt(m, id)?;
        Ok(l::atomic(&[minus_tk, id]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.grindParam",
    decl = "Lean.Fmt.fmtGrindParam",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:57"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindParam", boxed)]
pub fn fmt_grind_param(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let x = p::get_stx_arg_bang(stx, 0)?;
        fmt(m, x)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.thmNs",
    decl = "Lean.Fmt.fmtGrindThmNs",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:60"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindThmNs", boxed)]
pub fn fmt_grind_thm_ns(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_THM_NS.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.thm",
    decl = "Lean.Fmt.fmtGrindThm",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:68"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindThm", boxed)]
pub fn fmt_grind_thm(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let x = p::get_stx_arg_bang(stx, 0)?;
        fmt(m, x)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filter_",
    decl = "Lean.Fmt.fmtGrindFilterIdent",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:71"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterIdent", boxed)]
pub fn fmt_grind_filter_ident(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_IDENT.get()))?;
        let id = arg_of(&stx, 0, K_IDENT.get())?;
        fmt(m, id)
    })
}

/// `fmtGrindFilterGenCmp`
pub fn fmt_grind_filter_gen_cmp(
    m: &mut FmtM<'_>,
    gen_tk: Syntax,
    op_tk: Syntax,
    n: Syntax,
) -> R<TaggedDoc> {
    let gen_tk = fmt(m, gen_tk)?;
    let op_tk = fmt(m, op_tk)?;
    let n = fmt(m, n)?;
    Ok(l::infix_operator(
        &[gen_tk, op_tk, n],
        l::InfixOperatorFormat::dense(),
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filterGen<_",
    decl = "Lean.Fmt.fmtGrindFilterGenLt",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:82"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterGenLt", boxed)]
pub fn fmt_grind_filter_gen_lt(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_GEN_LT.get()))?;
        filter_gen_cmp(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filterGen=_",
    decl = "Lean.Fmt.fmtGrindFilterGenEq",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:87"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterGenEq", boxed)]
pub fn fmt_grind_filter_gen_eq(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_GEN_EQ.get()))?;
        filter_gen_cmp(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filterGen!=_",
    decl = "Lean.Fmt.fmtGrindFilterGenNe",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:92"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterGenNe", boxed)]
pub fn fmt_grind_filter_gen_ne(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_GEN_NE.get()))?;
        filter_gen_cmp(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filterGen≤_",
    decl = "Lean.Fmt.fmtGrindFilterGenLe",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:97"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterGenLe", boxed)]
pub fn fmt_grind_filter_gen_le(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_GEN_LE.get()))?;
        filter_gen_cmp(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filterGen<=_",
    decl = "Lean.Fmt.fmtGrindFilterGenLeAscii",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:102"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterGenLeAscii", boxed)]
pub fn fmt_grind_filter_gen_le_ascii(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_GEN_LE_ASCII.get()))?;
        filter_gen_cmp(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filterGen>_",
    decl = "Lean.Fmt.fmtGrindFilterGenGt",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:107"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterGenGt", boxed)]
pub fn fmt_grind_filter_gen_gt(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_GEN_GT.get()))?;
        filter_gen_cmp(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filterGen≥_",
    decl = "Lean.Fmt.fmtGrindFilterGenGe",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:112"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterGenGe", boxed)]
pub fn fmt_grind_filter_gen_ge(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_GEN_GE.get()))?;
        filter_gen_cmp(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filterGen>=_",
    decl = "Lean.Fmt.fmtGrindFilterGenGeAscii",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:117"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterGenGeAscii", boxed)]
pub fn fmt_grind_filter_gen_ge_ascii(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_GEN_GE_ASCII.get()))?;
        filter_gen_cmp(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filter(_)",
    decl = "Lean.Fmt.fmtGrindFilterParen",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:122"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterParen", boxed)]
pub fn fmt_grind_filter_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_PAREN.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let f = fmt(m, arg(&stx, 1))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::parens(lb_tk, f, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filter_&&_",
    decl = "Lean.Fmt.fmtGrindFilterAnd",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:131"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterAnd", boxed)]
pub fn fmt_grind_filter_and(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_AND.get()))?;
        filter_binop(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filter_||_",
    decl = "Lean.Fmt.fmtGrindFilterOr",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:140"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterOr", boxed)]
pub fn fmt_grind_filter_or(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_OR.get()))?;
        filter_binop(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_filter!_",
    decl = "Lean.Fmt.fmtGrindFilterNot",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:149"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilterNot", boxed)]
pub fn fmt_grind_filter_not(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FILTER_NOT.get()))?;
        let bang_tk = fmt(m, arg(&stx, 0))?;
        let f = fmt(m, arg(&stx, 1))?;
        Ok(l::prefix_operator(
            bang_tk,
            f,
            l::PrefixOperatorFormat::WithoutSpacingIfAtomic,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grindFilter",
    decl = "Lean.Fmt.fmtGrindFilter",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:157"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFilter", boxed)]
pub fn fmt_grind_filter(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_FILTER.get()))?;
        let f = opt_of(&stx, 0, None)?;
        fmt_opt(m, f)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_ref_",
    decl = "Lean.Fmt.fmtGrindRefAnchor",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:162"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindRefAnchor", boxed)]
pub fn fmt_grind_ref_anchor(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REF_ANCHOR.get()))?;
        let a = arg_of(&stx, 0, K_ANCHOR.get())?;
        fmt(m, a)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_ref__/__",
    decl = "Lean.Fmt.fmtGrindRefAnchordOrd",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:167"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindRefAnchordOrd", boxed)]
pub fn fmt_grind_ref_anchord_ord(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REF_ANCHOR_ORD.get()))?;
        let a = fmt(m, arg(&stx, 0))?;
        let slash_tk = fmt(m, arg(&stx, 1))?;
        let n = fmt(m, arg(&stx, 2))?;
        Ok(l::atomic_infix_operator(&[a, slash_tk, n]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind_ref__1",
    decl = "Lean.Fmt.fmtGrindRefTerm",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:176"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindRefTerm", boxed)]
pub fn fmt_grind_ref_term(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REF_TERM.get()))?;
        fmt(m, arg(&stx, 0))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grindStep",
    decl = "Lean.Fmt.fmtGrindStep",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:181"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindStep", boxed)]
pub fn fmt_grind_step(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_STEP.get()))?;
        let (pipe_tk, f) = match opt_group(&stx, 1, 2)? {
            Some(g) => (Some(arg(&g, 0)), opt_of(&g, 1, None)?),
            None => (None, None),
        };
        let g = fmt(m, arg(&stx, 0))?;
        let pipe_tk = fmt_opt(m, pipe_tk)?;
        let f = fmt_opt(m, f)?;
        let filter = p::nested(l::soft_spaced_atomic(&[pipe_tk, f]));
        Ok(p::maybe_flattened(p::combine(vec![
            p::Component::with_sep_after(Some(g), p::Sep::wrapped(p::nl(), p::nested)),
            p::Component::some(filter),
        ])))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grindSeq1Indented",
    decl = "Lean.Fmt.fmtGrindSeq1Indented",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:194"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindSeq1Indented", boxed)]
pub fn fmt_grind_seq1_indented(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_SEQ1_INDENTED.get()))?;
        fmt_seq(m, ";", &args(&arg(&stx, 0)), None)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grindSeqBracketed",
    decl = "Lean.Fmt.fmtGrindSeqBracketed",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:199"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindSeqBracketed", boxed)]
pub fn fmt_grind_seq_bracketed(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_SEQ_BRACKETED.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let steps = fmt_seq(m, ";", &args(&arg(&stx, 1)), None)?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::bracketed(
            lb_tk,
            steps,
            rb_tk,
            l::BracketFormat::sparse(p::hard_nl()),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grindSeq",
    decl = "Lean.Fmt.fmtGrindSeq",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:211"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindSeq", boxed)]
pub fn fmt_grind_seq(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_SEQ.get()))?;
        let s = arg(&stx, 0);
        check(
            is_of_kind(&s, K_GRIND_SEQ1_INDENTED.get())
                || is_of_kind(&s, K_GRIND_SEQ_BRACKETED.get()),
        )?;
        fmt(m, s)
    })
}

/// `fmtGrindKeywordFilter`
pub fn fmt_grind_keyword_filter(m: &mut FmtM<'_>, tk: Syntax, f: Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, tk)?;
    let f = fmt(m, f)?;
    Ok(pseudo_app(&[tk, f]))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.showAsserted",
    decl = "Lean.Fmt.fmtGrindShowAsserted",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:223"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindShowAsserted", boxed)]
pub fn fmt_grind_show_asserted(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW_ASSERTED.get()))?;
        keyword_filter(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.showTrue",
    decl = "Lean.Fmt.fmtGrindShowTrue",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:228"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindShowTrue", boxed)]
pub fn fmt_grind_show_true(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW_TRUE.get()))?;
        keyword_filter(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.showFalse",
    decl = "Lean.Fmt.fmtGrindShowFalse",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:233"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindShowFalse", boxed)]
pub fn fmt_grind_show_false(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW_FALSE.get()))?;
        keyword_filter(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.showEqcs",
    decl = "Lean.Fmt.fmtGrindShowEqcs",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:238"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindShowEqcs", boxed)]
pub fn fmt_grind_show_eqcs(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW_EQCS.get()))?;
        keyword_filter(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.showCases",
    decl = "Lean.Fmt.fmtGrindShowCases",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:243"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindShowCases", boxed)]
pub fn fmt_grind_show_cases(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW_CASES.get()))?;
        keyword_filter(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.showState",
    decl = "Lean.Fmt.fmtGrindShowState",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:248"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindShowState", boxed)]
pub fn fmt_grind_show_state(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW_STATE.get()))?;
        keyword_filter(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.casesTrace",
    decl = "Lean.Fmt.fmtGrindCasesTrace",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:253"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindCasesTrace", boxed)]
pub fn fmt_grind_cases_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CASES_TRACE.get()))?;
        keyword_filter(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.showTerm",
    decl = "Lean.Fmt.fmtGrindShowTerm",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:258"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindShowTerm", boxed)]
pub fn fmt_grind_show_term(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW_TERM.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.cases",
    decl = "Lean.Fmt.fmtGrindTacticCases",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:266"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindTacticCases", boxed)]
pub fn fmt_grind_tactic_cases(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CASES.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.withAnnotateState",
    decl = "Lean.Fmt.fmtGrindWithAnnotateState",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:274"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindWithAnnotateState", boxed)]
pub fn fmt_grind_with_annotate_state(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let tk = p::get_stx_arg_bang(stx, 0)?;
        let raw = p::get_stx_arg_bang(stx, 1)?;
        let g = p::get_stx_arg_bang(stx, 2)?;
        let tk = fmt(m, tk)?;
        let raw = fmt(m, raw)?;
        let g = fmt(m, g)?;
        Ok(pseudo_app(&[tk, raw, g]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.fail",
    decl = "Lean.Fmt.fmtGrindFail",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:284"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFail", boxed)]
pub fn fmt_grind_fail(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FAIL.get()))?;
        keyword_applied_to_opt(m, &stx, K_STR.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.renameI",
    decl = "Lean.Fmt.fmtGrindRenameI",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:292"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindRenameI", boxed)]
pub fn fmt_grind_rename_i(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RENAME_I.get()))?;
        let tk = fmt(m, arg(&stx, 0))?;
        let args_ = fmt_array(m, &args(&arg(&stx, 1)))?;
        Ok(pseudo_app(&prepend(tk, args_)))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.symApply",
    decl = "Lean.Fmt.fmtGrindApply",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:300"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindApply", boxed)]
pub fn fmt_grind_apply(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYM_APPLY.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.symInternalize",
    decl = "Lean.Fmt.fmtGrindInternalize",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:308"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindInternalize", boxed)]
pub fn fmt_grind_internalize(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYM_INTERNALIZE.get()))?;
        keyword_applied_to_opt(m, &stx, K_NUM.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grindExact_",
    decl = "Lean.Fmt.fmtGrindExact",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:316"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindExact", boxed)]
pub fn fmt_grind_exact(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXACT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.instantiate",
    decl = "Lean.Fmt.fmtGrindInstantiate",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:324"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindInstantiate", boxed)]
pub fn fmt_grind_instantiate(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INSTANTIATE.get()))?;
        let only = opt_of(&stx, 1, None)?;
        let approx = opt_of(&stx, 2, None)?;
        let (lb_tk, thms, rb_tk) = bracketed_thms(&stx, 3)?;
        let tk = fmt(m, arg(&stx, 0))?;
        let only = fmt_opt(m, only)?;
        let approx = fmt_opt(m, approx)?;
        let lb_tk = fmt_opt(m, lb_tk)?;
        let thms = fmt_tsep_array(m, &thms.unwrap_or_default())?;
        let rb_tk = fmt_opt(m, rb_tk)?;
        let keywords = l::spaced_atomic(&[tk, only, approx]);
        let thms = l::collection(lb_tk, ",", thms, rb_tk, l::ArrayLitFormat::default());
        Ok(pseudo_app(&[keywords, thms]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.use",
    decl = "Lean.Fmt.fmtGrindUse",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:339"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindUse", boxed)]
pub fn fmt_grind_use(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_USE.get()))?;
        let tk = fmt(m, arg(&stx, 0))?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let thms = fmt_tsep_array(m, &args(&arg(&stx, 2)))?;
        let rb_tk = fmt(m, arg(&stx, 3))?;
        let thms = l::collection(lb_tk, ",", thms, rb_tk, l::ArrayLitFormat::default());
        Ok(pseudo_app(&[tk, thms]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.finish",
    decl = "Lean.Fmt.fmtGrindFinish",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:350"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFinish", boxed)]
pub fn fmt_grind_finish(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FINISH.get()))?;
        finish_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.finishTrace",
    decl = "Lean.Fmt.fmtGrindFinishTrace",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:356"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFinishTrace", boxed)]
pub fn fmt_grind_finish_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FINISH_TRACE.get()))?;
        finish_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.have",
    decl = "Lean.Fmt.fmtGrindHave",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:362"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindHave", boxed)]
pub fn fmt_grind_have(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_HAVE.get()))?;
        let decl = arg_of(&stx, 1, K_LET_DECL.get())?;
        let have_tk = fmt(m, arg(&stx, 0))?;
        let decl = fmt(m, decl)?;
        Ok(l::let_decl(
            have_tk,
            p::empty(),
            decl,
            l::LetTermFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.haveSilent",
    decl = "Lean.Fmt.fmtGrindHaveSilent",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:370"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindHaveSilent", boxed)]
pub fn fmt_grind_have_silent(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_HAVE_SILENT.get()))?;
        let id = opt_of(&stx, 1, Some(K_IDENT.get()))?;
        let have_tk = fmt(m, arg(&stx, 0))?;
        let id = fmt_opt(m, id)?;
        let colon_tk = fmt(m, arg(&stx, 2))?;
        let t = fmt(m, arg(&stx, 3))?;
        Ok(l::local_signature(&[have_tk, id], &[], colon_tk, t))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.nestedTacticCore",
    decl = "Lean.Fmt.fmtGrindNestedTacticCore",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:380"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindNestedTacticCore", boxed)]
pub fn fmt_grind_nested_tactic_core(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NESTED_TACTIC_CORE.get()))?;
        let tac = arg_of(&stx, 2, K_TACTIC_SEQ.get())?;
        let tactic_tk = fmt(m, arg(&stx, 0))?;
        let arrow_tk = fmt(m, arg(&stx, 1))?;
        let tac = fmt(m, tac)?;
        Ok(l::assignment_declaration(tactic_tk, arrow_tk, tac, false))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.allGoals",
    decl = "Lean.Fmt.fmtGrindAllGoals",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:389"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindAllGoals", boxed)]
pub fn fmt_grind_all_goals(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ALL_GOALS.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.case",
    decl = "Lean.Fmt.fmtGrindCase",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:397"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindCase", boxed)]
pub fn fmt_grind_case(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CASE.get()))?;
        let seq = arg_of(&stx, 3, K_GRIND_SEQ.get())?;
        fmt_case_declaration(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2), seq)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.anyGoals",
    decl = "Lean.Fmt.fmtGrindAnyGoals",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:403"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindAnyGoals", boxed)]
pub fn fmt_grind_any_goals(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ANY_GOALS.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.focus",
    decl = "Lean.Fmt.fmtGrindFocus",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:411"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFocus", boxed)]
pub fn fmt_grind_focus(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FOCUS.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.failIfSuccess",
    decl = "Lean.Fmt.fmtGrindFailIfSuccess",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:419"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFailIfSuccess", boxed)]
pub fn fmt_grind_fail_if_success(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FAIL_IF_SUCCESS.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grindTry_",
    decl = "Lean.Fmt.fmtGrindTry",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:427"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindTry", boxed)]
pub fn fmt_grind_try(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TRY.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grindRepeat_",
    decl = "Lean.Fmt.fmtGrindRepeat",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:435"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindRepeat", boxed)]
pub fn fmt_grind_repeat(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REPEAT.get()))?;
        keyword_prefixed_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.next",
    decl = "Lean.Fmt.fmtGrindNext",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:443"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindNext", boxed)]
pub fn fmt_grind_next(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NEXT.get()))?;
        let seq = arg_of(&stx, 3, K_GRIND_SEQ.get())?;
        fmt_next_like(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2), seq)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.grind·_",
    decl = "Lean.Fmt.fmtGrindDot",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:449"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindDot", boxed)]
pub fn fmt_grind_dot(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DOT.get()))?;
        let s = arg_of(&stx, 1, K_GRIND_SEQ.get())?;
        let dot_tk = fmt(m, arg(&stx, 0))?;
        let s = fmt(m, s)?;
        Ok(p::nested(l::soft_spaced_atomic(&[dot_tk, s])))
    })
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Tactic.Grind.grind_<;>_",
    decl = "Lean.Fmt.fmtGrindSeqFocus",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:457"
)]
#[lean_obj::lean_export(
    "Lean.Fmt.fmtGrindSeqFocus",
    module = "Lean.Fmt.Formatters.Init.Grind.Interactive"
)]
pub fn fmt_grind_seq_focus() -> InfixOperation {
    infix_operation(false, Some((1, 0, 2)))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.first",
    decl = "Lean.Fmt.fmtGrindFirst",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:463"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindFirst", boxed)]
pub fn fmt_grind_first(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FIRST.get()))?;
        let mut alts = Vec::new();
        for alt in args(&arg(&stx, 1)) {
            check(is_of_kind(&alt, K_GROUP.get()))?;
            let seq = arg_of(&alt, 1, K_GRIND_SEQ.get())?;
            alts.push((arg(&alt, 0), seq, arg(&alt, 2)));
        }
        let first_tk = fmt(m, arg(&stx, 0))?;
        let mut terms = vec![first_tk];
        for (lb_tk, seq, rb_tk) in alts {
            let lb_tk = fmt(m, lb_tk)?;
            let seq = fmt(m, seq)?;
            let rb_tk = fmt(m, rb_tk)?;
            terms.push(l::parens(lb_tk, seq, rb_tk));
        }
        Ok(p::nested(l::horizontal_or_vertical(&terms, true)))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.paren",
    decl = "Lean.Fmt.fmtGrindParen",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:476"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindParen", boxed)]
pub fn fmt_grind_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PAREN.get()))?;
        let seq = arg_of(&stx, 1, K_GRIND_SEQ.get())?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let seq = fmt(m, seq)?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::parenthesized_seq(lb_tk, seq, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.setOption",
    decl = "Lean.Fmt.fmtGrindSetOption",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:485"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindSetOption", boxed)]
pub fn fmt_grind_set_option(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SET_OPTION.get()))?;
        let id_head = arg_of(&stx, 1, K_IDENT.get())?;
        let (dot_tk, id_tail) = match opt_group(&stx, 2, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg_of(&g, 1, K_IDENT.get())?)),
            None => (None, None),
        };
        let seq = arg_of(&stx, 5, K_GRIND_SEQ.get())?;
        let set_option_tk = fmt(m, arg(&stx, 0))?;
        let id_head = fmt(m, id_head)?;
        let dot_tk = fmt_opt(m, dot_tk)?;
        let id_tail = fmt_opt(m, id_tail)?;
        let val = fmt(m, arg(&stx, 3))?;
        let in_tk = fmt(m, arg(&stx, 4))?;
        let seq = fmt(m, seq)?;
        let option_id = l::atomic(&[id_head, dot_tk, id_tail]);
        let set_option = pseudo_app(&[set_option_tk, option_id, val]);
        Ok(set_in_seq(set_option, in_tk, seq))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.setConfig",
    decl = "Lean.Fmt.fmtGrindSetConfig",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:505"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindSetConfig", boxed)]
pub fn fmt_grind_set_config(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SET_CONFIG.get()))?;
        let seq = arg_of(&stx, 3, K_GRIND_SEQ.get())?;
        let set_config_tk = fmt(m, arg(&stx, 0))?;
        let cfg_items = fmt_array(m, &args(&arg(&stx, 1)))?;
        let set_config = pseudo_app(&prepend(set_config_tk, cfg_items));
        let in_tk = fmt(m, arg(&stx, 2))?;
        let seq = fmt(m, seq)?;
        Ok(set_in_seq(set_config, in_tk, seq))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.symIntro",
    decl = "Lean.Fmt.fmtGrindSymIntro",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:520"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindSymIntro", boxed)]
pub fn fmt_grind_sym_intro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYM_INTRO.get()))?;
        let named_arg = internalize_arg(&stx)?;
        let intro_tk = fmt(m, arg(&stx, 0))?;
        let named_arg = fmt_internalize_arg(m, named_arg)?;
        let intro = pseudo_app(&[intro_tk, named_arg]);
        let ids = fmt_array(m, &args(&arg(&stx, 2)))?;
        Ok(pseudo_app(&prepend(intro, ids)))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.symIntroLight",
    decl = "Lean.Fmt.fmtGrindSymIntroLight",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:533"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindSymIntroLight", boxed)]
pub fn fmt_grind_sym_intro_light(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYM_INTRO_LIGHT.get()))?;
        let intro_tk = fmt(m, arg(&stx, 0))?;
        let tilde_tk = fmt(m, arg(&stx, 1))?;
        let head = l::atomic(&[intro_tk, tilde_tk]);
        let ids = fmt_array(m, &args(&arg(&stx, 2)))?;
        Ok(pseudo_app(&prepend(head, ids)))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.symIntros",
    decl = "Lean.Fmt.fmtGrindSymIntros",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:543"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindSymIntros", boxed)]
pub fn fmt_grind_sym_intros(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYM_INTROS.get()))?;
        let named_arg = internalize_arg(&stx)?;
        let intros_tk = fmt(m, arg(&stx, 0))?;
        let named_arg = fmt_internalize_arg(m, named_arg)?;
        Ok(pseudo_app(&[intros_tk, named_arg]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.symIntrosLight",
    decl = "Lean.Fmt.fmtGrindSymIntrosLight",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:553"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindSymIntrosLight", boxed)]
pub fn fmt_grind_sym_intros_light(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYM_INTROS_LIGHT.get()))?;
        let intros_tk = fmt(m, arg(&stx, 0))?;
        let tilde_tk = fmt(m, arg(&stx, 1))?;
        Ok(l::atomic(&[intros_tk, tilde_tk]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.symSimp",
    decl = "Lean.Fmt.fmtGrindSimp",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:561"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindSimp", boxed)]
pub fn fmt_grind_simp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYM_SIMP.get()))?;
        let variant = opt_of(&stx, 1, Some(K_IDENT.get()))?;
        let (lb_tk, thms, rb_tk) = bracketed_thms(&stx, 2)?;
        let simp_tk = fmt(m, arg(&stx, 0))?;
        let variant = fmt_opt(m, variant)?;
        let lb_tk = fmt_opt(m, lb_tk)?;
        let thms = fmt_tsep_array(m, &thms.unwrap_or_default())?;
        let rb_tk = fmt_opt(m, rb_tk)?;
        let thms = l::collection(lb_tk, ",", thms, rb_tk, l::ArrayLitFormat::default());
        Ok(pseudo_app(&[simp_tk, variant, thms]))
    })
}

/// `fmtGrindDSimp.fmtStarOrIdent`: an identifier, or the `*` atom.
fn fmt_star_or_ident(m: &mut FmtM<'_>, e: Syntax) -> R<TaggedDoc> {
    use lean_types::init::prelude::SyntaxView;
    if matches!(e.view(), SyntaxView::Ident { .. }) {
        fmt(m, e)
    } else {
        fmt_atomic(m, e)
    }
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.symDSimp",
    decl = "Lean.Fmt.fmtGrindDSimp",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:573"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindDSimp", boxed)]
pub fn fmt_grind_d_simp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYM_DSIMP.get()))?;
        let variant = opt_of(&stx, 1, Some(K_IDENT.get()))?;
        let (lb_tk, thms, rb_tk) = bracketed_thms(&stx, 2)?;
        let dsimp_tk = fmt(m, arg(&stx, 0))?;
        let variant = fmt_opt(m, variant)?;
        let lb_tk = fmt_opt(m, lb_tk)?;
        let thms = fmt_tsep_array_with(
            m,
            &fmt_star_or_ident,
            N_FMT_STAR_OR_IDENT.get().clone(),
            &thms.unwrap_or_default(),
        )?;
        let rb_tk = fmt_opt(m, rb_tk)?;
        let thms = l::collection(lb_tk, ",", thms, rb_tk, l::ArrayLitFormat::default());
        Ok(pseudo_app(&[dsimp_tk, variant, thms]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.symRw",
    decl = "Lean.Fmt.fmtGrindRw",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:586"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindRw", boxed)]
pub fn fmt_grind_rw(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYM_RW.get()))?;
        let rules = arg_of(&stx, 1, K_RW_RULE_SEQ.get())?;
        fmt_rw_like(m, arg(&stx, 0), None, rules, None)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.bvNormalize",
    decl = "Lean.Fmt.fmtGrindBvNormalize",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:591"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindBvNormalize", boxed)]
pub fn fmt_grind_bv_normalize(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BV_NORMALIZE.get()))?;
        let types = bv_checks(&stx)?;
        bv_like(m, &stx, types)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.bvDecide",
    decl = "Lean.Fmt.fmtGrindBvDecide",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:601"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindBvDecide", boxed)]
pub fn fmt_grind_bv_decide(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BV_DECIDE.get()))?;
        let types = bv_checks(&stx)?;
        bv_like(m, &stx, types)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.bvTrace",
    decl = "Lean.Fmt.fmtGrindBvTrace",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:611"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindBvTrace", boxed)]
pub fn fmt_grind_bv_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BV_TRACE.get()))?;
        let types = bv_checks(&stx)?;
        bv_like(m, &stx, types)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.bvCheck",
    decl = "Lean.Fmt.fmtGrindBvCheck",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:621"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindBvCheck", boxed)]
pub fn fmt_grind_bv_check(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BV_CHECK.get()))?;
        let types = bv_checks(&stx)?;
        let lrat_file = arg_of(&stx, 3, K_STR.get())?;
        let lhs = keyword_with_config(m, &stx)?;
        let types = fmt_opt(m, types)?;
        let lrat_file = fmt(m, lrat_file)?;
        Ok(l::blocks(
            &[lhs.into(), types.into(), lrat_file.into()],
            l::BlocksFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.bvDecidePush",
    decl = "Lean.Fmt.fmtGrindBvDecidePush",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Interactive.lean:632"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindBvDecidePush", boxed)]
pub fn fmt_grind_bv_decide_push(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BV_DECIDE_PUSH.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_OPT_CONFIG.get()))?;
        keyword_with_config(m, &stx)
    })
}
